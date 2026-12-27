import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s28584 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212047908880) (lf 57349) (lf 57349)) (node (lf 10773348927598900822020) (lf 9298239960631389061144) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1728595) (lf 9298240000213807661152) (lf 1728595) (lf 1728595)) (node (lf 13724918087124272316468) (lf 134153237332056) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 11476770955) (lf 963877534721294388) (lf 11476770955) (lf 11476770955)) (node (lf 1974417) (lf 819754091852234796) (lf 1974417) (lf 1974417)) (node (lf 12839492374438441861148) (lf 122604942458892) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846119099) (lf 129749620391944) (lf 16846119099) (lf 16846119099))) (node (node (lf 99516071190675) (lf 8264825971336519286800) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107989974220161174) (lf 9150404814656219037748) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1876069) (lf 1044957720103157796) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 765693305077186580) (lf 3211529) (lf 3211529))) (node (node (lf 51129237020685) (lf 810731499300421656) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630279) (lf 8265069188806141919290) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 12818513976) (lf 16040943819) (lf 16040943819)) (node (lf 3342667) (lf 1098969576328593446) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1204363) (lf 109962102767640) (lf 1204363) (lf 1204363)) (node (lf 15503581351) (lf 810733699129049116) (lf 15503581351) (lf 15503581351)) (node (lf 16443400341) (lf 122606552645640) (lf 16443400341) (lf 16443400341)) (node (lf 16980549813) (lf 1099008066416705644) (lf 16980549813) (lf 16980549813))) (node (node (lf 9731940485) (lf 13423370304) (lf 9731940485) (lf 9731940485)) (node (lf 102816619585683) (lf 927843783054671916) (lf 102816619585683) (lf 102816619585683)) (node (lf 16980386013) (lf 81368088772628) (lf 16980386013) (lf 16980386013)) (node (lf 1153060609606975708) (lf 8707529812508821061644) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3691192343) (lf 1116971880478507024) (lf 3691192343) (lf 3691192343)) (node (lf 67623924883483) (lf 1135017069340753972) (lf 67623924883483) (lf 67623924883483)) (node (lf 16443547813) (lf 122606687289382) (lf 16443547813) (lf 16443547813)) (node (lf 3244315) (lf 6272640672762163413028) (lf 3244315) (lf 3244315))) (node (node (lf 778255) (lf 6862999526919656341528) (lf 778255) (lf 778255)) (node (lf 8486466157489704943750) (lf 1117005965339246656) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177957) (lf 115461539381316) (lf 16175177957) (lf 16175177957)) (node (lf 3342681) (lf 8707908131370195288106) (lf 3342681) (lf 3342681)))) (node (node (node (lf 10000375941) (lf 89620667170844) (lf 10000375941) (lf 10000375941)) (node (lf 102816082649227) (lf 8855274910680699322396) (lf 102816082649227) (lf 102816082649227)) (node (lf 1108007568553951430) (lf 122609640030216) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577650871) (lf 1062930883167813640) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706439) (lf 963883580894396494) (lf 13892706439) (lf 13892706439)) (node (lf 7852171315) (lf 131954818023468) (lf 7852171315) (lf 7852171315)) (node (lf 1843297) (lf 1062954525352886292) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 765688906225369100) (lf 2023663) (lf 2023663))) (node (node (lf 48930482233365) (lf 109960826978320) (lf 48930482233365) (lf 48930482233365)) (node (lf 8389091357) (lf 837769590544482358) (lf 8389091357) (lf 8389091357)) (node (lf 16577781959) (lf 909820589593149482) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 9002812838871671652388) (lf 3162411) (lf 3162411))) (node (node (lf 8191210140627507527822) (lf 9150404799263056248856) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15772377291) (lf 981902379933450326) (lf 15772377291) (lf 15772377291)) (node (lf 1974385) (lf 134155384815684) (lf 1974385) (lf 1974385)) (node (lf 3211625) (lf 108857557303352) (lf 3211625) (lf 3211625)))) (node (node (node (lf 891803995751956615) (lf 13086752812) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 59926403915789) (lf 1135017067730141212) (lf 59926403915789) (lf 59926403915789)) (node (lf 67626072694811) (lf 1004384090159480844) (lf 67626072694811) (lf 67626072694811)) (node (lf 140754200477940) (lf 97861098684424) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10403094675) (lf 1135026965952036954) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573461) (lf 1135030259721961516) (lf 134702322573461) (lf 134702322573461)) (node (lf 106994141370981130044981282) (lf 122606552907812) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050865) (lf 990868890010189836) (lf 17249050865) (lf 17249050865))) (node (node (lf 6107127827) (lf 9150548910053085855760) (lf 6107127827) (lf 6107127827)) (node (lf 1564859) (lf 9150512902146787754038) (lf 1564859) (lf 1564859)) (node (lf 136905372803301) (lf 1004411580500721714) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375425) (lf 945846087607533604) (lf 3375425) (lf 3375425))) (node (node (lf 15100813465) (lf 1080973871933161496) (lf 15100813465) (lf 15100813465)) (node (lf 7449731143) (lf 9150548944137946316878) (lf 7449731143) (lf 7449731143)) (node (lf 7718199347) (lf 115461539430482) (lf 7718199347) (lf 7718199347)) (node (lf 3424633) (lf 1099005860212703300) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 155655) (lf 1080953530431176720) (lf 155655) (lf 155655)) (node (lf 15369281669) (lf 819740897712635932) (lf 15369281669) (lf 15369281669)) (node (lf 12470512453668972421186) (lf 12818571332) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 136905641320629) (lf 1044957723861254236) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13624369291) (lf 837769590745808950) (lf 13624369291) (lf 13624369291)) (node (lf 32439150206995) (lf 1008905279020367916) (lf 32439150206995) (lf 32439150206995)) (node (lf 15101305051) (lf 1062954524816015372) (lf 15101305051) (lf 15101305051)) (node (lf 68727732019293) (lf 115454627168264) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12147925139) (lf 702640709660016656) (lf 12147925139) (lf 12147925139)) (node (lf 31339772813337) (lf 109963242897460) (lf 31339772813337) (lf 31339772813337)) (node (lf 7047258149) (lf 1098968476817285156) (lf 7047258149) (lf 7047258149)) (node (lf 3326217) (lf 9002812830075578630164) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230805) (lf 109961363685400) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027736550504384708614) (lf 9298276008120105762874) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772246187) (lf 127556167467064) (lf 15772246187) (lf 15772246187)) (node (lf 3260753) (lf 1044926379995103270) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1597587) (lf 963877532842246168) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 8264952078723155656732) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 134155184259220) (lf 122606955347976) (lf 134155184259220) (lf 134155184259220)) (node (lf 8121147479) (lf 765688905285599240) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973575) (lf 136352529055808) (lf 1140973575) (lf 1140973575)) (node (lf 6863008549520194945170) (lf 1135009369000722476) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1810589) (lf 122605479165972) (lf 1810589) (lf 1810589)) (node (lf 1056863) (lf 738667309266403340) (lf 1056863) (lf 1056863))) (node (node (lf 10268893319) (lf 7600869285471334072336) (lf 10268893319) (lf 10268893319)) (node (lf 1126004372998078618) (lf 9150512901047276126260) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7986815079) (lf 1062954526560845862) (lf 7986815079) (lf 7986815079)) (node (lf 3490079) (lf 8560036937906308562980) (lf 3490079) (lf 3490079))) (node (node (lf 1319055) (lf 7896017195049270280216) (lf 1319055) (lf 1319055)) (node (lf 15570903238) (lf 1080987063388209216) (lf 15570903238) (lf 15570903238)) (node (lf 7584211023) (lf 14965997636) (lf 7584211023) (lf 7584211023)) (node (lf 3244381) (lf 1044932977064607794) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1105927) (lf 981891931620196380) (lf 1105927) (lf 1105927)) (node (lf 1053944579064422562) (lf 927827290380304412) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 9076798001593970114710) (lf 122610311200776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077753) (lf 90164517175304) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9346855575561) (lf 1080977171206242382) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825639461) (lf 1080977167783411756) (lf 3825639461) (lf 3825639461)) (node (lf 123709958095008) (lf 1099000914557960212) (lf 123709958095008) (lf 123709958095008)) (node (lf 1958079) (lf 8707628891700623392780) (lf 1958079) (lf 1958079))) (node (node (lf 48932092846089) (lf 1116971880478670864) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362444829) (lf 963870381587300406) (lf 4362444829) (lf 4362444829)) (node (lf 1908841) (lf 122606955724842) (lf 1908841) (lf 1908841)) (node (lf 3522863) (lf 90165859516452) (lf 3522863) (lf 3522863))) (node (node (lf 4362346525) (lf 9150422813661565763608) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 1008926176720978010) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192107241) (lf 1044943978019749958) (lf 132507192107241) (lf 132507192107241)) (node (lf 3178861) (lf 127550328864824) (lf 3178861) (lf 3178861)))) (node (node (node (lf 9739988966106397196292) (lf 119857706909740) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11142328850567594819598) (lf 8855364982673246896156) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9224371956933029675210) (lf 860278797688422412) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 4563861512) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 1135030264486920288) (lf 14161207443) (lf 14161207443)) (node (lf 134152566751380) (lf 6863008546213539004462) (lf 134152566751380) (lf 134152566751380)) (node (lf 1876163) (lf 909817291058266148) (lf 1876163) (lf 1876163)) (node (lf 17248952545) (lf 9003074034455920082956) (lf 17248952545) (lf 17248952545))) (node (node (lf 10537361547) (lf 9298239956233342550032) (lf 10537361547) (lf 10537361547)) (node (lf 565315) (lf 9298276005921082507318) (lf 565315) (lf 565315)) (node (lf 16712081641) (lf 1004423675128807474) (lf 16712081641) (lf 16712081641)) (node (lf 3547567) (lf 1098968476817227812) (lf 3547567) (lf 3547567))) (node (node (lf 319523) (lf 8265069170114444247064) (lf 319523) (lf 319523)) (node (lf 999912930287337614) (lf 9150593980134220103758) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662515) (lf 1044957723190165586) (lf 16443662515) (lf 16443662515)) (node (lf 3187075) (lf 1044946171204403274) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 878300893584719896) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 927827290380140572) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698602707) (lf 105012755791880) (lf 14698602707) (lf 14698602707)) (node (lf 139104933028069) (lf 1099000919389798492) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 24740957921293) (lf 102265520652346) (lf 24740957921293) (lf 24740957921293)) (node (lf 92487031319406406334308386) (lf 837769590141796396) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16980353243) (lf 860277698713649172) (lf 16980353243) (lf 16980353243)) (node (lf 8389566573) (lf 134148203937800) (lf 8389566573) (lf 8389566573))) (node (node (lf 10268876933) (lf 8264843985735028801552) (lf 10268876933) (lf 10268876933)) (node (lf 66524279136281) (lf 1116991671687970868) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852564549) (lf 860285396503117862) (lf 7852564549) (lf 7852564549)) (node (lf 3326221) (lf 1062930883168108564) (lf 3326221) (lf 3326221))) (node (node (lf 121506840682637) (lf 1080947480969183256) (lf 121506840682637) (lf 121506840682637)) (node (lf 127008023060679) (lf 123158724870208) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930605) (lf 134153237332024) (lf 68727060930605) (lf 68727060930605)) (node (lf 3277139) (lf 93464394399786) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2483101701) (lf 1116982327987077144) (lf 2483101701) (lf 2483101701)) (node (lf 15570616484) (lf 819740898383806492) (lf 15570616484) (lf 15570616484)) (node (lf 1761367) (lf 14965735432) (lf 1761367) (lf 1761367)) (node (lf 16712130803) (lf 76971719622664) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301985295) (lf 117661166649379) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 123151745286188) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 794719) (lf 945860935041040404) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 8707601870102859120652) (lf 2105591) (lf 2105591))) (node (node (lf 14429642899) (lf 8855247882485865283600) (lf 14429642899) (lf 14429642899)) (node (lf 4362559533) (lf 8855401024664405458996) (lf 4362559533) (lf 4362559533)) (node (lf 7986798631) (lf 1098969576328912934) (lf 7986798631) (lf 7986798631)) (node (lf 3227941) (lf 765702101170208804) (lf 3227941) (lf 3227941))) (node (node (lf 1269903) (lf 9150395792063801491480) (lf 1269903) (lf 1269903)) (node (lf 50033081278475) (lf 1135039055815114816) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194343) (lf 127556167467076) (lf 16175194343) (lf 16175194343)) (node (lf 3440993) (lf 9003056040948131495986) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4764803079) (lf 95668450738220) (lf 4764803079) (lf 4764803079)) (node (lf 3020251173) (lf 1116978477548437532) (lf 3020251173) (lf 3020251173)) (node (lf 66526963769369) (lf 129755190755336) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445950943320) (lf 91263223513096) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 87970662170764) (lf 1008923975214694486) (lf 87970662170764) (lf 87970662170764)) (node (lf 64325255864357) (lf 1080981565829988396) (lf 64325255864357) (lf 64325255864357)) (node (lf 843877) (lf 1004396186398179364) (lf 843877) (lf 843877)) (node (lf 8658067521) (lf 76971719983116) (lf 8658067521) (lf 8658067521))) (node (node (lf 87971199107220) (lf 1080973871396290576) (lf 87971199107220) (lf 87971199107220)) (node (lf 8389042221) (lf 1135007169977516086) (lf 8389042221) (lf 8389042221)) (node (lf 1621357445551800420) (lf 1062942977796333610) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3277107) (lf 1098968476816965668) (lf 3277107) (lf 3277107))) (node (node (lf 6509830169) (lf 1008889885857677336) (lf 6509830169) (lf 6509830169)) (node (lf 15906611341) (lf 1117015866312949856) (lf 15906611341) (lf 15906611341)) (node (lf 17248952557) (lf 1099000917913403462) (lf 17248952557) (lf 17248952557)) (node (lf 3375473) (lf 1098999263142838328) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1188963496839159812) (lf 138549404860460) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 11745419407) (lf 8855446047466539712540) (lf 11745419407) (lf 11745419407)) (node (lf 9224371956382669815962) (lf 122604942196748) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 120952453529608) (lf 16980599027) (lf 16980599027))) (node (node (lf 7748434236364146507923) (lf 5756068777307456864272) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 927851486078681134) (lf 1499191) (lf 1499191)) (node (lf 1892547) (lf 105014367027236) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 738671707312914452) (lf 3219847) (lf 3219847))) (node (node (lf 14698111123) (lf 6715317487938654404632) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 1080966172667019322) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 1099000916571226162) (lf 1925227) (lf 1925227)) (node (lf 3260741) (lf 9003074047650059616292) (lf 3260741) (lf 3260741))) (node (node (lf 1368227) (lf 9150548914451132366872) (lf 1368227) (lf 1368227)) (node (lf 7584096335) (lf 9298276019115222040654) (lf 7584096335) (lf 7584096335)) (node (lf 16846315699) (lf 1099000918718709842) (lf 16846315699) (lf 16846315699)) (node (lf 3383707) (lf 1062977062656868440) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 878304192119652376) (lf 1138823) (lf 1138823)) (node (lf 10847144907794593103878) (lf 1080949679992438812) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16309182611) (lf 81370235961352) (lf 16309182611) (lf 16309182611)) (node (lf 136905641205941) (lf 1099005865245966440) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9887652997285959254020) (lf 1008913531397734458) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 100617462112403) (lf 1080963973643681836) (lf 100617462112403) (lf 100617462112403)) (node (lf 139103053766813) (lf 860280997248581652) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719085) (lf 6272559594774731063308) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12147990677) (lf 109960826814480) (lf 12147990677) (lf 12147990677)) (node (lf 66524816023577) (lf 981894682009878580) (lf 66524816023577) (lf 66524816023577)) (node (lf 16443580645) (lf 105014501081126) (lf 16443580645) (lf 16443580645)) (node (lf 3293461) (lf 1062930883168206868) (lf 3293461) (lf 3293461))) (node (node (lf 990879889489084564) (lf 783709902341521432) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486466157489772093634) (lf 963883575726948416) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429788191944845590572) (lf 122608834625604) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3178841) (lf 1062942977796112426) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630618117) (lf 89620667007004) (lf 4630618117) (lf 4630618117)) (node (lf 58827831894059) (lf 837755296893321244) (lf 58827831894059) (lf 58827831894059)) (node (lf 103367511432038939215052822) (lf 122608834625544) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880279) (lf 738671705165299720) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892722831) (lf 123158725681248) (lf 13892722831) (lf 13892722831)) (node (lf 31339638579221) (lf 113263120072748) (lf 31339638579221) (lf 31339638579221)) (node (lf 1843423) (lf 1004423673115541524) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 747674509863337996) (lf 2056439) (lf 2056439))) (node (node (lf 7896026202252887867526) (lf 900819990696345616) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3959857181) (lf 9150593965840568942644) (lf 3959857181) (lf 3959857181)) (node (lf 15638257863) (lf 122606955462698) (lf 15638257863) (lf 15638257863)) (node (lf 3162407) (lf 8707628904894762926116) (lf 3162407) (lf 3162407))) (node (node (lf 1564823) (lf 900819991233216536) (lf 1564823) (lf 1564823)) (node (lf 12175328519691862294538) (lf 1008919579651211342) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911055) (lf 129749620613188) (lf 16040911055) (lf 16040911055)) (node (lf 3162467) (lf 120952453627960) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355835527) (lf 100060054863916) (lf 13355835527) (lf 13355835527)) (node (lf 7315234859) (lf 981894680399265820) (lf 7315234859) (lf 7315234859)) (node (lf 1549304248956297240) (lf 134148203995144) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 136905775554793) (lf 93463052107784) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3422773267) (lf 1135024766928781398) (lf 3422773267) (lf 3422773267)) (node (lf 7852171285) (lf 1080983764853276716) (lf 7852171285) (lf 7852171285)) (node (lf 876647) (lf 105014366765092) (lf 876647) (lf 876647)) (node (lf 8657969249) (lf 891789696731480076) (lf 8657969249) (lf 8657969249))) (node (node (lf 10738671764) (lf 9150512881256066826256) (lf 10738671764) (lf 10738671764)) (node (lf 532543) (lf 1080973873946427446) (lf 532543) (lf 532543)) (node (lf 136905372803303) (lf 105015306289202) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424567) (lf 1062939679261229092) (lf 3424567) (lf 3424567))) (node (node (lf 10805813401) (lf 927851484602286104) (lf 10805813401) (lf 10805813401)) (node (lf 129757137682572) (lf 1135043458961997944) (lf 129757137682572) (lf 129757137682572)) (node (lf 7852679251) (lf 1044957722653294666) (lf 7852679251) (lf 7852679251)) (node (lf 3277173) (lf 120952453791812) (lf 3277173) (lf 3277173)))) (node (node (node (lf 2885902347) (lf 1135002774548742190) (lf 2885902347) (lf 2885902347)) (node (lf 8781505959233624260750) (lf 810743593928343596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725718605853) (lf 1004411577950584844) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315739) (lf 108856349327368) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182836931263069331474) (lf 6862873421732043227152) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 135801968418983) (lf 819754092523339828) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925283) (lf 990882084351082532) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 747678905762365460) (lf 3293443) (lf 3293443))) (node (node (lf 8043618171440365453450) (lf 8264843990133075312664) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 178125514752004) (lf 1008916280176803898) (lf 178125514752004) (lf 178125514752004)) (node (lf 16040960235) (lf 122608834625592) (lf 16040960235) (lf 16040960235)) (node (lf 3260743) (lf 91264028966950) (lf 3260743) (lf 3260743))) (node (node (lf 55528894341157) (lf 8855446045267516456984) (lf 55528894341157) (lf 55528894341157)) (node (lf 184725470445646) (lf 8855446079352376918102) (lf 184725470445646) (lf 184725470445646)) (node (lf 68727597867123) (lf 127558314950744) (lf 68727597867123) (lf 68727597867123)) (lf 13423370275))))) (node (node (node (node (node (lf 90117) (lf 109964250185744) (lf 90117) (lf 90117)) (node (lf 88255274414894044026257412) (lf 9298275989428408090648) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 63228026216531) (lf 9298276029010826690656) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936101522781798452) (lf 134148203995224) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13624254603) (lf 1008913530995081268) (lf 13624254603) (lf 13624254603)) (node (lf 16107552912) (lf 837768490630152236) (lf 16107552912) (lf 16107552912)) (node (lf 1567320846287716380) (lf 1004423672578670604) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 9298289549712696230074) (lf 134148203773960) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10268876947) (lf 8855121781696298680336) (lf 10268876947) (lf 10268876947)) (node (lf 1107989974220062870) (lf 837768491032854580) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7315726437) (lf 1062954526426628132) (lf 7315726437) (lf 7315726437)) (node (lf 3227913) (lf 765693306419363860) (lf 3227913) (lf 3227913))) (node (node (lf 6241361941) (lf 819738698689380376) (lf 6241361941) (lf 6241361941)) (node (lf 47834057990151) (lf 8043744288718243676218) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943787) (lf 6376063032) (lf 16040943787) (lf 16040943787)) (node (lf 3178833) (lf 1062940778772856870) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335435) (lf 109964250251288) (lf 1335435) (lf 1335435)) (node (lf 12282290311) (lf 900818891990007836) (lf 12282290311) (lf 12282290311)) (node (lf 16443482261) (lf 105014500835336) (lf 16443482261) (lf 16443482261)) (node (lf 16443547829) (lf 666609712007053320) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537279629) (lf 113262784528448) (lf 10537279629) (lf 10537279629)) (node (lf 133603213631667) (lf 1008908577555300396) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101304989) (lf 105013293023252) (lf 15101304989) (lf 15101304989)) (node (lf 1153060609606910172) (lf 6125057699778824273932) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 5838675991) (lf 6715425569931664982032) (lf 5838675991) (lf 5838675991)) (node (lf 102816351084699) (lf 7896134304032744914996) (lf 102816351084699) (lf 102816351084699)) (node (lf 1099008067021611172) (lf 1004423674323501094) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3359007) (lf 747687701855387684) (lf 3359007) (lf 3359007))) (node (node (lf 86441664369572614215221262) (lf 810731500105793560) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15570903238) (lf 981902372551442496) (lf 15570903238) (lf 15570903238)) (node (lf 16980517101) (lf 122609640030276) (lf 16980517101) (lf 16980517101)) (node (lf 3359067) (lf 9003074050948594499626) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074117765) (lf 107212853215260) (lf 11074117765) (lf 11074117765)) (node (lf 129205167055019) (lf 9150422815860589019164) (lf 129205167055019) (lf 129205167055019)) (node (lf 999917328870719638) (lf 12818513928) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9150697582724241866934) (lf 1098959680723648520) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892968591) (lf 963883583041880142) (lf 13892968591) (lf 13892968591)) (node (lf 29140480991253) (lf 136352864600108) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510321753) (lf 1062972117538930708) (lf 6510321753) (lf 6510321753)) (node (lf 2023647) (lf 765688907030675468) (lf 2023647) (lf 2023647))) (node (node (lf 31337759285257) (lf 927820693310537744) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362510381) (lf 9150422830154240180278) (lf 4362510381) (lf 4362510381)) (node (lf 16577781927) (lf 945860936517435434) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 90164517339172) (lf 3244331) (lf 3244331))) (node (node (lf 1318945) (lf 9297978751853001097240) (lf 1318945) (lf 1318945)) (node (lf 14698504331) (lf 1008923977697722454) (lf 14698504331) (lf 14698504331)) (node (lf 7584211049) (lf 1004418178912763974) (lf 7584211049) (lf 7584211049)) (node (lf 3260777) (lf 111056580591672) (lf 3260777) (lf 3260777)))) (node (node (node (lf 13745036271623) (lf 13423108140) (lf 13745036271623) (lf 13745036271623)) (node (lf 7315234829) (lf 7896134290838605381660) (lf 7315234829) (lf 7315234829)) (node (lf 104575551798932480008470554) (lf 860277698176778252) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905708437736) (lf 97862440861704) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12013707411) (lf 1080987066810892384) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 1117024657037197356) (lf 134702322458773) (lf 134702322458773)) (node (lf 1892581) (lf 891817740586237988) (lf 1892581) (lf 1892581)) (node (lf 17249050849) (lf 1062926485121859596) (lf 17249050849) (lf 17249050849))) (node (node (lf 6107389979) (lf 9150593946049359642640) (lf 6107389979) (lf 6107389979)) (node (lf 1564855) (lf 8855446061760190873654) (lf 1564855) (lf 1564855)) (node (lf 16175145189) (lf 1004418177570586674) (lf 16175145189) (lf 16175145189)) (node (lf 3440961) (lf 990882084149723172) (lf 3440961) (lf 3440961))) (node (node (lf 15100813457) (lf 1117002668952191000) (lf 15100813457) (lf 15100813457)) (node (lf 131405532717255) (lf 9298122896727891165262) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577896691) (lf 122609640079442) (lf 16577896691) (lf 16577896691)) (node (lf 3449251) (lf 1099008059235991620) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155659) (lf 734172511369134104) (lf 155659) (lf 155659)) (node (lf 1026919682161262724) (lf 837755296490553372) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12470404365078690807826) (lf 122609640030271) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980549875) (lf 1062970465587028060) (lf 16980549875) (lf 16980549875))) (node (node (lf 13624500363) (lf 107214598045750) (lf 13624500363) (lf 13624500363)) (node (lf 32439284424723) (lf 1080962874132037676) (lf 32439284424723) (lf 32439284424723)) (node (lf 139103322218715) (lf 1062926485121916940) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889558125) (lf 120952453791752) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 99516339658901) (lf 6641530507245635469328) (lf 99516339658901) (lf 99516339658901)) (node (lf 66524279136309) (lf 927840484519837748) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852630117) (lf 1099000915631702052) (lf 7852630117) (lf 7852630117)) (node (lf 3178765) (lf 81368424316948) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230797) (lf 927825091356885016) (lf 121506572230797) (lf 121506572230797)) (node (lf 118211393167559) (lf 113263120072768) (lf 118211393167559) (lf 118211393167559)) (node (lf 9224444023324234301610) (lf 127558314950712) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342673) (lf 1062940778773020710) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7158066364012550996100) (lf 981891931351760920) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368229) (lf 8855247889082935050268) (lf 1368229) (lf 1368229)) (node (lf 16376283284) (lf 105015306240008) (lf 16376283284) (lf 16376283284)) (node (lf 8121147447) (lf 801717702841434120) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154255887) (lf 138549404860480) (lf 3154255887) (lf 3154255887)) (node (lf 8929061901273753084066) (lf 13422297132) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16980353181) (lf 1004411578487455764) (lf 16980353181) (lf 16980353181)) (node (lf 909407) (lf 7305649320498383061004) (lf 909407) (lf 909407))) (node (node (lf 12282175639) (lf 7896017190651223769104) (lf 12282175639) (lf 12282175639)) (node (lf 1126004372998013082) (lf 9298086853637220974644) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7047274567) (lf 1062940778773078054) (lf 7047274567) (lf 7047274567)) (node (lf 3522847) (lf 8707610890496253411364) (lf 3522847) (lf 3522847))) (node (node (lf 1564833) (lf 8043591147639215128600) (lf 1564833) (lf 1564833)) (node (lf 15570903238) (lf 1117015860944044096) (lf 15570903238) (lf 15570903238)) (node (lf 7584210991) (lf 120959097602116) (lf 7584210991) (lf 7584210991)) (node (lf 3277149) (lf 1098976173398360114) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1006706695) (lf 1008913529384468508) (lf 1006706695) (lf 1006706695)) (node (lf 1053937981793255562) (lf 981870486714056732) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 66526963769431) (lf 127556167467016) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528305946681) (lf 909817289648668680) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1140957193) (lf 1117005970372755534) (lf 1140957193) (lf 1140957193)) (node (lf 3825639445) (lf 1117005965339246636) (lf 3825639445) (lf 3825639445)) (node (lf 1153045214564941984) (lf 860278799299035172) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445859000902036996286) (lf 9002776796880513089548) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 84628054252200188107210772) (lf 927851484065415184) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389140525) (lf 1008906378532094006) (lf 8389140525) (lf 8389140525)) (node (lf 66528037642343) (lf 1004423674591936554) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162419) (lf 990882084149461028) (lf 3162419) (lf 3162419))) (node (node (lf 6509830173) (lf 9297996766251510611992) (lf 6509830173) (lf 6509830173)) (node (lf 15906611403) (lf 1117012567778066522) (lf 15906611403) (lf 15906611403)) (node (lf 16175194349) (lf 1044957722384859206) (lf 16175194349) (lf 16175194349)) (node (lf 3244397) (lf 129749620555832) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1188959098322862084) (lf 123156241842220) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11745452199) (lf 8043744272225569259548) (lf 11745452199) (lf 11745452199)) (node (lf 8191345281055680184474) (lf 1004393985764278284) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615707) (lf 108856349229064) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013756563) (lf 1117024657037197347) (lf 12013756563) (lf 12013756563)) (node (lf 1098977826827436180) (lf 819750793988456494) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1876131) (lf 1004413778584485924) (lf 1876131) (lf 1876131)) (node (lf 1157563659344281824) (lf 6272631656766815633428) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 12550643867) (lf 9298275985030361579536) (lf 12550643867) (lf 12550643867)) (node (lf 581699) (lf 109963645550650) (lf 581699) (lf 581699)) (node (lf 16175145161) (lf 1044940128856637490) (lf 16175145161) (lf 16175145161)) (node (lf 3178821) (lf 8707854084876131860516) (lf 3178821) (lf 3178821))) (node (node (lf 352291) (lf 8855364980474223640600) (lf 352291) (lf 352291)) (node (lf 1071978770998050958) (lf 9298167932724164952142) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880275) (lf 1062964973599031378) (lf 16577880275) (lf 16577880275)) (node (lf 3219847) (lf 1044956066809086040) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 819744752580083736) (lf 1204357) (lf 1204357)) (node (lf 56628003266567) (lf 963856087935975452) (lf 56628003266567) (lf 56628003266567)) (node (lf 16309215443) (lf 76972189384712) (lf 16309215443) (lf 16309215443)) (node (lf 16980582645) (lf 1062977068226936936) (lf 16980582645) (lf 16980582645))) (node (node (lf 80999653353768227677749252) (lf 109964250529850) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 92487031301390908245950482) (lf 100059853537324) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14832853149) (lf 1004392886789505044) (lf 14832853149) (lf 14832853149)) (node (lf 8389566557) (lf 1099008059235991560) (lf 8389566557) (lf 8389566557))) (node (node (lf 12147957909) (lf 8855139796094808195088) (lf 12147957909) (lf 12147957909)) (node (lf 35737953542169) (lf 1135006070465888308) (lf 35737953542169) (lf 35737953542169)) (node (lf 7852564517) (lf 1004400584578973734) (lf 7852564517) (lf 7852564517)) (node (lf 3178773) (lf 1098959680723943444) (lf 3178773) (lf 3178773))) (node (node (lf 121506572181645) (lf 1116976278525018136) (lf 121506572181645) (lf 121506572181645)) (node (lf 118210990497927) (lf 131954818023488) (lf 118210990497927) (lf 118210990497927)) (node (lf 13429788193594314408036) (lf 134148203995192) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424599) (lf 1062942977796014122) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630585349) (lf 1116999920173121560) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 900819991501651996) (lf 1400875) (lf 1400875)) (node (lf 48934106587207) (lf 12818350088) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130791) (lf 1044912086343319560) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956875) (lf 117661167542358) (lf 9731956875) (lf 9731956875)) (node (lf 1482805) (lf 131948912050220) (lf 1482805) (lf 1482805)) (node (lf 778331) (lf 1004418175557320724) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 9002749775282748817420) (lf 2105583) (lf 2105583))) (node (node (lf 12282159239) (lf 9150395787665754980368) (lf 12282159239) (lf 12282159239)) (node (lf 4362559517) (lf 9298122882434240004148) (lf 4362559517) (lf 4362559517)) (node (lf 6912794663) (lf 1099000915765919782) (lf 6912794663) (lf 6912794663)) (node (lf 3260709) (lf 765702102512386084) (lf 3260709) (lf 3260709))) (node (node (lf 1564827) (lf 9297969744653746339864) (lf 1564827) (lf 1564827)) (node (lf 12175328519692063694914) (lf 1135043453861691456) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194319) (lf 127550328922180) (lf 16175194319) (lf 16175194319)) (node (lf 3490145) (lf 108856349327416) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4764917767) (lf 98966985670700) (lf 4764917767) (lf 4764917767)) (node (lf 24741897609229) (lf 1134992876326354972) (lf 24741897609229) (lf 24741897609229)) (node (lf 1549304248956297302) (lf 129749620613128) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 113643749955258445950943288) (lf 91265370996744) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1204243) (lf 1008923977362178134) (lf 1204243) (lf 1204243)) (node (lf 64325255864341) (lf 1117010363385823276) (lf 64325255864341) (lf 64325255864341)) (node (lf 942181) (lf 860285396368900132) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 1044912086343680012) (lf 8658034801) (lf 8658034801))) (node (node (lf 87971199107220) (lf 1117002668415320080) (lf 87971199107220) (lf 87971199107220)) (node (lf 8389042205) (lf 927851486615552054) (lf 8389042205) (lf 8389042205)) (node (lf 1621361843598311524) (lf 1062972119015325738) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3309875) (lf 909817289648930852) (lf 3309875) (lf 3309875))) (node (node (lf 4362346513) (lf 1080947480969347096) (lf 4362346513) (lf 4362346513)) (node (lf 15839494346) (lf 1135030264822464608) (lf 15839494346) (lf 15839494346)) (node (lf 17248952553) (lf 111063492919370) (lf 17248952553) (lf 17248952553)) (node (lf 3539313) (lf 1062977062656868408) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1138699) (lf 837765199141748782) (lf 1138699) (lf 1138699)) (node (lf 16040452263) (lf 9150593952646429409308) (lf 16040452263) (lf 16040452263)) (node (lf 1810525) (lf 105012756250636) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 127550328602632) (lf 16980599019) (lf 16980599019))) (node (node (lf 1220629) (lf 684626311150501904) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 1008916279371497518) (lf 31339772796967) (lf 31339772796967)) (node (lf 1892515) (lf 90166329540644) (lf 1892515) (lf 1892515)) (node (lf 3227907) (lf 738671708655091732) (lf 3227907) (lf 3227907))) (node (node (lf 12550627467) (lf 702645109048705048) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 1116994970222854202) (lf 1663171) (lf 1663171)) (node (lf 7315742795) (lf 12818350136) (lf 7315742795) (lf 7315742795)) (node (lf 3293509) (lf 765703199876530214) (lf 3293509) (lf 3293509))) (node (node (lf 1400995) (lf 8265123213309972791320) (lf 1400995) (lf 1400995)) (node (lf 6510206993) (lf 8265123247394833252438) (lf 6510206993) (lf 6510206993)) (node (lf 16309182643) (lf 122610311200856) (lf 16309182643) (lf 16309182643)) (node (lf 3441023) (lf 9003056064037875679324) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1204359) (lf 89620398735384) (lf 1204359) (lf 1204359)) (node (lf 10847144912192639614982) (lf 1116978477548273692) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8929206034056095482002) (lf 122605478772744) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114357) (lf 1099005860212703327) (lf 16712114357) (lf 16712114357))) (node (node (lf 86321394720907) (lf 1116994973108994106) (lf 86321394720907) (lf 86321394720907)) (node (lf 133602945179827) (lf 1116992771199516716) (lf 133602945179827) (lf 133602945179827)) (node (lf 1843421) (lf 1004396185324437524) (lf 1843421) (lf 1843421)) (node (lf 139104664527069) (lf 666609714423037964) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12147925125) (lf 927820693310373904) (lf 12147925125) (lf 12147925125)) (node (lf 11511308765289750364184) (lf 1008916279774150708) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 15638241445) (lf 122606687125542) (lf 15638241445) (lf 15638241445)) (node (lf 3326229) (lf 1098959680724041748) (lf 3326229) (lf 3326229))) (node (node (lf 990879889489084556) (lf 900815593186639896) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 7896134315035445444742) (lf 981897974504865856) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104396091627) (lf 111063492804676) (lf 139104396091627) (lf 139104396091627)) (node (lf 3211609) (lf 990885382684606506) (lf 3211609) (lf 3211609)))) (node (node (node (lf 2483200005) (lf 85766403620892) (lf 2483200005) (lf 2483200005)) (node (lf 58827026554891) (lf 900822190524940316) (lf 58827026554891) (lf 58827026554891)) (node (lf 135804116164807) (lf 111057050353672) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880247) (lf 765693303332175880) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222795) (lf 131954818703472) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864371) (lf 117661166649388) (lf 64325255864371) (lf 64325255864371)) (node (lf 1827035) (lf 1044940126843371540) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 8560036924712169029644) (lf 2056431) (lf 2056431))) (node (node (lf 1253401) (lf 8264961079325340647440) (lf 1253401) (lf 1253401)) (node (lf 8389091381) (lf 9150666023434607001652) (lf 8389091381) (lf 8389091381)) (node (lf 15638257831) (lf 105014769516586) (lf 15638257831) (lf 15638257831)) (node (lf 3211559) (lf 9002776810074652622884) (lf 3211559) (lf 3211559))) (node (node (lf 1826967) (lf 7600878297068635340824) (lf 1826967) (lf 1826967)) (node (lf 14698537163) (lf 1080977173689270350) (lf 14698537163) (lf 14698537163)) (node (lf 16040911023) (lf 129757338239044) (lf 16040911023) (lf 16040911023)) (node (lf 3195235) (lf 127550328700984) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11208417415) (lf 102265520603180) (lf 11208417415) (lf 11208417415)) (node (lf 59926403964941) (lf 1008916278163537948) (lf 59926403964941) (lf 59926403964941)) (node (lf 51133398278219) (lf 134155384815624) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283625) (lf 93464394285064) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5570256915) (lf 1008926174237950042) (lf 5570256915) (lf 5570256915)) (node (lf 64324987297813) (lf 1135026961187029036) (lf 64324987297813) (lf 64324987297813)) (node (lf 942183) (lf 122606552809508) (lf 942183) (lf 942183)) (node (lf 8657969217) (lf 1044912086343778316) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269787) (lf 9298086833846011674640) (lf 1269787) (lf 1269787)) (node (lf 516155) (lf 1117002670965456950) (lf 516155) (lf 516155)) (node (lf 16175145191) (lf 122607492333618) (lf 16175145191) (lf 16175145191)) (node (lf 3506487) (lf 1098968476817063972) (lf 3506487) (lf 3506487))) (node (node (lf 10805813393) (lf 963880281621315608) (lf 10805813393) (lf 10805813393)) (node (lf 15839494284) (lf 8043744299713359953998) (lf 15839494284) (lf 15839494284)) (node (lf 7852679219) (lf 1062960569982378058) (lf 7852679219) (lf 7852679219)) (node (lf 3309941) (lf 127550328864836) (lf 3309941) (lf 3309941)))) (node (node (node (lf 5033517067) (lf 837768497676632116) (lf 5033517067) (lf 5033517067)) (node (lf 1433745) (lf 819750793317302316) (lf 1433745) (lf 1433745)) (node (lf 68725987057693) (lf 945860934504169484) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846315707) (lf 111055641018376) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182836929063844724740) (lf 684626312492679184) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135801968418967) (lf 900819993112264756) (lf 135801968418967) (lf 135801968418967)) (node (lf 1990851) (lf 1004423674189283364) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 8707610881700160389140) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 8855139800492854706200) (lf 1286173) (lf 1286173)) (node (lf 1459221259480481796) (lf 1080973874214862906) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846266603) (lf 122609103093816) (lf 16846266603) (lf 16846266603)) (node (lf 3293511) (lf 91265371144230) (lf 3293511) (lf 3293511))) (node (node (lf 10773132750418740527108) (lf 9150593950447406153752) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 184724396556304) (lf 9150593986731289870426) (lf 184724396556304) (lf 184724396556304)) (node (lf 68727597867061) (lf 129755190755416) (lf 68727597867061) (lf 68727597867061)) (lf 89619861700624))))) (node (node (node (node (node (lf 155653) (lf 927831143100301328) (lf 155653) (lf 155653)) (node (lf 12148056197) (lf 783712100156801052) (lf 12148056197) (lf 12148056197)) (node (lf 50033618214931) (lf 122606687084582) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104933028083) (lf 134155384815704) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11476787339) (lf 1135014320561684532) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 98960341893164) (lf 1466419) (lf 1466419)) (node (lf 1567320846489067548) (lf 1044940126306500620) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 2072701) (lf 108857557303304) (lf 2072701) (lf 2072701))) (node (node (lf 99516339626131) (lf 9150269686876188377104) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 900822192135553076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852597349) (lf 1062939679261450276) (lf 7852597349) (lf 7852597349)) (node (lf 3260681) (lf 8707628896098669903892) (lf 3260681) (lf 3260681))) (node (node (lf 6241361933) (lf 837753097467297816) (lf 6241361933) (lf 6241361933)) (node (lf 12027664488512300269574) (lf 9298140900131284402234) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846250187) (lf 14965997624) (lf 16846250187) (lf 16846250187)) (node (lf 3211601) (lf 891803991590617126) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597579) (lf 927848735823216664) (lf 1597579) (lf 1597579)) (node (lf 15503646887) (lf 7600869292068403839004) (lf 15503646887) (lf 15503646887)) (node (lf 16376365266) (lf 122606686879752) (lf 16376365266) (lf 16376365266)) (node (lf 9298276040563618513076) (lf 738667307118723080) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10537246853) (lf 123158389325888) (lf 10537246853) (lf 10537246853)) (node (lf 133602945163411) (lf 1080966172666970156) (lf 133602945163411) (lf 133602945163411)) (node (lf 139103322218653) (lf 122605479067668) (lf 139103322218653) (lf 139103322218653)) (node (lf 1139548161054703836) (lf 6272631652368769122316) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 5838921751) (lf 810727102059282448) (lf 5838921751) (lf 5838921751)) (node (lf 855786745484361882) (lf 8265069185507607035956) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892455) (lf 1044940128051331110) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 7453232293481722200100) (lf 3408159) (lf 3408159))) (node (node (lf 1319067) (lf 900818891721572376) (lf 1319067) (lf 1319067)) (node (lf 1646790) (lf 1008926169741606976) (lf 1646790) (lf 1646790)) (node (lf 16980484325) (lf 12818513988) (lf 16980484325) (lf 16980484325)) (node (lf 3391835) (lf 97861098733618) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074183301) (lf 109964250284060) (lf 11074183301) (lf 11074183301)) (node (lf 129204361715851) (lf 9297996768450533867548) (lf 129204361715851) (lf 129204361715851)) (node (lf 1108007568553951382) (lf 14965997576) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 765702099425329160) (lf 2039929) (lf 2039929))) (node (node (lf 7600842263877932630150) (lf 1008919577168183374) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64324987412517) (lf 138551887888428) (lf 64324987412517) (lf 64324987412517)) (node (lf 106390194929471084095537184) (lf 1098983322371915796) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023615) (lf 765688908372852748) (lf 2023615) (lf 2023615))) (node (node (lf 48929945329673) (lf 1008885487811166224) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362510365) (lf 109963377115190) (lf 4362510365) (lf 4362510365)) (node (lf 15503777959) (lf 1004418177033715754) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 891802890870915108) (lf 3359023) (lf 3359023))) (node (node (lf 2214830105) (lf 837753097870065688) (lf 2214830105) (lf 2214830105)) (node (lf 129207314800843) (lf 1080981571735781462) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194665) (lf 122608834773062) (lf 7584194665) (lf 7584194665)) (node (lf 3309929) (lf 115454627168312) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13745036271621) (lf 13423370284) (lf 13745036271621) (lf 13745036271621)) (node (lf 1433647) (lf 8043708243428550230044) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357961242) (lf 738667311078342668) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140754200477928) (lf 1062947375842476040) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 14161191059) (lf 1117015863829921888) (lf 14161191059) (lf 14161191059)) (node (lf 99517749035156) (lf 1135039055815114796) (lf 99517749035156) (lf 99517749035156)) (node (lf 1925349) (lf 1004411579561197604) (lf 1925349) (lf 1925349)) (node (lf 17249018097) (lf 8707908114877520871436) (lf 17249018097) (lf 17249018097))) (node (node (lf 85232590957988797898440714) (lf 9298167898639304491024) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564847) (lf 9150593966940080570422) (lf 1564847) (lf 1564847)) (node (lf 16712016101) (lf 105015306551346) (lf 16712016101) (lf 16712016101)) (node (lf 3506497) (lf 1044925280483475492) (lf 3506497) (lf 3506497))) (node (node (lf 1008894837687255184) (lf 1135017067461705752) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 113813078204559) (lf 8265123242996786741326) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846332147) (lf 1044950575089516626) (lf 16846332147) (lf 16846332147)) (node (lf 3506553) (lf 1044943972181147718) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 89620398571544) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 85766202294300) (lf 1368103) (lf 1368103)) (node (lf 12470512451469747699730) (lf 12818571352) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104664576181) (lf 1062972122370768988) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7453250302387237781643) (lf 109964250497078) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 63225878437907) (lf 1116991671687872556) (lf 63225878437907) (lf 63225878437907)) (node (lf 123709890977949) (lf 1098983321835044876) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926889492573) (lf 127550328864776) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10537345173) (lf 900805697044971536) (lf 10537345173) (lf 10537345173)) (node (lf 35737953558553) (lf 1008905279020466228) (lf 35737953558553) (lf 35737953558553)) (node (lf 7315693637) (lf 860280998456541222) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 909808493555810324) (lf 3244301) (lf 3244301))) (node (node (lf 88521223348365) (lf 963853888912719896) (lf 88521223348365) (lf 88521223348365)) (node (lf 127007486189767) (lf 117661166649408) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941613) (lf 129755190755384) (lf 1941613) (lf 1941613)) (node (lf 3162451) (lf 9003074048749571244070) (lf 3162451) (lf 3162451)))) (node (node (node (lf 872488965) (lf 1008895936929988632) (lf 872488965) (lf 872488965)) (node (lf 1908903) (lf 9150395794262824747036) (lf 1908903) (lf 1908903)) (node (lf 134155184259220) (lf 122607492284424) (lf 134155184259220) (lf 134155184259220)) (node (lf 7986798647) (lf 76969572139016) (lf 7986798647) (lf 7986798647))) (node (node (lf 5301723147) (lf 138551552344128) (lf 5301723147) (lf 5301723147)) (node (lf 8929043885775664726162) (lf 113254932676652) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16980353181) (lf 909808494965243924) (lf 16980353181) (lf 16980353181)) (node (lf 115457138689183988937637950) (lf 738667310608580620) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429659287) (lf 8043591143241168617488) (lf 14429659287) (lf 14429659287)) (node (lf 9224227823600260169882) (lf 8043744285419708792884) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274535) (lf 1062972118746890278) (lf 7047274535) (lf 7047274535)) (node (lf 3178789) (lf 9002758795676143108132) (lf 3178789) (lf 3178789))) (node (node (lf 1826977) (lf 8264952076524132401176) (lf 1826977) (lf 1826977)) (node (lf 1900745) (lf 1135030259721961536) (lf 1900745) (lf 1900745)) (node (lf 7449731119) (lf 120952655151172) (lf 7449731119) (lf 7449731119)) (node (lf 3318163) (lf 1062947375842623538) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543577607) (lf 1134996726765027356) (lf 1543577607) (lf 1543577607)) (node (lf 1053944578863022218) (lf 1008892084880932892) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53332287348761) (lf 127550328922120) (lf 53332287348761) (lf 53332287348761)) (node (lf 70926621024345) (lf 90165859352584) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 9731956877) (lf 981902377450422358) (lf 9731956877) (lf 9731956877)) (node (lf 7852204085) (lf 1135020364117164076) (lf 7852204085) (lf 7852204085)) (node (lf 1153045214564941984) (lf 1004393987374891044) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067577) (lf 8707664920497642422284) (lf 8658067577) (lf 8658067577))) (node (node (lf 84628054252200188107210760) (lf 963880281084444688) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389140509) (lf 1080963973643763766) (lf 8389140509) (lf 8389140509)) (node (lf 13282196226605860044900) (lf 1044940128319766570) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195187) (lf 1044925280483213348) (lf 3195187) (lf 3195187))) (node (node (lf 2214797329) (lf 109961363849240) (lf 2214797329) (lf 2214797329)) (node (lf 14832722061) (lf 1135026966287581274) (lf 14832722061) (lf 14832722061)) (node (lf 16175194345) (lf 1062972120894373958) (lf 16175194345) (lf 16175194345)) (node (lf 3342701) (lf 134148203937848) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1188963496369373188) (lf 123158389325868) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11745452175) (lf 8265105201110486532124) (lf 11745452175) (lf 11745452175)) (node (lf 9224371956933029675162) (lf 860285394758287372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255332443) (lf 111055640920072) (lf 8255332443) (lf 8255332443))) (node (node (lf 14161240211) (lf 1135043453861691459) (lf 14161240211) (lf 14161240211)) (node (lf 1098977826827436180) (lf 837765192497971246) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1925351) (lf 945860936114782244) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 6567779561946705330196) (lf 3162371) (lf 3162371))) (node (node (lf 14698127515) (lf 702645107706527768) (lf 14698127515) (lf 14698127515)) (node (lf 614467) (lf 927843783054721082) (lf 614467) (lf 614467)) (node (lf 16712016073) (lf 1044957721042681906) (lf 16712016073) (lf 16712016073)) (node (lf 3195205) (lf 8707908128071660404772) (lf 3195205) (lf 3195205))) (node (node (lf 417827) (lf 9150512885654113337368) (lf 417827) (lf 417827)) (node (lf 1071978770998018190) (lf 9150666037728258162766) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880243) (lf 1098993770618060882) (lf 16577880243) (lf 16577880243)) (node (lf 3416479) (lf 1062970465587003480) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 878301993096364056) (lf 1335429) (lf 1335429)) (node (lf 56628540137479) (lf 981870486713892892) (lf 56628540137479) (lf 56628540137479)) (node (lf 14430134419) (lf 122604941836296) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028021) (lf 1062977062656868447) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9887580933094851559428) (lf 963872585778118714) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 92487031319405306755432466) (lf 109963377033260) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16980353243) (lf 860278798225293332) (lf 16980353243) (lf 16980353243)) (node (lf 8389501021) (lf 6051198665889813790732) (lf 8389501021) (lf 8389501021))) (node (node (lf 99516339626117) (lf 810727101253910544) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524816023605) (lf 927851486481334324) (lf 66524816023605) (lf 66524816023605)) (node (lf 6778560549) (lf 105014500982822) (lf 6778560549) (lf 6778560549)) (node (lf 3195157) (lf 81369766592532) (lf 3195157) (lf 3195157))) (node (node (lf 720662262378037388) (lf 1134990677302935576) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 127008023109831) (lf 136352864600128) (lf 127008023109831) (lf 127008023109831)) (node (lf 110016824881924623630630956) (lf 134155384815672) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3490135) (lf 1098971775351849002) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409392645) (lf 1135014318682636312) (lf 1409392645) (lf 1409392645)) (node (lf 32438747504683) (lf 9150404801462079504412) (lf 32438747504683) (lf 32438747504683)) (node (lf 48934106488855) (lf 6375899144) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130775) (lf 1062926485121237000) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956871) (lf 119860190535770) (lf 9731956871) (lf 9731956871)) (node (lf 3825639475) (lf 136347495432236) (lf 3825639475) (lf 3825639475)) (node (lf 778327) (lf 105013293285396) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 6272640659568023879692) (lf 2105567) (lf 2105567))) (node (node (lf 14429642887) (lf 9297969740255699828752) (lf 14429642887) (lf 14429642887)) (node (lf 8389140539) (lf 9298140896832749518900) (lf 8389140539) (lf 8389140539)) (node (lf 16040927463) (lf 860285396771553322) (lf 16040927463) (lf 16040927463)) (node (lf 3309861) (lf 8117333094534983532580) (lf 3309861) (lf 3309861))) (node (node (lf 1826971) (lf 6863008534118911098904) (lf 1826971) (lf 1826971)) (node (lf 12175256455500754599946) (lf 963883583377424462) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943823) (lf 127558314950724) (lf 16040943823) (lf 16040943823)) (node (lf 3514795) (lf 111055641018424) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 98960543219756) (lf 4765048839) (lf 4765048839)) (node (lf 59926403964965) (lf 927851484870721564) (lf 59926403964965) (lf 59926403964965)) (node (lf 1549291054346977304) (lf 129757338238984) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 113643749955258445950812216) (lf 1062940778772611080) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3422724115) (lf 1117010366271782998) (lf 3422724115) (lf 3422724115)) (node (lf 3557072917) (lf 1135024762163740716) (lf 3557072917) (lf 3557072917)) (node (lf 827459) (lf 1004400584444756004) (lf 827459) (lf 827459)) (node (lf 8658034785) (lf 1062926485121597452) (lf 8658034785) (lf 8658034785))) (node (node (lf 10268885140) (lf 1135017066924834832) (lf 10268885140) (lf 10268885140)) (node (lf 8388976669) (lf 963880283634581558) (lf 8388976669) (lf 8388976669)) (node (lf 1621361844068098150) (lf 1098971775352168490) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3326259) (lf 90165859614756) (lf 3326259) (lf 3326259))) (node (node (lf 6509830161) (lf 1116976278525181976) (lf 6509830161) (lf 6509830161)) (node (lf 14765605004) (lf 1117024662405972080) (lf 14765605004) (lf 14765605004)) (node (lf 1153054011731837160) (lf 122609103208522) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3178869) (lf 108857557303364) (lf 3178869) (lf 3178869)))) (node (node (node (lf 2885787659) (lf 95668450885678) (lf 2885787659) (lf 2885787659)) (node (lf 96218744414351) (lf 9298167905236374257692) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725987057755) (lf 76972189843468) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 129749620293640) (lf 16980599003) (lf 16980599003))) (node (node (lf 29139004497941) (lf 6641512492847125954576) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 1117002670428586030) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990891) (lf 122606553071652) (lf 1990891) (lf 1990891)) (node (lf 3252619) (lf 8707601874500905631764) (lf 3252619) (lf 3252619))) (node (node (lf 14698111115) (lf 900805697581842456) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 1135009369000771642) (lf 1728707) (lf 1728707)) (node (lf 7315742763) (lf 6375899192) (lf 7315742763) (lf 7315742763)) (node (lf 3342661) (lf 8707628905994274553894) (lf 3342661) (lf 3342661))) (node (node (lf 1466531) (lf 9150566928849641881624) (lf 1466531) (lf 1466531)) (node (lf 7583948817) (lf 9150566962934502342742) (lf 7583948817) (lf 7583948817)) (node (lf 9224480056519836713138) (lf 127556167467096) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 107212584779800) (lf 1335431) (lf 1335431)) (node (lf 12282355879) (lf 1134992876326191132) (lf 12282355879) (lf 12282355879)) (node (lf 16443482323) (lf 105014366601224) (lf 16443482323) (lf 16443482323)) (node (lf 16980549861) (lf 1099005867393450088) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731940491) (lf 1116999922454822970) (lf 9731940491) (lf 9731940491)) (node (lf 102816485367955) (lf 102258876825644) (lf 102816485367955) (lf 102816485367955)) (node (lf 16980386013) (lf 860285395295158292) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345131228) (lf 666609715228344332) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6641530511650192507012) (lf 1008885487811002384) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1531963) (lf 1080973873812209716) (lf 1531963) (lf 1531963)) (node (lf 16443613413) (lf 1004411579695415334) (lf 16443613413) (lf 16443613413)) (node (lf 3424537) (lf 1062930883168370708) (lf 3424537) (lf 3424537))) (node (node (lf 990878240020267148) (lf 9150368770466037219352) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8486430125394151096454) (lf 1008919572671742016) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177963) (lf 111057050353732) (lf 16175177963) (lf 16175177963)) (node (lf 3227993) (lf 1062942977796276266) (lf 3227993) (lf 3227993)))) (node (node (node (lf 4630683653) (lf 810737553593761820) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 7600896313666168111132) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 118211661586583) (lf 115461539381256) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 81367618715656) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706443) (lf 136352865214584) (lf 13892706443) (lf 13892706443)) (node (lf 3557187621) (lf 119860189937708) (lf 3557187621) (lf 3557187621)) (node (lf 1827031) (lf 1044916484390510612) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 8707610877302113878028) (lf 2056415) (lf 2056415))) (node (node (lf 13745439023113) (lf 9150404794865009737744) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959791645) (lf 9298239976024551850036) (lf 3959791645) (lf 3959791645)) (node (lf 16040911047) (lf 122606955561002) (lf 16040911047) (lf 16040911047)) (node (lf 3260711) (lf 801730897383931940) (lf 3260711) (lf 3260711))) (node (node (lf 1564815) (lf 8264961083723387158552) (lf 1564815) (lf 1564815)) (node (lf 15772278987) (lf 1117005970708299854) (lf 15772278987) (lf 15772278987)) (node (lf 16040714415) (lf 134153237332036) (lf 16040714415) (lf 16040714415)) (node (lf 3309923) (lf 129749620391992) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13355901063) (lf 102259078152236) (lf 13355901063) (lf 13355901063)) (node (lf 3020201997) (lf 1080973872201596956) (lf 3020201997) (lf 3020201997)) (node (lf 67626206978131) (lf 860268902083624972) (lf 67626206978131) (lf 67626206978131)) (node (lf 1153058410315284712) (lf 1062942977795899400) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5570453523) (lf 1008926176385433690) (lf 5570453523) (lf 5570453523)) (node (lf 99517816152213) (lf 1080987063388209196) (lf 99517816152213) (lf 99517816152213)) (node (lf 942187) (lf 105014366863396) (lf 942187) (lf 942187)) (node (lf 8657838145) (lf 1062926485121695756) (lf 8657838145) (lf 8657838145))) (node (node (lf 3959660571) (lf 8265105194513416765456) (lf 3959660571) (lf 3959660571)) (node (lf 516151) (lf 1135017069474971702) (lf 516151) (lf 516151)) (node (lf 16712016103) (lf 105015306387506) (lf 16712016103) (lf 16712016103)) (node (lf 3277113) (lf 891802892078989348) (lf 3277113) (lf 3277113))) (node (node (lf 15100813469) (lf 981894680130830360) (lf 15100813469) (lf 15100813469)) (node (lf 1695823) (lf 8265105228598277226574) (lf 1695823) (lf 1695823)) (node (lf 7986896979) (lf 1098989367538212938) (lf 7986896979) (lf 7986896979)) (node (lf 3252619) (lf 129749620555844) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9597722763) (lf 98966985769012) (lf 9597722763) (lf 9597722763)) (node (lf 1974447) (lf 837765192095219756) (lf 1974447) (lf 1974447)) (node (lf 1567320846489067610) (lf 945832893937762316) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16846250203) (lf 5906137096) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182836931262867980292) (lf 900803498021683216) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 855784546461073558) (lf 8264961099116549947444) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1990819) (lf 1044940127917113380) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 9002758786880050085908) (lf 3326211) (lf 3326211))) (node (node (lf 51129237069837) (lf 9150287705672744402968) (lf 51129237069837) (lf 51129237069837)) (node (lf 1459221259480481796) (lf 1117002671233892410) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726091) (lf 115461539381304) (lf 15906726091) (lf 15906726091)) (node (lf 3162443) (lf 1044926379994841126) (lf 3162443) (lf 3162443))) (node (node (lf 10773348927599370608674) (lf 9298167903037351002136) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 184725470298128) (lf 9298276025712291807322) (lf 184725470298128) (lf 184725470298128)) (node (lf 13724936103172250681444) (lf 129749620613208) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 837759150552727568))))) (node (node (node (node (node (lf 90119) (lf 1008895936393117712) (lf 90119) (lf 90119)) (node (lf 15369412773) (lf 810733698323677212) (lf 15369412773) (lf 15369412773)) (node (lf 63228026183699) (lf 12818571320) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712114419) (lf 1044956066809110620) (lf 16712114419) (lf 16712114419))) (node (node (lf 11476885643) (lf 837769597188259894) (lf 11476885643) (lf 11476885643)) (node (lf 32439284441139) (lf 109963242799148) (lf 32439284441139) (lf 32439284441139)) (node (lf 15101305051) (lf 1044957718492545036) (lf 15101305051) (lf 15101305051)) (node (lf 68727732084845) (lf 111056580591624) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537312403) (lf 9297843639466133225488) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558581) (lf 9297996781644673400884) (lf 35737953558581) (lf 35737953558581)) (node (lf 7047258181) (lf 1098983323445657636) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 801722101290909716) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 83567179038744) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736546106338197510) (lf 9298167921729048674362) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250155) (lf 122610311200824) (lf 16846250155) (lf 16846250155)) (node (lf 3244369) (lf 909818390100131878) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335443) (lf 963859940656201752) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 7896017197248293535772) (lf 127005875364007) (lf 127005875364007)) (node (lf 14765670548) (lf 105014769303560) (lf 14765670548) (lf 14765670548)) (node (lf 2023543) (lf 747674506507681800) (lf 2023543) (lf 2023543))) (node (node (lf 702640716170477700) (lf 131954482479168) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133603213598867) (lf 1116994970222805036) (lf 133603213598867) (lf 133603213598867)) (node (lf 2072797) (lf 105013293121556) (lf 2072797) (lf 2072797)) (node (lf 1153060609204256988) (lf 738667308461096972) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10268893331) (lf 900818891184701456) (lf 10268893331) (lf 10268893331)) (node (lf 1126004372998078634) (lf 8855364995867386429492) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7449944167) (lf 1044957720237375526) (lf 7449944167) (lf 7449944167)) (node (lf 3440927) (lf 747687704002871332) (lf 3440927) (lf 3440927))) (node (node (lf 1319063) (lf 7600869289869380583448) (lf 1319063) (lf 1319063)) (node (lf 15570903238) (lf 1135026961187029056) (lf 15570903238) (lf 15570903238)) (node (lf 1135039063399416036) (lf 6376063044) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3490139) (lf 97862440910898) (lf 3490139) (lf 3490139)))) (node (node (node (lf 90169886736517) (lf 963877533110681628) (lf 90169886736517) (lf 90169886736517)) (node (lf 837765199679471754) (lf 109961632284700) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1108007568553853078) (lf 120952655151112) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528306077785) (lf 90163711868936) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1187857) (lf 1008919579315667022) (lf 1187857) (lf 1187857)) (node (lf 64324987412501) (lf 1008919572671741996) (lf 64324987412501) (lf 64324987412501)) (node (lf 140752589668572) (lf 1098959680724262932) (lf 140752589668572) (lf 140752589668572)) (node (lf 1958111) (lf 8560054939110678544396) (lf 1958111) (lf 1958111))) (node (node (lf 48932092846101) (lf 1080943082922835984) (lf 48932092846101) (lf 48932092846101)) (node (lf 8389140533) (lf 927841584031465526) (lf 8389140533) (lf 8389140533)) (node (lf 9076870068535266164902) (lf 105014769680426) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506479) (lf 909817289648832548) (lf 3506479) (lf 3506479))) (node (node (lf 2214830097) (lf 900822190256504856) (lf 2214830097) (lf 2214830097)) (node (lf 129206509461643) (lf 1117010368754810966) (lf 129206509461643) (lf 129206509461643)) (node (lf 13577380161132323242088) (lf 1004423676470984774) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342697) (lf 120952453791800) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9739988966106397196292) (lf 117658683621420) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11142328850567594852366) (lf 8265069172313467502620) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104576584825608357357895706) (lf 1004392886252634124) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140754200461544) (lf 1098976173398310920) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 12013723795) (lf 1117015865977405536) (lf 12013723795) (lf 12013723795)) (node (lf 134152566751396) (lf 1135043453861691436) (lf 134152566751396) (lf 134152566751396)) (node (lf 1990885) (lf 909832139095752740) (lf 1990885) (lf 1990885)) (node (lf 17249018081) (lf 9003056020057410568204) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537361555) (lf 9150666003643397701648) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705568800) (lf 9150666024534118629430) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638241481) (lf 122607492595762) (lf 15638241481) (lf 15638241481)) (node (lf 3522881) (lf 1062939679261392932) (lf 3522881) (lf 3522881))) (node (node (lf 303139) (lf 7896134288639582126104) (lf 303139) (lf 303139)) (node (lf 1071978770998051014) (lf 9298140911126400680014) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662547) (lf 1044950569250971730) (lf 16443662547) (lf 16443662547)) (node (lf 3539321) (lf 1062958370959065158) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1106053) (lf 878297595049787416) (lf 1106053) (lf 1106053)) (node (lf 30239724199943) (lf 109961632120860) (lf 30239724199943) (lf 30239724199943)) (node (lf 12470512453668770955282) (lf 127558314950719) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16443662517) (lf 1098999263142862940) (lf 16443662517) (lf 16443662517))) (node (node (lf 1155085) (lf 1116999922186387510) (lf 1155085) (lf 1155085)) (node (lf 92484965266054652776169490) (lf 1135006070465789996) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1810651) (lf 1098955282677751820) (lf 1810651) (lf 1810651)) (node (lf 68727329366109) (lf 129749620555784) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 99516071190661) (lf 7600761199080276983824) (lf 99516071190661) (lf 99516071190661)) (node (lf 66524816023607) (lf 1080962874132135988) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315693605) (lf 1004396186532397094) (lf 7315693605) (lf 7315693605)) (node (lf 3293453) (lf 1044916484390191124) (lf 3293453) (lf 3293453))) (node (node (lf 121506840682645) (lf 1008889885857513496) (lf 121506840682645) (lf 121506840682645)) (node (lf 113812943986823) (lf 119860189937728) (lf 113812943986823) (lf 113812943986823)) (node (lf 62129722712109) (lf 129757338239032) (lf 62129722712109) (lf 62129722712109)) (node (lf 3227987) (lf 93463052222506) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1409359877) (lf 1008913529116033048) (lf 1409359877) (lf 1409359877)) (node (lf 1908901) (lf 9297969746852769595420) (lf 1908901) (lf 1908901)) (node (lf 16376365204) (lf 12818251784) (lf 16376365204) (lf 16376365204)) (node (lf 7986667575) (lf 76970377445384) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301723143) (lf 113263121031246) (lf 5301723143) (lf 5301723143)) (node (lf 8929061900174174208146) (lf 119852807749676) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1826911) (lf 1004413777510744084) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 8560027917512914272268) (lf 2105595) (lf 2105595))) (node (node (lf 12282159251) (lf 8264952072126085890064) (lf 12282159251) (lf 12282159251)) (node (lf 4362559541) (lf 8265105214304626065460) (lf 4362559541) (lf 4362559541)) (node (lf 7449927719) (lf 1098983323579875366) (lf 7449927719) (lf 7449927719)) (node (lf 3195173) (lf 765702100364902436) (lf 3195173) (lf 3195173))) (node (node (lf 1269911) (lf 8855247886883911794712) (lf 1269911) (lf 1269911)) (node (lf 1663051) (lf 1117024657037197376) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 122610311200836) (lf 16175194347) (lf 16175194347)) (node (lf 3375457) (lf 1098976173398458418) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2617319431) (lf 1135014318951071772) (lf 2617319431) (lf 2617319431)) (node (lf 8633913991695749628042) (lf 1080949679992602652) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 66526426882073) (lf 127558314950664) (lf 66526426882073) (lf 66526426882073)) (node (lf 66527500640313) (lf 1062939679260966920) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805715085) (lf 981902379597906006) (lf 10805715085) (lf 10805715085)) (node (lf 31339638464533) (lf 1008923970718318636) (lf 31339638464533) (lf 31339638464533)) (node (lf 140752589668512) (lf 860280998322323492) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658067553) (lf 76970377805836) (lf 8658067553) (lf 8658067553))) (node (node (lf 87971199107220) (lf 1008916277358231568) (lf 87971199107220) (lf 87971199107220)) (node (lf 3557138461) (lf 1116992771199598646) (lf 3557138461) (lf 3557138461)) (node (lf 13282196226605860044900) (lf 1044957720505810986) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227955) (lf 1062939679261130788) (lf 3227955) (lf 3227955))) (node (node (lf 4362346521) (lf 927825091357048856) (lf 4362346521) (lf 4362346521)) (node (lf 15906463885) (lf 1080987069293920352) (lf 15906463885) (lf 15906463885)) (node (lf 16175177961) (lf 1098987168514957382) (lf 16175177961) (lf 16175177961)) (node (lf 3285391) (lf 1044956066809086008) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1188963496839159814) (lf 136350381572140) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 16040452267) (lf 9298140883638609985564) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956933029609626) (lf 105012756152332) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255135803) (lf 5906038792) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161436819) (lf 1135043458626453624) (lf 14161436819) (lf 14161436819)) (node (lf 134152566636692) (lf 109962840244270) (lf 134152566636692) (lf 134152566636692)) (node (lf 1990887) (lf 1004418176631062564) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 738671706507608084) (lf 3187075) (lf 3187075))) (node (node (lf 12550627475) (lf 6641530511643681980440) (lf 12550627475) (lf 12550627475)) (node (lf 680003) (lf 1008908577555349562) (lf 680003) (lf 680003)) (node (lf 9150666052579048063176) (lf 1062954527366152242) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3227973) (lf 9003056033251550101540) (lf 3227973) (lf 3227973))) (node (node (lf 1351843) (lf 9298086838244058185752) (lf 1351843) (lf 1351843)) (node (lf 8781650092016033906830) (lf 9298239990318203011150) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 1098993765584724050) (lf 16846315731) (lf 16846315731)) (node (lf 3359103) (lf 1098999263142838360) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597573) (lf 837759151089598488) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 1008892084880769052) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16309248211) (lf 105013292728328) (lf 16309248211) (lf 16309248211)) (node (lf 16712114405) (lf 1062977070374420584) (lf 16712114405) (lf 16712114405))) (node (node (lf 9887652990688889487364) (lf 1008908582051905594) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 102816619602099) (lf 1008906378532012076) (lf 102816619602099) (lf 102816619602099)) (node (lf 14832853149) (lf 1004393986301149204) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245805) (lf 6124985642184786214924) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537312389) (lf 79169132527632) (lf 10537312389) (lf 10537312389)) (node (lf 66524279119897) (lf 963880283500363828) (lf 66524279119897) (lf 66524279119897)) (node (lf 15906709733) (lf 122606687027238) (lf 15906709733) (lf 15906709733)) (node (lf 3277077) (lf 1044916484390289428) (lf 3277077) (lf 3277077))) (node (node (lf 8117288054694580748428) (lf 6862972505321892069400) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127007486173319) (lf 138551887888448) (lf 127007486173319) (lf 127007486173319)) (node (lf 13429734148749317144620) (lf 108864469516356) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3539287) (lf 1044928579018194986) (lf 3539287) (lf 3539287)))) (node (node (node (lf 2483134469) (lf 85764860043292) (lf 2483134469) (lf 2483134469)) (node (lf 25841543503883) (lf 9297978754052024352796) (lf 25841543503883) (lf 25841543503883)) (node (lf 103367511432038939215151126) (lf 14965833736) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130743) (lf 1098955282677071880) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745239183) (lf 119860190797914) (lf 11745239183) (lf 11745239183)) (node (lf 31339638579237) (lf 138546787123244) (lf 31339638579237) (lf 31339638579237)) (node (lf 778319) (lf 122605479329812) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 747674507715854348) (lf 2105535) (lf 2105535))) (node (node (lf 14429905047) (lf 819734301314039824) (lf 14429905047) (lf 14429905047)) (node (lf 3959857197) (lf 8855446060660679245876) (lf 3959857197) (lf 3959857197)) (node (lf 16577798375) (lf 105014769418282) (lf 16577798375) (lf 16577798375)) (node (lf 3326245) (lf 8560054952304818077732) (lf 3326245) (lf 3326245))) (node (node (lf 1237135) (lf 819738699360550936) (lf 1237135) (lf 1237135)) (node (lf 12175328513094792527882) (lf 981897981886939214) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943791) (lf 129755190755396) (lf 16040943791) (lf 16040943791)) (node (lf 3539297) (lf 5906137144) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11208351879) (lf 100066497314860) (lf 11208351879) (lf 11208351879)) (node (lf 3020251149) (lf 963880281889751068) (lf 3020251149) (lf 3020251149)) (node (lf 1549304248486510616) (lf 134153237331976) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 113643749955258445145505848) (lf 93462246801416) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5570207763) (lf 1117010368419266646) (lf 5570207763) (lf 5570207763)) (node (lf 7852171301) (lf 1008926169741606956) (lf 7852171301) (lf 7852171301)) (node (lf 827427) (lf 90164181794852) (lf 827427) (lf 827427)) (node (lf 8658034753) (lf 1098955282677432332) (lf 8658034753) (lf 8658034753))) (node (node (lf 10738671766) (lf 7896134284241535614992) (lf 10738671766) (lf 10738671766)) (node (lf 1564735) (lf 1008916279908368438) (lf 1564735) (lf 1564735)) (node (lf 1621361844068098148) (lf 1099000916034355242) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3359031) (lf 1044925280483311652) (lf 3359031) (lf 3359031))) (node (node (lf 6510092321) (lf 1134990677303099416) (lf 6510092321) (lf 6510092321)) (node (lf 15839346828) (lf 1135039060915486832) (lf 15839346828) (lf 15839346828)) (node (lf 1990771) (lf 1044946177043005514) (lf 1990771) (lf 1990771)) (node (lf 3228021) (lf 1062958370958917700) (lf 3228021) (lf 3228021)))) (node (node (node (lf 5033271307) (lf 1116999921649516590) (lf 5033271307) (lf 5033271307)) (node (lf 131403384971407) (lf 9298275991627431346204) (lf 131403384971407) (lf 131403384971407)) (node (lf 53332555816989) (lf 122604942295052) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980598971) (lf 134148203675656) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182728842672787832836) (lf 6715299469142098378768) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93696104730989123407757334) (lf 6863008549512073887796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925315) (lf 990896932388569124) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 9002749779680795328532) (lf 3285391) (lf 3285391))) (node (node (lf 14698373275) (lf 8043483061248158040088) (lf 14698373275) (lf 14698373275)) (node (lf 178127595151426) (lf 927851486883987514) (lf 178127595151426) (lf 178127595151426)) (node (lf 7181262891) (lf 14965833784) (lf 7181262891) (lf 7181262891)) (node (lf 3162439) (lf 9002812839971183280166) (lf 3162439) (lf 3162439))) (node (node (lf 1351717) (lf 9298140881439586730008) (lf 1351717) (lf 1351717)) (node (lf 7584096273) (lf 9298140915524447191126) (lf 7584096273) (lf 7584096273)) (node (lf 2007157) (lf 127550328922200) (lf 2007157) (lf 2007157)) (lf 3539327)))) (node (node (node (node (lf 1597575) (lf 109961363611672) (lf 1597575) (lf 1597575)) (node (lf 11745419399) (lf 6862999529118679597084) (lf 11745419399) (lf 11745419399)) (node (lf 14832787605) (lf 90166329114632) (lf 14832787605) (lf 14832787605)) (node (lf 139104664461493) (lf 1099008064269221996) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10537246859) (lf 1135009371618508858) (lf 10537246859) (lf 10537246859)) (node (lf 133603213615283) (lf 109963645501484) (lf 133603213615283) (lf 133603213615283)) (node (lf 15101304989) (lf 1004400583371014164) (lf 15101304989) (lf 15101304989)) (node (lf 1153060609606975724) (lf 666609716570521612) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1237015) (lf 1080943082922672144) (lf 1237015) (lf 1237015)) (node (lf 3959840811) (lf 1117002670831239220) (lf 3959840811) (lf 3959840811)) (node (lf 15906676901) (lf 1004418176765280294) (lf 15906676901) (lf 15906676901)) (node (lf 3490073) (lf 9003056024455457079316) (lf 3490073) (lf 3490073))) (node (node (lf 990879889489035404) (lf 6715425574329711493144) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8486466154191170060422) (lf 1080977167783411776) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484331) (lf 122609103093828) (lf 16980484331) (lf 16980484331)) (node (lf 3277145) (lf 8707854088174666743850) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630814725) (lf 837759151358033948) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532266470469812234) (lf 8264979100320919928860) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 135804116066455) (lf 115455096930312) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 81369766199304) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222791) (lf 138551888470140) (lf 11745222791) (lf 11745222791)) (node (lf 3557187605) (lf 123158724870188) (lf 3557187605) (lf 3557187605)) (node (lf 1827023) (lf 1044957719029415956) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 9002758782482003574796) (lf 2056383) (lf 2056383))) (node (node (lf 48929945346069) (lf 900822189719633936) (lf 48929945346069) (lf 48929945346069)) (node (lf 8389091373) (lf 9298276004821570879540) (lf 8389091373) (lf 8389091373)) (node (lf 16040911015) (lf 1004411579963850794) (lf 16040911015) (lf 16040911015)) (node (lf 3309863) (lf 801730899531415588) (lf 3309863) (lf 3309863))) (node (node (lf 1826959) (lf 8855256894083166552088) (lf 1826959) (lf 1826959)) (node (lf 13893197963) (lf 1135020369217814606) (lf 13893197963) (lf 13893197963)) (node (lf 8855513644349823500462) (lf 134148203995204) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3178857) (lf 134148203774008) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13356032135) (lf 10939269164) (lf 13356032135) (lf 13356032135)) (node (lf 7315234853) (lf 1117002669220626460) (lf 7315234853) (lf 7315234853)) (node (lf 67626072694859) (lf 666609717040283660) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153058410315284712) (lf 97860293378056) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10134659219) (lf 1117012567442522202) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573477) (lf 1117015860944044076) (lf 134702322573477) (lf 134702322573477)) (node (lf 942147) (lf 90166329376804) (lf 942147) (lf 942147)) (node (lf 17249050873) (lf 1098955282677530636) (lf 17249050873) (lf 17249050873))) (node (node (lf 6107144219) (lf 8855401004873196158992) (lf 6107144219) (lf 6107144219)) (node (lf 516143) (lf 8265069186607118663734) (lf 516143) (lf 516143)) (node (lf 15638257865) (lf 122607492431922) (lf 15638257865) (lf 15638257865)) (node (lf 3350935) (lf 909817290588504100) (lf 3350935) (lf 3350935))) (node (node (lf 10805780625) (lf 1008916277895102488) (lf 10805780625) (lf 10805780625)) (node (lf 5302214727) (lf 8855401038958056620110) (lf 5302214727) (lf 5302214727)) (node (lf 8255332435) (lf 1099000918181838922) (lf 8255332435) (lf 8255332435)) (node (lf 3375481) (lf 1062977062656868420) (lf 3375481) (lf 3375481)))) (node (node (node (lf 10403029131) (lf 109964250480692) (lf 10403029131) (lf 10403029131)) (node (lf 16174669969) (lf 95661806960684) (lf 16174669969) (lf 16174669969)) (node (lf 1567305453124927516) (lf 105012756414476) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16846250171) (lf 127550328700936) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182836931263069331460) (lf 7600743184681767469072) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1107989974220161190) (lf 8855256909476329340980) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8929278100447367282850) (lf 1044925280483532836) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178761) (lf 765693304271880212) (lf 3178761) (lf 3178761))) (node (node (lf 1946329101) (lf 9297861658262689251352) (lf 1946329101) (lf 1946329101)) (node (lf 1459221259480481796) (lf 1135017069743407162) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726059) (lf 122609640030264) (lf 15906726059) (lf 15906726059)) (node (lf 3244363) (lf 1062940778772758566) (lf 3244363) (lf 3244363))) (node (node (lf 10773348923200854310916) (lf 9150666008041444212760) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 184725470445584) (lf 9150666047623862812768) (lf 184725470445584) (lf 184725470445584)) (node (lf 112434676557187077582389300) (lf 129757338239064) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 89619861864464))))))
set_option maxRecDepth 524288 in
private def p28584 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b2a868c67509321a822d8c677064d16be2d885af09fd433e1b1812b05f943363d887e18fc61f82865c74b0ed50df61b4803d01f6425c1be50c986ea10aa521caa714a2290c1988a1aa18f12f431e8391088d43164ea89c90662264a860c3730b1213fa553d0c1156a0ccc55350c3808240ba194c3610651415e82b81d9035e06622a1c2b1005609040b9832a8a7f150c29f86ca852707b414950c1867a0d245b950bf8cee0ca285ec52b00a2154c03690bb8f8a1c1e3d68706a17302ac134432b86c20caa85bc3610cee0caa85ac58901160932105c1ef0a420b7c10550b38a0e154a858c5bb0b6e13fa22bc43308ad42be0f58075047d133e37484ce8e83096c3a04e9f889e11345e84b01960205240a28e9a96033b440a18e9e95f3141c1be499f936e267c8578af906322c02857c30d06222c424cfc9b71362267c18789a2a15b011408e50ab8d721abc33250a9825a11121bdc03906f5429e0d290a5835e0542851c3610bca17a419350a183d601ec11f509983de426284fc5e7084d1d06286857506d207ac03a80390e811dce3d68772a13b06940d78156a137148431247198f5a1c6284cc0430415425e3ba871b8ebe1c6a84ac4ed09de1a0a849c5ab06be02ac133509186d20dee286837aa11f01d4833508d8a161a442cc508b8a1e15d40f5807520b208f4807872ca1131d2c3895087a0ba1b7c365508586e212fc25e83a0a10705240a28f0aa10301ec11e474b8fd21d2a83fc0b901a105660ac85130a1e3f8a0accf590a163d6a0aac155034e056283ec0ef08350bd61ae82f4a0f700cc1bd806920f317e43b64fc586b23f1283bc03306f541d61b8805901860e82152c02b20020a9418050738ec21d163f88744a0e306ac0de80d0a0bf04b40ab505d8ce619c427f504582be119a1f5c4bf01860faa81fc679082e11b281ec7650f671ed43d94fc583ae0d9a3e5c041204200aa3e0c3610cfe16bc365478f8972127c265419f8be603bc156419d833a06940cf473989c2417c2cc4701858e035407e46fb8a12080237bc53300aa0e2237ac1ff0de301ac377c72f0bf31fac38043fd87fa17e2333c2d704be080a1fec3fd1f921cd437d87731f6e146c1b48f49007e40f22fcc3fd1f923edc28d8f49007e145c7e5850104be07fa1fece6f0bf23d240f3906f208a3f34280903f1cde3edc83783fd1f860db428087350df61dcc1be45f99cde3edc83783fd1f860db4280851f1f960dec3b786f50f9615cc2fc86670b2517e628090451f9a39bc83783fd1f86147c7e58fb706da0dec3b586ef0f721db437887c10f1e07a4296905d0bf2154a333d0710ded198e33386b10cc51bde28f8fcb1cde3edc83783fd1f860db4280837b0ed61bbc3dc8739208a3f3427584e7040e08ac37b8f7b0a96013c10d905d05e2176c7e282ad1f4d41c60f4878f84563dea37bc5011cde41bc1fe8fc306da3edc1bd87710dee1f643b686f10f8241143c78fcca0df00cc7db43fd87fa0da47db506d8dc21a721fec3fd1f6d409e827873087fb41147e68501207a1db43b787730de21bd437d87c10f961cd41fe8fc720da147c7e5868f0b8a409c2c9506da08a3f342808f4920d7079c81fc2d704010ff681e876d0de21e14247903f1cde13a427283c907960f341ee8fcb1da2032c2e283fca07f39bc28080831da200b47db836906fa1dbc37a870d1cde020c768808b1f2240fc0399066a0d31a3c2cc5067805a41960658096a0c71dbc2e286f50f96165a1bbc36906ed4186270905f8f921fa43dc505d86da15cc2704fc58bb2176c7e280ef1f4d416e3478602a0b3079c01b826104050dfe1b4837ea0af07640a95055814e061c0c681c0a0a70dec2cc90518ede413e3ee87caa09b0b5c825c6910c05411682285211e923edc01f850103fe14847a4851d04be3f2a824c7730df6411e39a81fea08b1cd437d87730a423d247db803f06d240f2821c6f70fb2180a3a0c23f0e821bbc3b5837ea083190409b8300a07f096c1298fcb0a3e3d2281ec50106fd40ee288803d06fd40e606b80fca06f144c16d8202a06b190409b84448e47072c0d184c50e461fc43d747ed81fa1e9639987178f9e1c5a392c1a30f4a1fb43925033812e0fd42cb50318cb2196c36547e58e3e1ed43f2502f8102029a816c4b9099d40ae30084db0aa540a633f8326a04f13642a85025810209ac1255023823a008481080cf014d408607080df0381407e3a587e90fa940462a990110e710fae2de83ea9e6b12fc2de83ee8d4f096479a46a58d4a1abc3534fff83ea0b847ff501d8256053a80dc4bf07d5406639f877b8f5a1dea3bec7e90ef9405e17190158a42401a3bbc6ef0eed404e3bb90118fd21efa807c7e90e811e4637b8790a01b14ac1c3500b8de21f023c7c55309b617f23a8c6f70ea11dfe3bf87dd0f1d1cee3f5873aa0131fa439c474f8e9e1d0e3ee8742a00f07bc10550058a5a154a801c131026a00aa800c133025e00aa5a7c129024e00aa4e0c67502da11b24dbc9c1169e0c5c18589b6969f27045a7830913a9270618a8307062627027ffc0e30bd20ab27fec1a7035e066a7fdc1d90256055a7fcc1a90362066a0ffc1e703fd3fde0f884ef054608a202dc05b059a0ad41648f4080b7016c16082d71e79016e7a882bd1f55015e02b805b03813fd635a86af02ee11b21bcc36906f1) (q (ReplayFast.packedGroup 6 0x45ce2bf824aa0e741cc13351718b4617528b7cbd122db254c1f98bbca2d705ac85f5169860e24f2849c1d321261b6c3a291678ec20d9a8b2c103022200aa59cc6af1671458e2088444a2c31474312515f809e086a8aec12f05f9456e0b38107032d456607182a8a0ab04dc2234129825a111a093c4a9035e04a409390fb223a41528abc3c302ea11ba8aac15702aa04445a75153803604728a6c3bb0d5e1acc893c46f1feb06c480d46fd8e3a1bf259fc041014d2cee0d8846e89c3402c2704b3982ee449c7fa4b29882240d258fc09716231c443ba4a8d8aa628b6805876c926728b48a98932945b28b45468b3e945b28b48a68b2916762c7c59c4a8d951a0d2c588507f83b641fa8a9ca2d03b6453405191519ff2034259dc1dd22492ca659d91511266454c594911f1459454e51681db229a0fc42648b38a2a3453451683f71672453e0ee84c8a29b12a4516512983c61322516cb11225228b28a5c71d0ec60d9a8a4c5892035451e2a0839e963f1b8458f51458dd2131a8a1c3bb0992131c0d286af08dd450628f9006a27f129c1ed5117a22e0dfa89ec16702d200aa89dc16b216d44e60b38107033144de35886b90d4544d62cc87110f9944ce31c86ca8bdb17b43655131808a401a897c553225b402c397512b8cfe0caa265c6e3099544a61a48a8ca24f067c19451258dd213323c7c57f04911d7e374878e88cb1d7c23251238ad60eb2252c6e3094944860868154a1ff05b487f511f83b6028c83f511d814a045c0cb44a18dc612842634b1f87e62c7c59485a3223715ac82950eb8dc643aa88cc201222f1cdc3ba5115a0020c0a889c68108e144460958300a21f139c15642a78cf605bc153832ca21b3b141308f9ca217182c34e42a185420bf2884c1a9036e0542883c12b060544160b6846ea20715141cf466b83620342233c15f08f219ac233510183ba127c26450ff877611ba87ec26120b2409c2cc50fb83b204340cb408d877e023287cc1770d0211ba87bc38b07da43d63608446a1e7078c81644a5894a42e2878c6ed0e2603ea3e9c7670fa543ae0f184caa1730774266471f8e3e1d92847c7910ee1422e0db8156a1030784816507b8ee61c9a83bc5b307d941a628890e0a0b707648755055813e00aa829c5b30ba941361c58446a08b1b3c81bc47b0989409607785f3055d150e0fa8542a0470104811500d80824152152c36305491c8e258872295f30da482947f786d241ea37ac0310de91fd6285905a8fe7144c82647f18a1641a2265c4b909951fbe0198af88fd70d7c85c47e984c2422a3f1c36920ed1f762bb90808fb3096c84747cf896641123dac36b20191eb601d90368df7079c37d4701807a1c023d3c1f320490a3e0f6828e83f7079c0fd436786b20d9a133c35f04cd08fe0f5823e847b07ac11e438986d60e2217bc35d05ed086e0f4821a843307a410c421783d2085a134c35f04d10ede1b683b68403079c10041fd83ce07f2101c1e704050a560f68294852307b41484769807a0de2206c36f08190e161b58384870f0dac1c3440986de1022205c36f0815118e259846288cf12cc23347218ed21c823b3c7690ecd1d263b4874883471ed40d1475f8f6a1e9a38fc7b50e3d00363af800c8e6f1d7c39b47118ebe1c42384c75f0e111d563af87548df31eb437c470f8f5a1c3a3c9c7e30f251cae3f8872a8f471fc43d147578fe21d5a3dec7cf0fb11eae3e787aa8f3f1f3c3cf475d8f9e1d720b2c7dd02c91ea63ee87a88f0f1f743c3470d8fba1c323cdc7eb0f351e163f587848e531fa439446ed8fd21bb23c6c7e90f191ab63fb86ac8f771fd435647b98fe61ab2395c7ef0d5913863dd84e08e531ee427047278f7a13820d1c72903451c8639581a28dfb1c9c0d141658e420592006c6fd00191be637c800c8de71bcc00646ed8dda0032333c1e70a16199a232c4b308c910de25a8436887312d421c43b586da0ed21dcc36d07710ece1b683b2881f0dbc20744c58962131286dc1f321b543560eb90d48b630d842d844cf8972133a854c4bd215143060f990c0a17f0d8485f4fc58dba3f12850c577214141f62f9907ca0770da481d50598a1e41623c7c1dd0f1d1bde1b586f6a07f12ec81f502986c240a24e0c499138109e61b2827887df12fc1f7424783e6091a125c1f3049509260f9824888d312ec23443c986e60f221f4c4bf07d10f9e25f83e687db12fc1f642ff86c60bfa181c36306050c161b18304865b0d84196432786c20c9a192c361064908a60f88228849b07cc12642a983ea0aa2156c1f50559106e1ba841a873f0dc41cf4449897a1122223c4bd088d111625e844485fb0d8c17e430186c60c02158c1f505610aae0fa82aa855f07d4157424f83e6093a1d0c37107410e761b8839c87330dc41cc439b86e20e6a220c4bd0881110e25e844288e312ec238446d897611b2235c4bb08d511be25d846e899312e426444c78972131a266c4b90999435e1b890d6a16b07cc85a5035897a40d20cfc1f5033d41061b19040a1df146431250ed8f621c763f1871ca1d704340a850e9807a0dfa873d09706fd439606b837ca1c71d6c3cac7b50f291d663f18758a1c318041bf90df8ee61f6a86ec0d506f9436e13680850495436638c87daa1af017c2a283a0817f02fc05d802aa1ab12c436e84c48997127426550d387e2) (ReplayFast.packedGroup 6 0x304292dc52b0aa14966115899c99c726741158ce2a4af1df41db5235986601446cb4ce399ba48344ce8ce3045633f2671c507133a47f41bf876d201608ac6718cd9246a479a92ac0d701f5494e0a491bca4a300fc0198c1ca49f2d141888b949bdb035c1b08363192a0ac42f48deca49b01d403b8d3b2426366a925c2d104014926019837f20f201aa923c0d51945491601987750eda1c24805806d062242ca921c31106322a4a920c36106c60d944d0c2491342091a91fd23f0a12141c66e523f9b62145467e523d84a234ea91dc36106c648e607182b0a46f186c32f52358c9e33c2919c05100d948c601d8143237548be27a8624a4570acc911922b19ba48b615e8d5ca4570acc911922b19a60ad466c522b85660af491191cb1346094469a5229807e4462913c051028601b2912c1431839488e1b0836306ca0aac15484ef003608a2910c36106c636f48fa8d5c849f0204127521f80ea025a90ec73703fd486e39687350e5e1ddc383900b24331ed403583f50aa1485e0358551018e17041415215857a1bea909c36106ca48462c4808b049d483e3ca87ba89c313842a9512da25a15428eac60123aa1bea906c22d1339482e38c80fca41315dc1db51678eae459a688c45117e51e4628282c71a211de63c88778a40f142489786fa97f711345fd52058a260b141004963889e11444ae496192c2241422689628ddf1bbc0ff5203896e02c40d1520191ee0c3c47d47a581aa0b0c3d24d118bb634428ffc6f90e6947f61b1836523f7151402f82289a3334648fd8e010c9237d28fdc64f0c96386268ccd811b12191c6c84ccb80760b3c0a187a4934313b400c8228933b34644ce8ccb007e14544d082b3223344641bf51f98a2a34be01f8d2ea0671cb439a87310efa1c3c8279033076d47de0a4806c9a5f445c1014d2580ee419a68ac2b30401344632386009a1b0d0454e499986c60d945758311133132561b0836318d303bc2f982b08e9f07ec8ed8096847f000c002823f0e9e0a52611cbaf06222d324e5c7490d5926761178c691a52343468a89a106c21adc1b186c51a4a267464a82e305ba34bc32f8d110c92290c18f8b4302162dcc18690c4933b31a46948d0d1a2a26840dc836103560d8c07991f7133a0b7c688831f1846053c0a189b5130a0c3c1a590c50c2a272a4cec0f31a4a31a46948d0d1a2a06e41b086b703561b141b28d2f0cbe1924611814f028626744c98235139147de0798c691a52343468a81b906c206ac1b28c23029e050c4e28999046a261a694c36106ca47aa634cc691a2a26841b081ab03660d8c69491f705c632540ca817f1412282c506830f066a290c30a8a1ca3ef31a46948d1506c21adc0d581b306c61b148fb8c95032a05fc5048a0d061e290c117865ea3ef34bc6348d291a2a268435b86c5045e349432f864906c2290c8fb810b132534a613182571a5147de1b191d3956a0c3454d4d299a5234344d1c36106ca1e3a4d0d1d3192a47dc0dc83610356308c0a78d150286268c4d08331130147de1b0836305b20afc6978d1123eb17a415551f18a3e42628e9d1f106c60d848ac8d1123a6332c0228365200e139428f82491a5234342c68d2f0d7e0d8435b869f05821a4418f8b06a3e701d404c51f1a3a6332c8f7c0452029476e3868730a3a7474c68882bd23b547b65108a1f066a28ba8f5c081048d1e9607d87a50df547a60288388a3cf14ac85951dba3ba476a8f2c03f2351478e2f080dd081947760dc81ab02ad476e68a8363133e47742b691daa3c3051c07d51df935a26ac23a89b2a3bb0d8c68a899f0d6e1b1433251db86c6476657d89a5061a2c228e9c36106c60aac15491590bd2034c64a8d2f05b600ec28982010e6a1ccc38c87bd01f6474c09d8645133e34528ebc2030c0247563de8732a3a70d841b182ab0bae17a43008d2ea1c7438c21c51d18226054a8d6c44f2359473e3ab8760a39b47348e78bb907ea253a8e7c3f707e2252a8e6c95117760fcc5e751cb807e41241bb45ed8be217b28e4c03b03f5471e305861d216147163588446a38706a480d51c1895228e48e18b030c4247028e1c4a914720d3c54e51c196ea0d5454e51bf8146076c0cd51bd8062144c16891bb80da1bbc10051b9809e00cc036907906f146de1c08549074d46d636f86130cc146ce3738660a36302cc05a802aa173127c37390b8a35f078426542f78dce40b2092c62f024a0bda8d6c1230c5210da8d5c2850bee0bb24c5c3f1131546a628a837ea34f4004015829906011f2e04081f30f95469631583110ca5468e5ea83f1177946861f88a5ca33f0c44090919d8c560bda8cdc9df23333a7c5e1519788ea11ec50a5195826e11228c9c47512fd46460e8814ca31f46345e3845113b54636225844d13c503b6314865481d303b407481c0a31710442205189823206528c3c36102d607028c2c16b0655460e4a98bd507ea2ef28c0c16d22b70f042374bf1895202941ed496b92d60fcc5f85149940611d44fa511d895244748ad802aa0af087413c4bff8216415a5f6c22d0759259e12585b5229125664ac8bff12ce0fcc5f6495992b20fdc1fa8be892b3258c1f88958a2ff16f406183eca2fb254c8be8bd4a1bf437c2fe408d817a02328bec3f717a145ee16e9130a2f315bc11851778566456402d5175810245ca546ca8d06fd))) (q (q (ReplayFast.packedGroup 6 0x325467685d909ea093c66782a91a061f5c3bfc3d1079e33dc673807b0aee116c207877f07711f5e1548d03192a33b42ec82b3000a0dfc3b887bd0c061a4c1e88cf6855313d41278ccf0aea325467685d905661a4412c86030fae413c846423b992a0d841b182a922b20aac06985e91a0e33b466e8c91035606cc16c8c7b0476340c1e88cf703321a4c0c18a2e98f71afc35b8c5d8d3e0f44350423986c20d8c11c82a90556004c2739006847700f41b082d90d2216545838b130fb60ccc90542398476483426a8c95056608e462e8d73194633146be4c5d84720acc11d8aa7241a135464a80c903d231746398da11a520dbc2ec85951a761f542ba87290a5a08bc6d84c5d856603240f4836918f632c462e85d91a521a4464c86030aea1f54394822f0a5a32ea63dc2b318f63304662cc8d0b2933061178de498f71adc2c686bf0d3e0acc36285490c92197c66085d918f634a43488d4304b22b9a660c601191b485c3ed423985662a9c90684d500ce08e46628d911bae330211dcaa7241a1354033823b047233146468e1f1bae47c41598d911983431462b4aa786c20d8c2f482df055508ee90684d5192a0d8435b86c50bee37b411d8cc11bd600f406b85d91b1a0b4c117865f154e384a11dd20d09aa08ec86c8c6ea41b0d841b182dd22b143660d581b3032a17dc1b086b70d8a08bc642903b8cbe30f63248a428477268c28f8c9523e245ec159823b1932350c69b803d01ae30f407d8143184d30f638b8771207508ee61e8ca31afa00f42ec80d706d203240f4822f1b1230bc29687ef009e1dac80486ed0e5208ec10c4aa78c922a9c30090d901f930f68f882b30bee06e435b81ab0d8a08bc32f814f187a379465d8c4b01ae43160a1837c987b0d8432490c5187a32c460b85d90066438261ec649007a050c61e85d921c137b62fb81b906c21adc0d586c51b6e147c8bd8ca71ae608bc6d8865f1866053c32481432189135603384d50a0a14446d8822f19b91356033836106c608e42838ded0bd20ac415582df05c2034c26a8c909bdb341c1178e1889ab00f428684d5019207a41b083630bd20aac15982df18c6340c66c8b77199e37b438983cf19ce01ec376804f183937b691280fa84730a1466e922105be36f2033c28500ce1454289850f18e648846de8db705660b845bb8d73194e34ec01d8dd704a2472439a871901f6051c6d2406780ce08e49068deca43315d42cb520d807e483416d82010e6a485e3b9903aa41b00fc88c836106c60acc16782ab0bd236426f6cca3059248a26ebc0d31bd91bee027924880cf08e437d82851b6231cc653920d1bae031c142920d007603246b982010e6a1c1c619804f0286019a906c2b320970b6c9104dd79bae36dc1b28d29050634ec2e082550aea409a6ebc3650b9e0a0a2cac5d9209508e637d8c9506c20d8c7ff923b22b2175c27a82b31bae36c46398da11b7a35cc127836f1a7609440fe872d0e6a1ccc39887070f7a413c6198031047209446de8365050617042e785951b6d08e6064804f20120d841b180c700ce483411c830d06322a4419a85fe847303240f4836106c62a4c54e8211842208e4394520d81920d9410b830d14fd165634885750b29093e1b08365049d375e1b1836122b2338e15992288df70d841b18ce3007e1bec8ac82b31bad445e32486008df7338c88b803f06d203242968c17009e1fbc3b587750eda402439b900b04361bec859830b1945445e67182d5007e375e88b86fa99c70a141b0836319c60acc8ac922105b6329a671cc7319c607f469acd292479338e619872f20161cd438380c90a5a0d940278031242d2dde1b083650afe093a4cec26103fd1fc62ba87f08193338c6eb899d248203246718b770a12483469a922305661bec39a877306fe34ea906d20d04a2338a90ac52b00a24862906d20d19c62ddc28481ff24ae486a813c1fd204e165a8fec597243a1f32833c52b1b2f17142a84c09a0ce032c003806a8f2f0d94141472180d642ec2a840c9a45603243908c11133a49046718253184d1c86671922b0192267492080d916ee142490a926081b331cc1298d3a819348ac9068ce316ee14240f3899d23fa0d5c93181ff0e5a1cd439787770e0e1dcc80592611812365c639923506d614ac919924d071201ac2a981cd02461bb406480d901ba1c843cb91aca4c748346718b770a1207fc9068ce316ee142439a877306fe30ca92fc64f0aa548ae906922b24be486e6198b77133a47f46cb852b19c61424028921b03fd497e915920d19c62ddc28481ff24af338c5bb8509222d48ae906922b19c62ddc284837f242b1dd439b920d19c648545bb522b933a49046718b770a1207dc8fe8d971a7609546db83cf2456366c37d807b0aee0f7c92b872ca41b338c6ebc031007e30ca6e4c3df070d2dde906899d23fa372467181f706c21b240de8c4b0062498c932925f1c260f3c9158db107de375c1d3926107be2e2c5bb87750e6e0cc4101525f99c648344ce925f04aa499a92fd20d189649946d892610eea1cdc92f8ce2a4c749949068c8524c6338c906899d04a6499e9208d4ca4cb483467181f7247d498e9068ce3189600c40ff920d0e6a1dcc6d8926199c600c41bf525f806207fa92cc70f20cd08fe18f823e99c74964671925119b9497692e8033005a31ca92ecc330072) (ReplayFast.packedGroup 6 0x1fc612d87f093e7341c3ba49ef897612fc4d5c08b0b120f223fbd1a317a102be0578df88807006405340af935612a44f787f70d6a1b0c6da80af1c3a27cc32e85112292112c4be883306ee1dc43de840306a61802201c4bd0976100c2ed8de920fa35b28a4c0af1c3a1b0c35a865d097227ec4fec64b1b1502be6da89ab13de108c20e8cbf1bd200f406b80af0ed21dd438d835301f502be01e80f70e2e1dc43b440ad815a02bc37649f3897212ec4f987f70d6a1b0c6fc865d229127be4d584a7097212fc4f789fd07e60fc44838281140149be0d681b5244a47c40cb526d8a424262935c11912ed477e25c84bb23bd499e25e84bb247947be010801b01c642146b684ed16ee0f2422d8dd8a333401434e5149889627d24d8c6210d4126ae35e86b513621a844d5509786020c0c14d89f7844a13fa4d5c6b50d8626c432f8e1d1c1212e425d89f7212e45248cc84750bf626aa8cccd8b03761b0c4d9830b05a2270c5ef8d00a12f27f44d685fb13f527de70484b90d6a1b0c4d8865f1c3a362c84b919913ee27ea8ccc4b9097625dc0d681b5097e11d44f78119032e028c1f98906a12f12ec35a86c31362197c70e8d8b13ea27de3258df89363382425c84bb212e26c48cc862112ef25dc8f789f308f627da8f7c47708f227f28ccd097136206b40da8119033126c670487f7097212ec4d689ab08ea26cc30989b1089637e284bcd8b212e0b2468050979c12499c8cc82b31b16148484b82b323dd466615987f7097212ec4bb91991a02148484c8c87030244c465f51999b1606ec25e86c3097e4662933cd8b1c121fdc0dd84bd0d8612fc933926b1a02466616782b7197e35b47ff8df908424664181526b9b160acc0dd86c30a42426464391ef197e0604309897d06162f7c4b852678566362c35e86b5035a06d40cd86a3059247c46805199a1ae37a42198dcaa12f06b40da8cbf032e42641678d00a0e706ec0d68156a00b011480b4c81821644c25efc22b0605257e84b80f6929b1e6c3b647f78fee0eb425c84bf097a25345e183f317691fde14087f692bb02c42d6907292af1c3438147f7837e12f40d684bf0fee25744ab8bdf07e603444af4957837e12f40d684bf07e20fdc068895692bb06fc25c84bd035a12fc5ee8bf907ea03444ae47f7897212f43fb83ad17851fde25e84bf190238241e883cd1c2e36d46ec850d200a0fc41fb8bb50fee0e9a802c4bd097e2f7c1f983df1b961fde86b8c4f1a4e013c3fb4c81898637e263cc645097212f422891988aa3321c2838c81200a499c1bf87750eda402c3848c87097a12fc60a855121ae48d463c4551982a321c25c84bd097e31ac296804f0aa201b40358451089e49a61fa8bdca4cf00cc60a5005a00a321a932c0e50835498e3de87c2a00b0da480287c50ee61fbc60a5261889e2cba92bc0e3215948f61ba907ca46b1db480587750e121dac3bb9214a45731e486b8c6aa44b147c89850058a0e12f425f91e718f2435c8028c6aa447169c2be83d4a3431a040bb832aa207017c8815193a34229524bbc977232625e290dc6e50cc9485e516855092c7141c92f466b834a19aa4b0c96312c1482e0f182f6a383015410c47ad84c21eb28cac2531cb945ce1dc84dd081d411e3879046a06701dc2b990328fdb09743f651198d821752830d0611bd943663238452a0730b640bf9038a19709ac8b950898a1207fa3f6c2d502fe1fb41014e1f80ee025a6f6c5c50b2d37ae296804f04310ede03b8573076d379620787790f6936ae2ba825b215d350e296915e9a6b14ac2a94d078e3603ea67bc08901160caa676c6412329339e1d68398998b00fc1014cc1806e00c47174c7b81ba0af414a8c7b040531b66588c6c993b423c1bf4c8d8472019c6468c9d19630af46514c9d8a2a00fc64e82d52231328e28a9228993309545c24c8d8472019c0648d5d18e6329c6468c9185e635ca646c0d5058600ec6468dbd192234d40fd4c9181aa1cb439a874b0e320a4c07e85e10306368420e8daa991b144c2ed8201052631ee3a5872c970f0bcc6c64b7781ba2dda5c2c51523952dde2f0840e95ef05140364999866a2a123f3c7670fcd08e60338cdd047233623ebc6450aa51dfe5c28b8708ee29122cac77306ed135636b86550fce1d9c1b342a98dae0d9a127c34d155108ee87380fc8473334c06482f318c608e4269850d0a22340c6838b77199e0ad411d824f055232442108ced01ba1dfa154c0d5007a03ec8448292849f2ddc66780c905e60d841b1813b063226645a08235152508ee5bb8ccf063e0d841b18af70c362d0a11cccd30472324415a80c905e6093c683823b055233b211dc5db01920bcc06e823a849f0324179842119da037412742a99a0e1adc0d583630d8a107c67b84cd19e2198432584c316c908ee149874b0faa08ea127c42119da178414990cb06ed08ee300864b19e108e666980d5057248941be406786c20d8c03384d504723374631823b0566093c68382e10bd232441588dd70026008415480a70192031c37d8c1c85530aa40d581b307a20662154cc911a52333c681857504b200f41b0837f0eea1dbc38d904f01fa16640c1834d0682470467b424f80ce08e4631824f1a52333a127c0670472337426a8c630476093c91d8c9106c20d8c15880d3192a33b42ec82b3191a1dfc2ca8d02849f)) (q (ReplayFast.packedGroup 6 0x41441bd454b93de002c56b8d491b52381412d803905c615d4322850315f2152c34285d721352b5e005864f1b0e002c4f7900515ad152e2ba81eb0a060da41bf876b0ede1ca4827854b0b2d2b5e2818dc11aae00e41bf825b0aea1dd457c871123e605ec56b45fd801617f44b1c5071b7517f64b1800b23de1db480585fd0aa637fc3278d8e8f9b02a4005912d0f9a354a2fec4bd097e14b429585fc9aa714244f78d53006e07fc39a877323df0dfc6dd51d5809e1bd28d1c7750e22487a4cec575201e1ca46d585e10bb20c746af87cf1b811f36054912d133a002c2ba89ef1aa614246f680370a121f328cbcae108ee2b6a56bc4b9097611e48cb8ad6933b02a489689ef1aa6468a3e6c7cd0e6e26728d1c00b0a1227bc8e58d3c9aa709841298d52a25b097401b800b0a12468c3ba837f2259468e01b800b0a1248728a4c185197144b625d80a9097e15f41e48073006e002c28490471b9600dc2848097214244b40ff50a1897212fc1fa83f7158d258e0168c548ea7141c1bf45fd9b9a435c69640a98152023c1eb40a992c602a485090cd001643543a985fd008a147c912901722f60acc1bf822b0ed61dc43b690090f7a402c8a48d951ae234cc62d82f31a85452600590d51796002c859901589b61802614c257185117f63a9825d083e33bc00590d508460dfc68587710bb21ef480a860106a217f280ac64719e91d4e00590d5083e367c6d1836d00ee1d4c67084231b8236a42ec864723aa0b446bb47539b4607dc28f917b0456357c80a8d1b186e07b406e8753009e1be286ac5090a0e141467090051b81433601c802d186d428605489630846023c00581bf0d6a12e40d686c3097e197c0688bcb15962b7c1f98920a09337c43248d7ea07b15fc12650159b4633846af80dd0bc24894159822b1aee0a4c1798d1a9c3b023c00581bf0d6a06b4361837f19c240146e0865f1aee30dc06886490196248270bc52d0a56339666690d719c938260eb86dd06ce40f486a44078dda101c3944db5809e36d24b1cca9001632dc6fc850700720dfc3b6900b12c632926fcc4bd097e14b42958c9721ae32aa6f4c4bb097e0f7c5db4bcb979619243238d84979738143278d94978f12e425e84bb17962f445e3918d08ee043452f4405880a0e0c3764dd989b2154a6e5c4bd097e14b42958dc79a36435c6cc4db5819649226c5c4bd097e348486b8dc49adb0ea45e44d4f8a0e136c296852b1a2a00e41bf87710f7a1a4c2fe4d15897a12fc69990d71ba1344625e84bb24c9340607182ae998b147c8bd4cbf897a12fc296852b190f348c86b8dc6989f15fc2d34c0f99662b5464f4bfb8a1200dc1014b778b4e09f41244ad588b62dda4fec31f21411f3e2f480e305c20aba057c36906f6098405741418a120dfc057c0370a124122054c08f07a9002e4fe8ad5190e002c0548cbf0846401468082531a9e27bc1ea40a9815202ba005cdb500162e14680400b815e05040058d1081532fec6fc400b815236d456a8c87007227f40578421084637a47048df906f21dac3ba87710f1a1c443d5809908fe002c226840a828302a46da8ad5190e00e44fe80af027605ec0a08cbf08420b8c8568de901c635b41bc908f16ed050656a817f190d04fe28a8cc4815302a470489fd189e37e2054cdb515aa321c01c80a906f21dd438d89fd097a12ec22d8de906ea41f421085e71ada32fc20d80d50302004c07e82b3202902a66da8ad5190e00e44fe84bd097612fc6ec89ef1a9e01d40548de90842179c20e8cbf083638240c0802106f20f243ba857d0e22385c12d809881532b546438dd913de353c03a81eb1b6a00e41b489fd015e303c2578d151c12108c65f8df9028204fc06b83cb1c2e42443b587750dda1c4403a803904b61d0404c809702c619bc3e780a90e49345656a8c871b6a00e41bc87750e222b5464389ef1a9e01d46da803904ae061404c4ad59bf227f456a8e09189f108c6c54ad59b6a27f4057813b097612fc70e876b0eea1e3439b8ad5189e362c2108041219a37a46808433007e34546e591ef0239313e0578ad5089a38743b887ab02f611fc2429149189d405616190151a0145264fe84211bd2116c34a8dd9079e385a56ace1d0ed61e343be89fd1b1610846f490cd1a022b541e78dd908b6102c204800b09ba0ee268acdb50a2a345256ace1708e61af435a84bd0d461a5412f8ad4a19b40144fe4e1d9b6a27f41bc876906ee00fc65f850d1a02385c17191f09b1732fc5fd80ae9a2337e4627ccbf17f705146274be180aa14cc1c34a7388a22f824fecdb51bf227f401f8d01007a32fc70e85110d6a1b0c32e83770ee21ef46c5864b059a180449985db05ba35b2536c1d10daa1314866865693fb387453689fd1bf129b670e8a6d0bb214441bf87710f7a180470e82cd1b1529b65fd8e1d0a220dfc3b887bd0ed61d2c3ba86b5097212f436184bb1bd20dd483e8d6d0bb61c0465f80e5083e106c6fc865d1c12139c53685fd0c0211e423a868f05660b145398e1724de3402536ce091c3a176c057844f08a229b4159914894db12e425e8603165e11e408c8a6c8e03176c38d8511058e1c0406a860306820a525fdc0af0d6a12e425e86c3097637e432e8d1117f62fd2688c4b9097a12ec2278d10815f41cc0575149858a44c46805043a0861dc2683d2670849) (ReplayFast.packedGroup 6 0x35dc7ff8d5f0bc2037417982930e9a1d4439d87330436000410047418062013c8dd4739897212f4393c72724c226b2393c44b08a226a2356c35b0842120c6d184bf097a435c241835b015231dc6bb8d99079e367c00584231b5e116c6d484bd0976193c2198bf48907002c284922886b707b4054800b18c2324c284835b19861ab4654803f06fe1dd439b872709060802393c00b1bf207b46498509195200fc1bf876d20161f5a241c3cf195e32a4284803f06fe1dac3c683d119721c9c3b887ab0eea1cdc24181fe8e4f179c2f48c0e89070acc28e86250d0a0af41a78c9f0906499c22d8cb28d5b332400581ed192632a42848695807e0dfc3ba873720d51a2625d84bf0a97020c1e4435b83da324c0058ca90a1237e401f837f0eda402c6cb41ed80160d6c2a580430aa237e43448521083a32cc654850707a2330c1e68caf0ae6401c1b782df193e07b42f087270ee61f8c60d46898aa2152c1ad86c70d6a0f4466185d50e71153e30092630a9d15462a5835b07a2002c1ad854b0d121ad43618695200a197c35685511b1e388432484df06ed1ab6005854b06b61a2434a86b50d86197c2a886ac8e731ad4361865f00162f2c1d685c517a9154636386b50baa002c25e84bf0a4a14ac67383a30aa11ab62e283770eda402c5e5854c8d2b1b1c35a85d5079a002c344841f0d8636ec6e58d771b46367c2e2836f0ae6108c32f8dc10c92176447587290f7e1532344c50312c515466e68dd11b8a17143238bd48a9702a4293c55118ed0d6e35e86b506b6149c8cc852706b6152c02290170d12388434a8e108d131a4c3488e0c8a97149c022835b00161ad436190170cbe152c7088d870c9208ac6c381bb0d860c0c6918b6905e635a42fec0e305ba443c8bd454b8d6a1b0c02290170cbe002c2a585fd0e721ab43448df120921d02344c45b00161b1c35a87491c42377c4f786891aad1d263248741859a046449946ad9afe1ab422d8d7a8e73344408c84e722611ab66c7800b0d8e1ad44f78d390d13175412c85c515c917f625d8adb174e0d0c08c8b348a9712ec2a585fd14de0d245d345fd8a9617f46c782591a7227bc1e945fd897217f423b8349175917f60dd86c314a629dc1878bdf146d149e65c835b1986149c664868f0d7a1ad434e80a918c2002c36184bf0bfa1a2423b86ad0146329432f864912d51ab6664800b0d6a1b0c652865f0c9229da344ccc900161ad436184bb194a197c3248bfc8bfb332400586b509721b0c652865f0c92300a2a5c4b90976465c50e452786b6330c0548c61008632e435e86b5097206b40da84bb0416327c19481990d461a543bf831f19360204123827b205d0d6e054835b18c2149c2a58cc900161af435a81ad036a1b0c0cc832b207632922a5c0a918c2149c8f8804300161af40d681b504160cb40cc8ca50c3632dc3278a428a4f47c4021851f0d7a06d42bf8081049a0ca416f857f0d7a1ad40d681b503321a8481782810b4d0d6e28f86bd0d6a06d41ad857f198a401419486a116ed0d6e293800b0aa20d6c8f8803305660b8c5e58c5b0a53141c1bb87710eda1ef4805902a8a4f06d435e832b00161ad43618d3d1b5e31dc8f882e305ba370432f86a11abe35dc349831f0c922e221adc00b0ea615443b691f120160acc1718bcb0a0e42cc8f384db0a5a438468a40a9801612ec25f80a913de1f341ad83cb0afa0f240398527219a14a46a58d3d0ea61dd40c28711013202540658c288a5314a425d84bf0afa0f2400883cb13de002c2a587530eea1db4388900b0bfa30a490f45fd8a0e30846149017214230c42ab864918b5152e6d78257030a47cc38887750016435470e45298796023c00581bf035a06d406885290e221dd43a98daf0196066c12b8185121114a60658257243d149e654850700720dfc3ba87111836032c8a4809486b70d6c2fe80a913de326c0058d5319510d6e2fe87cd0152002c1ad89ef19a215d412d850319c200e43f8435b801617f428180a913de0d6c20f85290a4e34f46e58da303d6096c2ba836f20c1149e00580a90bfa0d6c293854b13de108c3448d568d1b05248dc46898a0600e41bf876d2016191c2e285568a97002c6a985fc8a53107c28189ef09ba175c294803906fe1dac807854b0bb217842118d711aae038c16e8dab063a0aba2a5c50300720dfc3b7904f13de351412d8dec8a4f107c2938de30bb2108c7024529883e368c2ec84231b81149e6d489ef1a920da428181eb0aea0dec3b5872909c314b42958d8a89bf28b4859435b801627bc2a5835b1a7a00e428184bd097e0dfc3b6900b151a479c2968d3f21ae343a1adc54b0016140c0f5835b09be136c2eb8d1109c2149c6d144e189b6140c01c8a8c86b7152c00585030d7a1ad4361835b0d3a19742708df31a9e32fa270c57504b607ac2818dcb1b5e370434788ed0e710d6e2ba81eb0a06418c688835b09c1149e4ce87bf0aa50d6e2ba825b00ea140c257803920f6149c294852d197e0dfc57c87410ed61dd4346868906b6403c38886ad047a487c3a487eaa0c715d40f58503097612fc27784f50bce0f2400c908509c241ec296852b20c541ee2818df289c3368c6e5836f09c1418e1158d1c9be70da42ba81eb20f60dea6a9c57504b600e456bc5030fe3418c1bf454b93de002c2a586471a9236a46f983690fe2)))) (q (q (q (ReplayFast.packedGroup 6 0xe6a51bc5790a2e13fa4edc059038126a61118302933b076c05a81c091db31b463948e58bda0aba46ac1cf029520a623b84c4904f209c41484fe8d13112c34448b191aa1134472481f8b6a13fa3e6c48922851e46040824c8eff1b7c32e473b8c36198a392c30f061a27ea344c6d501d914a632482d10a5119b62ed82928c9b12e425d8bc914b211ec5e644c38f1a10321c4c43323c501a601f837e800704f41c08549098601a40f6835b000610841d186c30a921ad433285070c9a33d46ff803f0711193636386b5097212fc2a485d50c9a193c3fb464d8d8e1ad42a485d5097a35fc6c784330b8a2f12231c3f1157110d625e84bb0707179c20d406980d202b462281431b0902b60a38145186101a607981ad0376054409e83810a920ea42618507007a0dfc3ba87090e361dac35a84b9097a1b0c25d84bf13b627744ec89df103e0e0c326866d00d2035c6f18665231901a61c1836b01ee02b437681cb02be0ec421a8069188910d625784350866302c39284628cdb03cc0d681bb02a212e44ef84bf13b200f41bf87750e121074624806987e601a2326c0f3097a12ec2398477084e03dc2f380d30835130e09e8381037612e425e81ad097615246d484c301e630dc1d48151028a276c4ee89df086646346d18613083a279423a8dae898736a409e83810a920d6c2108da30866108c6d783a9097212f42618bc28bbb17a4312454d859e08021f0c7290ae21a221c4c37f0eda402c83340539a42346c3bf813d09c21ad436185490a0e1f34029835b0712347c20f84211a46197439d8bc6871310cc1bf876b0eee2672029c5490f9a141c3bf813d180a0dac27084b9097a12bc25f837f0ed61dd43b8876d0eee1e3438d87bd0f3e402c4768d2313521e4468f8433081a102c4588bb517860e242ee866d015a014c2a680f708ae19340af81cb03460f843dd4791897a12ec1ba907d083a1e424d4c4bd0976035c06a8d1f247a344a2a6c77f027a138425c84bd097e152463c854d13522ed41f88bc293531ad425c86c308663a7c68f841d0cb923b62a487cd027a141c1bf876b0eee1384476899d8712014461248ed88e615243e6813d0a0e0dfc3ba871b01e61dfc25c84bd097610cc68f837520fa344c21780d511da26744d4837d05660b0c9368ccc9353113474f80f50c362c6a4cec0d501ee051461248ed88e603cc25c81ad036a31ac0cb818114b6113407b47ef8042004c05347cd807a00fc0f68ccc8f23344c3c88d328eff46dc09e473b9a66191c690462f805e489a09ec13d0a0e258a09ec74d0a9223b44b581ed005e12f425f896306d21fbc3ba871b133a435c09e87530c5e148420e8d8b1a4605144d4413d92c60da43a687ef0ee21ef42a488ed12d607b43bf8a370f9a1cec68a879102791cee4b183690e9a1fbc3ba871b0a9223b44b581ed0efe00bc6c5814506fa03dc159873a946f258c1b4874d0fde1dd438d854911da25ac0f6877f005e18bc16f873b146e03da39dc8ed12d615240f6817f24da1cea317cd1511da25ac3a6854903da18bc51bc1430e9118be4b1854911da25ac0f6877f06fa0b4c3a4413d86d21fbc3b5878d0e960b1c862837d027a18ba4d4c77f06fa03dc159818121321cea4cec96306d21d343f7876d20161524476896b03da03cc27081bb097212f40d684bf1b1605441d4814513b627644ef844b07e215324b5c4bd097e3392476c509097a12ec2a488ed06b625ac3a9837520fa10843e68d1512c60b14914496b92d634541b7874d13521cd43b9899c93531d34018850920d526763f7896292d70dbc4b188ed0a921d3428484e1097a12fc3f780030eda402c4b590d71b2e37324b5c50909c2365c6964963897a12fc6e3462f8bc20a4c20681250c5e438a3bfc0d701aa1dfc3a985f30f9923b63a6874911d714241678ccb001248c23f6c03b0fd91dfe25e84bb01a6035c20d87528a4f035c8f044e18a5a14ac270874c8a4b106c21544e18a5a14ac27087cd0e921dfc2a482b70572149a270c4e10efe0acc295852d0a4a06ec35a84bd035a1b0c25f85490e92055c332814911d6193c4f18d150bd223b486b83a891db06ec3618d1d0606421400d82ac8f9b12f425f87cc91d71dfc2a482d105a6149e0f685268fe317e438a45938ede413c2c9477f8a921dfc0f6852709a248a46e547d7807e43823bfc52d0a561d246c5864f0d86152435a8665037612f40d684bb097e03cc0a3815310661dfc06b80d50ea641f43e6cd6121ae344a3bfc52b0a5a362c3a4814709a20df46e54753897a12fc68f90d71b851d3625e84bf1872435c6124749897a12fc6bc90d71a2d1cee25e84bf24551af680486fe8a4f12f425f8e1680070d6c0f680a9001610840018cef18ce0f3c2118ceb19c233ec28383770ed61e3456a852719a91ab6040824a8a4f0d6c7ff87cf015207b463386bd037606d436183030656120e2bf87a680070d6c001848308460b246c3448380060d6c0548527079e1ab424182c91af51ab621082c91afd120e22d800b0a1212e425e84bb097e0eb45e48bb709060e6c02484c31b5231141f992488907116c2618de91b89000e1ad80a900161ab42418c770c8a10842118da31b5e0f3c6cf845b1b9614242a987bf0f8e1df43c687370402000c00291728d5b120c356835b0016142421081bb0d86372c6d18d1b0606) (ReplayFast.packedGroup 6 0x25c64b89230954b073c18c9226948347848c049bd954a28641988a4092e30c644b847258e4a480418c89bc9153344c4c4481d903a22a2946c05122a1489e36d8366903b489c18c881ca5172d641f88b52a5132e445c983f117152f162568bc4a4fb11445c84a3fa4fa28fc1988a16a50f0f4406852858db6171a941c6150cbd4a0630a8660a4ff0eec1f44aa586920ccc552527d86920ccc551527b813a02848005097a0aa425a4fbd055026e35246f889f69a7b094c69e50998b62426485f49b1894e26c293cc2531ec549de0d381b701a126c635d86b3136149d6237841aa4e72afc2288988a4e30dc41d4526f86e20e924bcd1e1039e07244bc40ef81de10aa918ca35061a25f2900c72516c927264e4830d168522a6454883296d3280c1868b68a2d314742ee502b9bd240aa885c3f31715438e02a821aa06f046483046f38d9a114481b433b86720cec529449d893a1bcc88585ae81db1f9c0764a4b88ea292a699c60f05cd252691889cc920b34cc4828949062e23ea482c313062a2412699c933124a0c6447a4923924634cc4a44923a1c60c541878922a1c745a44994d3f852e438c194493d9a7e40b249bc93d24020c641888936927b2524482830d1279499624d83d28ddf1bbc0364525891e14926efc6c11bbe207a4b0c13b12c1498e0728424a4c30e3c0305231862e2c22915c1a70605442e35d86b3221525c64b9830f12e127164e2830f1369489e40e830f102922a6454830d111d40be81789dea43f0cd451d4bf988a2113c5fc521d8bd20ab2901c0b907d102d605a80609b2f14cc7f249bf937e0c3c4e94c239b2e308a8f9c0310de207ea8f7c051009e3e128f3cb9317aa0c644f051e183ae072c0e88972a3a726a48d351c196422c6c23a8b18a3772e248c74ccb99962c3a8cdc53d0731466600e8019001e088c8008060974f294c23b8ba6a32f277c18c8bd0a31f463c8cd42a593520a926f6ce111bd946361978345068e29128c0c9d1038a29328b9c319062a26928a8c507249143362f490cca29322f445c844b1165450e18a8b5aa25b145c29a51178a1a4922450c8a1108a0d1443f509b8bd2426a887c07f00fa0702882c059073943fe2c1824aa1d3021c0e050e3835e0c02870c3750849435621280e5023943366f9842aa18b06c41964fef8c923fba85dc48f08d11c8e23b815f0e4542ce2c182488f2b1e543b2502f87e2276268ec043205d317635d86b318b932e614f8cb8911704843158d1c903b2074188888a99cf339c1d150a9822605522dfc4ef09ea16fa850c3131265282e5058a0706662a0a505c345065e282a63bc32718ee0ca284cc173049541f635d86b30b4641ee253869c860b0c140d7832ca0f3105c1dd8468a0d7010408e50678af2169a831c16b052e0ca2830c4a9033941560f881f505fd412635d86b3208f129c35045358a6a15ba6efc38b1bbd207e2dc881ea0770a7c194503994320d34572502b9c2213fa813c3531419405e30491b28fcb1f9446a4e9f843a0a6c17f4e218d661b04304865e9c3b104c2228441026a0e7270bcaab061a2a52708c37506e211026fcd24323a537ce0fa83750be613fa436c56d0cc921ae435886d09fd37c614d83009bdb400c2234de9882642a26efc413088137460f084ce9b9b12542374dcb810a092a4c0cdcb06320c544c04dcb930e0c5c5424dc7869a285a379c61d0de5126624c91049b870a5c8204dbb826e0c1248dc3f707e2246a68dcd1b1a89367e0d2846c9a4f349c5e74d9786320c345b34d698936131a6abc121166910e631484389aa711445ca46fd8dfa052a6a7c6230a45302e0188c0b00a21bc26a4c1370605351629991c09a7f069c2234acf959e2b4a69ec037208e487a593cb2712620fcc59b43d989520f62699c9370616249247bcd331a7a23d418588f69a7b0c4418b89229a6724f44998309120934b6696893315fe0c444d74d2d9a5a0c5c18589be9a5b2d9c18489fe9997274c18b8bae975341e40384b9f973e0fcc5d446f38d761acc665416582ca1bca693c45117a9347e24784110849347638e87590fc22cd40a582c70ca933962288adc8807003c2014a9b99ca2a6c1838ab4931b263c225898c959f11442278ace95a7264c56f844d15a5346e39f877b0ded344e56183191555343e187898299d71acc36086190aca197a672c30b062a2a4a668c0e30559333685d806a9997127434e4cc582260bba661c21d0605330610e910695930fcc5644cbfa0f21f8a65cc16b06512aa665c8347065e2aa265cca9d06762ada657c033009e37ac35ec6bd00d5326e0ed819498f7485c1bf4c7981aa19b263bc08704952a362838a8c98db143c8134c6b8bc231ea152c4fb05492be62868af898cf141488b48ed80ce23b2630c5031b2d1e9601d87a4824f069c0934a378a6a28da414c1cb1051153601d854c9873141c87447ad83ce1eb2614c0352071309601c837e981f0d7c9014bdf84b62f7a4d4c1331351302e0189088980b00fc6604c038936132224bc49723012ff60f0905e8fbb125c87f437b86d20dea0f5c1eb0fb915460798550938312ec4e0405380a6349a5fac5070fc52f7e03a857504792f1e288837e978b076c8a84bb5877e02f41f44b898c8241525bbc5350a6e1b2a0b6c49302d92cd631582f482db10440b6846c94df0f241e94a4380ba)) (q (ReplayFast.packedGroup 6 0x1db43c283f90b8a37f20d0c4b70966102a072c07308aa145c28d8c470ed61dd423e877d0e6e03946298c1f090200fc62c8c3b187e0f3420f8c130f5a3062072c4730eda1e143b5877d201212dc25880e509020fec06581a118ca0f3467441a1818e1dac3be84810a0200cc20491cb1946095416d81a118fa107c62f41a183420f3465641a18342020c0408d408343064c59f40e589ca1aac25b84b303421aa466380e51b02032c6458d050b8e0ed41d987d1000e01ec26c87451aa2099c3d382191a55311e28087e318a6307c01f909088fb1dc43d5847d18a6323c623447d8ee21eac25984b1197a11f47054cbd80661dc43d587750e6e323c3338cf8989b0b6c65144558a0212cc2588c4d08aa381c3f187710f5611f6349847c88ab140401984091bce12d4258841f197a0dfc3b8879f08aa37da663ccc71c2a147c67f440986fe423c2044d059c16322c1e68dda998f145c28d8d048813176425984b50811323e25984b1191d316625984b50bb231648484c8f8d1e11f262cd08f081101ce0398dbe8e3f01f4041901a890312dc2598573076511560a2845480e701cc66384b50962380c3b487710f3e11540a28c58881701dc1da407380e636fa1c2c6e920a501ce25b84b51aaa342428a8c5900e6373c02883850eee1dac3f140e5896e12c438f40739aaa342462c84811a62017c1b881f1096e12cc25891e50ed61db43be878d0f0a0fec0658c8f00820394015807301060ed46ee40e5896612d406980e5081637ba38fd1e50e3e0fea6c0c4b7096236026aacc59045e386c6c98bf5248a08ac69844818a2a4bc406380cb191e472c6518515006612cc258837f0ee21eac1a7825106a2355424090c30326383a978c5150df54bbe2968d430622154a976c5e105254bae016806aa48b14b4027876b248a40248af52e98a3644c40aa52e787ee0fd459252e58c0a184440f51d786c618dc3654e0980be38228e1d1c3099141e60f084c8a0271acc1f6405780ae08a2704c545073917ee2fd8ac29bcb18f422345ef8a26475a2f5c5ef0bd61b2a6c2c6390d9617bc2244d81a3ca1c7c1fc43ff87fe1c7e3c3876e8caf17942f186ca81db074c36b80ed06cd177e33c90788b87041408a80be88bb36146c081c086b31b740eb83670ec61f84314865702461c7c18c86290dba075c258835907e2170c70483670ec61d8438e87930e56235421c91ad0bbe117406b80511bc91c7e18c871e8f6b1d8c3c9843907e6496c80987b4a5c7145c2b746338c6618c427f52e18afe1e4296fc629089e195a32ec6350cb94b761c5904d25b706dc1f6471fa3221c7c7e244398246113c21c52d98506030c2de89cb07d54b5e38f9226a5ab0e2c8bf443786323f12038c5ad06be12cc3b187650ec21e4c607872b08c210da037c071000201ba969c115014a0672968c57d07914b3e2a086ca95e32ddc2b745a98b5216ac57852cd8dce1332965c1f104f14b2658e892707ea2c524e5d0b504f10e0e2178383084d0e6e02c839a84d312dc1af85ad139609a2963cf1904aa3c028bcc1f109e613ac0f79178a58b0dcc27b84e90b4e0f4a95dd2bb07cd4b0e5908a8715560d1c5624b21a5822c241a58b20a5830d0c1a88b9690cb04340cc486390c6219401552bf89c613b42d352bd87324aee1cf8059203526665418999151d4ae62bd85a6a56f12ac35252b58d761abc2ea52a1894e1a922b0c6210d491566309877e81ff15842ac905c8007000c00540f983c20bda002c0ff000a03e28ffc1e7009e2ec68ff81fa8db31b643678bb0974b29345d684791749495e017837ea4031454950512d8b1a480284dc2df21353a7e16e92569be317248964de98c7637c26abc63b1d3d35261888d56997300cc5e34ad38cf632e224cc67509312b3e31c8de8892f19046a444078cfa125a202c36f080d0dae1b58404931b2b4c567898ca567098479751a38daa1312828d05106ed22c68d1837e8e9f00dc3a7482d905a22c4418482da56620b422788d0a567114422588269d873b0c130825b1e613b0e76182551d514a567b692951dc93a96131825904be3a923e9c1cf0fa54ac685a83d4a54f3a8c12b8f20a50b4a9c128825d1d85443688692848fa71f4c91352af852e16c2231cac108c62afa956cf9704aa3d5a955cf4f1daa094c7c95297a5564a5a886d10d1e66096c75652ab84b6098472252859f3a3b8c1298f6696df013c8f94a3f947e2dba3e9c7d3250940be81789e0a41301ec90452a9937a2aca953cf3104ae3aa275ac25d04a23ad2714c2511c514a9612b8e44a54714447b752a18a1a141c7b6529f8a12143c28a8fdea53b00cc8344f739efe09547b9529b8ed61df41dc52998bb2180a4e3c989139a0cc44e352979c52095471249bb861e26ea94ac2531f41465671a91951c9d1bc602786f0a21b09548865293809e143c37852919de6050c7a446f180621bc4100528f9eb209447cc4ff1969e055a5d4c7e300662ea27f3cfdd1fce3fc49468e8e8e9f01d4129874ea463143c10040978aea096c03a9135012d4806286815896df2dbc52651e19cae0954723507b8c4241ea520ca3b148e2aac19e8b6a92f325e45204bd59bf2261a5b7cb6f067a2ac25accbd5061e2d6251dca3b06920ccc54f4a3b941e0cc451d51818226429a689c1ef040a00aa5a3c311168d343e6fc8d0f1325) (ReplayFast.packedGroup 6 0xd942dd86ca82db14e41cc407382da01cc24d84b7078a12cc0b68b9b229e131c53286e3069a2f9a039c16d00e60f940d2847108da05da238c48702d90f963ce816c80e701cc1f28519078a12dc0b6848b075a29521f2c16d09160f1425b84b508e21e741f281a708da298c8638a5488db10440b6846d078a12dc25a8b99069a2f8a238c16d00e611c42f285e7090e367c264448b891a453a238c16d078a12dc25a83e508e21044460447182da0f941ba879d034a11fc27f848722b511b6371848b098d0f963ce81a5090e05de23686af098d05b61e28073096e12d42588bdd0b8e05b4533867907ca0e4c1c88781096e12cc2588be5118e231423f84b517ba11c44f481770c1e182c592835317d511c620888c7118a11c4236842302a911c60ba9165214d05de25884b7118a231c27f84b517ba12cc5f28411206a2d7c2a4847f0bee1aa431184af17d246943ef87571a920a14238817717020a1c592862106822faa238c8c7118a11fc238846d218212441968beb06822e02257c411095e18d48b18c07035e40c42c084708f1712548ab4781875a0f92372c1750f5119e625b84b1078a0e945dc4623861a2e720b6c3c5096a12c425b8bdd09662f94311868102d9199e16f83288c4712dc2588b81096e12c456383311739171e03985c707cb0f1425b84b117710f161f283c5091e453228dc49b20f10f961e284b3096a12c41f28bf30f422f221f2c4b3096a146c5e0851b00e60f942e3c51907590f9625a84b3119a233c1e283e50d66300c24d87810cce470a28dc3c500e612cc3d08b8f0a36188c24d8b19229e0d1452c451b878a1e8425988b50d6238441f286b30936470c26483bd03520fe427f4449893644a21f2c3c508921b8c1f2851b096a12cc5d18bf7068e2cb41a6833514d62b4c5c1451b878a112403985e70d621b92224c3e500e6179c1e286b30d6212cc25a84b117e61f2422443e580e6179c1e286b30d5e0eec1f383e52035112622483ec878b0f14247851a878b146c1e28d6900e612cc258841d0f9219e228dc3c51ad212cc258851b0f920f1403985c70bce19e22e3cd69078a146c25984b10f5a171c46d88dd103e0fb40db83bd0f151eb603984b3096214646b645c79ad212c4259851b11b623741e280730f5a1f342e383e70bce207a3e6cd690a3612cc25883c50f930e2c5e447ad80e614741e9451b878a0eec208851a8a530eec89343c58f5a35a425884b511a2234c2598bf300e614a42ef83bb07a6147440f8ff5078914a625984b1096a2fcc1dd84b3096212d45f98529071a2f0a1e2c47f09fe0f1423747ad9ad212d425884b3091e2fca3c1c3bb07a5105e3f3865287f316e41ca83ec84cf0dcc28e83f880e7099c03984170f0601cc13386b1090e458c0d384c88f431acc35892dc8f3b121c264478380e6099c25b84b50f062e6424384a1229e2f8c1a68a628f0701cc3e68266882f121c263407384ce1e743c183a506ea1e843c1826700e612d4258838b071a234423f8417103e13fc1e2901b0362123c23747a982e200aa3d0c267096212dc25a8d1f17b91e7624784248f330f0424a859f07a51e0e25b84b10f062ee23c4c3c121751e0e133878308221e223c5cde509fd1e2625a84b117851e0e13383bb04ce123c28d43e583620f942384679888611040db86c107d9099e25884b30f06236c25b8be5096a2fcc46e867900e61e241338ddf25b6110a3c4c783096612c45e447878d6619823c2c6e71ad11e0e33c849b08491b9622281a7180519e625984b50cf21b943c184a117ed1e0e33c84b509661b945d19101069a29aa372c6e50cf20e941c584b709661e0c2508be68f0712dc3728679074a0e2c259910114ca0d345cd4781896e12cc25a81a70352431c5ed8745871a16e41f646e58cf201cc355849b098e132435886b3034e0dd425b84b3096a2f045db88b50826111c80d83950ccd1aae0d48c028cf312cc2588bc9096212cc46d84b717ca12d45f9837500e6099c6ef83ed036e379482686c10c720f9c333c3bd09fd171e1f383e90d8211260db84488a530f9c1f486bb1675146e234846b0d763fd2280c539089112060bb911288ff19e433e84fe88fb1444612445581720fb2229c5350ade102e29c83ec881314dc31c84fe87f7010c05343f98afa13fa1dac5cb0d95099e25b84b3096a12c45f9838b17c906861698c6681cb1b942ea407384ce039403983b503420f2c6ce41a18a3e337c28083f903420f4463a43f98f021cdc1e88c75006e492c6ba43b584ce039403984b7096236e41da83fb0f061f241fc85c51b66146c66f83cd1b3a15cc12f908c87f71df424083cd1b390ed60728c7501ca36e403984b709620ed41fd878b0e6e102428d8cdf006e199a204c0e500e612c425b83b507f61e243cf8db31b4e12d425890d8876b03940658c3484cf03940398dad04ce36cc28b8db90d1e146c66f8db9096e12cc25886a504be2b8456687cd15b50ece1c583a484cf03940398dad0a0212dc25984b50962099c6dc851f19be369c32384530f321e843ce879f0efa1cdc3c387a90f860fec23f83b318ea02445fd82d11ae90ece25b84b3079e36746ec83b284cf12dc25885c507f21e243d58c8e81cb01cc28080e508120ed413344098a020ed428f8cf30a52360a1dac4b50962191c1bb894d08a5099e25b84b106ee))) (q (q (ReplayFast.packedGroup 6 0x6e41b081bd035606cc1b1821282c300346fd80dd1346351c06481b906c206f435b81ab03660d8c36280671aca0c7c0b0900508ba19841798b43045e34620b0c00d1bf6268c6a380671aca0c7c06481b906c206f40d581b306c632d422e815305e626d40a18c4281bb0dac67880dd1aca00346fd8357007e14541b28c7f191a45d46a3831f04a205821b5ccf101ba359410ac2bd04290d5e7008cf101ba11b46b242db863e2a0a06ec36106c60374700835705660b6c8ac8cb486af019c10ac25d23f10376033851506c217dc3e78cb51bae1fb2006c36106c6003470080dd1aca2a9c03385e919e20aac13082b323f1037606e8d47019206e41b081bd035606cc1b18259063e084e54882f308b9037606e80391a5231fa06ec36506c248446e9800d1c02143406e8d2918fe084c8028cf0842701dc1318573057a416487e87350e1e02641a08161884231ac6f040dd86ca0d849088dd3196a03546948369019207a463f826300ee05fc04c870b0dda013c621400d8a1a0da41b083650426351c9088dd30ae634a463f803906f601dc3b587750ee21df438d87bd07720edc0068cb505b21e342b980c903d230341ab80dd1aca32546f085d901ae103494c845f06d61ca430080fb0c5210e4345852f241d03763a581e90bb6035439486ed042a19b2006c737019207a460683570fe233c49068d650bb61ca4298852f1886013c00680dd02c2215430086030d9a1a1c34784650f7521560dc81bd035606cc15d845c8fe30d841b1905905660b143f8421390aa33c41098d650bb6143442c837f0066310a42cc5750a1a0da406481e90ed61ca4296822f1be9084e2ba850d06d203240f4920d192a019c65a8de1007201d41bd80d70bb21dac376900f0e52084c5ef485586c20d8c12a91f905660b6c1628cb50fe345646b247e5897a44ca3efc5ed05611f4661189fe8f9b06bc19447c98cf640ea3dfc04f22a11ed6123808521d11eb631b86648f53073c8a5479d81ba4bb23c0c50903f91d563aa87c68eaf3b943248ee88ea315742b284fe8e7b23b463146f99d620944764409580720dfc58880948d530f5496883da8c4713cc275856e86db098c75342919a1e2f52146c5072545024e01b820323b6024a145c4ed09ca15ba144c1f3259508d62b4921a84230a6417e420f8dae048c3f292de81b33b0c7cc8f5904a63b7201ac03519ba036411a82110512493401b828b194e083c6ae922105b60a42107c0c906c60b0c1b6820f15010a2e01a8cdd051200dc926823504220364064836106c645646ae836d041e0a34540420f83d20a2c143820f10aa2ec21b6c36306ca29e41438a7a8513036463980671a52357418f8d3a842308446198d73037206ac1b18da502ae05244c142118422357464880c884230acc06c803519ba03240f4836106c60d9463480671b4200dc1b78289194e48ec1708d730bae13d46de82490a2607ec69d872d0e661ef41b68623042229fa311c335061e17fa1b6c2b306c62a4c1998335141217fc085924313050a261b1836118d236841b7803519ba019c01b924d05660a24064429186c60d846348da106de00d466e80c900ce00dc926828981ae47fc61940d9806a337406481e906c20d8c1b282890522329c646803b249a036453e885d041e0db415981fb0e5a1bb406a80d71aba31a46d0436d806a0a4464680d9194e33741b08a830586412a148c289006a33741b0836305220db48ac922d15050db6144836105222a740dc81ab1ae60c348e889848523032406c80671922357206cc03519ba023c13080d9134636da146c2b71ae50a261b18361152208d601a8cdd04be09446db89a31a7500d606480351aba08bc6d88c331ae614b402782f304361cf43a88289046a0a3c14880d50bb6329c8028dbc846b08d46b980351aba0acc15d926d1b790a2611a8d291a7600d418f8d5c846b03241178db10a5a00d46ae8d7305e630cc027821b0e7e188c0f4836318e6497492686a905121be41b688591b3608d49098d3a851303241178db1006a35746b98289051a035465390051b7a192428282928d5331cc926925d019208bc6d8852d006a35746b982f31866013c10d873f03d20d8435b83630d8a222437c80d5194e40146de865f0c922d0a344c2bf02fe287a01ac0351ae5188e064836306ca35cc31180351aba0bcc575833114f500d6064836106c631a40338aa7241a36849268dbd194e0dbc06b803505a630cc33cc1e9009e050c87846239ae603240dc836103560d8c1b28ae915da0bcc1868d5d132e48340a74617861a2642303c1cf03a624022e3c4510ec61f843c9871d06320fdc36a843902464b7c34491910a0a01443da448d8aea1662149c52d05e6154c3df90090e96086c004829288e331242e3800b1b5e2fd43b6900b0eea1c243b590090eee141c2388cfb03da00bc246921500da04f49778d868bcf03ec3f8806c8b8f11c41178cfa88e311c46d745bb87ea2b1a258cd11084912be0658d3c89232c7c3f1447188e22e12246c4bd097e013c0288c8689171f8c3ba871120c911c6238825d190511c6245847107a5122e245917504ca31246d78515007e09ac691804f19461f8c3b5877520121c2410b806d0612361a245c2511a9511c64f78d4b04aa094c70683cf190511b61628ca287cb145c2e785a6878b185c30384fe82ef) (ReplayFast.packedGroup 6 0x42e439f861311060d1c474445b86e2210c22d853310fd116e4018375084a13ec27484f709e2209c22888d70c26186c440845b1001210e44988b29007200c431926f111a210c449c44d1045223624d880324de45240de84a9114120be417844f11cd21fe225844d1065209646388b71049200e1b883750886069c70886b1205a0e9447689971006208a431d26f116521162b68662837b0dd40de484389360dc41d288b8900722e422888bc8ff3044c17247cda4de45223bdc61b05cd1cfe08c861b2191165648f8844837b186c0de45338ada0e8a240c34d1001116e1a388d8880b1454671421b807e145464e8ad483f318dc17f41bd822610aa085c16b064901ee5c28f1480ab3e9c1628fcc804b00c428791fc803f06f4159810b1946042c0de81f905e201541b9801f1f863d7c117822b1fd221847c3401f804a00a400f801724de218c1788055043601ec115823511260cc44004235852e0bfc17e86b90f9901ee937802509ee0dd47b08f6300f6116c126831d0901086e1b8837304363d744018f6700a20f7c88b88af07d6232c531421b806608bc11591ef080a1cfc10d8f89046a3e12202c77b0ee61f8c5fa84d11b923f9210dcd431b2e457a02ac2b306e23a146518e4d045e08ac7468e530a0e14ac02a821b0b2a1cfa0fcc10b037a0acc937888d03f239bc2028ca31c991016274822b1ca60bcc731917b05be43220fcd26f037a042c44682b30ff213ec014837106e60dd401981f9108608b48f78ca31ebe3d847ae8f271e9214cc1798f3f05620c74240845b1ec6200c7b3850d0ae61f8c3b5877713061012401c3711eba0dcc7af83d11d5a0f7c06588af2406200a421d26f111a07e40de810b00660acc1b88ca31eca3d7411ac507246a2fd20fcc10b037a0dc4117822b23de07e493780250052007c00b886300660de4854877510461c2403580c7046a0b8c08c8663108a029c45e809106223b4211ac375084e0f440658b0083f307e41b8822b23de08bc0858235108521869228bf490870dc488b8fe6846b49bc45d8a63119a0fd445741f9804a005c937822f021613a41b885c1050220040fc80a710c2208c1868fc91f82141c5fa8a2d24b507e61b983d6821706f47db880124de00a400f8025002e218c085830d063222340fc88bc821749bc411815502160d2442241f9804a00a400f801710c613a427b8637114608d445f85a7117616447ee41bda4de00a400f8025002e0dc443f88ad10863f5473e8f550062218c0fc8fb710020c4c18a90bd1fb608b40de8fb6908749bc456837114ca3d7447088c310fe29ac4008313037a0c5411688431ec929ae4568f4894cb49bc43f8b8506862002531c0c70505238672688e11cdd260e1d88be091c30dcc74383751d1249bc43f84fb00520b3c16882b71c7e3a4473182af063a120422d84231d15230e019803f1c9922b62748017200d06f61898307062a208c44681bd1179229e65f806c914b1ae4357866091471b7c94045778a66438a03dc37306ea3d847aa8f5f1ec63934799845b00660de403d8577253521866408154909f1ae434f48438a0e42f2400c84f114a210c40088ad06e62184451898307b121861b883732405213e40088ad21d6210e13f8283100222b42d188c29003218445388e1114a213c42183731196228c1f98801014612a41ea486191c22294531837106e60fc44304a6387ee2002470c84f10861a14251885c91970dc41b9888890c3480c451427f84fe232c4568843109f0d5443048499092238442748cb9186232c45288cd1146260e2d183f1114d232e875898291870dcc1ecc4a707a509fe4c1827f1306230c27b84e90b4e0dcc05183d89187260c1b980a3095a0f5245bc451089a232c4cb88c289030dcc1ba8893090222da4c2c4fb09d20dd421389850849238647088e894ab00a400b8375084e109430d811c91c311dc47049eb9c52389246ec34111312126424847908f62372424c84b08ea21224cbc6351c21260e13e8982930b046431249839002233445183f5114d247e2b6927091db0dc41ba88db825a110a468c1e12599233e30990e0919b16f41b8837301860fba460c1af034e066245ac1a904f11a9e45a86a71ed522d6128825f1f3d22262d983e690bb1d7c96242c181863cd20b3c167020a06620a8c2c105ae0542160c85d1dee0b04776485d857e0b647a04859963611444d2408981120f222bcc5790af61b2a42ac6af0be91fc648f8ac915b91fb6272922e8f770b3c651470b8d821acc33243c7817a0f1a345d29f24023d642818f568d13181430884fe8cf33d943248f688cdb33944c846018b0e0ca2298d0050cc5137e01c8b1e88db141c2968c7a88cb3d343238f50878f0f1c80d445f87e627aa206d0d707490a4e2ed82bb05250ee68738004876f19046dd437b89be2fd21b5c14924650d5e02791f68677022c2c4824a842713bc273856e82a30b5415e8f08822306dc0d4811102a106f631b910682c3427c31240dda3da463419d8a38801b00d406481b9037a06ac0d98369001a37ec4d18d4702c200e403a8213196a0d5c15980dd1aca035422e867918850376109836b01b90d5e10980dd06ae35941b5caa7192a10aa1abc00d1bf6268c6a3831f042632d40b0808f06c206ac0d981950d11084e0b0800d1bf603744d18d4704ae48346b2831f0192)) (q (ReplayFast.packedGroup 6 0x216e77482531f45214e2cf85a50c65214630c860909fd213642689ed0896279a426c44d14e5212e05e80c1100521262b48662908f18d4330484384b63dc2420c49b085d20fe0ec90fb021a429241ec5170b4d20e602e89da8aaf030401540018002002407d440f81ae103a2aac55709a2155241ac02f15ed14f629e92ce8d1340646a24419845a09e2078c4190bd203c200bc0170d111d4600b8750878b005c1e2447f802e11fa204c01708111b9600b86e49067005c89e40ff802e03fa319c0170c65170e00b85c2905f005c88a482d802e4b92415c0171fe120a600b927a904f005c84b4825802e27da411c0171a25127600b849c903f005c8cc481d802e474a40cc017103d205e00b8a36902b005c8e34811802e46c2407c017234d200e00b91648fff005c88e47cb802e1f2a3fec0172161049e00b81268ff7005c8aa45af802e16ba2a1c0170a851fe600b90868f9b005c82e477b802e4002393c017169d1bce00b90028057005c01544ff802e13fa36cc727126513f627e84eb09f213cc416466f87760482318c1f503e2433a303c6b1205917be7b98f228bbf12a41ed433989ce0ce21b3c1d306cd0a9627e82a4838b18e40e245938cea3732146c5150519075e0eb8606842304bc10845258dba1b62259c48f0bbd0f1e2da83c6817f005c1328655017d0ede292842e867313bc86642a58c760a920e2c4ef1c3906f60e286f282c70304930410b8c62405a076c0ed0672028c0768339178a042a090c0b9203503b607681bd0b260cc419785ef0966058c0e9865501560d7c0fa81f110a61fe43bd880d10de1b5c18c83670eca068c090812310ae0edc43345ef81da164c197833102161f34370833910d2434431088528b2703b43e6885f066e21f419c810b05db168c2568560837b03b43fd87fe81db07d40f9810b0b6203b444d889110b60d0c3bd887a81db07d40f9810b0b6203b440b88910ff217ba076c33903ea07cc08585b101da1b5433740ed837a07d40f9810b0b621ff42c980ed110d06f60fa81f3021616c418c889081db07d40f9810b0b6207c41db88950c52048c401833903de06f443d889101da17dc17641bd900607340fa81f3021616c40de876306ce22422c9c80303ea07cc08585b10ffa07340f7831111220d9c3b1888b0b2621ea401c33903ea07cc08585b108a219be25288968bdf21ec1a1885a867307d40f9810b0b620ce4337810a858b0b142ed85ee8f9b195413282828217203c40181f503e60d2c1aa87cd02162102407c80303ea07cc45583310692227c085884c900721c442f81f503e6200c1a6832502d620e2401c80310bd20260ec88648dd31ba46b4423f8bc208fc635480583ea07c40fc47f983ea07bc3fc477b83ea07bc3bd4339900a0ce442d834f107d0ce619b833910712016429887b067a20f23fdc3310ff51aae30986628cab1954355827b100a203c1f9827d1011203e144827d11911aae355865504fa238c13d8804900f1b848b848058d561954144880f100a201a407c6ab0caa0a241fb83f5118920161f8880490070cd442d480183a6489a3e6c85f11560cfc44846ab9ad207cc0f886550d661aac13c47b9835240b23adc1b704f10a2606185bd05111cfe25486cf823210ba32ac85110ea0cc41a588730caa21e2249c49303310bb608c82ec8cdf18840fa81ef05cd19560fa81f30b6116562db82788b2718ac090871d0eb21f840a58d490caa03cc8d5453389b2164a23ccbd314b611e45e444fb807a257c1bf44f7839e4b5c46a44f19e923f2c12a8f9089d3478473a44b78dbe4a0a240d2972329116e35d86a087df15b439d43758dce21b21b9c63706050dc636784c486bb00cc45343538d721a8217ac1cf244d0b8e75a92a6850f129c216427f8daa20a2114d0ed234506f618b871d0fc2052c16c8654805308a4118401f89360f5200bc01f0052005c1b8837306ea200c0de8ced1c22110c4cb88ed0d621ae40d384cd08d21094213827f023a0acc31082e310920a1c40e8fb91e961454400834b1a5d0a1e1a981bd11da265c41a845111dd09fe1ba8803037a109c4cb8119130a06f4476899706e20dd467684fb00520ab48b5899f06a60dc41ba81bd0886069c4018e110d62133447686c106e606dc1f788250d7211a408f8627132e33b41ae8833111e237c499889d03a2058c14382f50eb6303c43b832f04fd0d761a9837106ea06f422181a71006384435884cd11da1b041b981b707de209425b86b908d2047c3138ced08a21b5440a882b102220641ae866f050e2cd43ac87b90b5a0cbc13f880e86a70dc41ba81bd0886069c4018e110d6213344768ced09f600a427484f709e2005c21284271ffe0d4c4748621023a220c8b58899066e21aa1a9c80306ea06f41b88443034e384435884cd132e109467684271ffe1ae40d78685130a212c19488dc837b200c22d853309021cfc468884b037a208c441835311d1120626087cd0a6616542408801068a208c22d81bd1109208e40188ce8e7f116c3e683751006109c089842509f613a40f092cd09961892299c45b10060dd4086842688b7200c22d853311a61cfc252885c8e7f200c22d8533100200a400b8375108e1094213811d0c420d3446c4533900614cc52a873f089e49bc45e473fa4de208a299c8030a6620bc25289848a6720044018375084a) (ReplayFast.packedGroup 6 0x11cc0348424815338141688cf480d30b0c002855100d2499c02d40698586002c5e580050aa211cc0348cdb1b2a35dc25885d70fad01a600282c300162f2c2a8886709c211cc25885d70aa60b0c00285510016219c3e287c30ee61ef41bb8c671b81001600282c306b601a40a3886a80d30b0c1ad800b08e612f425d8d770a0e109c217838324ce034c6ad806910f6336a034c6c303760b0c001820d0606002c6bb8c390eea1c6c01e818301fa0acc15f85211ab5001616380050586002c03487a51ab603cc25d84bd247a1e72034c2c70d8606ec16182b900060834181800b000a14240f384e106b602a42108fff18e235dc6bf8d5b06d201a410d85e10ed60f846bd42c78d8606ec16182b900060834181800b000a1384163835b10da3ffc440864f086a24cc15b8d5f007e2a3221ac2b9097212ec310811324d50b1e161800b000a14242a682cf0e6a1c642bb42b98586002c002850908e60b1c15c80f3059e1e94216922910c90ae61638005058611cc25e84bb06b610d416882b7057235c221ac2c30016001416386c30d6a197c28484b9097648a46e086491266044c08c897d13ea11dc4fd42c78586002c00285091aee365401f80690eea1cdc16392051ab50b1e2398d06857348f4212400589f630dc27d82c3000a00f40f68c20800b13ec61082c30016141c1bf87750e3613ec239855103da0014001842d0572499c616400585861544239820d000a10ba15cc0d501f60ae41638d94800b1b0c0dd8303058607b4005850706fe1dd438d8183000903de15680130415001607b800501a6035406b82b3086a48746b147c7858e437227dc2c309f607b43e38ce1006621a23e3c2c3001621d427d835b09c206ec36180310a1221a443b820d009e0c0c03691bd0e1237043e3925f110521de4b1800300a246f46e048698586002c43a84e110d22fd41bd91b90eea192443b48758586002c6bb8bf5006646e43ba88750e9121de68a88758e1248ca436c2c30d6a1b0c33244fb81e621dc43a92670586002c4368d771ab6141c06a818309f521b6079887710ea499c01782c3001604f438287090e2e1dd443680d5057203ea09ec02f00da18bc09e4875858621d46bf88691b4521de07984010f3b11cc21347799b2a33240a18c5a8e9b1d3401e803318351d36654802f186d1aa635482d505923292354ccdb0596324a2bbc18300090de6677925519250b0e0dd84bd0d8612fc1bc857710fa0b0c86b8779060601243548877084208bc43f8885111600fc8f2876b0e96221c6208c2d0f3a1d32443d1f7110d222e6d48c37029200c403648858dfe1c243a5877523ca258c6af8da30f3b0bcc15b879c90ef15dc1bc8877045e21fe67a8ce112d61a34610487785861de4024837903ee21dc34a8da924a630da354c473097a12ec354487d8aee0de423984bd09760e0c21380d30036499c3bc8d991956358415c86f71b891de625e84bf0c991bde0a3803d0d8f27cc3b4437986f215de1c082c3874a0b0a1bcc57708e606ec25e86c3097612fc6bc90d706060de46ad86a9a47a3ffc21243799aee35e43548c310d8e35ec01983790ed61e342bb8ad51afe10846ca8695045e336a363c9ef079e34e46c7822f1932336a2bbc473097a12ec25f8383003615dc6bc864d8a720e822bbcd77194a1da43ba8709007a06d40df81bb035a1174056923318610b0e36186b5097a12e40da81bf037606b42bb845d0c9a054c8c786610c3646d46528473097647041178cdb05861b1c6ad464d90fa15dc6bc81b5037e06ec0d6845d045a345c36183030d6a193433084211ffe35fc6ad84330dee1de48f1464d8aee06d40df81bb035a222c22e4577845a15dc43f88850d8619348da888a8c9b12e425d864d021a27744ef847513c9222e0dd84b9097a06b40ab918e910b1b0c0dd83030d6a12e425e813b231e19848da861b097212f425d91c106122d5c2268b5490ff15dc43f81470292306a43fc6c30d6a12f425c8577035a06ec0a9918f0cc2186c8da84730976477c117887f19260ae43638cd490ff11cc0d684b90d8612f40dd8153231e46d425d86b50cc2186c8ef82cf056e327c363d23d084d15de116887d10fe11cc0dd84b9035a06d425d8dc51a42222c0a98885045e33d42bb8dff0b9e21ac4bb81970146313c3634577996e0b3c01d84bd097648c4396873520121c642bb82f31ace48f46f180d710d603ea442c6c3236a222c0d681bb02a608b4181888d0c422212446c473085d222e117822d0d8606ec1818cf5110638141688513245236a2443c1bf037606b40da845d110633d2442c1bf037612e425e81ad036a463c4cf845c91073ffc440cda91ace145415b922890d706fc0dd81ad036a21aa43fc51908e6139c258423f863e08fa43ec4bd097e05b21dcc03d077121ee161922890f3157c27f46f788661bda354c473097612fc29c908500321aa2326c4b9097611e4326847708ea298234ac5110d2921de239842524ce342c6e08cb11ae121ce2ec85db10e633ba43ac473085121ce9338cd48a4314842f48871855a004c803485d90ba2982436cc2d17ea357a435c45d188a050c65b48698016218400147d78a221f5a363c6c7037e1064141413d809e04f2258c4b1085d219e28285091a1521969338d5e90c71b0435985b90b6a2144330485da43e291a1dac5d10769))))) (q (q (q (q (ReplayFast.packedGroup 6 0x313a298c53102a91cde36585a68e5305240a18f1c8e43396c0a18f0285f3083406481bf05f20ddc27f471b8c2a1c5e36f869e857303b410382b88e2b06c40d481988e271ae4357865e8d871c143618a468e0b0d2c0c8c34914c1062e0c8818b01511c0652e834917251bde28c85e921811b2e31981a08d8f1a6416146c386aa2e5a35ac50718f51aa628392171849195e027852d0e4116fe2df88168c5f2bbc4cd831915e917e690d86630a3a18ca2f6c0e3005517ae06780cd0151179e49c8953061e25022f0c30b1695176e54d8a81150a176618789328a9b153448c458f90b224ca2bcc129097515de61189bf0fa115465d0830d16c1153e1b983030a6e15ba2a6cab907e62afa29fcb91061e2d5a29ec0371c3d001600289328a4f0f14049452197160fd45c944fb837e0ab2270c11305d1135e885894089a311fc23744c3a04a43e491e44bf84be11ae12e8ee287870f0c23544bd963a2c541f88b1a89772b0c55d844b157d12e623d847514b110fe21f91468963132426381a72389122e40880d088e3040408780be88bb43042bf83d6882310443c444578ffa113605f8278886b09ac19d443387e22402207c03309150c8e19180a88803061c05443e1810e02a21dac61b10910ec631a8664870f0e1c1c4c3890292051477743899c8e051c71c4387a5223932001c00310710df6001853c86f3000c1da4377800615e21b7c0030f690dae00187de82ef000c0bb435b800636121acc00311c90b4e0018af0859f000c88742c7800617aa161c0030cad015e00180568437000c8eb41ed800626720e0c00316ed06fe00185ec8377000c8c341b580061f2a074c00301d106b6001900c8343000c3fc4153800640c207bc0030f81035e001902081a7000c81140ad80061b2a054c0030381024e319866080d30fac4b34053800607c434b86990b3e14fc27f402f86320d62005c17f04ba024a002cb1b08962c5a001c02f186e00bc62280ad000a11c40018c5b0c96014c20f80f68007002c01f802f015a3114001800508e2107462091a90eea1c6c29380a880a700bc62d8c410bb2054a017c053015a00bc00580030292328c6e080ad0016000c6518513237a1d04028896280a7002c0018ca31b5100be0058003194636a40028471083a02b40058031000601a465180031b4600bc65487050e2e149a017c35706d6258a005c00b000a11c40178c930846002c6108cf5015a000c68588730c964a74670402f8016308467a800508e203cc017841d24ce014c685402f801630840568cf50292338401780f3000633bc1bc80d721ca1a3438984d301a6130a0a9c00b184230dc01f821a81ef002c61085f7186e00fc8d487710f7a1dac3a58775183610ac200870101ed014e66a8c9319c20514029413d8062481a07dcb8d089a2732056c00b19b6000c6518d76801704f40da81bf001606ec0d681531afe11746188003005e02b406b80fb0e2a17e49198835009e1d220a9c153001636540028471037e06ec0d681b5083e499c6528d5b08ba35dc05680538a221f1a005c22f02a6002c5e5907302a61b0c35a865f03da014c0a189d513260014238834b094e280a029c1a10456014a0d0c00b02a6316c28284e103da1b0c35a865f20e6000c0028471037608340f4830305220b0c07b836f0bb206842a787d50fb61ca438c858f185231541e88c148587176c1798c79203e06820a9c00508e21074001842302a630c460d8c3718820b1c6224153800a11c4211874d083a000c0df81bb035a06d40a98d7f1aee117465280ad01ae1b1a0a9c00508e2108c3a6841d02a632cc6d18de305860d5c317875285871c243ba876882a7001423884230e9a06b40dd815300060b0c167804f0d1a32dc43580d70bcd0b3e0d681bb000a11c421181530e9a0b0c25e84bf06b60b4c16786ff0e12325c3bb877521ae0dfc65584d1086647a21adc36f000600142388cb710d6362c06b837d00a203ec26b84d309a214343898dff0eee1e3437683cb070e103c1d88dd485a706b40dd800508e2108c0a982c3097a12fc1678c9721ae0dac65542cf80060b1e06b86f6858700142388423000632a46d481430a4e1c4c38a878d0bf21e6c1ab896308ae0e2439c82df1abd0ae63e484fe8437000c61b906918b503de25e84bb185a48f462040a98846306a001c0a90006365416b82d90435000e05482b91ab606ec36182c3000608341818fff0d5202a415c8d5b0bd20acc36181bb0586000c106830301ed0b0e05482b91ab60acc00284710a320b0c25385dc858702a425d84bd0572356c91e8d7f00d232940da81bf037606b422e86451aee08bc66d8515186202b492b87710f3e115c8dc8748857302a415f82bd0437336c09ec22f03d903f60079152815302a411780a9001615440f682d301fa000c6e08c390eea1c243bc813d18b503f636181bb041a0c0c05485510d6a06b40a98665136d034e677843312d502a610d80fd000a11c415c8d0b01a625ac20f8cef03761ad425e81ad0d8602a433084330c96055c610814913e10ae610d80d305a234540548dc10a2a00fc1bf87750e120dac62d421b80d21aa2069c0d30d51079e3278a8c81fb03f468582d3192503f616782d11991034e36180690d6a198436181bb041a0c0c83989b680d300142118470800b001403482c3000608342a8823080d3) (ReplayFast.packedGroup 6 0x259605f859492b725a44ad896507ea2faa4adc3f107ee256a37ccea50df12a764de85429527126c1ed4a8d8d321a5c41c4a83871a0ef427f4a8187d6435a471c3e924fe0f34471445f88660fdc22f42a782de0a9a53fc363137a4572436c6c110d925a64b48c0107e62fba53ec9bd005527de1a08ae4937b039c4fb4789937a1e249544a7b878205e253cd0c107a51eb637387ac8cbf1b1435b865e94e714741bb86970b4d29b6284912f03fd12f694484bd062640ba2c2c5810b0929ae40c845492532c9c973892907e224ba26fc4df1849240e18c90a091ff0d541a48b128c2318440d040ef81c603ba219c903086623fa534c69b10d10d6e87a835a8c671b7c3194a658dbe1a8241cc363107100ee09f81fb006e00ec74e4a638c2a1a922fac6c10d7617d440c4a61a4220f5a52cc33b07ad29568c98a5a94a70d345b54a0b89ce169a426c3f1109927d613383d4922729a448983f314e1238e20d8424912b20641f648778f8620ba336c66d15c521ae16b91f880a71694029400b85aa002a3cdc79b1415209644a88768f370d0c4714275837221aa02bc27500ad19f6140879a8b7f17242df44198b7a1062107c319041d19063208824867313d419c44118cf627d20e5c1cb20890f0e33e841082eb05d41e142a1825e0a82248c0330921083e227820e805f113c017480fa0aa203a527c2d505ae3c4a525c99b156929168d0923c8b1703b42c54a3998da3d0a1e4c3d7079228de24783da946b0c0482a877a945f0bf418181f50f8520be82a882e945b0c4c4f14a1f97b2279418c8b968f4b1e94183914293870b1c222479f86320c3c4e147258e4a1e7a503d1d9060e0c4c4dc4661802e19824fbc0eb015127d614f832693e703b440849f1853a0c924f7c4f50b0e228c05649e78de611122d7c33316fd162e2d7858a93bb354c4e640e9884e03a41c149db95562b0c18a8a8693272b0c555830f152921be406886f0632217a4c0c9811326428455a49d586322b2a4dfcfb7170a3d224dbc98f15be0c6455847e58fca02b24cbca8f132e2a124cccaa9133121de43b9027156d26164c28ab092fb25f44c3499d852e42624cdca1b069a2b9a127c333049d265e1a68a06913719dc44d49958d761a8a4c2cdc715c1260e0828115005525f64ca834d12d903460ed80a301a112e625c8ac490ef0d1c1a28a1c821f1ae443b4101821e04040154977a0be12ea4b5d07d100d258e31e83028b2f1434828859692bf3ef48fc8f4e923f49cc5614779958a2aac25cc34d141d06ee07686c3113a2c840ed8c9b037604543bc447988f212e45308477179924060f180d091df3d2412e8ed091db2254510834b145d23a619e8a2091cf0a5c19248e59a6e094466c48e386620d2450f4683865605bc27d832684d305d40b9868283db07b476282511d5907b612b825d1e6502c605882688167028c0ed907124ee19ac06881ed0165238614b91108c7b20a493b435b86b6379427f44438c7a151a098c13108850e4631e839091bf3e6c93c8ee0919f097c46748dd91ba393a450c8a11e5522fe12f88be91bb094472e48d98d62446246bc4ed07410ffe1ff8c2491a709541308ec691a3097c12c8e44919f096479b48cd8d8605ac44e46f98df2095c12e8f38897f12fc75648cb84b23b02443c887105523261288f9c918f1bcc3bd88a2918b0e4c01548c388a229b245fc2591e4122f61288f92914309447ba489f913e228451c833f14a511ae2358f669177098475b48b99c5a391c1308e74916f097476a48b384c23ef2457ceaf04b63cda456c26304ae3e4a191c363026e0c8c82048aba55622ac12d92b291573a9c12a8ec081bb227c06e48a38a6e190a450c3310696291244fc34906aa0cf45ba489d91322e5c19f8b6a91371b8434f489986960cc45bf48979122278c4dc830f139922561a1834f06a2294a449c5f105cd2246927830d06322d6a447c9d124fa2eaa446c9e5139a0d344ba4147828e052471d47cb8afa406a3e3c7cb0f8d162e2c584fe88871054221488b8a2e21ca443c04102a922162888515225a3dc23eac32d0cf61f52441c51905861892440c315060e28d23ffca5114420c2c51840b381661ffa3c3c6c10f0d21fe320881c90fb19ec33f87508ff314e46f240f786c202b407b87f890f71b140dc844690ef162c2044875821200aa436c6b910d911ee23d8a4a90e70ddc2d3486d8b161f0a435c0e709f521a628e87ed0b4d13e62d2859f0f8513ae27c84eb0b4d219e8fd9041220521961df901a90b30244515484980060e7a02bd2410352372c276805690731f0c05644b78c6e12da10dc6df043520d62bd87f98cf613fa3f2c7e50c7a13fa3efc9ad06222bf22f0c5e117551d263a48bb287230e442a3479f96961e7c5d547db83a223ea3ebc5f501d2104c09c42a7854e0cb43eac67f09fd1f461b2837d20e91ca63948e41028e3a3a3e5cb011c46051c71847c7960238b23e1c63f0c7613fa372c6e508dd16162c280ac8f8315fc27f40fb81f62e423dac5f10d051e965a2830b17291e7e18889d08f3b0d544eb4471835206dc238814e8f3726c4833443f80ba10fa3c6c3770b4e26c439b4789949e0cf45b846338c66197a3bcc10510210a4e324850505251da63948fca8ea73c040a18f8e8e371c6c35c84b68e9b01fc053474996a20c444eb47398a3e)) (q (ReplayFast.packedGroup 6 0x13c453453f8a7e2f422b5c56b163517365de830f16a515ae5e8831517210016002856b0b4644fa2c5c58b1309165e519830f14bd001600283ad1241162e2c58bad06aa29322c5c34b069229d22b5c56b000a03dc11891f10226158a2b5c2810ad600141188aed07f515ae2b183d1000a0a0486192b500821d341d6832b1481158e0aa80f686b30d644998b0d061e2bf22adc6d50ca10f863e6869e86b31784183831516c909d63e19106800b03dc2e99081000906b6425910882071e940814127810a0f82081c1ad1265001607b856b020600144bb822f01ee055c0958993137d001607b810301da049c2e7822f000a0f5c44886f8800b25cc07b856b020608bc1ac82810ba6173c2e680ed02aa055c84e905f0ac6156c0958275163e1f54443917700090d6608185d30b9a03dc1408d292186053c80e835889f711c413c4359825a27bc13e86ac835b2bec1878b08820708bc2e7870b01ee15ac0d381a9035607642b1855b12e606b437c815507b6276c48b842301ee0554081856b034e06a40d581d90ac6156c11789730e1606b42e786f90ba6173407685c10976125c4e184fb0bb615c402d8596835b05542e985cf0b9a0a0407684030fde2d0c0d6839d01062c7c2c583d325420d6420f877900b6257c00288868e1709f407b85cf06760f5c076870a92e742a407b4953814a027c3934127821a049c0a742cf859e2cfa3cec79d12a625ca3cec3490f39278e1888b4090930e7c424801902f126e644e8aab153e0cd456249218d861de22c7c08324c903de37480f71242278c4dc858f12420eb418440dd81ba2662184d1d9140e27341848b448b1f24842c749e38c6e486a4ebccd9057a35624dcc0f712421cea4bfc96d061a28224b8cbbf12aa0fcc5e94953869625fa4a4ce17131123764f2834b1399234646888dc924315a407b437183aa0dc2449c893169520e64a49173145a24ca344c2d71f7d17c63448be082db465c5c8412f92a60c6447e40f7a24605b449080f70a3e17442e580ed0b46167444b84970f8620e417f83030be245ec84d812f076d25ae4b88a3112e60c4452840f7a24624844b588a904fa03dc4dc494992922e524dcc3d706762b6a4b5c16d045e2484891889700860a0446c882f12d616cc38f492182da08bc2c7c0f70b82163a0b6c2311242448c07b85cf02da09f44548a59221905b62e6892122460a042b1855b112e05b4076896b07ce0fb40db8303077a1f0a4b5c399232e45b418c8b1711f90e6626b8b9082db125c0768399073e1c7c007816d10ed248611885cf01ee245e7db8fcb1e9222de12f8b8491330d541a48748911f245c490831911e51ad644788990d6a274244cc31706262eaa448c27d0675223e4998b0d063226b235ac31513f5199e4eb8317176518e60838187000600aa2c7cfc91cde3dec7db8533806611b222ec37f0a661ad21c4c033007e391a1b5cfb919463d2a163caf7116d03de16380f701da173c2ce85f8858f03dc2d180f70b9e0eb448f888f06d60d2c163436b86962792163cbd908a22f4a07bc0f701ca03dc163891f111e163c95a823106d618844b5436b8e0a226446686670e7d0b1e1d680f78ad215ac8c7888f092e03dc44889b9061e278a07bc5690ad6247c447918f16a20dac2c7855b0ad6158c11781191476174c2e680ed06c203dc16386b90c722c5422e88aa86d715a42b5888f123e163c2b4856b231e2d44098855b0ac608bc2e985cd04fa0e241b5862105dd0e2615980ed16a90dae35c86c505660b941b58aeb07120f4c446833b23092d462b4856b123e223c8c78b510b1e156c2b58563045e174c2e680ed02322d6c07b8a3a96b71ae431c836d162b04641408b1f16292d462b4856b111e247c5a8858f8686163a5a8c5690ad6463c2ad8563045e174c2e680ed05662d445aac0f70712271a5a8c2b30876109c215862115d712a4446838995d6328c1c44b4f8c16187427f49c38ff213fc20489c296970b9c91c82ee82db0e7c0b6805914730ef480d495f821e1102163c4ff08120b1c220459792be165c51c458b81da0d8407b86b90b1606fc19340b7816e240259ace090731277656589dc910f2324235870b9396055459a808103be221a072c70b01c92d0e2d982810e3e2cfa59ac1f30082020469487270359272e0d4908a848b091413c42c18b7a0b0406189ca8fa3435c3e885949317263c4c58990965b070427f4b279b86435a521c7c306050e6624b8399148615041814b25a48a1f8a590c5bd164110fe17f843f05f92b6e56d826304ae3e7256dcec504b23b8a464cadb04be232256dcadb1ecd2c860618278963f108c58ccaed167d2c5e1f989d8962b0a0417782e70212046408d82b121861d34195496584862592588c3a9231d2c063e182fe90873acc4218f3a95ef096412f8f2e95eb141c2868fd2919700cc01e8e3c917b146432c865b0c2a21ca2c3c5830b0e054a456c8ad11963b5245bc8bd1e9d0db61b688b71e9d2bc60d8827886db097c1b64aed81060f4a575d0831cd12ba6247852890eb046c43a40d3819a034a261c4c308492b9e13790fe95b709647994ad590320482569c0b71b952b36075832a95970b241668f6893bb3d2416b8fcc911f27744474ac989860cec8d04ac790320f9a505c4f5141512fe5cb8b9108ea2e3a235c46b04c612fa4b4c7fd04f1) (ReplayFast.packedGroup 6 0x3d0c4598ece90ab0a5c126466d87ae0cec45546618502077c33688551315188e74c8ea104aa3a5230bc6df10a6167c33045018a022aca289c5130a2a3efa280c1df0502185c54c440983be0a048179289061a4a2c0ef8281205e0c345ab428b8c460a2c28b92e3081214024cac6b313291b2e28b86cb25c52bae01b81fe8ddf00c43774ae18456001256dc4ad03392b36560891915930fdc55f4ac7834a11ba556c3950b7127ae4f5825d254928fe55683f11565034e0ef80d2947b03b4059485588a2434a3c4c6b110a904563c48a3d147d04160ed819b020a04540c4477f869a273238bc0ed0efe1c4c4298716956f02044b34a5b97220d2452d4a57a57e313c19540b5872602d2528c1db14ad234e4698bb306aa294252bc66b0329293e52f8b95069a2f6209cc05d0271195e2e2865692eb297c52b844f12e9292681c8ab2947b0fc45278ab7147a0cc45244ab7867a0d245b644d18b264afc26840b58de602d24c5c1df0502262a557cd0d156d1af635e8d4293e733342a9418993e60622300cdcb0c020dba34fc6e30d3d2aa61be839e910b0a04145827b0d590c3e5ec8b97061e2d720acc88502b12a8e1a48a54954318542d2899a94cb0f3c62e901a80bf07c402f802a865703b419545bf8a2e0a0413d855d0b7e1cda527caad14220ccc550499b81da1f3453248afa05222ba0efc99b03be03b452781568fb720943ed4a77869e283c1a28aaa94e7290485f8920949f02740508726869f0d0c1a78a46860f0c1c18a8b668bb3176457f4a4d96122a1c1a48a22932f28cc62747db8fb6265a46bc2470492006446b49dda20609e4590919a93af144482149d184f60cea4ddc6b90d5e29ca4cdc1df24ee055a4a2c64f1fdd234e4cd834b069229da457c41109fd1f5e94a88af11a64a520c0c1810909075e0eb87d691ff075c47f81cd1289246e12a8eca922748f4564902491ff075c3eb89d088cf2abc55b8467141911ee23d8ba691db285c570834115451056010841513cd1f962b683ac8fb723fc47647a587162b1a062c0c5173e0fdc3d247d783aa1f6a3e8c4a7085d1f064dd89ce889724cc497844b12551e3632683a48bf3173c2fc468985921a222a8c91b0aa108fe128823e8b73158c8154583a2ee0b6207bc0f713ad0a9e01382a6822f045c55444438b72110a1d8c6e70761091605d824480af06c402b44198186106213bc58304ed17b60fa85ec8e0b07cc3e04579836e1f5a2b4c2810f19043e360810e8a8715e448f42f983ea0be211fc2bd047d12e638284b8859f28c4167443d8ad216ea167c7e505ce0bbc3e880e3084a1cfc08d8c950be627741ea8403050602fc16781a703ca131c35886af1986150a167d0c3059e244c21e83a49227046c3a68913149e1aec82b49dd8be603b42be83ad12b7145c43c49058b7a229e3f888648fcb0a0c1b287d101da10bc45387e5008241ac04f863907491f963e8828307aa15f43f284a107ca0eb23f2c7d107aa15f4212895b120a0eb41d285170abe1f946f9805a920b23bc4ee890492b726044df85bb25aa26324a3d0f90cea455c81e47d194621f422b4c95b06aa15a23e8c49b159a0f2c14183eb01da0eb41d2855f094e08b428b8a0b0dd60f9495c9067189e1f445268595128e2d2a566c4a9075a145c1168acd094e313a566c283094e0f942ca81b12256037248ec291113322644b5475b85361f0c18187fd0eb5246e18c8b468fe30e3c4a145bb8fe2246c2dd891c9227100c0848139059d1e5622d90668ad3244c2b483f712261e542b44457853e115a540c725126e0fdc2bb4351998606dc82b4337843a113208bc343066e0d445ba4107822e041c0154a758fde41aa533c57d1079294e1568acd055521c628f8870949f0f3c3f7927492e715fc86d490592661ad448283f712e5128e251819c949b410417c8496946715fc84c878e946308bc1d64a2d855a0aac07590b69413083411849fb83da2602474c21d05051e6e3cd8b0311d22a124fccecf19463a9a13bc2771b9527be10e8496906b3d445c28fbe85b30b6416482cd05963bda16cca4f1ea20b6477745638d62158a0b1c2230266058a195c835065527a609588278f86209a4e1cfd11f8e191c7e74993845a125a4c2c225060525de2af8225046125ce5878319135d0e9e1d391fb0461257e578912a928f06c48954779a0360fa42dc839e8e171de458e45059032406a146c70b051a3d6c2828f569287155c1f648658056155c43240c5818a251a48bc425114e106a094c409025118e60c686388fcb1b641c58928818b1f944a2405980b20312488c3e30749243e34b869905a5229e931842e912328a448583f714550bde0d482f6910f2a041d3407b80f63bca42ec1b1035206522d7c85d0b5e294c18e834110b9212e5c98bd7069a29723f2c3f107ee250a3eacbd717a60fc45df47a587ea2e72219c43313d20fd44fc4557817a155a22dc6b308b50d4e35883528f2b0fc44874443872a110a3bcc92707ee2c6a0c7cbc70a22437a0c4c18f031202a2005c075018e002a385c28d0a2614247f046518f2a10e22d7c5af172d178635885e088af0a7422b45e18d721b043f24569922624441fa8a668ac71ae436086c50fc914c649989a706322c2a07bc2b50592334a002c00501ee158c29882310ac715a4002c00501ee04342b145db8066))) (q (q (ReplayFast.packedGroup 6 0x7cc51982ad1fee13bc8a082310c2e1e6c10945f583e61afc2d2863d0afe07cc13d824b0f1e28cc00c80210bea290a35fc57f107a0eb486d86b781a2248234ad2e1256117d67fb84ff044a0ab2029c51d0afe07cc02983e513461a5c34c81c109fe17a413d8a3280a717d428e8c4f13461b1c02981f30afe2a3413d8231132e092c16f8021055917d628e8c4f13462b9c137867d0022265c80385e900a608c22eac23904ae333a2c1cb351711155e4ef88fd07ee2782270c4e10daa1b5c5c844e197a21b745ca44cd97220fdc5c944918e2a0f4442e441f89521c521fec51d0b4d0be628382f8856f3c6c1fe8e43045e08ac78f82b71df90ff678d8ef707370b6465142f9a492001c24842db82921bba15bc8611e2508fe15b85d4838b26ac04083d4832f06c40d4819682af410417c84968273440c590839b13b9042e6e1910305fd037e06f8139200a0b742708207167e020c03e87ef00821d340ab849b084a042c250874d1a3a126c37482db04560a0c2308b21207e071411f42db859e0f4a11fc6e90936245c50583d2821722948d9810b08de18d420d4157a00a055c117866282af2b840ab80df0272401410384030fde03b402082db0f2a219411f42db82ae04e458c423f81be04e480282dd09c22cfc041815707a60b3c8e6415781be04e480282dd040e2cfc20f84a701da055c11580050879055e2fa871e8273046406f411782660bf206fc117013e401406f9131045e03b40068041021a18e433183a910720ff208bd1f1167e020c1e9804101da401489884e70fde42b42018b3f010601f408b84e3045e107c1d68139073e238c57091cc81bf47c406f8b3f01060f4c25387da8273236c0968445073a1b0438f411789362ff484089170d5e1b9206fc22f200a064c08b8663229e027c11780ed0082055c3bd86f301be04e45884157813e06340c381932262139411791f1200a03b40068041015244e431c85570752463c68f8a6e822f027c0c6804107d103ee0c986a4801b03ec047815704720b6c01a85110326045c0068361045e197c3cb80c7047e312c61e8c2e85b700d400680c9045e13346c84157811e019c01a800d02ae32c42ea41578d2a00d207dc08f00ce00d408b800d01f608bc3cb80c70192055c16d84cd98ae218470c42db8192144411f8c2b0526312a11fc6fb0191055e2c180c881f7003401a808f04721afc35b86a101f6328a08bc0c9041a001207dc361022d0036802800c81ef018c3cb400d811e00d411c8405011e08e401a851503561adc21184cd03721b142108445001a20dc69483631ffe03b407b856d0aba0f142b8823f23ba281c07d40f7837206ac0ab8d2906c20d8c4cf8d591a6e239407b82da906f2824064423f9a6e356411f8d7c89a7136c269925e8d9340446a14275844a09d211dc03d0475068e28e81a3121d172636486b30d821724445482b822e20ac5898a8f06622c1a415c68513320cfc1a58b0287d303b4415427787ce09dc1f447d984d608c23dcd1d51ef11e6e950842f885e0eb22c1cd890f7e30ba217c517094e1f6435986e30b3e1ee41ea822d04f608bc19d842f24ee03b4521866b216e160c059879b01da02cc140811b0212229c08a47b9845e028407680b30b3e145c25381df074a10943dc853912b637cc69947d981da145c25383a50a721f3435047b9a1aa1f423d0c25f04ba3af23a9c5c51e991d0e7de85c51f751c760fa9213011629f223dc47b17490c1634e8241052e1b0435d83048bc313fc3fe8244806f143c129803705920264398820288831784220469d80420044120844c82ff05fc017465781964bc22eac5d51e823ebc02d8ca28ca7034c53a461181961f644ab92ea8bf7032c32b45d59f56399c1178fb104563ddc4308fae891b05141dc409980ea1d0c386904f1b5602641a0848c8a030a0428045c78bf62b122d5c6e10ba9166e07686df0aba15941f045219bda105620a88c489ab1ac442744cf8dae194a25bc6770d4512d610f8282890f0a0c232c27104610dd634e83750ce619c43a8446183de0a0c1158968876b0cc458243758e261a721a2c4650c9e192c7b743218ea639620f8c345068600ba0d1c6e10a321a5c2cd85c90d8e2cb20b2c93d0f4105368c78803221104c610680c903e21842088ca41216e248206dc521128101e609881110aad00be017896d00f2146c50b4079805e25b40ef8aec80c708b4002402f80c6285c2e3802e80e319c43398751096d01960e7844f0c520c6426a4063889224241ba8a050f72284c09181cd00c6451426784a1090e06a45068a1d142a1b443ed83b51436113c314831906ce1d8c0388793142210e41c0907680c725fc1ba8a19140a1ee4509883b106e283418c86d30c52113c2d580ab039a0d7c09184b5154a424c3b187650ec21c743c981a30e5605348d6807908c2036c190806300ca05921bac7b914262834507837512fe1b5c13e8a1905ea2bc63b187930fc210e48db92de92ff1e1450d4375941e283409d831912fe286c31b83748f732bc457b47a187161e843dc83ec95e3283c6b484490f422bc44844af78dd22862578c3f5142124f61c5893c805f286450783f1142228345788a1b005e0ecc5094af18fca283a49ec6b30d8224f2576c90907ee28642e3d123141d08a62e38436829711440e8822902951e363c683ac9167) (ReplayFast.packedGroup 6 0xa0c34b8699011202b4076881487471a5c34c8089015a0d9407680a3102a0a0a044c0890d360f9c7fc85a30bc61b04076851d0d2e184c252859f09f21bfc2b188a307da0e8a044c69b07ce12642f186c101da1a5c0ed819b0b3e1bfc22a808907a90f9e05183cf0b46178c36080ed0a3a1a5c30984a50b3e13e437f856307ce228c1d1c3a32399126634d8499138210841e7819c8e7b115435e46fd84ca19543fe426f84de42ca039c0730df91cae039872a8c3f183430f88188d4319dc35043758dbe0dd239bc54d0502118a398c34b07310ee628c82c309fd0b2e28381430596060c1dc46ed902e146497186ed09fd1bfe28e86990b3e0da427f46ed8af6054a36ec56323151b2e37388468d9339a45c28e468d8f4ad483646bda2fe0a0a354c325105519e61dd8888882f1e8475141c98dae105c0e441a381da068a332c2730505096e311825b04c23baa32fc50f0a163d42294c3510505026e2d985288017002c04d463980161d6a0d1c00b0345049e00581268883002c22040d38016034a300c00b0d95041600581048bd7002c55445d5801618020c4c00b031116fe00585be8b0f002c31c4585801621220c5c00b031515d600588bc8ae3002c2c34569801626f22a9c00b10e5154600589ba8a0b002c2c240e9801603a2280c00b11050df600586c686f3002c39b4377801615a21b7c00b0bd50da6005837c86cb002c1bc436380160dda1b0c00b06dd0b4e00582d28587002c16141c1801607020dfc00b037d068600581a082a7002c0a940d78016035a056c00b015902a600580a88007002c0c38983031a000a1a2c1df0505093e44f802f049e2aba05ec0bd020d0c7e1218df285f3183430f84fe85c719942b28526856b07843fd428f83c2407213bca830a09005e00585170cb619642ae8377002e21ca08ad1fb206a435a01dc00b045e12a41e881150936108c34d85cf02aa08b428c8c4f0b4e4ae4833857102a629a41598277005e0a3c1c387c700762e143968321201e42bc3a7831d11da0fdc4fb428f931e26441fb88f284ef0acc17189eb250a328c1c391b8822b19ac24d869b0b9e0f2c28c90670242295c08a4259a2fe0cec13b423984aa486211bc2b323e20b620abc15723f507a636e83fc83670fd490441ab86262aaa0caca77149903de07b825d04c63dc207bceb304be3ba2064c2c9056a0b2c77640af93660d344b7409980820f6a033c3450cf23d2201ac7a911a900362a887c113d9002e07b809900ce268c005873d006a032432b80af01960be467e400b81ee02644d18c4b00ce00d49288c1d184e094484487350ee6002c00681ff1821002e0338c1d0132268c61380f7189648fc01a8c8d182e002c064852d0f2e17043544141933e077c49140af84ba1752033c09901ee00d4064836106c6268c5708797018e077c0578141189630bc61385070a5a095c0338c111856003415a82f3063e305c5a089b501aa0c6414787550aa5050601a80f701322b843cb80c703be02bc4d18369019207a4019804f0282362469b8caf04ae08dc035806718de1bfc6ac800d248e1bb20a0c03501ee02644d18ae10f2e031c0ef80c9009e02bc8a88d4d04ae019c642800d028105fe02780330a0e14b44f9414181920d841b1817f1a9902be4d180c906c20d8c05781411a9a3624148865f200a2a9c0bfccbb1ad6050c179831f136905063df80c8815f03241b08363185e309c148865f154e30ac179831f1521026607b81ab03660d8c04c80af15c21e5c06381df0282096461782910472197c0479005032a05fc60b423986c60964617850103be00d403385c50471096606380c90f7e00d211cc0c90a5a141c1b18c511b1a213c14886450d91050601a80c90282019c11c8c51109e00cc124c04f0d7908e628380c906c20d9437d8c1123d60964613414184c62172057c0af0282098c12e8d02828308e4646800d04be3222057c73d006a00e404c80af0282340a0ffc507184902be04c803506c20d940ff85710aea09240578cce83ff00d401c8ad7013303dc01a836106ca384c286887919fa00fc12f81ff0e621cf4047809914c2353243cc0f7006a03245708c4b0f2e218602780c7222d21760648c5110c23632427c0c9170e35ba39ec73d001a323207bc84f20e203da427c08f001a08bc646483b9076097c1288f0490773bd412c8eea8f371e6c94748378ac6279a0e4c1c905511fc603088228f3b275c5e3479b84be0964798478f9c4a098c727409b8136061c3bd85ea84372a84531407180e2086a3adc4ff0f9a0ddc35146bf900a1afa2f0c0230bc11bbe28b83ac86af00cc1ab46318c6227a200ec01d0ddd06d600681b48ca705bc4f841d791fe13040eb42458b6e0912014c281005110060c6800d080115e60068652837306e42bc474d86ca2a72379c1f50eb51176281845c837723340dd445783ea115a31cc0410c711a0e1b0868286b721ec1ad46ef801e1fc224ac495128d0f8607683e08dcb1e744be46dd8a3a2a322d8c281005240a42d885a68d8b3a9c5c28ece8d7f18dc40e46b78ace21e22fac4a10afe20f41d680539806077449040298afe2b4c01485170b4a0eb435b40298afe313c13d80290cfa0cec090824b094e021c2c981c4805309ec2bf85f50496004400c914100a620f495f802880a715fc1258021003200443c785f500a6)) (q (ReplayFast.packedGroup 6 0x154a2fdcedf1c6e3b9c76b8b251d7d1766247878281ff184c83680ff0d8d0c2e185830285270a4c7324575877e0f5a279c2931c5508de3238024844f26a44074055846e0152105c5cf0ae90206008808083eb13cc1134085810a082a0dcc36503e9007600d801c816b069c0dc400f801e02d22eac4c10cc102a62ea80a882170a5c0854105820a326a2dcc0ed115d0a2614489048b370a5c17e44b3877612cc40c8ae908fe4afc1e9456f8632009229ec7531e9d14ee8b5828103ea226a296c145007d145624088ab0286096a281d07520ad111e223825d0f1d02060108081089913c64818a03062a26ca1f4c09f03b20fa2272d2bf189e22ba271cccb120626bc18a89fe8617433c31d8d00860f0c1c5a68b0f06162eba183c3070bb1089e27184ed044e2c02049c6e70aca054c04944af8b723014724802d1d5102b636f88530159126612f8e7489071c9400683f10aed04c636f9103093204c432e445d8c2a166c38d44338dae1b4c559440f842643ba1ffc1a920250d5e65c87750e120d5a1eec69708b90abe010869d055d086e28b807483ff157410d4025804a39ba07cc0f9239900960128fc903fe3f2c1178f4904be26fa0ffc0251f9208b47bd8169045e3d241ff80251f9207fc1178f491f6e14542e783cf194626fc3f1876b0efa0f741a180c487bb3f0c1ee83eb241213921ffcfb7018e4bc20ffc0251f9208b47bd81ff1e923b4432b8fb683ff00941178fc8804b0ffc7e585c503fe3dec1158f49081e3f0c2b9825f0049103e21a84f1137d0ffe2a483ad07fe3b4406581ff1ef608ac7a48509081e3e4401488ef1231103e2578ed087ff15240ff8f7b04563d2428483ad1f6e00c42418f9117ea1dac3ba876d0eee1df4384900b242a3f0470483dd24120f3c7e141ff881e10cc7e581ff20de0ffc7db846d17ea0fd43b590090efa37ac904826509cb45d47c843ff809e01ac384877507fd07fe02781fe881f3f0c027840f079e07fe768802d019601ac384877503fe3eda207c52d081e3f2a22fc02d0a0617ea219c52d081f31843e2877307ff2fd47db439b88be10ca1bec9bf007e0e1c0a28b851cd10da627684e500e90b0e84a81c084b7096c3118ef504a63c1215bcac7224908fe11587f08473154434c82c30dfd08de168823e842b07041b483a883a3234c52541b385de1f6a0ced2bf141627d20bec3ad02d3112424d85cf0942145c2d38c4f099206a40a5c283045a165208ad0d70876045203ac0630add01ce0ce8168809b018c141404b966a207a01fcf0b1c7a0134787850700e600fc74d80cb00e900fe0268f0f0a0e012c7888e3d0fc61dac3be900900e600fc0a583cf00ea3bfc0d98f0c80eb08ac37d8ef880e7012c7888eef00ea01347878e9b00e647943b590090296094477f414b9c7a45d424182651bd63be203ac25d1709013671e822f1dde013474d8657045a3be2026c22f1dde012c7888517007e170403980ed04a23bfc0408ae70afe00a462789730bea0f3c80d91cd194605f416c404b807e171478788b700e900fe0a5804b1d360134788803f1e1e08bc12f8eee809b012c74d804d1dfe120c0028ef9005225cc2bf808115ce07cc11c8f0f045e0f9477785f5079e406c6518237239a05f61be86b6809b0134777825102970134039cb851ddd013671e822f1e1e00cc236822b1df1012e0258f0f1c7a013477f807300eb08bc777407380ea1454129840e809b38f4065804b1e1e013477792f123ca3be43ba853b0e22097410a886b0a7a3c1c15b86f71e190136025822f1e1d012e6508e3d0a0e032c1ff81ff0eda402c3ba87090aaa4bac5d4800700960134228814b03a202540be8072807f3c4401f8f0b0b8a08ac77c8239919611b201fcf0b0b8a140c2a48eef23ca1dbc82782391dfe38f401f839a88bb1a64056427581da138c2768274807f3bbc65182b30a1a1f8c3b6900b007e3c3c11885c50f4e11742aa84e509ea1a14322862487373bbc1cd8f0a8b7f196428283b88b7300e4019803f1c49017e02080d700bd13e6065850f15d61bd439a800724b10dd611582fc862f074c0e68986844b0c5c5d0419d938a0c644f1416993922dca044c0890c2612940b485a30b3e16940ce80ed050618cc429855d0ada06842de91cc833b05a42d2859f0112184c0768633223e16fa0b4c4ad0112184c0768374811316e42568089014a027c0518169226e029404f80a302d212b44178a35045a23a40fa86c682d303b42d184f911d220ba044c5b9095a03b40448ffd033a26a41818107095a05a48df822511d117ae41182e4811344dc0448352844b03b437085a30d464adc89b867303ea2d3c11282fe8bc7088c08b45b9933e12de25586210d9d04a607685b90a7204a20d5c1ab1311126635c86350bd5111e71a825f1c490fe61f681b7088d0f9e3ed918510550e8e45f88a085a73f645c28f62848f018c169420b84da091a0fac61d04161b8425584b703ea15848fa41f58956082c37084b70f9e23042f481f5226e261431c420b89560f6c2b0820b07a60a0c4ca84a50bd20e8c89d84b704da4304494809f03ea0f9a105c3d305060294105809f132a12942f481f505660e8c89d84b704da43041f389ab239a25dc59c43e7a29a45fc1fc923d0b0e109a1d1c5e90f9e42d4155871520ad0d9634d83a31ff21a5c044836501a2) (ReplayFast.packedGroup 6 0x7d401242558cea1e2a0fac0dd0386008c0a38519074a0da48c78017088210741ee41f3976a070e0108011028e146429c8075002e070c2ba8289013a013208ec145023a00fa0e1c14700c608bc00b801901ba17dc2a4864d132607cc13d8449090600940e181f50ba9070e01180210022095404e848b038609bc21d866d15bd09be3368a96839318ac0e44255956207d604e866c83e7051c03180190c9a264c00b80dd0bee1524006802503ea25641cd80c503ae1144154862b03e507d62c78a9283e72d8c5af83f51275043e010801105061134040808b07ad03d629b8283112e07d442a8350810b01ec04280dd028e26dc148898103e6018c28c810f0676013412a80f515aa49dc6f44255806a0fc451f89d51315043e06e8147136e018c01a827b021d02160a380dd1302095421182e501ba051c148807b052e09bc04290b51ad21ac44d4901b0f1a22a212ac14701ba0a4411680eb898e1324358922a80f7018c0a380dd0a3201ec075827b13020a446ab86fd20ae14a40d4860681d7018c141807b028e0374148822d21e644a487586b10606127c0d780ea80f703740a38063006a01ec13d89b7021f0fdc447407b80f603740a3806305062604148886f019e08b40668a7f028e146404e80a11052028c43b881d054a0dbc2cd8a7b021d03d6031814701ba0a44066886f130214642298277105237a203dc063028e037428c807b083208b4141927701722604148886f0a9e37a413b407b80c603740a3898d0b7619ac93b8981020a051c06e898124ee08b4031802f09060bf4170898b01ea01ea0a3c063028e108c076855d002e196432d82e30a0a0f4a0a3c54b045e133c1c380170ada12cc394850f0aba08b432c865b01ba106c063920b028e09542318d3d0f8e0274050882f085a0c2443185bf0241051e0a387208837186c076855d0ada196428c804d083610648e690b90fb515c6240910d029222aa2a5c55d0cb2196c0f9857105c5133e2ae856d0cb2037428c84cf0a96130481788210a4e447c490454b899e13042b680dd0aad149e41681a0899f133c2b680dd2172128444644cf8ada03744ef44b386c614b4012443d8186406a06ec15501ba005c08681df163d037606e822d03be14640aa89cb000a10f48e684530aba005c07683d7077a0f1221ec42320f103760ef80ed0a3203742af89cb002e018c0aa84230c162d3c53c814a887718ac15440dd82aa15b428c80dd06530b842ee40dd8ada055484e810d0a32044c31280dd0bca0ca220dc6050dfa068220ac60f14f10aa626787e70551101e46486ad08d50ff627a84ed21820f3437c43dda31e1b741e9854b07b50f1e2dd839b11a20b1c0a1883a87732c044cf438388420b921b1ce69002e08bc72384991709087e0c586a4832f185433b9046826333ac37e40bd818202f40cb412da51229541a687d481ff19cc33887510e2500ee25286130dbe00ec8e684ad0d420a0c96c85bd22fe088410f822d026100ee07684ab0b4603fa00bc063025a005c2af80ed00760d8c1e783b907fa282c2e4838302324b4c04f841f080e109c80d83c30836006c3c643c3874a10ec20a4383802e04b4007855f06c60ee40be806314160ff41e780ed007614643f783c708420f0c1c187a508790f0e20180ed09660f0c3c643c7802e04b4007855f06c60ee40be806307fa00ec2138b3f078e10f21dcc0ed0b3e0be21b1c063025a00ec07686210339005e0968063002e03b495f821b0c121bb2096c063025a005c207865b0cb20d8c076855d0a32149a00bc063034603b400b412d80c615b40078869050603b440a80630ada21a434c80ed0abe0f7409683b88adf067c8128497148903d60128143070e03d46518e7c821f043c43688a286e311d41b844eb839e1944154442f97a611442b78b96827f1e0409f91c91e2d10b642f8857061a2032006c9370aee0fd4006439388d61e44464420b9086098448d41c196960aaa007c00f0759054e6518e4681d7093c47387da801f003c07586990d2e0704076859f169d03ae217800f8b920a0428b92b904f6003c41e80eb141600a40a98a570b6246140d281b10cd6294c943822d01a6125c489842c82a7003c41540eb8af613d40a99160801f003c31080eb086e003a075c00f13620f74217400f8a2e00a414092bf001e19ac1959277020a093a007c28114ce0f4405180a1013a003c11782ef05ce17b41408a0b074a0e4c48b90f9049d003e117828104160f44894809d0142282c2758517045a1bac2a988c706de03ac015800f11460bf414b80a3049d03ae08480eb05c918d629c821a8c4714dc10d4437894e0d4a0f8c1df107104b6253859f226d01e60ef899e806b2acc01a8add025a1b540f8899100f22b4418c843715e22b02096c62315c500d6250803515c642e452440359566128457286cd00f22b440f88991089e048c03283190bee04b401a427784ee22520f8c155022604340f88a8a80f318d44c8807915ba44048d78a488c7317dc096c0f3108101e62608635132204b40ef80ed00f22b3231ac6390c6a2b041d985ba8c6b28f431a4639a20218d652481f1151618d430a86df108d18d631a84a115b918d6571802f0c6a2a6431c87b70ece10dc559463988a209fc5948ad88c6b0c44228802483e307c455940798b760e2c03c90f68c471f94560461d8a3e)))) (q (q (q (ReplayFast.packedGroup 6 0x45f418a870b0472092c49f8247066a2552123c1df048e0ccc486424b83be0c5438583f716f60cd45eb84a717fe0ccc52e423983be08e2123c4ad17fd08e65bc83311599089609781d70256018c82d8a3b025e075c095905b017a236447089db044a0d2452f4225825e075c095905b017a23644708315149904be0fa81d7107205b4112829704960c6411c812f0aae0fcc05e8063048e276211cc24b03ae20e41128dc306320a5c2f1823903ea0a0481788a901720d2c3bc89e5077a2672125c1d71072089414b85e303ea370c11c824b05021fdc45480b90ef20cec957834b17b1092e14b917d22de02f403182478b66236408592db060108964e38319044908e60fa816d04f604bc1fb827d23cd07d628d81f5063212844f2834b11510896454833116f907d62508bd906962b0a0f9c9e107ea27620ebc89703be179c0eb81f303ea46bc29f41f587ee0fcc5ac85cd017a018c370905283e70c3c0eb81f3069a165a0ebc1f303ae2e4c031889703be248437081f50a7e080e05e905309ad07d649091af112d07ce44b81f3095220fa0f9c897014a0fa20ebc89722422aac52381d706aa0c3a0ebc89703be179c8d783f70a7d055e10e8a42800b173c05e8005075502f60ab81d70b461ba42e5800511120fb412c83bb079e0f2c07680bd08f22b8446f82d283af168407686e90b3a17e42e885cb000a055c1f681b7035a0d6c8c741578dd20a042d18156838f071c0e98a4682af075c4b84005a246055c881800482af055c00241d78e6215320abc5a10a8a172c2e8827d02ad065e0cb8e6a839338b472b82531c8d070e49888590069068e49a892f08ea24b2092c30d0249065e1ef8e6c8313225c0a340c9819200fc16a82bf1e79011602281df1d3e038c0c44161807222c20a3d18f004904f636f819680e32014038411d83be0a044ef8b9115e62f3c5dc895d05e9045e2ae866281fb077c14840f58db610cc55a40f182b2005434540e98f5a18dc00a91b281bb143c10140cb8c96052418d400b81be077c02181ef0bfa002c74f408f811e032c24040d3959e2ab440c8a388167131c1ff84c881330c544f64085844a14c203dc509202a04f203ac0ed0c3e08e435e40598afe17e462740478b121652013cf3f05763da2011c77f13c9005602380230a32051c11680dd00b209ec8758015045e0da403a81a30a72092c03d8027092e46ec203808480f70094163891e804f18844cf4015802e01640238023028e08b406e85f70a92188404c802506c602cc24b84a7227e028c0508579002a0f0c2134015802a009c08e807a81670264012804700b243ac0a380dd09fa011c310801701660e94253913f0a72033c06680d3169e1e640744099808e188400b805904f6051c11680dd0112267c2af8993094e44fc04c80cf019a034c2ec80e8813318841d2913f07420f4c0698117067615bc2134059808e008c031814701ba005c25080f507a605842af83a503860ef43cc85890b02188404c8089001a03c40f285030f1a016407e80e8813303d400b83d303860ef40b083a50702011c250802300c6051c06e85f70a9200941b1839b12b2031404c896117f211442759268813300940eb80ed073625640628145055200fc31380990a41070e0b0855f008e05d60768b4e82c303b40a3851900ea14e41b480f5008e128400b80dd0c4220e4012918f02c20f7207ac4a7008d03c6076814700c608b406e849702c2003203dc80b103620c40e48812808f011c03d80a300f6011c0118063028e146407a80f1081e114c08c841e81e303b41d2838f0b0e03c20b0c063028e14640b083a506d214d42b183f882c314e41c5807481e303b405284a9083e20cc01588c101e209da07ac07b2202018c8e6807b002e4404023822f01da008c031814701ba14642af83a50b0e12a40b08415078d01ee07a822d002e01ec117814701ba070c0ba8290838701ec07a822d002e08bc4c9808502eb232446883a30d1a1e6a07ac07b01da051c06e8519045a03d42ee87ed077103d6023807b01ea157c1d2822d00462b9c28c806301da051c06e860f09fe43040ba827b024247ac11a8449090505d6573822f167e1fbc201804d05ca090c21e82b11326193207ac04700462b9c031814701ba14641b48075081e221407a407b80f60e94490407b828e0d8c02380dd00f6009437281d1028a114401f858b084644a4861407b828e14e428c8017045e0374163824f214643bc2dc832906fa1b92023c047004a14640a38175065200fc1b1814520c203743724047802e14640a381750bba426c19485e901da008c031804715260f6c1eb8a370dd601ec1b480750a6a091c1e487b50a720a744a1407b802e03b40a380dd0a32157c35b90c107fa01ec43f829082eb005c031814715260f6c375842302ea070c11782e483870f5c01181470fda140448883c882eb018c0a3822f05ca103a011c1c3074a051c011822d02ea037444b81c5893603aa011c14700c607143758063028e071420781c30042008c00885190a6a250c109822d00ea0da40ba80dd048e09a42418a4316020a5c0d382e10586124c2d741c581ba05d43108147107105d60e183a503e6440425080dd02ea12cc4464175884207cc24d84c70d5e13240d381a502ea070c5da91010942018c28c83a5084e0714116854f1ffe0cb42d741f383e6) (ReplayFast.packedGroup 6 0x1dcc848850f1c5e40cc01b8e7b04f60cec72c402d820a015c06382b3005a00c40fd91f30e6a013c383806f02923e2c27c8eb8805b015c063802d1e5603c404bc6fb1eb100b602b802d1d4601ae4308ea8805b015c063802d012e013c430806b0c2209ec381870d1a4a044204bc281006a17140638f29002a3cb42858691025e025c79289d11e4104467a9833b1e61041602b8281006a031c159810502b600b40888f4f0ea6005432f8f510d2204bc04b815682b7391c8fc8e6882af3cbc4e88f46822313e45b78f7e820b38b47538eb725263b5202bc22d075a09ec93b8057015219ac0828867016f0a5c52040a984f647ea02bc22d0756015c93b866b020a02a412c811081530a042318a5506924a2202bc66b24ee078c05b822d00ae02a41d58156815302a414b836082af49dc33581050221015e116866b120249dc08280570756044209ecf231b6a3d0a07ec1df061102567de8ecf1cd23de422f8fba80e701e47de403d8cd607bc0ef8281007a03f410381d70892120c05c907f12d609dc3e4833d00e500f60ef803d017901161158211104500f6007927703de08ac103882706060bf42cd84ed0d620b7416f83e114a2093a005c27b04560114007803d0a0e002c03c82630b8a38b42998eb680f3031c73a86fb1efd00f601e8ee504ae29647d0403d818e14341318ebb0df638ca005c22b008a003c03c800b1c4e098c72a400b84f608ac022800f00f200f4802800b0bfa02541498e92812b141c13184f30bf500f604a8263021e00f471140959c6a095c52c8e5c80f3141c0638033012a043c0bf82491b6a191417882f30eae01e416f8ecc812b141c06387e3175249243b8876d0286001c3de900b02ae401409e82cd0c920dec2aa84db0b8a17fc75e83550129055e77d82631d2d04f67c682630bf500e601c810e811319ac93b8088808b19ac93b8045026e2904044cc9b020a4892022d27703be055c4568045032a06ec05e813d14810116335927703be076c64d81050336022402286a882af09ec52c4137850200a428f90b714ad002e0ef800b075a02f2097ce1f0ae644d2093c26715a9043e2e2846c8217077c05e400b86e607e4005927681c318f41b940bd802220e205dc11905dd02c612787db0dca34fc44c8df88137001488d408d84d62682040c0050a3e488a030c0050b4d008e2398399013612fa008c01101560d1445480810046287c0eb8297217e178c0d7817302de01842f540239152008c0eb8685067e07d45b590631241008e00881d70d7219a435d80230c5e02346e182970cee042c18082ff143e06dc10680b103ea2e52058c6cd03ea2e3431480b107da2e2a046c8a901032904044889c80c3075c03082dd06e9018605581d700c245e4040804b80820dbc06780cd00fe061c070887f044e00ac360863f0446207c025866f0b361612040c08100460184454866b015645e40eb811b02122044480808d231e07b2046c11b10fe02342c1408180c200440eb802906760f5c06680cf156e012c0da4061802202ac1414023802202ac1a2401180220da40eb8265017a0184040816d0046075c10e8234810308740958cc108e2166c360824d20ad01860eb821d04ca02f40558305010205b411c8b908023075c6ab821d04ca02f432a80610462081c10286310dfa21dc008816c80c3075c10e82450b6e13b410889ef04ca1954118820510461dec05f8061008e4af2011c1d704ca020432a8137115208741b4822f002a093417382ef0de6145c37c802300821ae440e408783e623f2040c1d70caa02f409781371aae087400886bb0dfa081c1188df1002a008e45481d70d3e056a008c1d7043a09ec12280ab0022069c6618157040e08c4311810e8023075c10e8137060a00441088337216a020412280bb0032355c4f7812702ba008c11782070bc2151c3bc8b348047075c17f8023046200541774023810e0b741189189115202ac265883d0726111c4ba81490045057617d87c3040e08c428c82e6826f0874108812b1982078436081370022049c19b413799821b0410e812b0b36433c14784fb05ba09341b48230825f075c10e88391982433c360863b055e0ad42b540bd815602f4097883903be07d426084cd128104be09b812e82b708d444e412f83ae09ec10e8235098202ac09792d9073104de0eb821d042227bc09582751982166c360847109f642d409b824d06d208c495e823e826f075c10e84c10256166c055827b13de006411282c1239902f60fa8aee815704dc0eb80ab0256018c05e8281048d04de6e880ab907204dc03180bd0502075c0fa8b95128227345c6844f0246056c270816d07e62e2c13e85b30c5e4ad446c85ab06be02ac4548b9702ba291c831889c82bb0d043918b6b171e042c33c415b826e2e344e68123050225040e6883900c602f40eb827d070a4ad43178b8b0b5a2b840ad8c0f0e8e28243f5415b8ebe291c0ad815f02ba2e3c5b58489052e0cb419d82b6826f07d40eb8583026e02f403185b303ae20e46e18b6b20820a6424b822301da201c4328b9706822fc4523413783ae04dc03180bd05022ff4123c1f51722135c2d985ab20b62482112d103073e150488341f583ae04bc09581df03ea09d411291cd22fa0c54385824711c2370c14b859b0d721b04881821d25760fb419d90c4848f07d409781df044a)) (q (ReplayFast.packedGroup 6 0x7c431b855901da15942ae81a10a4e4122016c00f002e002c0ef89b100e202f2007c017001600f4007810b01fa185438b400f802e00f400581df001e1aac4cf400f801e005c01e800b0892077c140871b1362120c0168121079a158201ec0ed001611240ef8281007a003c2b685670906267c05c82770c1a4a8201ec0ed021603f430a845d0dbe15942ae843706ed00b601e802c805300a405c80ed075a159c31e827709ea08b4521402980161124014804900960eb4028c1df050212f2025c44901da077c140822f045a264c00a80e10d6a138c1f8884d159614c2024c04904f603b4116822f002a08d4108802d05ce0bbc8f5829b0c7a258c04e836f009605e400785670d6e0f04436404980160124028822b005a028404e86be80a318dc0768962809309ec07681df017a18f40078049046a258c24b821104620ea446b803d040e21b404e836f14f6209a024c27b01da08ac01680a1013a207408a83a88053002c22481df05021024241856d075a102200bc00b0892077c14087db049e005c014812d00921f942414049964e08d2014c24f0fb6002c0ef8029009202c43608121123a09ec14b833b064d01260ef86e50892162c0e8845106220c6400b83810502149412787db12f203b435c86bb0cf619fc340812108f60ebc26287b10f5e1e4c3d1843908ce012427f8207005a1c7c050881d113101262a28395046a2d22014c24f0fb603b401486b90d5e21f491b40298fb6093c00580170052048405c8cf70092159430c8207005a0bbc11880cf00bd01263ed824f0092002c00b8029024233dc07689d104f6194c193829723f60ef43a884ff04620e5c411404989ea0a7c13d8c76805303b435d83e30b6a16f46758c77053e2b5200bc24f0fb603b40ef801708aa096436086bb082202c46758a6a802f112414083a50259002e0398049001600a400780c701da005c118827b00a201e404480a31f7639a47c7825118163eca051cb8519464b041b2834e811301240638f431c8e3d349468f4480f314740078e0910ce15142f4812680a301cc024800b002e033413d8231001e031c14680791e86391c92480511e8a034443380a9016e065203cc00b009200a403c883504a23e5203cc00b00920f44014800f08920a0416b8ca306d63e3c3498251158a299423140178502003c224803b07a216340ef8549002e145c1e7879504f60484944902f0b521f4a039c049001600b4335800f032a4b0c0ed84a703350126005800f009219ac04481371481012628f800f08920a041e791f10cfa0484231928901462a8a005c073045e034c0058fbd04be3d0a005c00b00e6034c06680c7019e08b400a80f100f20414088911710c201247918f81036a313401f41118932391a082c4e910c217ba069c0730d92034c5c28f4f10c208b479140d3818e3d0c11680f10f7101ce140807301a600d429e8b850e85034e0058073019a033c13d828108920b1c1198ab723d6034c944811d0692028c8c940d384f608c41d38323081901ce0398095875a01da039c111045602547de8af500e502562e2811f1f75002e14080d3020a08ac04a8af5001601e401a81110b8a047e4308f7c820b09ec33680d3050200d4082853d170a3ef2069c22f045a00540ac807301a622cc45c886111763c8a088ce730b8a39d2082c281006a1d4c2e28ed309f239ca069c6c90d8a13e409e405780ae1b2a055c93907ea2d4a03bc023007501be3278d34805f210c105885a80472b840178023000a4b0c0ca806f0a760d0c1da406f950e00149618195065e14ec54f402f80ee008c1a5802300ee1b4403780ab0502246456183670eca1ecc0698989020a00bc0de86e9157d0416011828112321b4403780ab00c600141b387650f664ad43af8919157e247c39b83710fba2af2069c06304fa034c880810d03b21cdc884901d046216cc8fd83ec81a7008c140891900ee1b4403780ab00c600141b387650f662364076802f1ba22afc39b81cb0a8612ec0d68d4f01a501de03b8105000a018c2d580ed0939041603b875f0972008a03bc02300ee04140c88ac4820b1b840318005256a41ea03bc2ed00de008c055806317b22f4c03b8fc5021a07643b1901d029e1d641188b5d023e08348ce407797b210bc4f240239556008c03b86c2812f3d346518fba8047025c81b8077020a0a043af8aab04fa018c00292b500462b842d980970e3e046425486a7083e259a082c2810ebe0e62072c1d5038e44045c84097a58601de14086e100c612841018b9080df018c00280e480af00541d8403b812e25445c9806f00ae2f3c082803b00ee2b0414183f31776030c1988b7b22d603740dc8a6481bb45ac0dc86a480772e4c06e8097020a00ec0888b9303ea0092088c06f00ae349c41f89e0820b2f5c5c9834b1581037652e83490069025e51e80778e022b02037c4a70952212a02bc06f2202015a037c4a117ad015e342884a805b49dc3358057005a08c4014800f0502145c00a854f0cfa01bc28b821306d22d2c85b85a680df145c076855d06f20cac27a8b4a806f0054118402d8566015c01680f1006d01ae12f825d1db900de22380c7006e1bc43d04037888e031c01b80971e5500de223826300d6105a016c0c70566041401680f1006e392471284df02c201dc72289d11c9500de01b8b851d0100de25780dd0e6a) (ReplayFast.packedGroup 6 0x102a02cc0592152004a02cc4a70b3e16940098059000a01cc0e5811e80e7188400940598c2a07fc0f1404d8a2e339a013c0270026013402ac005215206ca026c0eb004f009c28b8015091e00143ca804d0aba057c09e899b00b215f459d814a809b001431a824b01a5009e002802704620794881820304a1009e2478027000a034c02683bb023d013612a8593092a06bc0d88171027208fc0094027800a282c95f8013004e1ce428f81df0b4e06c42be81d4804f001406982310fb207b48d08b4b0aa204dc2348c69070500861fb80728027024c00280550156004c1e7817307d60132009c0ab004e024c02a85170042004c0028845045a24cc05680c1018e1f7c69683f7024d031e82085e305fe0bf431d81b703e61e32060c0ad0126001402a8027004221141168013219e0c1c1ac83f7028102b60498055004208b405580c7004a02b40608155021a03b405b8a89145202447168ea71d6e144c3a040ed804e009405680c102aa04344e580ab0042211404980550a2e001407683f703a204a42bf814a81db02ac063800501da27e2060c0ab012600144d680b107ee26ba056c0270156008442289330126001409d84510db202dc59b83a507164b9a055c0c70042004c02d402780aa001405686230c6a145c29a8013018e024c010811f015606ec1fc8bb50182053401340ad800a00844528787015a282c02a85170042045c044857d000a004c06380d307d6016c105409380aa008428b800502fa08b406980930a6a0da40ed85f51169024e4528787012615fc077c2f70b29031e1178054804f009c0124055818e08e2013c055004d031e1d680ef04620874118820d0042004c002803b00b6198c08189331612031c57d81d3244e1d8c3ac919f134a42740aa810d14e503be0108005244a03bc1158b210fa21ce2077c3ad00420014420811e81d700541d64021804203ac2cf86970d3208540ba40eb80420d940ca4021800a21a400a90ab002614740028c4f064e20aa009c0050042147c8a0801301d617a490e80d30dfa07a42bf859f06a218dc8b440eb8042450400992250456001407780eb1416125c1db40ef804248943e840eb800a282c43840e7843608c2071c005141500860758021055a48740cf80051416129c212402181de08e411080e301d62fb40aa80210026067c002827301ce13d42738a0b037e057c0f786e3133e051a073c0ef0472088407385a50b3e0222073c23901de09c42b480e703ba1f6a073c0eb055608e407782730042432c0738bed033e093488184450d621ae43414239800a034a077c231002a03ba075c0eb000a07b411c824702aa4274883812b04ea1bbc185863b0e0a0caa123c005036721140e540eb8366126c12380ea83b70014265883c8367076c0d98239802a09220edc3cf07a2001406981ed13de00dc26141b3800a06cc33181170f0e145c11681db02be016411c8373036e052a11cc0050366045c0ed8a0b033e334421541b3836615fc86d800501a61f6428b80aa836700140d982391ff6034c4f78147231e27ea11cc19f0366001411c913b141633442548428847300148ac82ab15b6282a0d9c0050366282c25385f3084906ce00280d304724afc10d8231036607b466842398b4a129c51686fd06a60d42119c2390465097600280c301a5096611a811e84a7001408f425187da047a126c005049745fc08f42498462091e00281ec8473270c4a28ff30c963faa085c10b0632068211ac0050b4e419c3e54213899a01e20fcc0050c0a1a5c0fc82128157114c08f409b8136174c1d6400b801602aa06dc00b01b5037600580dc8347002c0d141c38016155a07cc00b01f103b600581c2810f002c043405981da016203ac00b00e908ce005917c81ff03b407f419d81da0672006c00b001907a607681e8844b03b417c40ad81da02b2049c0ed0125088e07684e48297002c0a5421380161af2026c00b009906e600581b88417002c9644203801619920fcc0ed0dfd07d60058acc83e703b413b400381da000a0f8c0ed0d6d07be076883683db002c47440df8016037a0f2c00b090d0406076810083c703b431941e1801612d20efc00b08c10536076814c83b703b430b41d981da18020eac0ed09a10746005844a820f03b408340c5801603120e6c0ed1601072e00582ce838f002c54041bd801622420ddc00b0e1506b607688648343002c1cd419b81da158a0c8c0ed10e9061e005888e82ff03b44a941798016100a0b9c00b125105be00583fa82db002c68e416181da1f0a0afc0ed06f10576076885082b7002c2dd415781da1d420a7c0ed078904f6076847e826f03b4133412f81da170a096c00b25b1049e00588f6824303b440b411f8016473208ec00b167d045607688028223002c8c1410b80162562082c00b218503f607687cc81e303b43bd40e181da1c9a053c00b014d034e005828281a3002c0f240cf801624d2066c00b1249031e00589268173002c49540b7801624ba058c00b11e900ae076802a8153002c48a40a3801623ca050c00b127d027600588f8811303b427f40858016241a03cc00b128101ce005895480e3002c48c405f8016252a028c00b129d012e00589308093002c485403d801623c2016c00b121900a600588fa802f002c496400f8a620c4c042400b947a003c014800f002e002c224802d00a2))) (q (q (ReplayFast.packedGroup 6 0x16f4097838d00e60f8435880c301ca03f4041801d014a03c407080b503e5051620c80d28217006c00840c582160312058c9ad01620fdc06a405384ca034a010c02100a62f4a010c02100ed008e2e28076803f008c00f400b8046002a01cc023007103d601180f4827b008c109410b8046042a023c023008d04e601181c281f3008c07c40878046021a006c023001900d60118034826b008c27141338046088a097c0230e7904b601181f48253008c0f6412780460792090c02303c1031601180c4823f008c0e34117804606f2089c0230375044601181a0821f008c0b9410d804615da084c02302b5040e011812c8203008c08f40ff80460442069c02301a5037e0118a2a81b7008c538404b8046012a06ac023135d03360118b308157008c59b409b804625ea04cc0231679025e01189d28103008c5004061800201b201dc06b1d51003e00785310132273a011d1230045009e01281450009007e00a83ad023d002e01d80db061a002a008c01902d2198c00980190102440400f857d00c2147c00886630566025c0138a4e803f007c00c408181c6024c00c83cf07a21324263914f034a06a435786b302f211bc80d839d0962245a02ac0550d8501f61708327113901560ee84cb119a066201cc03515720fd403840059cd200e473a800509360062002c0391cea006402a8e4702fa001202ac40500f9001601c8e7501020154002851f0156034c071809300c2077c11582650afa44147288e6b032e17c2040c07d0566015401c8e7502a6147c00280d3018608d203ec039002639d202ac0551cee39c401c8e7500321304342807d1c5a11f43b887ab030a121203ec0391cea0064252868500aa39dc28880050102037c8f8851f02da232c159816f00fa0dfc3b887bd03be175c301405586c639cc28380391cea015473884a7079639b40668e2d184a1dac807809b0156395c00982df1cbe095c4fe409b80aa39c401c8e750a3a129c0668e470182026a066c0551ce200e41e88e7480ab0d8c7398507007239d402a808101be47c401f82b305be060c11d80d51cbd020601c8e751c8e10140094055807239d402a80391cea0204723809b839201d48fc408186c639cc2838e2d184a1dc43d58473007239d400c84c1200a00fc0c08685010100e604d80cd045e00e2066c22b0137391c12f86c8807339447398e69046200e406f88cb021d00e67348e2d1ce600e4728408b8c8e32e44a684588113026c58780cd07ee2c34880809b161e03341fb8b0d1442128458983551509011e0b185bd0186087482b83eb0e8a04b4023808b054200ac044856704121f62044c0890546073204dc6e9161a2c2406683f307ee2c2c04d8b0e81f7184c36f80ff208d03d63ec80d280ab001402a40ed8b8203d2073c31909d50396039821e81bb074c07240d180e603ea063c073256d03060028c4e817701cc06e40ad800a1542055c0050e71024e00292be80eb0acc0554073894a0062033c0050339018e031814a80ab17d400c404d82fe062a00dc17d0033006400d83ac804f0094323806719463efa00dc0190026005402a401984a6001400c83cb004d006600c8005257e282c00d8013009a299c09b83bb0e7611e4119404d87aa00141e7802787d6034a00dc0190026001400d816b009a295a00dc00501a612a400c80051416004c34a801b0a3e077c03981a902cd006e009801b0e7e2fb401b401b8d2a006c1388013004e013628e851f0175009e00c800504b1006e00c800500361b0435985c90c3a08c200dc01304f204bc2484019800a009c35d80190cee167c2d280130c82066c069801b112608bc07e8221072201d2013c0130b3e00642d2819b000a034c00d80550026167c00c85a503360014069801b0c820134084811b0226046405f80d1004e104c04480ad045e03043fc4027809a004c08c811301a200140698109023602fc01386df0b3e00642d2819b0036190404984ef015a08bc14580c185ce04d43a640ad800a034c11080750031024e35980130b3e00642d2819b000a034c00d808903b21e248bd811f000a08c40f086b30359013600280130b3e00642d2819b01a6006c177822f04560ba402680758886047a026c5a50b3e37cc14340278026167c00c85a503360014069904700371a6434b817704490066009800501a6006401380050e72006c09c824a804f006c002811f003245fc1f591030afa0f94118401b87de006400286eb004e006c50592bf002a147437e8c4f0aa6190c10e821120ae01cc2324027800a009c881824a804f006400286eb14164afc07387390c3a01cc10886428037006c206800500324afc50586eb004e013481e80750422190c30e8b4a80eb001450580730462172427d81ca80e7001428f8205017e077a026c01b000a006495f8a0b009a1782013c01b000a00645058059004e1a74090823080b3001495f87390a3e081422b85a7054e2592013c00500324afc50586eb004e190c0268552804f166c17781330321006e00280191416030c37781f280330164253800504ba01cc009807508b600640e58155003a406c1df81008033016412e800500e6004c03a84a708b60d4c2cf83ed220618d41188205004e13bc1cf8019003626a4069844d207a0ae48c08188804f01642538005002601d4013891680e709742d2859f094e07e40f1899b08b6) (ReplayFast.packedGroup 6 0x1c454a8aab1586262418b91671a9101ee06981f70462002c10e807b001e021c7ff808a80f70acc06981f7012a0b8466281f70462002c8fc828d03fa1ccc3de821d012e00147df8fbb046e01ea04bc949108a0a4204ac0d303ee08c410e82210fb2099401485e902aa07dc118800b012a2fb44c44095856647e409f872d201e0254190809703d604dc7da4097856647e401a8743012b186c6fc409183ee0242049cfbd0fe63efa048c0f705a20db2047c00f01172e143444089959201c2043c00f05920b5401f40859fba193c7ef405d8486257a01dcfdf00ba3b6a016c17b012200b40428019001600dc01d40858016006401b808382b2002c01481050746234416388c90f36013c0a4835c807703dc235800b082e111c1b6835700750206040801925410206075806080fb0c3409291cf100101e639d800e80ef0524296406ba2fe00e2034c0610071019e7cc8b851e71019609680618042034a02fc129052101763f48f9680b300d44db83f7030d00b601680d280a33884098404d82c2151a023c04701a5012e0088e4904c23a02023c021018a011c08f40438d0e1caa016c22f075a008200fc591003d0086016804306960084198804b094201dc1fb8b79095a02ea025c34b0042128402680768087012c4909101027900b603c802d00a212841a58020805b01e403b800b07e2017c59080c306920d2c198802d00420284021824100d101361fb8a5a8097128409e4041802201ac01d82631eb10076136801d020900f6173805b001d00be854800e803b0634200805d0369005e08c800e8027002c11840118036004400c84a111390046069801b0032128404980110c8a086c009800b00b208c2008c0190942004c049800b01a60044025851d02ba0304077401181a6006c00c84a10126038c025813707d603fa005c041094200442fb810b009a004411580410982002c240822d0fae44342b8808b01b100460058011003a0f5a008c011007a005400e80d307d6006c70480130456002c00b8ea71d5e3aa4755852b1d5a12bc0f3401785660134115800b19464a12008c22b0016004402686f88023005c01780410942004c00882e10a3a04cc44e4011805e01042508010807b00f4020402f808201340be822b001603ac01740178456002c026806102aa005a030c01b0082128400584a30d85005e28a808f002d015638c870700c1013613580d2801b0b94064800e801708ac069826b00ca003400a800b058e04a423283ad03ae03ec46686c3009a2022006c01909420f4400d80ad00aa01f41f3400b81a609ac115801d058e234400583eb02220524464400b8942034c135822b058e019400a8129003a0fac0068057110e002c46e40658456034c135822d0252198c02582c7075a075a020c0d3003a0fac5f6810080570bac0a8800e803b08ac00e801909420f3c1e58067021500760158435003a01049638ef080830074040822d00823f7c74088eb1eb1010621a80412559007600e8435005620ea00ec01d045a02041e687bb00ca3db472782cb1ed501961168065086a233a040c435058d019611680418b8a025200ec435005622ac28a848104b6055400b801d045a023c3eb85c511d63ac2015c4350102006403283bf0df2010405380d302420514015818d0105020603283bf086a020402080a701a604840a2802b03ba020e23280d6810310d437c817d00ca0efc040801302420642040c43511560204881805702522ff444b408180ca45fc0694065824210d45f680650102020c0208107014d020609488ab03ae002c07c808680cb006425083cf0796019c008404b803200f6250810a80530b64177800e803b00a401a803d013604e400c84a907a60074040834b012d00f61a48096805300a4880809a80531284040834d012d005e0148017007a0d240514017802e003c0258085068e00a2025c029002e003c25580bb065e027200bc029014612dc1a58084801f022400780170096037c250834d0131012e880801780ca034c044800f0096005c089810f22fe0fac96a838d077a033411489330ada053c331406581a6003c06a8113021e45fc1f5838f077e0292024cf67170a3f7200bc0ab001f003c00b87e51265005e00789330f0a044a007c00f002e1284067808922020d3402440178226043c1d9800f0032044c08785d9002e02dc05483d900ca11dc00e811680cb006405484a7001e02e4314864503a2043c2ec8017016e02bc2e280650f621f842ad85f725410196089801904fe019408b40af80323fb2054c00f0c8a07440578019021e17640d180a909523fb2054c0cf022e0d5405440af801e033c2c880a8801f003c0878113076602241fb800f165e044c08780d322fe0fac1c0838f077e039c05880a5822a0552032c4ad003a0f4a007c00f014a128404491010a36126c0598381015e039c513834d1665003e24d80a507ea2c8c32290790112269c007844f00ca048c31c84f6814b12841fa80a516560224880834d144902960b2808909420084880834d144501ce069917f2206040a00fc7490f3e2da200ec0c7094a007400f4043895a02ec85a401d803a01cc2ef401d81a616f400e80a50ace02d406980c300e6039429181a70456010c0818b210e3a45aa052c0d30b7a04bc1c680b501a20eb40a290c10672029205ac1b922d62fb408140a581a6)) (q (ReplayFast.packedGroup 6 0x15b40068003000a008c0258021009e32e4019876b0eea40243848d4500da01540048db500720074163400380ea0244008859100061284040400d802a01d40ac805301060014011804b004200a40278cb900661dac3ba876f20121c24827821900da1364004800f0b32022c0c980488017001c00a822f00020184005808300ca008425085c68017018401a8001000e01d41168015045e014c322800b007a008c015804b004200a40278cb900662aac03880dd0ed6489c36d90090ec2086410b809d0a5e18b4021400b80c206ac000400780020eb4030812d0942001a001c0930ccd000602980030002006c009800b001a001400b822f002a012c0118021071232e4027876b2012086426d807d0f390036009800b0006000400d84a10076005c11780150022071400640138006006c00b822f002a004c04c4017875a000a009c001007601040e282908003000c5188045000a006402980290002002c1188037004600942a480210cbe013c0258389197249243b587750ee200b480487090f7a123410b821900da00fc26d862d253a1e743fa88c30b22005c06d4001808a00ec0018053000208b40118025131a10c468d805507160422000c035003201140004011804e004c00f803106ae0042022c03b008e016401dc097000701840288057045e00ec14880051312009400180768077015c115808900762cd421f805f00e500ee01d822b00d601ec02e8067011e08bc40f8045010a0134046405780ca1284028806100ae2b1403c801506d20f9403e407980c200d4118820d02522aac4c48a951586073c91391cf233d015e05e805180a208bc03c405180c201942508057013e2b14028801502d201f624d804880a3018401a80f500a2049c1188087041a2aac0388989152a01f455d409f80ca01840748948813b2be426e818e809300a4010868f0091026602583890131026e002804b0bb6008a04cc02900421a4457c84dd0f39003e002804b007236d4011400381a6000c007405181a60144007409787de003a00ec01d01a50116022800e812b0acc1854001800214f2049c2b309e102461598134811f1bf4069408d8bc2034a045c2b30af102264f780d2810f415c0694085848a034a041c2b3130101fe15987fe80f702fc069406f85664ba2035c211001d01a6159814080cf034c6ab800e80bf0a5c007405d840e003a02dc24301a501560008f44809700047a1404980023d2a01ec00119ad00ee102800e80730004753403180023d62015c0011c8d00a60008f4e804f0004795402380023c8a010c0011ea1007e0008e4e802700047b3401180023dc2006c10d003e0a42004c027007d001e15992c28007008400484a102322482000c001000e0f3c008801901a60fac0be8038800300a40fb800100460eb2000c00700b600a40fb801304620004433826b00560034001807f013e0c94310824e802700a40fb802280030004002805b056607dc345801303fa328c3978e7f1cfa39e4805806e800f00c46028001000a00a40fb8015000e39847178e83009639f432582c4806307dc1188001000a016c39d90a90081002639d891e80030004004816900310026000801900120f3c06983eb02fa01a2004c1f70462000400c84a10052006c015851d00123824433827104690026000803100b60acc00881fb0e5e402c39a870f0e0e1cb43bb8008805707dc014803c8013328c0188c091db63b642849214800f101402d4001800200c402d82b3005207dc003822d002a00aa003c0010062016c159802903ee08c4345800b04021cb4399872f201e1d2c3ae900b0076328c0248fbd1f5a3f7c16d80850292134c003800914da0c6c14a84d905e20c748fd808d04ca08f4033403b8062016c15981f70d160804397900b0e6a1c1c39687770002328c7ef92151fad00ae0ac82010e661d746518fbd1f5a3e0c7ee8fe305e6032a000c02903ee0004011c015007900060fb823101a609943ec802b17da016c00080290046000c03f809f14e5000e001811c8047016c1598ca3004600ea015c1f70462002c1d4806a8003016c15981f7005200ac02a8001194600547ef40018062016c15981f7005200ac01b800b03f61cd4383805500ba01b43b9871917ea000478c405d80ee1da202ac05d00be07dc014802b03ee00c402d82b3006e002c0fd80550e69017e03b814300490176287803100b60acc0fb8029005600dc00581fb0e6a1dcc3f1805d03ee00a40158037045a3c5a02ec03100b60acc0fb8029005600dc00581fb0e5e402c02d82b30b8a318426c8c6c80b7003c01481f700be016c00a805c80bf003c15e81f70a9208c4164800b00522e147d2405d85920af47d440418016017a014c05d01a60084020800f0022002c03d801503ee157c2b380910052020c0c984250ade0c7c812405d808201ec00a808e808301ec00a805d03ee0bbc00882b30232328c041804080bb01ec00a81f7198a022403d822d01a60acc00a828501160a4428981fd0e661ef4043801b0ace024c14f81f10dfa0172049c1f70382175c5c28092811701ec11680d3002a03ec3c3856d13720a7c02e8156811301ec00a81f7198a01ec4c98297053608b4069801503ee0bbc07985490112022c00d89770ace178408c811b049e1354113408b95862aac4c4820f1575022601a856d01d20222043c03501da) (ReplayFast.packedGroup 2 0x6000488084a11049000600c8003000204ec002806f002a08b4890815902aa272c03285670ada026c003812b145e025402d8062800f2a6c034802d110201fa002c3ad00c9000e017800180a60004003822f002a08b403a81590016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28584 : (runProg 6 (evenMask 217) (s28584,get4 s28584 0) p28584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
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
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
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
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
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
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h30 h36 h40 h68 h84 h86 h88 h92 h96 h98 h102 h104 h106 h108
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28584 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4008 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z888 u20 20),Z5055,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2083,Z5870,Z2083,Z2083⟩,⟨(R Z2989 u42 42),(R Z6686 u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z226 65),Z4400,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5327 u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2372 u38 38),(R Z6084 u108 108),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3166 127),(R (R Z6846 u68 68) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z488,Z4747,Z488,Z488⟩,⟨(R Z1390 u92 92),Z5519,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2541,Z6224,Z2541,Z2541⟩,⟨Z3352,(R Z7072 u98 98),Z3352,Z3352⟩⟩,⟨⟨Z689,(R Z4938 u86 86),Z689,Z689⟩,⟨Z1765,Z5683,Z1765,Z1765⟩,⟨(R u113 Z2738 113),(R (R Z6474 u92 92) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3670,(R Z7342 u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4082 u36 36),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z950 84),(R Z5104 u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u106 Z2172 106),(R Z5964 u68 68),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3010 106),Z6712,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4516 u36 36) u96 96),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1273,(R Z5355 u86 86),Z1273,Z1273⟩,⟨(R u102 Z2388 102),(R Z6121 u92 92),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R Z3226 u94 94),Z6899,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4797 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1467,(R Z5550 u36 36),Z1467,Z1467⟩,⟨(R u113 Z2576 113),(R Z6276 u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3445,Z7173,Z3445,Z3445⟩⟩,⟨⟨(R u15 Z739 15),Z4967,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1817,(R Z5730 u96 96),Z1817,Z1817⟩,⟨(R u102 Z2791 102),(R Z6546 u98 98),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3732,Z7486,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4146 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1063,Z5135,Z1063,Z1063⟩,⟨(R Z2236 u108 108),(R Z6008 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3063 127),(R Z6746 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4626,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u30 Z1295 30),(R (R Z5379 u36 36) u86 86),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2454,Z6162,Z2454,Z2454⟩,⟨(R u127 Z3257 127),(R Z6934 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z578,(R (R Z4849 u36 36) u96 96),Z578,Z578⟩,⟨(R u30 Z1510 30),(R Z5587 u96 96),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u113 Z2634 113),Z6319,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,Z7226,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z757 79),Z4989,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1905 102),(R Z5774 u36 36),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2859,(R Z6568 u98 98),Z2859,Z2859⟩,⟨Z3794,(R (R Z7655 u92 92) u108 108),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4272 u86 86) u96 96),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1095,(R Z5156 u36 36),Z1095,Z1095⟩,⟨Z2314,Z6032,Z2314,Z2314⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R Z6808 u68 68) u98 98),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z437 65),Z4708,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1324,(R Z5414 u86 86),Z1324,Z1324⟩,⟨(R u49 Z2524 49),(R Z6196 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3292 127),(R Z7027 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4892,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5630,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2684,Z6416,Z2684,Z2684⟩,⟨Z3614,(R Z7278 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z791 79),(R Z5018 u36 36),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u40 Z1983 40),Z5826,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u49 Z2932 49),(R Z6654 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3860,(R Z7767 u98 98),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4038,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z906 84),(R Z5075 u86 86),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z2104 u42 42),(R Z5915 u98 98),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2995,Z6692,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z238 65),Z4423,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1241,(R Z5336 u86 86),Z1241,Z1241⟩,⟨(R u102 Z2376 102),Z6094,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3185,(R (R Z6869 u68 68) u108 108),Z3185,Z3185⟩⟩,⟨⟨(R u106 Z495 106),(R Z4752 u86 86),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1397,(R (R Z5532 u36 36) u96 96),Z1397,Z1397⟩,⟨(R u49 Z2545 49),Z6231,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3359,Z7106,Z3359,Z3359⟩⟩,⟨⟨Z704,(R (R Z4942 u36 36) u86 86),Z704,Z704⟩,⟨(R Z1789 u36 36),Z5707,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2745 113),(R Z6482 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3692,(R Z7389 u108 108),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,Z5111,Z969,Z969⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z5972 u68 68),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3024 63),(R Z6716 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4548 u96 96),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1282,(R Z5362 u86 86),Z1282,Z1282⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6132 u98 98),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3235 63),(R Z6907 u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4818,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1496 u94 94),Z5564,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2596 49),Z6286,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3465,Z7185,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z744 79),Z4973,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),(R Z5747 u96 96),(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨(R u63 Z2814 63),(R (R Z6552 u98 98) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3745,(R Z7575 u92 92),Z3745,Z3745⟩⟩⟩,⟨⟨⟨Z88,Z4172,Z88,Z88⟩,⟨(R Z1071 u86 86),(R Z5140 u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2241,(R Z6016 u68 68),Z2241,Z2241⟩,⟨Z3086,(R (R Z6754 u68 68) u98 98),Z3086,Z3086⟩⟩,⟨⟨Z354,Z4638,Z354,Z354⟩,⟨(R u30 Z1299 30),(R Z5394 u86 86),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6168,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3261 127),Z6944,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z585,(R Z4857 u96 96),Z585,Z585⟩,⟨(R u30 Z1514 30),(R Z5602 u96 96),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2647,(R Z6332 u108 108),Z2647,Z2647⟩,⟨Z3543,(R (R Z7233 u92 92) u108 108),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z761 15),Z5000,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1923,(R Z5779 u36 36),Z1923,Z1923⟩,⟨Z2886,Z6590,Z2886,Z2886⟩,⟨Z3810,(R (R Z7679 u92 92) u108 108),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4294 u86 86),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1154 u24 24),Z5169,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2342,Z6038,Z2342,Z2342⟩,⟨Z3124,(R (R (R Z6819 u68 68) u92 92) u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z447 65),Z4720,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5431,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u113 Z2528 113),Z6203,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3298 127),Z7036,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4902,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5652,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2691 84),Z6436,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3620,(R Z7286 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5032,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2025 u104 104),Z5833,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2947 113),Z6664,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3866,(R Z7809 u108 108),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4068,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,(R Z5080 u86 86),Z935,Z935⟩,⟨(R u106 Z2110 106),(R Z5954 u68 68),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3002,Z6700,Z3002,Z3002⟩⟩,⟨⟨Z261,(R Z4470 u96 96),Z261,Z261⟩,⟨Z1257,(R Z5340 u86 86),Z1257,Z1257⟩,⟨(R u106 Z2380 106),Z6102,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u30 Z3195 30),(R (R Z6877 u68 68) u108 108),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u106 Z500 106),Z4764,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1404,(R Z5540 u96 96),Z1404,Z1404⟩,⟨(R u49 Z2549 49),Z6242,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3380,(R Z7116 u92 92),Z3380,Z3380⟩⟩,⟨⟨Z712,(R Z4949 u86 86),Z712,Z712⟩,⟨Z1799,(R (R Z5713 u36 36) u96 96),Z1799,Z1799⟩,⟨Z2768,(R Z6490 u92 92),Z2768,Z2768⟩,⟨Z3703,(R (R Z7429 u92 92) u108 108),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4114,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u92 92),(R Z5116 u96 96),(R (R u84 (R Z1020 u68 68) 84) u92 92),(R (R u84 (R Z1020 u68 68) 84) u92 92)⟩,⟨Z2189,(R (R Z5984 u68 68) u92 92),Z2189,Z2189⟩,⟨(R u127 Z3045 127),(R (R Z6726 u68 68) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4565 u36 36),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1287,(R (R Z5369 u86 86) u96 96),Z1287,Z1287⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6146,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),Z6915,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4823,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u30 Z1502 30),Z5574,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u49 Z2609 49),Z6291,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3491,(R Z7192 u98 98),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z748 79),Z4977,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1886,(R Z5751 u96 96),Z1886,Z1886⟩,⟨(R u127 Z2837 127),(R Z6558 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3760,Z7631,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4254 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u30 Z1081 30),(R Z5146 u96 96),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2261,(R Z6022 u68 68),Z2261,Z2261⟩,⟨Z3092,(R (R Z6767 u68 68) u92 92),Z3092,Z3092⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4678,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1303,(R Z5405 u86 86),Z1303,Z1303⟩,⟨(R u49 Z2509 49),Z6176,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3268 63),(R (R Z6977 u92 92) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z4865 u36 36),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u30 Z1518 30),(R Z5607 u96 96),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6343,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3559,(R Z7237 u92 92),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z765 15),(R Z5008 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1970 102),(R Z5784 u36 36),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u88 Z2900 88),Z6600,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3826,(R Z7684 u92 92),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4310 u86 86),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u88 Z1161 88),Z5187,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2347,(R Z6056 u92 92),Z2347,Z2347⟩,⟨(R u127 Z3151 127),(R (R Z6825 u68 68) u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z455,Z4733,Z455,Z455⟩,⟨Z1341,(R Z5465 u36 36),Z1341,Z1341⟩,⟨(R u113 Z2532 113),(R Z6214 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,(R Z7043 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z657 79),Z4908,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5660 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2700,Z6448,Z2700,Z2700⟩,⟨Z3637,Z7292,Z3637,Z3637⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5045,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z2038 40),Z5837,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u113 Z2956 113),Z6672,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3881,(R Z7846 u108 108),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4076,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z940 u20 20),(R Z5085 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u106 Z2119 106),(R Z5959 u68 68),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3006,Z6706,Z3006,Z3006⟩⟩,⟨⟨(R Z272 u38 38),Z4500,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1264,(R Z5349 u86 86),Z1264,Z1264⟩,⟨Z2384,Z6110,Z2384,Z2384⟩,⟨Z3214,Z6886,Z3214,Z3214⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4789 u36 36) u86 86),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1413,(R Z5546 u36 36),Z1413,Z1413⟩,⟨(R u113 Z2569 113),(R Z6254 u98 98),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3418,(R Z7135 u98 98),Z3418,Z3418⟩⟩,⟨⟨(R Z720 u94 94),(R Z4955 u96 96),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1812,(R Z5726 u96 96),Z1812,Z1812⟩,⟨(R Z2778 u38 38),(R Z6536 u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3725,(R Z7451 u98 98),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4126 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1038,(R Z5127 u96 96),Z1038,Z1038⟩,⟨Z2214,(R Z5996 u68 68),Z2214,Z2214⟩,⟨(R u127 Z3056 127),(R Z6731 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4576 u36 36),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1291,(R (R Z5374 u36 36) u86 86),Z1291,Z1291⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6156,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),(R Z6927 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z562,(R Z4828 u36 36),Z562,Z562⟩,⟨(R u30 Z1506 30),Z5582,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u113 Z2623 113),(R Z6304 u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3498,Z7200,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z752 79),(R Z4981 u36 36),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1896 u38 38),(R Z5764 u36 36),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2849 127),(R Z6563 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3765,(R (R Z7648 u92 92) u98 98),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4263 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u30 Z1085 30),(R Z5152 u36 36),(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z6027 u68 68),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3099,(R (R Z6783 u68 68) u98 98),Z3099,Z3099⟩⟩,⟨⟨(R u1 Z423 1),Z4692,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u30 Z1307 30),(R Z5409 u86 86),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R u49 Z2514 49),(R Z6186 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3272 63),(R Z6992 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),Z4881,(R (R (R Z617 u68 68) u92 92) u108 108),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5614 u36 36),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2678,(R Z6402 u92 92),Z2678,Z2678⟩,⟨Z3575,(R Z7255 u98 98),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z785 79),(R Z5013 u36 36),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z5788 u36 36),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u49 Z2920 49),Z6620,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3847,(R (R Z7759 u98 98) u108 108),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4366,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1181,(R Z5313 u86 86),Z1181,Z1181⟩,⟨Z2358,Z6068,Z2358,Z2358⟩,⟨(R u127 Z3162 127),(R (R Z6839 u68 68) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4739,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1382,(R Z5510 u96 96),Z1382,Z1382⟩,⟨(R u113 Z2536 113),Z6219,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3325,(R Z7056 u92 92),Z3325,Z3325⟩⟩,⟨⟨Z669,Z4917,Z669,Z669⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5668 u36 36),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2727 113),(R Z6460 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3647,(R (R Z7333 u92 92) u98 98),Z3647,Z3647⟩⟩,⟨⟨Z882,Z5051,Z882,Z882⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),Z5857,(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨Z2966,(R Z6680 u108 108),Z2966,Z2966⟩,(R Z3934 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4012 u36 36),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z889,Z5056,Z889,Z889⟩,⟨Z2095,Z5871,Z2095,Z2095⟩,⟨(R Z2990 u42 42),(R Z6687 u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z227 65),Z4408,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5328 u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6088,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3175,(R (R Z6847 u68 68) u98 98),Z3175,Z3175⟩⟩,⟨⟨(R u106 Z489 106),Z4748,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1392 u92 92),(R Z5521 u96 96),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2542 49),Z6226,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3353,(R Z7077 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u30 Z690 30),(R Z4939 u86 86),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1783,Z5693,Z1783,Z1783⟩,⟨(R u113 Z2739 113),(R (R Z6475 u92 92) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3689,(R Z7360 u98 98),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4084 u36 36),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z951 84),(R Z5105 u36 36),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u106 Z2181 106),(R Z5966 u68 68),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u106 Z3011 106),(R Z6713 u68 68),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4524 u96 96),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1274,(R Z5359 u86 86),Z1274,Z1274⟩,⟨(R u102 Z2389 102),(R Z6122 u92 92),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R Z3227 u94 94),Z6901,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z519 15),Z4813,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1490,Z5560,Z1490,Z1490⟩,⟨(R Z2593 u98 98),Z6280,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3460,(R Z7176 u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z741 15),(R Z4968 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5738 u96 96),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u102 Z2793 102),(R Z6548 u98 98),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3733,Z7488,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4148 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1064,Z5136,Z1064,Z1064⟩,⟨(R Z2237 u108 108),(R (R Z6010 u68 68) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3068,(R Z6747 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z346 79),Z4628,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1296,(R (R Z5380 u36 36) u86 86),Z1296,Z1296⟩,⟨(R u40 Z2465 40),Z6164,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3258 127),(R Z6936 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z579,(R Z4851 u96 96),Z579,Z579⟩,⟨(R u30 Z1511 30),Z5596,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u113 Z2635 113),Z6326,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3521,(R (R Z7228 u92 92) u98 98),Z3521,Z3521⟩⟩,⟨⟨Z758,Z4990,Z758,Z758⟩,⟨(R u102 Z1906 102),(R Z5775 u36 36),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u40 Z2865 40),Z6580,(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3797,(R (R Z7662 u92 92) u108 108),Z3797,Z3797⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4274 u36 36) u86 86),Z146,Z146⟩,⟨(R u30 Z1096 30),Z5166,(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨Z2317,Z6034,Z2317,Z2317⟩,⟨(R (R Z3121 u92 92) u108 108),(R (R Z6813 u68 68) u108 108),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z440 65),Z4710,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1334,(R Z5415 u86 86),Z1334,Z1334⟩,⟨(R u113 Z2525 113),Z6198,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3293 127),(R Z7029 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4899,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5647,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u84 Z2686 84),Z6428,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3616,(R Z7283 u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z793 79),(R Z5019 u36 36),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2015,Z5827,Z2015,Z2015⟩,⟨(R u113 Z2940 113),(R Z6656 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3861,(R Z7768 u98 98),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4050,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z915 u86 86),(R Z5076 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z2105 u42 42),Z5930,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z2997 106),Z6695,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4428 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1247,(R Z5337 u86 86),Z1247,Z1247⟩,⟨Z2377,Z6095,Z2377,Z2377⟩,⟨Z3188,(R (R Z6874 u68 68) u108 108),Z3188,Z3188⟩⟩,⟨⟨Z497,Z4754,Z497,Z497⟩,⟨Z1398,(R Z5534 u96 96),Z1398,Z1398⟩,⟨(R u49 Z2546 49),Z6232,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3372,(R (R Z7108 u92 92) u98 98),Z3372,Z3372⟩⟩,⟨⟨Z706,(R Z4944 u86 86),Z706,Z706⟩,⟨Z1796,(R (R Z5709 u36 36) u96 96),Z1796,Z1796⟩,⟨Z2750,(R Z6484 u92 92),Z2750,Z2750⟩,⟨Z3696,(R Z7390 u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4104,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z997 84) 88),Z5112,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z5978 u68 68),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u63 Z3025 63),(R Z6718 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4550 u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1283,(R (R (R Z5363 u36 36) u86 86) u96 96),Z1283,Z1283⟩,⟨(R u106 Z2393 106),Z6136,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3244 63),Z6908,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4820,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1497 u94 94),Z5565,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2597 49),Z6287,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3467,Z7186,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z745 79),Z4974,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R Z5748 u96 96),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨(R u63 Z2815 63),(R Z6554 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3746,(R Z7577 u92 92),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4176,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1072 u86 86),(R Z5143 u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2248,(R Z6018 u68 68),Z2248,Z2248⟩,⟨Z3087,(R Z6756 u68 68),Z3087,Z3087⟩⟩,⟨⟨(R u40 Z366 40),Z4644,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u30 Z1300 30),(R Z5395 u86 86),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R Z2503 u108 108),Z6170,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3263 127),Z6945,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z588,(R Z4860 u36 36),Z588,Z588⟩,⟨(R u30 Z1515 30),(R Z5604 u96 96),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2652,Z6336,Z2652,Z2652⟩,⟨Z3553,(R Z7234 u92 92),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z762 15),Z5001,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1958 102),(R Z5781 u36 36),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u88 Z2889 88),Z6592,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3813,(R (R Z7680 u92 92) u108 108),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4298 u86 86),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u88 Z1156 88),Z5178,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2343,Z6040,Z2343,Z2343⟩,⟨(R u63 Z3127 63),(R (R Z6820 u68 68) u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4721,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1338 u92 92),(R Z5432 u96 96),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u113 Z2529 113),Z6204,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R Z3316 u96 96),Z7038,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z647 79),Z4903,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5653 u36 36) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u84 Z2692 84),Z6438,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3632,Z7288,Z3632,Z3632⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5033,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2027 u104 104),Z5834,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2952 113),Z6666,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3868,(R Z7843 u108 108),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4070,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,(R Z5082 u86 86),Z936,Z936⟩,⟨(R u106 Z2112 106),(R Z5955 u68 68),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3003 106),Z6702,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z268,(R Z4476 u36 36),Z268,Z268⟩,⟨Z1259,(R (R Z5341 u86 86) u96 96),Z1259,Z1259⟩,⟨(R u106 Z2381 106),Z6104,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u30 Z3196 30),(R Z6883 u68 68),(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u106 Z501 106),Z4765,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1406,(R Z5541 u96 96),Z1406,Z1406⟩,⟨(R u49 Z2550 49),Z6244,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3412,(R Z7117 u92 92),Z3412,Z3412⟩⟩,⟨⟨Z715,(R Z4950 u86 86),Z715,Z715⟩,⟨Z1800,(R (R Z5714 u36 36) u96 96),Z1800,Z1800⟩,⟨(R Z2774 u38 38),(R Z6491 u92 92),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3719,(R Z7432 u92 92),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4116,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R Z5117 u36 36),Z1023,Z1023⟩,⟨Z2191,(R (R Z5990 u68 68) u98 98),Z2191,Z2191⟩,⟨(R u127 Z3049 127),(R Z6728 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4568 u36 36),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1288,(R (R Z5370 u86 86) u96 96),Z1288,Z1288⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6148,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),Z6916,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4824,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u30 Z1503 30),Z5576,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u49 Z2610 49),Z6292,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3493,(R Z7197 u108 108),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z749 79),Z4978,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1892 u38 38),(R Z5752 u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2840 127),(R Z6559 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3762,(R (R Z7643 u92 92) u98 98),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4258 u86 86),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1082,(R Z5147 u96 96),Z1082,Z1082⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6023 u68 68),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3093,(R (R Z6774 u68 68) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z406,Z4680,Z406,Z406⟩,⟨Z1304,(R Z5406 u86 86),Z1304,Z1304⟩,⟨(R u49 Z2511 49),Z6182,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),(R Z6979 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4866 u36 36),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u30 Z1519 30),(R Z5609 u36 36),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6344,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3560,(R Z7249 u98 98),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z766 15),(R Z5009 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),(R Z5785 u36 36),(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R u88 Z2903 88),(R Z6610 u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3832,(R Z7685 u92 92),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z194,Z4322,Z194,Z194⟩,⟨(R u88 Z1162 88),Z5188,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2348,(R Z6062 u98 98),Z2348,Z2348⟩,⟨(R u127 Z3152 127),(R (R Z6826 u68 68) u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z459,(R Z4735 u86 86),Z459,Z459⟩,⟨Z1343,(R Z5469 u36 36),Z1343,Z1343⟩,⟨(R u113 Z2533 113),(R Z6215 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3321,(R Z7048 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z658 79),(R Z4910 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5661 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2706 49),(R (R Z6454 u92 92) u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3639,(R Z7295 u92 92),Z3639,Z3639⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5047,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z2039 40),Z5853,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2958 113),(R Z6676 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3883,Z7850,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4078 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z941 u20 20),(R Z5086 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2135,(R Z5960 u68 68),Z2135,Z2135⟩,⟨(R u106 Z3007 106),Z6707,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z275,Z4506,Z275,Z275⟩,⟨Z1265,(R Z5350 u86 86),Z1265,Z1265⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6112,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3220,(R Z6889 u92 92),Z3220,Z3220⟩⟩,⟨⟨(R u106 Z505 106),(R Z4791 u86 86),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1418 u20 20),(R Z5547 u36 36),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2571 113),(R Z6256 u98 98),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3420,(R Z7136 u98 98),Z3420,Z3420⟩⟩,⟨⟨(R Z721 u94 94),(R Z4956 u36 36),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1813,(R Z5727 u96 96),Z1813,Z1813⟩,⟨Z2781,(R Z6538 u98 98),Z2781,Z2781⟩,⟨Z3726,(R Z7479 u108 108),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4127 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1039,(R Z5128 u36 36),Z1039,Z1039⟩,⟨Z2229,(R Z5999 u68 68),Z2229,Z2229⟩,⟨(R u127 Z3057 127),(R Z6733 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4580 u36 36),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1292,(R (R Z5376 u36 36) u86 86),Z1292,Z1292⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6158,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),Z6929,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z565,Z4834,Z565,Z565⟩,⟨(R u30 Z1507 30),Z5584,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u113 Z2624 113),(R Z6310 u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3500,Z7201,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z753 79),Z4983,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1899 102),(R Z5765 u36 36),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2850 127),(R Z6564 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3767,(R (R Z7649 u92 92) u98 98),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4266 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1086,(R Z5153 u36 36),Z1086,Z1086⟩,⟨Z2300,(R Z6028 u68 68),Z2300,Z2300⟩,⟨Z3108,(R (R Z6788 u68 68) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u1 Z424 1),Z4694,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1308,(R Z5411 u86 86),Z1308,Z1308⟩,⟨(R u49 Z2515 49),(R Z6188 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3273 63),(R Z6998 u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z618,Z4882,Z618,Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5615 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u84 Z2680 84),(R Z6404 u92 92),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3578,(R Z7256 u98 98),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z786 79),(R Z5015 u36 36),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),Z5823,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R u49 Z2921 49),Z6623,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3848,(R (R Z7760 u98 98) u108 108),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4374,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5314 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2364,Z6078,Z2364,Z2364⟩,⟨(R u127 Z3163 127),(R (R Z6840 u68 68) u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4740 u96 96),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1383,(R Z5511 u36 36),Z1383,Z1383⟩,⟨(R u113 Z2537 113),Z6220,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3326,Z7066,Z3326,Z3326⟩⟩,⟨⟨Z671,Z4918,Z671,Z671⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5669 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2731 113),(R Z6464 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3649,(R (R Z7338 u92 92) u108 108),Z3649,Z3649⟩⟩,⟨⟨(R Z885 u20 20),Z5052,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),Z5864,(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨Z2978,(R Z6682 u108 108),Z2978,Z2978⟩,(R Z3986 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4018,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z904 84),(R Z5073 u86 86),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2096,Z5890,Z2096,Z2096⟩,⟨Z2992,(R Z6688 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z232 65),Z4420,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1235,(R (R Z5329 u86 86) u96 96),Z1235,Z1235⟩,⟨(R (R Z2374 u38 38) u42 42),Z6090,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3177,(R (R Z6851 u68 68) u108 108),Z3177,Z3177⟩⟩,⟨⟨Z491,Z4749,Z491,Z491⟩,⟨Z1393,(R Z5522 u36 36),Z1393,Z1393⟩,⟨(R u49 Z2543 49),Z6227,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3355,Z7080,Z3355,Z3355⟩⟩,⟨⟨(R u30 Z691 30),(R Z4940 u86 86),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R Z1787 u36 36),Z5701,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2743 113),(R (R Z6476 u92 92) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3690,(R Z7365 u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4092,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z952 84),Z5107,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z5968 u68 68),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨Z3013,(R Z6714 u68 68),Z3013,Z3013⟩⟩,⟨⟨(R u102 Z291 102),(R Z4540 u96 96),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1277,(R Z5360 u86 86),Z1277,Z1277⟩,⟨Z2390,(R Z6124 u92 92),Z2390,Z2390⟩,⟨(R Z3228 u94 94),Z6902,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4815 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1494 u94 94),Z5562,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2594,Z6282,Z2594,Z2594⟩,⟨Z3462,Z7180,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z742 79),(R Z4969 u36 36),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R Z5743 u96 96),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨(R u102 Z2796 102),(R (R Z6550 u98 98) u108 108),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3735,(R (R Z7568 u92 92) u98 98),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4152 u36 36),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1065,Z5137,Z1065,Z1065⟩,⟨(R Z2238 u108 108),(R (R Z6012 u68 68) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3071,(R Z6749 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z349,Z4634,Z349,Z349⟩,⟨Z1297,(R (R Z5381 u36 36) u86 86),Z1297,Z1297⟩,⟨Z2477,Z6166,Z2477,Z2477⟩,⟨(R u127 Z3259 127),(R Z6941 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z580,(R Z4855 u96 96),Z580,Z580⟩,⟨(R u30 Z1512 30),(R (R Z5598 u36 36) u96 96),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u113 Z2636 113),Z6328,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3536,(R Z7229 u92 92),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z759 15),(R Z4991 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1911,(R Z5776 u36 36),Z1911,Z1911⟩,⟨(R u40 Z2871 40),(R Z6584 u108 108),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3799,(R (R Z7673 u92 92) u108 108),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4276 u36 36) u86 86),Z152,Z152⟩,⟨Z1129,Z5167,Z1129,Z1129⟩,⟨Z2318,Z6035,Z2318,Z2318⟩,⟨(R (R Z3122 u92 92) u108 108),(R Z6816 u68 68),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z441 65),Z4714,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1335 u92 92) u94 94),(R Z5416 u86 86),(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨(R u113 Z2526 113),Z6200,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3295 127),Z7034,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z643,Z4900,Z643,Z643⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5648,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u84 Z2688 84),(R Z6430 u108 108),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3618,(R Z7284 u108 108),Z3618,Z3618⟩⟩,⟨⟨(R Z810 u96 96),(R Z5020 u36 36),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z2016,Z5828,Z2016,Z2016⟩,⟨(R u113 Z2943 113),Z6662,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3863,(R Z7788 u108 108),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4058 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R (R Z5077 u86 86) u96 96),Z917,Z917⟩,⟨(R Z2107 u42 42),(R Z5935 u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2998,Z6696,Z2998,Z2998⟩⟩,⟨⟨Z244,(R Z4432 u36 36),Z244,Z244⟩,⟨Z1254,(R Z5338 u86 86),Z1254,Z1254⟩,⟨Z2378,Z6098,Z2378,Z2378⟩,⟨Z3191,(R (R Z6875 u68 68) u108 108),Z3191,Z3191⟩⟩,⟨⟨(R u106 Z498 106),(R Z4758 u36 36),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1400,(R Z5538 u96 96),Z1400,Z1400⟩,⟨(R u49 Z2547 49),Z6234,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3375,(R Z7110 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z708,(R Z4946 u86 86),Z708,Z708⟩,⟨Z1797,(R (R Z5711 u36 36) u96 96),Z1797,Z1797⟩,⟨Z2753,(R Z6486 u92 92),Z2753,Z2753⟩,⟨Z3697,Z7397,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4106,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5113,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z5980 u68 68),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u63 Z3036 63),(R (R Z6719 u68 68) u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4552 u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1285,(R (R Z5365 u86 86) u96 96),Z1285,Z1285⟩,⟨(R u102 Z2394 102),Z6139,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3247 63),(R Z6912 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4821,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1499,Z5572,Z1499,Z1499⟩,⟨(R u49 Z2598 49),Z6288,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3488,Z7187,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z746 79),Z4975,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R Z5749 u96 96),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨(R u63 Z2826 63),(R Z6555 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3756,(R Z7595 u98 98),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4186,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1074 u86 86),(R Z5144 u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2249,(R Z6019 u68 68),Z2249,Z2249⟩,⟨Z3088,(R (R Z6759 u68 68) u108 108),Z3088,Z3088⟩⟩,⟨⟨(R u88 Z382 88),Z4674,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u30 Z1301 30),(R Z5396 u86 86),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨(R Z2504 u104 104),Z6172,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3265 63),Z6969,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z590,(R Z4862 u36 36),Z590,Z590⟩,⟨(R u30 Z1516 30),(R Z5605 u96 96),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R Z2668 u36 36),Z6338,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3555,(R Z7235 u92 92),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5002 u36 36) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1959 102),(R Z5782 u36 36),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u88 Z2892 88),Z6596,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3817,(R (R Z7681 u92 92) u108 108),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4300 u86 86),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u88 Z1158 88),Z5179,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2344,Z6050,Z2344,Z2344⟩,⟨(R u63 Z3136 63),(R (R Z6821 u68 68) u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4731,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1339 u94 94),(R Z5443 u96 96),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u113 Z2530 113),Z6210,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,Z7040,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z648 79),(R Z4905 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5655 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u84 Z2693 84),Z6440,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3633,Z7290,Z3633,Z3633⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5034,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2028 u104 104),Z5835,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2953 113),Z6670,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3875,(R Z7844 u108 108),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4072,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z937,(R Z5083 u86 86),Z937,Z937⟩,⟨(R u106 Z2113 106),(R Z5956 u68 68),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3004,Z6703,Z3004,Z3004⟩⟩,⟨⟨(R Z269 u38 38),Z4490,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1260,(R (R Z5342 u36 36) u86 86),Z1260,Z1260⟩,⟨(R u102 Z2382 102),Z6106,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u30 Z3197 30),Z6884,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨Z502,(R Z4785 u86 86),Z502,Z502⟩,⟨Z1407,(R Z5543 u36 36),Z1407,Z1407⟩,⟨(R u49 Z2551 49),(R Z6246 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3413,(R (R Z7132 u98 98) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R Z718 u94 94),(R Z4951 u86 86),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1808,(R (R Z5715 u36 36) u96 96),Z1808,Z1808⟩,⟨Z2775,(R Z6492 u92 92),Z2775,Z2775⟩,⟨Z3722,(R Z7433 u92 92),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4120,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1025,Z5125,Z1025,Z1025⟩,⟨Z2198,(R (R Z5991 u68 68) u98 98),Z2198,Z2198⟩,⟨(R u127 Z3050 127),(R Z6729 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4570 u36 36),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u30 Z1289 30),(R (R Z5371 u86 86) u96 96),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6150 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),Z6917,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4825,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u30 Z1504 30),Z5580,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u113 Z2621 113),Z6298,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3495,Z7198,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z750 79),Z4979,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1893 u38 38),(R Z5762 u36 36),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2846 127),(R Z6560 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3763,(R (R Z7644 u92 92) u98 98),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4259 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1083,(R Z5149 u36 36),Z1083,Z1083⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6024 u68 68),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3094,(R Z6777 u68 68),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z414 1),Z4686,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1305 30),(R Z5407 u86 86),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u49 Z2512 49),Z6184,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3270 63),(R Z6980 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),(R Z4867 u36 36),(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨(R u30 Z1520 30),(R Z5611 u36 36),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6347,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3561,(R (R Z7252 u98 98) u108 108),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z767 15),(R Z5010 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),(R Z5786 u36 36),(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨(R Z2906 u104 104),(R Z6612 u108 108),(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3842,(R (R Z7736 u98 98) u108 108),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4326 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1167,Z5189,Z1167,Z1167⟩,⟨Z2351,(R Z6063 u98 98),Z2351,Z2351⟩,⟨(R u127 Z3153 127),(R (R Z6827 u68 68) u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z471,Z4737,Z471,Z471⟩,⟨Z1364,(R Z5471 u36 36),Z1364,Z1364⟩,⟨(R u113 Z2534 113),(R Z6216 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3322,Z7051,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z659 79),(R Z4911 u36 36),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5662 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2707 49),(R (R Z6455 u92 92) u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3641,Z7305,Z3641,Z3641⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5049,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z2040 40),Z5855,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2961,(R Z6678 u108 108),Z2961,Z2961⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4080 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z948 84),(R Z5087 u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u106 Z2168 106),(R Z5962 u68 68),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3008 106),Z6708,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u102 Z277 102),Z4508,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1267,(R (R Z5352 u86 86) u96 96),Z1267,Z1267⟩,⟨(R u106 Z2386 106),Z6118,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3224,(R Z6891 u98 98),Z3224,Z3224⟩⟩,⟨⟨Z506,(R Z4795 u86 86),Z506,Z506⟩,⟨Z1447,(R Z5548 u36 36),Z1447,Z1447⟩,⟨(R u113 Z2572 113),Z6260,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3434,(R Z7165 u108 108),Z3434,Z3434⟩⟩,⟨⟨(R Z722 u94 94),Z4964,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1814,(R Z5728 u96 96),Z1814,Z1814⟩,⟨(R u102 Z2782 102),(R Z6539 u98 98),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3727,(R Z7481 u108 108),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4134,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1046,Z5130,Z1046,Z1046⟩,⟨Z2230,(R Z6006 u68 68),Z2230,Z2230⟩,⟨(R u127 Z3061 127),(R (R Z6736 u68 68) u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4584 u36 36),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u30 Z1293 30),(R (R Z5377 u36 36) u86 86),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6159,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),Z6930,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z567,Z4836,Z567,Z567⟩,⟨(R u30 Z1508 30),Z5585,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u113 Z2632 113),(R Z6312 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3503,(R Z7215 u92 92),Z3503,Z3503⟩⟩,⟨⟨(R u79 Z754 79),Z4987,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1900 102),(R Z5766 u36 36),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2852 127),(R Z6566 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3773,(R (R Z7650 u92 92) u98 98),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4267 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u30 Z1093 30),(R Z5154 u36 36),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2301,Z6030,Z2301,Z2301⟩,⟨(R Z3118 u108 108),(R Z6791 u68 68),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z426 1),Z4696,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1322,(R Z5412 u86 86),Z1322,Z1322⟩,⟨(R u49 Z2518 49),(R Z6194 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3274 63),(R Z6999 u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4890,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5616 u36 36),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u84 Z2682 84),(R Z6410 u98 98),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3585,(R Z7260 u108 108),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z788 79),(R Z5016 u36 36),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1977,Z5824,Z1977,Z1977⟩,⟨(R u49 Z2926 49),Z6627,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3854,(R (R Z7761 u98 98) u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4378 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5315 u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6079,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3164 127),(R (R (R Z6843 u68 68) u98 98) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4741 u36 36),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1388 u92 92),Z5517,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2538 113),Z6222,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3327,Z7067,Z3327,Z3327⟩⟩,⟨⟨Z680,Z4919,Z680,Z680⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5670 u36 36),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2732 113),(R Z6470 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3661,(R Z7340 u92 92),Z3661,Z3661⟩⟩,⟨⟨(R Z886 u20 20),Z5053,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),Z5868,(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R Z2986 u42 42),(R Z6683 u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4034,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z905 84),(R Z5074 u86 86),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2102,(R Z5907 u92 92),Z2102,Z2102⟩,⟨(R u106 Z2994 106),Z6691,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z237 65),Z4422,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1236,(R (R Z5330 u36 36) u86 86),Z1236,Z1236⟩,⟨(R u106 Z2375 106),Z6092,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3182,(R (R Z6858 u68 68) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u106 Z492 106),Z4750,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1395,Z5531,Z1395,Z1395⟩,⟨(R u49 Z2544 49),Z6230,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3357,(R Z7095 u92 92),Z3357,Z3357⟩⟩,⟨⟨Z702,(R (R Z4941 u86 86) u96 96),Z702,Z702⟩,⟨(R Z1788 u36 36),Z5704,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2744 113),(R Z6480 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3691,(R Z7372 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4098,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z961,Z5109,Z961,Z961⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z5970 u68 68),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨Z3018,(R Z6715 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R Z294 u86 86),(R Z4544 u96 96),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1280,(R Z5361 u86 86),Z1280,Z1280⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6130 u98 98),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R Z3229 u94 94),(R Z6905 u92 92),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4816 u36 36),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1495 u94 94),Z5563,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2595 49),Z6284,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3463,(R Z7183 u108 108),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z743 79),Z4971,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),(R Z5746 u96 96),(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨(R Z2801 u86 86),(R (R Z6551 u98 98) u108 108),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3739,(R (R Z7573 u92 92) u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z4168,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R Z1070 u86 86),(R (R Z5138 u36 36) u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2240 u108 108),(R Z6015 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3085,(R (R Z6752 u68 68) u92 92),Z3085,Z3085⟩⟩,⟨⟨Z353,Z4636,Z353,Z353⟩,⟨Z1298,(R Z5393 u86 86),Z1298,Z1298⟩,⟨(R (R Z2501 u104 104) u108 108),Z6167,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3260 127),Z6943,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z581,(R Z4856 u96 96),Z581,Z581⟩,⟨(R u30 Z1513 30),(R Z5600 u96 96),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2645,(R Z6330 u108 108),Z2645,Z2645⟩,⟨Z3542,(R Z7230 u92 92),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z760 15),(R Z4992 u36 36),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1913,(R Z5777 u36 36),Z1913,Z1913⟩,⟨(R Z2881 u24 24),Z6588,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3800,(R (R Z7678 u92 92) u108 108),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4290 u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1153 u24 24),Z5168,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2319,Z6036,Z2319,Z2319⟩,⟨(R (R Z3123 u92 92) u108 108),(R Z6817 u68 68),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z446 65),Z4716,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5417 u86 86),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u113 Z2527 113),Z6202,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3296 127),Z7035,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4901,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1631 u24 24),Z5650,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u84 Z2689 84),(R Z6432 u108 108),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3619,(R Z7285 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5030,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2024 u104 104),Z5831,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2946 113),Z6663,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3864,(R Z7789 u108 108),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4064,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z934,(R (R Z5078 u36 36) u86 86),Z934,Z934⟩,⟨(R Z2108 u42 42),Z5942,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3001 106),Z6699,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z247,Z4464,Z247,Z247⟩,⟨Z1256,(R Z5339 u86 86),Z1256,Z1256⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6099,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3194,(R (R Z6876 u68 68) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z499,Z4760,Z499,Z499⟩,⟨Z1401,(R Z5539 u96 96),Z1401,Z1401⟩,⟨(R u49 Z2548 49),Z6236,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3378,(R Z7115 u92 92),Z3378,Z3378⟩⟩,⟨⟨Z710,(R Z4948 u86 86),Z710,Z710⟩,⟨Z1798,(R (R Z5712 u36 36) u96 96),Z1798,Z1798⟩,⟨Z2757,(R Z6488 u92 92),Z2757,Z2757⟩,⟨Z3701,(R (R Z7424 u92 92) u98 98),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4108,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z5114,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R Z5982 u68 68) u92 92),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R u63 Z3037 63),(R (R Z6721 u68 68) u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4560 u36 36),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1286,(R (R Z5368 u86 86) u96 96),Z1286,Z1286⟩,⟨Z2401,Z6140,Z2401,Z2401⟩,⟨(R u127 Z3248 127),Z6914,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4822,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u30 Z1501 30),Z5573,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u49 Z2607 49),Z6290,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3489,(R Z7190 u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z747 79),Z4976,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1871,(R Z5750 u96 96),Z1871,Z1871⟩,⟨(R u127 Z2834 127),(R Z6556 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3758,(R Z7596 u98 98),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4188,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1075,(R Z5145 u96 96),Z1075,Z1075⟩,⟨Z2252,(R Z6020 u68 68),Z2252,Z2252⟩,⟨Z3091,(R Z6762 u68 68),Z3091,Z3091⟩⟩,⟨⟨(R u88 Z393 88),Z4676,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1302,(R Z5404 u86 86),Z1302,Z1302⟩,⟨(R (R Z2505 u104 104) u108 108),Z6174,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3267 63),(R (R Z6972 u92 92) u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z4864 u36 36),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R u30 Z1517 30),(R Z5606 u96 96),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R Z2669 u20 20),Z6340,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3557,(R Z7236 u92 92),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z764 15),(R Z5004 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1960 102),(R Z5783 u36 36),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u88 Z2898 88),Z6599,(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3823,(R Z7682 u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4306 u86 86),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u88 Z1159 88),Z5186,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2345,(R Z6054 u92 92),Z2345,Z2345⟩,⟨(R u63 Z3140 63),(R (R (R Z6824 u68 68) u92 92) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4732,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5454 u36 36) u96 96),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u113 Z2531 113),Z6212,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,(R Z7041 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z656 79),Z4907,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5659 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2694,Z6442,Z2694,Z2694⟩,⟨Z3635,Z7291,Z3635,Z3635⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5035,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2029,Z5836,Z2029,Z2029⟩,⟨(R u113 Z2955 113),Z6671,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3880,(R Z7845 u108 108),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4074,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z938 u20 20),(R Z5084 u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u106 Z2115 106),(R Z5958 u68 68),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3005 106),Z6704,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z270 u38 38),Z4498,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1262,(R Z5348 u86 86),Z1262,Z1262⟩,⟨(R u102 Z2383 102),Z6108,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3208,Z6885,Z3208,Z3208⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4788 u86 86) u96 96),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1410,(R Z5545 u36 36),Z1410,Z1410⟩,⟨(R u113 Z2568 113),(R Z6248 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3417,(R Z7134 u98 98),Z3417,Z3417⟩⟩,⟨⟨Z719,Z4954,Z719,Z719⟩,⟨Z1810,(R (R Z5716 u36 36) u96 96),Z1810,Z1810⟩,⟨(R Z2776 u38 38),(R Z6534 u98 98),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3724,(R Z7450 u98 98),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4125 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1026,Z5126,Z1026,Z1026⟩,⟨Z2212,(R (R Z5992 u68 68) u98 98),Z2212,Z2212⟩,⟨(R u127 Z3051 127),(R Z6730 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4572 u36 36),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1290,(R (R Z5372 u86 86) u96 96),Z1290,Z1290⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6152 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),(R Z6920 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4827 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u30 Z1505 30),Z5581,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u113 Z2622 113),(R Z6302 u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3496,Z7199,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z751 79),(R Z4980 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1894 u38 38),(R Z5763 u36 36),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2847 127),(R Z6562 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3764,(R (R (R Z7647 u92 92) u98 98) u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4262 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 Z1084 30),(R Z5151 u36 36),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6026 u68 68),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3096,(R (R Z6781 u68 68) u92 92),Z3096,Z3096⟩⟩,⟨⟨(R u1 Z415 1),Z4688,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u30 Z1306 30),(R Z5408 u86 86),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨(R u49 Z2513 49),(R Z6185 u92 92),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u63 Z3271 63),(R Z6981 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),Z4877,(R (R (R Z616 u68 68) u92 92) u108 108),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨Z1553,(R Z5613 u36 36),Z1553,Z1553⟩,⟨(R (R Z2673 u20 20) u36 36),Z6348,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3572,(R Z7254 u98 98),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z768 15),(R Z5011 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),(R Z5787 u36 36),(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨Z2912,Z6618,Z2912,Z2912⟩,⟨Z3845,(R Z7739 u98 98),Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4364,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1171,Z5192,Z1171,Z1171⟩,⟨Z2352,(R Z6064 u98 98),Z2352,Z2352⟩,⟨(R u127 Z3154 127),(R (R Z6828 u68 68) u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4738,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1366,Z5509,Z1366,Z1366⟩,⟨(R u113 Z2535 113),Z6218,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,Z7052,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z660 79),Z4916,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5664 u36 36),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2719 49),(R (R Z6456 u92 92) u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3642,Z7331,Z3642,Z3642⟩⟩,⟨⟨Z864,Z5050,Z864,Z864⟩,⟨(R u40 Z2050 40),Z5856,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2965,(R Z6679 u108 108),Z2965,Z2965⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4081 u36 36),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z949 84),Z5103,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u106 Z2169 106),(R Z5963 u68 68),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3009,Z6710,Z3009,Z3009⟩⟩,⟨⟨(R u102 Z282 102),Z4510,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1268,(R (R Z5353 u36 36) u86 86),Z1268,Z1268⟩,⟨(R u106 Z2387 106),Z6120,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R Z3225 u94 94),(R Z6896 u108 108),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z512,(R Z4796 u86 86),Z512,Z512⟩,⟨(R u30 Z1452 30),(R Z5549 u36 36),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u113 Z2574 113),Z6272,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3437,Z7171,Z3437,Z3437⟩⟩,⟨⟨(R Z723 u94 94),Z4966,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1815,(R Z5729 u96 96),Z1815,Z1815⟩,⟨(R u102 Z2787 102),(R Z6540 u98 98),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3729,Z7484,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4142,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1048,Z5134,Z1048,Z1048⟩,⟨Z2235,(R Z6007 u68 68),Z2235,Z2235⟩,⟨(R u127 Z3062 127),(R (R Z6743 u68 68) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4588 u36 36),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u30 Z1294 30),(R (R Z5378 u36 36) u86 86),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6160,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),Z6931,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z569,(R Z4839 u36 36),Z569,Z569⟩,⟨(R u30 Z1509 30),Z5586,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u113 Z2633 113),Z6316,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3505,(R Z7222 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z755 79),Z4988,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1901 102),(R Z5767 u36 36),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2855,(R Z6567 u98 98),Z2855,Z2855⟩,⟨Z3793,(R (R Z7651 u92 92) u98 98),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4270 u86 86) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u30 Z1094 30),(R Z5155 u36 36),(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨Z2312,Z6031,Z2312,Z2312⟩,⟨(R Z3119 u92 92),(R (R Z6806 u68 68) u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u65 Z434 65),Z4704,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1323,(R Z5413 u86 86),Z1323,Z1323⟩,⟨(R u49 Z2521 49),(R Z6195 u98 98),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3291 127),(R Z7000 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4891,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5628,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u84 Z2683 84),(R Z6412 u98 98),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3613,(R Z7267 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z789 79),(R Z5017 u36 36),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u40 Z1978 40),Z5825,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u49 Z2929 49),Z6628,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3858,(R Z7766 u98 98),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4384 u36 36),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1218 88),(R (R Z5316 u86 86) u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6082 u108 108),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3165 127),(R (R Z6845 u68 68) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z485 u42 42),Z4743,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1389 u92 92),Z5518,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2540 113),Z6223,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3351,(R Z7070 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u30 Z688 30),Z4920,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5671 u36 36),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2733 113),(R Z6472 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3665,(R Z7341 u92 92),Z3665,Z3665⟩⟩,⟨⟨(R Z887 u20 20),Z5054,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),Z5869,(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨Z2987,(R Z6684 u108 108),Z2987,Z2987⟩,(R Z4006 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28584 ok28584)
