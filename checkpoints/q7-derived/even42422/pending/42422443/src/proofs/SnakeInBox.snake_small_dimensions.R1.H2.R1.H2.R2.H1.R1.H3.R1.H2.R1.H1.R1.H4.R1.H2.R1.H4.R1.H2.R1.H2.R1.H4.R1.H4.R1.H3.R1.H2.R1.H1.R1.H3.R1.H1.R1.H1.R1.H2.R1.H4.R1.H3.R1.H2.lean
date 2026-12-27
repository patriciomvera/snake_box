import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s26199 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135014319756378152) (lf 57349) (lf 57349)) (node (lf 126456052433030) (lf 954857686519414828) (lf 126456052433030) (lf 126456052433030)) (node (lf 16040714383) (lf 8560199052099731406856) (lf 16040714383) (lf 16040714383)) (node (lf 16712130743) (lf 8560280149878373056580) (lf 16712130743) (lf 16712130743))) (node (node (lf 92368641532036) (lf 6346436645261274316816) (lf 92368641532036) (lf 92368641532036)) (node (lf 16040452239) (lf 927843785336537146) (lf 16040452239) (lf 16040452239)) (node (lf 16644751572) (lf 846758097832935444) (lf 16644751572) (lf 16644751572)) (lf 2105583)) (node (node (lf 12013723795) (lf 100060390408216) (lf 12013723795) (lf 12013723795)) (node (lf 12282388631) (lf 1062954524547579912) (lf 12282388631) (lf 12282388631)) (node (lf 876647) (lf 828760191729549348) (lf 876647) (lf 876647)) (lf 3326251)) (node (node (lf 121508719730843) (lf 774711502401011752) (lf 121508719730843) (lf 121508719730843)) (node (lf 138551150198956) (lf 1062977068226936936) (lf 138551150198956) (lf 138551150198956)) (node (lf 16846266603) (lf 6936804531906789441586) (lf 16846266603) (lf 16846266603)) (lf 3309923))) (node (node (node (lf 1597587) (lf 1008913531129298998) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 837765195719196718) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438020455122562727954) (lf 8117234002149041668108) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141303956185273) (lf 1062958371496099910) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 80999653353768227677749252) (lf 95667175669776) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7583637521) (lf 138546787516488) (lf 7583637521) (lf 7583637521)) (node (lf 1810525) (lf 8560090972305744085012) (lf 1810525) (lf 1810525)) (lf 1056889)) (node (node (lf 116558232961156) (lf 113257214492696) (lf 116558232961156) (lf 116558232961156)) (node (lf 8120639529) (lf 105013293514772) (lf 8120639529) (lf 8120639529)) (node (lf 7315726437) (lf 882808885621522468) (lf 7315726437) (lf 7315726437)) (lf 3375425)) (node (node (lf 270359) (lf 116559507521576) (lf 270359) (lf 270359)) (node (lf 1663171) (lf 7231790284410349322248) (lf 1663171) (lf 1663171)) (node (lf 139104127590573) (lf 8560136028093227171896) (lf 139104127590573) (lf 139104127590573)) (lf 3252619))) (node (node (node (lf 10000375941) (lf 14228676692) (lf 10000375941) (lf 10000375941)) (node (lf 4094009387) (lf 9298167915131978907694) (lf 4094009387) (lf 4094009387)) (node (lf 64327135158341) (lf 8707628891700623392780) (lf 64327135158341) (lf 64327135158341)) (lf 16846119099)) (node (node (lf 774704907278172292) (lf 136349106503696) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 133053390676114) (lf 138553095848026) (lf 133053390676114) (lf 133053390676114)) (node (lf 139103053766869) (lf 846758101591228436) (lf 139103053766869) (lf 139103053766869)) (lf 3293449)) (node (node (lf 10330428900450345598996) (lf 8264925057125391384604) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001394393267) (lf 1044940128319766570) (lf 138001394393267) (lf 138001394393267)) (node (lf 16040927463) (lf 108859436351524) (lf 16040927463) (lf 16040927463)) (lf 3457353)) (node (node (lf 8191210140627507527822) (lf 7822203208151649861676) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217821732469624815622) (lf 74774575611912) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1076488969238724782) (lf 8560199078488010473528) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3506559))) (node (node (node (lf 13745036271623) (lf 1008926176385433690) (lf 13745036271623) (lf 13745036271623)) (node (lf 59926403915789) (lf 138550679928886) (lf 59926403915789) (lf 59926403915789)) (node (lf 12618104422856248573974) (lf 8560136003903971360780) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 139104127525053)) (node (node (lf 1140973581) (lf 1008898681950502936) (lf 1140973581) (lf 1140973581)) (node (lf 7852204053) (lf 1135024762163953750) (lf 7852204053) (lf 7852204053)) (node (lf 778319) (lf 909808496374530068) (lf 778319) (lf 778319)) (lf 3391773)) (node (node (lf 14698373275) (lf 116558702215196) (lf 14698373275) (lf 14698373275)) (node (lf 8389107771) (lf 882810542942093372) (lf 8389107771) (lf 8389107771)) (node (lf 108807751488355205487820872) (lf 8117414162626811232298) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3473751)) (node (node (lf 352291) (lf 1008900880974020652) (lf 352291) (lf 352291)) (node (lf 12175328519691862294538) (lf 8707691939896383438856) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846315699) (lf 8560280145480326545468) (lf 16846315699) (lf 16846315699)) (lf 1597464)))) (node (node (node (node (lf 155655) (lf 1008913530458210348) (lf 155655) (lf 155655)) (node (lf 7046766629) (lf 963864885774172204) (lf 7046766629) (lf 7046766629)) (node (lf 15034073232) (lf 8560280116893024223240) (lf 15034073232) (lf 15034073232)) (node (lf 16577781943) (lf 1044942873474957380) (lf 16577781943) (lf 16577781943))) (node (node (lf 5033517067) (lf 756683909751963664) (lf 5033517067) (lf 5033517067)) (node (lf 385065) (lf 14362001480) (lf 385065) (lf 385065)) (node (lf 51133398278219) (lf 945837291111481364) (lf 51133398278219) (lf 51133398278219)) (lf 2056383)) (node (node (lf 14161436819) (lf 12482723864) (lf 14161436819) (lf 14161436819)) (node (lf 466999) (lf 860290892316508172) (lf 466999) (lf 466999)) (node (lf 1892581) (lf 909824986230177828) (lf 1892581) (lf 1892581)) (lf 3424565)) (node (node (lf 121506840682637) (lf 95668786282536) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564859) (lf 5460866824533992112136) (lf 1564859) (lf 1564859)) (node (lf 16040943787) (lf 8117414167024857743410) (lf 16040943787) (lf 16040943787)) (lf 3228009))) (node (node (node (lf 1409359877) (lf 1008913531397734458) (lf 1409359877) (lf 1409359877)) (node (lf 129204361732267) (lf 95665028399150) (lf 129204361732267) (lf 129204361732267)) (node (lf 118211795902611) (lf 801717702841630732) (lf 118211795902611) (lf 118211795902611)) (node (lf 2056315) (lf 1044946172009840714) (lf 2056315) (lf 2056315))) (node (node (lf 9887652997286160605188) (lf 9150368766067990708240) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 3959873587) (lf 13825343566) (lf 3959873587) (lf 3959873587)) (node (lf 68725718605909) (lf 7231952420594004721684) (lf 68725718605909) (lf 68725718605909)) (lf 17249050873)) (node (node (lf 3691192343) (lf 136347495825432) (lf 3691192343) (lf 3691192343)) (node (lf 136351858475176) (lf 105015977410596) (lf 136351858475176) (lf 136351858475176)) (node (lf 7852630117) (lf 990895278289027108) (lf 7852630117) (lf 7852630117)) (lf 3506497)) (node (node (lf 10551960966120767406094) (lf 11275206696) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 11953940559313576148996) (lf 8559955857719852957704) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 138554371817644) (lf 7453367412465659838520) (lf 138554371817644) (lf 138554371817644)) (lf 3506553))) (node (node (node (lf 1105927) (lf 1597552) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 102266795671606) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995510293) (lf 801717707270930444) (lf 51132995510293) (lf 51132995510293)) (lf 68727329366109)) (node (node (lf 5301739535) (lf 963849492611383312) (lf 5301739535) (lf 5301739535)) (node (lf 7852204083) (lf 16643981424) (lf 7852204083) (lf 7852204083)) (node (lf 123709890928797) (lf 8560172037099036901396) (lf 123709890928797) (lf 123709890928797)) (lf 3293453)) (node (node (lf 1269787) (lf 819740898920677404) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 891817741525762098) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911047) (lf 115456506216484) (lf 16040911047) (lf 16040911047)) (lf 3293515)) (node (node (lf 270365) (lf 819749695013699628) (lf 270365) (lf 270365)) (node (lf 963883583311200390) (lf 8560054936911655288840) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8657969261) (lf 8707854095871248138296) (lf 8657969261) (lf 8657969261)) (lf 13087408144))) (node (node (node (lf 40134926082057) (lf 1135030264486920288) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739125901) (lf 1008906379606097974) (lf 130303739125901) (lf 130303739125901)) (node (lf 16577650887) (lf 8560172032700990390284) (lf 16577650887) (lf 16577650887)) (lf 9445872513899808129212)) (node (node (lf 9731956877) (lf 94562832187416) (lf 9731956877) (lf 9731956877)) (node (lf 7852040213) (lf 1135043453861691504) (lf 7852040213) (lf 7852040213)) (node (lf 1827023) (lf 8707854076080038838292) (lf 1827023) (lf 1827023)) (lf 3359007)) (node (node (lf 51129237020685) (lf 138548935098396) (lf 51129237020685) (lf 51129237020685)) (node (lf 499757) (lf 1062957277017636932) (lf 499757) (lf 499757)) (node (lf 136904835915945) (lf 8560172049193664806954) (lf 136904835915945) (lf 136904835915945)) (lf 3293533)) (node (node (lf 12282355881) (lf 113261241024556) (lf 12282355881) (lf 12282355881)) (node (lf 981897982089117834) (lf 8117414143935113560072) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727597867093) (lf 1062952873937961020) (lf 68727597867093) (lf 68727597867093)) (lf 119859854393368)))) (node (node (node (node (lf 1138821) (lf 13087653934) (lf 1138821) (lf 1138821)) (node (lf 7046897705) (lf 9298167914032467279916) (lf 7046897705) (lf 7046897705)) (node (lf 1835152) (lf 1062924286635638792) (lf 1835152) (lf 1835152)) (node (lf 13872528070710259515448) (lf 8707773038774536716358) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13624254603) (lf 94567664025616) (lf 13624254603) (lf 13624254603)) (node (lf 368681) (lf 16912449608) (lf 368681) (lf 368681)) (node (lf 138003407855819) (lf 81371645378580) (lf 138003407855819) (lf 138003407855819)) (lf 1958079)) (node (node (lf 1677893637) (lf 138546787188760) (lf 1677893637) (lf 1677893637)) (node (lf 3825655833) (lf 105013292859412) (lf 3825655833) (lf 3825655833)) (node (lf 1925351) (lf 97864319909924) (lf 1925351) (lf 1925351)) (lf 3506487)) (node (node (lf 121508719730829) (lf 102265856147496) (lf 121508719730829) (lf 121508719730829)) (node (lf 1056825) (lf 7231754255613330292744) (lf 1056825) (lf 1056825)) (node (lf 1941613) (lf 7453376416366379712562) (lf 1941613) (lf 1941613)) (lf 3260781))) (node (node (node (lf 2483134469) (lf 1597512) (lf 2483134469) (lf 2483134469)) (node (lf 129205167055019) (lf 123156980039726) (lf 129205167055019) (lf 129205167055019)) (node (lf 8043744303020015894674) (lf 891789696731217932) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980599027) (lf 990907374527807570) (lf 16980599027) (lf 16980599027))) (node (node (lf 86321394720901) (lf 102264245534736) (lf 86321394720901) (lf 86321394720901)) (node (lf 63225878437907) (lf 123159530176596) (lf 63225878437907) (lf 63225878437907)) (node (lf 53332555767837) (lf 828743703081713684) (lf 53332555767837) (lf 53332555767837)) (lf 3162371)) (node (node (lf 14429642899) (lf 7822176177757792567324) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 120959097602084) (lf 1531963) (lf 1531963)) (node (lf 7852564517) (lf 891820483057057828) (lf 7852564517) (lf 7852564517)) (lf 3195205)) (node (node (lf 1564833) (lf 9298113868637915480104) (lf 1564833) (lf 1564833)) (node (lf 125358554259650) (lf 801715503818375176) (lf 125358554259650) (lf 125358554259650)) (node (lf 7584211023) (lf 8707746009480191049784) (lf 7584211023) (lf 7584211023)) (lf 3375485))) (node (node (node (lf 1122439) (lf 1008919579315667022) (lf 1122439) (lf 1122439)) (node (lf 4094009381) (lf 100063074910262) (lf 4094009381) (lf 4094009381)) (node (lf 14295916741) (lf 8117396131735627300876) (lf 14295916741) (lf 14295916741)) (lf 114852675792889672121417788)) (node (node (lf 11745239183) (lf 756690501989793816) (lf 11745239183) (lf 11745239183)) (node (lf 3422855189) (lf 963883577471844430) (lf 3422855189) (lf 3422855189)) (node (lf 1008927827197329564) (lf 8117459186528457113620) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3457297)) (node (node (lf 10537361555) (lf 837755300114546716) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 105015306780722) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892551) (lf 129750157590564) (lf 1892551) (lf 1892551)) (lf 3457359)) (node (node (lf 6509830169) (lf 8264961094718503436332) (lf 6509830169) (lf 6509830169)) (node (lf 57729259987013) (lf 801715508247674888) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852679251) (lf 1062950674914705464) (lf 7852679251) (lf 7852679251)) (lf 1008913528579162128))) (node (node (node (lf 79791760605869320014209030) (lf 774698303697911824) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 129753983303820) (lf 1008908577555415098) (lf 129753983303820) (lf 129753983303820)) (node (lf 9076798001593970114710) (lf 891789699818504204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1056887)) (node (node (lf 10805715085) (lf 1008900880973791256) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 666607518017028104) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450695200) (lf 828755793682972708) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3195173)) (node (node (lf 85837127537679366701088780) (lf 963856089681149980) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8389107757) (lf 1044943978019749958) (lf 8389107757) (lf 8389107757)) (node (lf 128108541542568) (lf 8707755008982864412714) (lf 128108541542568) (lf 128108541542568)) (lf 3440993)) (node (node (lf 15503646889) (lf 123156845821996) (lf 15503646889) (lf 15503646889)) (node (lf 1695823) (lf 7748515291257270468616) (lf 1695823) (lf 1695823)) (node (lf 112434676557187077582389332) (lf 8707755023276515573828) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 138551552344088)))) (node (node (node (node (lf 1204359) (lf 107214061568046) (lf 1204359) (lf 1204359)) (node (lf 15637749897) (lf 819750794525327406) (lf 15637749897) (lf 15637749897)) (node (lf 63228026183699) (lf 6789068428839538032652) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130793) (lf 8707854103567829532742) (lf 16712130793) (lf 16712130793))) (node (node (lf 13624369291) (lf 774698308261478416) (lf 13624369291) (lf 13624369291)) (node (lf 925741) (lf 117655261069384) (lf 925741) (lf 925741)) (node (lf 8191345281055680184474) (lf 765693308298412052) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8658067553)) (node (node (lf 117108525670533) (lf 15033171992) (lf 117108525670533) (lf 117108525670533)) (node (lf 466969) (lf 891817739512496148) (lf 466969) (lf 466969)) (node (lf 1925315) (lf 990893079265738788) (lf 1925315) (lf 1925315)) (lf 3440955)) (node (node (lf 8117414157133615939724) (lf 1008898681950765096) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 614467) (lf 666607514057605128) (lf 614467) (lf 614467)) (node (lf 13429788193594314407980) (lf 1044932977870307378) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3457393))) (node (node (node (lf 4630814725) (lf 123158389325896) (lf 4630814725) (lf 4630814725)) (node (lf 1053944578930204810) (lf 8265096203806836424750) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1744981) (lf 76973598867468) (lf 1744981) (lf 1744981)) (lf 16846315739)) (node (node (lf 6346382602072256233604) (lf 117657408552976) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 133603213598867) (lf 14362214486) (lf 133603213598867) (lf 133603213598867)) (node (lf 12839492374438441811996) (lf 7748479269057321205780) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3285391)) (node (node (lf 963870385950048390) (lf 6862963500321660567580) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11585104750433446281242) (lf 860285396771553322) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 15906676933) (lf 1062957271447273508) (lf 15906676933) (lf 15906676933)) (lf 3342661)) (node (node (lf 1826971) (lf 6715398563727063498796) (lf 1826971) (lf 1826971)) (node (lf 1630279) (lf 891787497707962376) (lf 1630279) (lf 1630279)) (node (lf 16040943791) (lf 8117459206319666413624) (lf 16040943791) (lf 16040943791)) (lf 3359103))) (node (node (node (lf 1237127) (lf 981902379597906006) (lf 1237127) (lf 1237127)) (node (lf 7315365933) (lf 119858981978166) (lf 7315365933) (lf 7315365933)) (node (lf 14295802005) (lf 7231970430594467725324) (lf 14295802005) (lf 14295802005)) (lf 139105067049149)) (node (node (lf 11745222791) (lf 774711497837576216) (lf 11745222791) (lf 11745222791)) (node (lf 4094107669) (lf 1008922872280514644) (lf 4094107669) (lf 4094107669)) (node (lf 1135030266232471708) (lf 7748542319452104507412) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3473689)) (node (node (lf 12550627475) (lf 963856087936204828) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 1044940129259290680) (lf 1548349) (lf 1548349)) (node (lf 66528037642313) (lf 8560118005998136262698) (lf 66528037642313) (lf 66528037642313)) (lf 3277139)) (node (node (lf 10805813393) (lf 837764096207568940) (lf 10805813393) (lf 10805813393)) (node (lf 1477237857281687560) (lf 7453313342881852227592) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7718199347) (lf 8707746011679214305340) (lf 7718199347) (lf 7718199347)) (lf 107214061027352))) (node (node (node (lf 756683911430455428) (lf 1116971880478343184) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3154468879) (lf 123157785346106) (lf 3154468879) (lf 3154468879)) (node (lf 16711950549) (lf 1062926485658894348) (lf 16711950549) (lf 16711950549)) (lf 974959)) (node (node (lf 10134659219) (lf 11677319192) (lf 10134659219) (lf 10134659219)) (node (lf 1396180759429439510) (lf 882810539452432392) (lf 1396180759429439510) (lf 1396180759429439510)) (node (lf 17248821469) (lf 990885382684229668) (lf 17248821469) (lf 17248821469)) (lf 3162411)) (node (node (lf 86322065875085) (lf 6420241649148895789096) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021037) (lf 122609103437898) (lf 139100906021037) (lf 139100906021037)) (node (lf 7315742763) (lf 8560280135584721895466) (lf 7315742763) (lf 7315742763)) (lf 3539297)) (node (node (lf 100067236446342) (lf 927836088755142700) (lf 100067236446342) (lf 100067236446342)) (node (lf 16040714443) (lf 882780301540491272) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 909834884653596740) (lf 7986667575) (lf 7986667575)) (lf 954870333855924252))))) (node (node (node (node (node (lf 90117) (lf 94562832375852) (lf 90117) (lf 90117)) (node (lf 1384489) (lf 9150539918246993887276) (lf 1384489) (lf 1384489)) (node (lf 8781650092016033906830) (lf 8707773004689676255240) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880279) (lf 8707854102468317904964) (lf 16577880279) (lf 16577880279))) (node (node (lf 1812045835) (lf 6420223621556246741008) (lf 1812045835) (lf 1812045835)) (node (lf 1071961176664260750) (lf 1008908578629353530) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16644833494) (lf 882786895388770324) (lf 16644833494) (lf 16644833494)) (lf 2105535)) (node (node (lf 14161207443) (lf 12214255640) (lf 14161207443) (lf 14161207443)) (node (lf 16577388695) (lf 105012488208392) (lf 16577388695) (lf 16577388695)) (node (lf 942183) (lf 846774590507466788) (lf 942183) (lf 942183)) (lf 3457325)) (node (node (lf 88521223348365) (lf 9150359772062875484200) (lf 88521223348365) (lf 88521223348365)) (node (lf 138551150198940) (lf 127556167565416) (lf 138551150198940) (lf 138551150198940)) (node (lf 15906726091) (lf 8560118010396182773810) (lf 15906726091) (lf 15906726091)) (lf 3342691))) (node (node (node (lf 873778601320824964) (lf 1135014320695902262) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 90068884532266470469812234) (lf 11677532206) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020456222074355730) (lf 8707529812508821061644) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 17249018041) (lf 8117513259410799607882) (lf 17249018041) (lf 17249018041))) (node (node (lf 9887652990688889487364) (lf 7895990169053459496976) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 925713) (lf 1135043453861691464) (lf 925713) (lf 925713)) (node (lf 53332555817045) (lf 8707664924895688933396) (lf 53332555817045) (lf 53332555817045)) (lf 8657969249)) (node (node (lf 954848892909928580) (lf 116555749425176) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120639513) (lf 105014769303588) (lf 8120639513) (lf 8120639513)) (node (lf 7852597349) (lf 891816085010481188) (lf 7852597349) (lf 7852597349)) (lf 3408193)) (node (node (lf 270351) (lf 117659019165736) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 7305577260705321746440) (lf 1728707) (lf 1728707)) (node (lf 138554371817700) (lf 8707709980683172020280) (lf 138554371817700) (lf 138554371817700)) (lf 3375481))) (node (node (node (lf 13221601413) (lf 14362894422) (lf 13221601413) (lf 13221601413)) (node (lf 3020251149) (lf 1116988373153480750) (lf 3020251149) (lf 3020251149)) (node (lf 46734814781461) (lf 765688910251900940) (lf 46734814781461) (lf 46734814781461)) (lf 9298289549712696230074)) (node (node (lf 774704907479523460) (lf 138548129792016) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1089973376620322962) (lf 15033303136) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 121510733455517) (lf 7305793440084505690132) (lf 121510733455517) (lf 121510733455517)) (lf 3326217)) (node (node (lf 10330428896601853558792) (lf 783712104586002460) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103916399583387) (lf 105014769909802) (lf 103916399583387) (lf 103916399583387)) (node (lf 16577798375) (lf 111058459639844) (lf 16577798375) (lf 16577798375)) (lf 3162443)) (node (node (lf 1318945) (lf 8264925065921484406828) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 6936741458422261956616) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856946281) (lf 909828287583830072) (lf 62129856946281) (lf 62129856946281)) (lf 3539327))) (node (node (node (lf 40133315338247) (lf 1117012567442522202) (lf 40133315338247) (lf 40133315338247)) (node (lf 90673421238057828838834188) (lf 927841586313281590) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430134471) (lf 8707709956493916209164) (lf 14430134471) (lf 14430134471)) (lf 1153060609606910172)) (node (node (lf 1140973577) (lf 1134999473395925016) (lf 1140973577) (lf 1140973577)) (node (lf 4093943829) (lf 1008926170815397978) (lf 4093943829) (lf 4093943829)) (node (lf 1843423) (lf 8117513229723985657876) (lf 1843423) (lf 1843423)) (lf 3440925)) (node (node (lf 1286173) (lf 119857237147676) (lf 1286173) (lf 1286173)) (node (lf 4094124061) (lf 891817742196850748) (lf 4094124061) (lf 4094124061)) (node (lf 108807751488355205487820840) (lf 8560136020396645777450) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3490135)) (node (node (lf 417827) (lf 94565516771372) (lf 417827) (lf 417827)) (node (lf 99740291233317385788735498) (lf 828737106011947016) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16309182643) (lf 990895279899902012) (lf 16309182643) (lf 16309182643)) (lf 113262784528408)))) (node (node (node (node (lf 155659) (lf 1135014320024813612) (lf 155659) (lf 155659)) (node (lf 31338833158153) (lf 9150548925446248644652) (lf 31338833158153) (lf 31338833158153)) (node (lf 1687696) (lf 990866692597579784) (lf 1687696) (lf 1687696)) (node (lf 16577650871) (lf 1062957271984472132) (lf 16577650871) (lf 16577650871))) (node (node (lf 9597722763) (lf 6420241635954756255760) (lf 9597722763) (lf 9597722763)) (node (lf 385041) (lf 14630469704) (lf 385041) (lf 385041)) (node (lf 67626206978123) (lf 990873288056274964) (lf 67626206978123) (lf 67626206978123)) (lf 2023663)) (node (node (lf 1220629) (lf 589848) (lf 1220629) (lf 1220629)) (node (lf 3825655833) (lf 882810539720867852) (lf 3825655833) (lf 3825655833)) (node (lf 1925349) (lf 990889780730806308) (lf 1925349) (lf 1925349)) (lf 3359031)) (node (node (lf 121508719763613) (lf 783718701655769128) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564855) (lf 630578717038575624) (lf 1564855) (lf 1564855)) (node (lf 16846250187) (lf 846774594265645106) (lf 16846250187) (lf 16846250187)) (lf 3309929))) (node (node (node (lf 2483101701) (lf 107214866874426) (lf 2483101701) (lf 2483101701)) (node (lf 102815948431499) (lf 116559910174766) (lf 102815948431499) (lf 102815948431499)) (node (lf 133605361361107) (lf 828739301008506892) (lf 133605361361107) (lf 133605361361107)) (node (lf 8389615707) (lf 1062960570519355466) (lf 8389615707) (lf 8389615707))) (node (node (lf 86321394720907) (lf 9297942718657935556624) (lf 86321394720907) (lf 86321394720907)) (node (lf 7717969971) (lf 138552290541646) (lf 7717969971) (lf 7717969971)) (node (lf 51133398294557) (lf 7748461254658811691028) (lf 51133398294557) (lf 51133398294557)) (lf 17249050849)) (node (node (lf 5838675991) (lf 138546787516440) (lf 5838675991) (lf 5838675991)) (node (lf 16644513974) (lf 107764957872164) (lf 16644513974) (lf 16644513974)) (node (lf 7315693637) (lf 1044938474622779428) (lf 7315693637) (lf 7315693637)) (lf 3522881)) (node (node (lf 1319067) (lf 136350717116456) (lf 1319067) (lf 1319067)) (node (lf 97926681115941660810297348) (lf 8707529810309797806088) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1135037413930598572) (lf 7748515317645549535288) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3539321))) (node (node (node (lf 4764803079) (lf 16644595832) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964965) (lf 837769593765707830) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327672045589) (lf 6936804511016068513804) (lf 64327672045589) (lf 64327672045589)) (lf 68727329366077)) (node (node (lf 5301985295) (lf 1008885488885170192) (lf 5301985295) (lf 5301985295)) (node (lf 4094058533) (lf 16912449648) (lf 4094058533) (lf 4094058533)) (node (lf 139103322218653) (lf 882786898610257940) (lf 139103322218653) (lf 139103322218653)) (lf 3326221)) (node (node (lf 3959660571) (lf 100066027552796) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109995) (lf 909832140035276850) (lf 138001260109995) (lf 138001260109995)) (node (lf 1958119) (lf 120954064437284) (lf 1958119) (lf 1958119)) (lf 3342667)) (node (node (lf 6509830173) (lf 100067101294636) (lf 6509830173) (lf 6509830173)) (node (lf 1035941177349128326) (lf 8707628889501600137224) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8657969257) (lf 990893080876646456) (lf 8657969257) (lf 8657969257)) (lf 954870333050617872))) (node (node (node (lf 79790579942186610048679940) (lf 136352529055856) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130304812884109) (lf 1116992771199991862) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430036119) (lf 8707745985290935238668) (lf 14430036119) (lf 14430036119)) (lf 1139548160517701820)) (node (node (lf 9731956873) (lf 11543085080) (lf 9731956873) (lf 9731956873)) (node (lf 11363464596172407341076) (lf 12818571300) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 1843297) (lf 990873289667346452) (lf 1843297) (lf 1843297)) (lf 3440927)) (node (node (lf 51131384569877) (lf 927827292662120476) (lf 51131384569877) (lf 51131384569877)) (node (lf 499741) (lf 107764958265412) (lf 499741) (lf 499741)) (node (lf 136904835899561) (lf 8707746001783609655338) (lf 136904835899561) (lf 136904835899561)) (lf 3318163)) (node (node (lf 11745435783) (lf 116559775957036) (lf 11745435783) (lf 11745435783)) (node (lf 1053955576127045770) (lf 8560136001704948105224) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8389599349) (lf 7453376426261984362564) (lf 8389599349) (lf 8389599349)) (lf 123158389325848)))) (node (node (node (node (lf 1204357) (lf 954870335063883822) (lf 1204357) (lf 1204357)) (node (lf 7046766601) (lf 1116987273641852972) (lf 7046766601) (lf 7046766601)) (node (lf 1728595) (lf 666609713080860684) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466164280) (lf 909835984165224518) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11476787339) (lf 7600833256674315042832) (lf 11476787339) (lf 11476787339)) (node (lf 3020234769) (lf 981901273039798344) (lf 3020234769) (lf 3020234769)) (node (lf 138003407855771) (lf 6789167512429386874900) (lf 138003407855771) (lf 138003407855771)) (lf 9445859000902036996286)) (node (node (lf 5704458261) (lf 14227767320) (lf 5704458261) (lf 5704458261)) (node (lf 8120639543) (lf 860285395295158292) (lf 8120639543) (lf 8120639543)) (node (lf 1990887) (lf 846777889042399268) (lf 1990887) (lf 1990887)) (lf 3522871)) (node (node (lf 6936696433977169445004) (lf 11274879016) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1441222253529727008) (lf 7305541231908302716936) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 68727060930605) (lf 891810590539431986) (lf 68727060930605) (lf 68727060930605)) (lf 3342701))) (node (node (node (lf 4630618117) (lf 116561319460936) (lf 4630618117) (lf 4630618117)) (node (lf 837765199746654346) (lf 11677859886) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8929188018558074372242) (lf 990868890009763852) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980599019) (lf 1044950570056351826) (lf 16980599019) (lf 16980599019))) (node (node (lf 95117487743109) (lf 9664266256) (lf 95117487743109) (lf 95117487743109)) (node (lf 102816619585683) (lf 14227996756) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725987057693) (lf 7231970434992514236436) (lf 68725987057693) (lf 68725987057693)) (lf 3187075)) (node (node (lf 12282159239) (lf 8043537106642709839900) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 127556167467044) (lf 33539064487979) (lf 33539064487979)) (node (lf 6778560549) (lf 945863679390810148) (lf 6778560549) (lf 6778560549)) (lf 3227973)) (node (node (lf 1269911) (lf 8265123222106065813544) (lf 1269911) (lf 1269911)) (node (lf 116561454579844) (lf 828737101985251336) (lf 116561454579844) (lf 116561454579844)) (node (lf 7584210991) (lf 882806689819557944) (lf 7584210991) (lf 7584210991)) (lf 3391869))) (node (node (node (lf 13355786375) (lf 963886881576763476) (lf 13355786375) (lf 13355786375)) (node (lf 3020201997) (lf 1135007169977581622) (lf 3020201997) (lf 3020201997)) (node (lf 14295916693) (lf 8560117989505461846028) (lf 14295916693) (lf 14295916693)) (lf 114852675792886373586534460)) (node (node (lf 13892722831) (lf 10469212184) (lf 13892722831) (lf 13892722831)) (node (lf 7852154917) (lf 981897975981359182) (lf 7852154917) (lf 7852154917)) (node (lf 9298167940976811344028) (lf 8560181044298291658772) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3375385)) (node (node (lf 10537361547) (lf 9297996768450533867548) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 846777891391242296) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1908841) (lf 6936804527508742930474) (lf 1908841) (lf 1908841)) (lf 3490127)) (node (node (lf 270353) (lf 819749697698054188) (lf 270353) (lf 270353)) (node (lf 40136939708425) (lf 6936804508817045258248) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852679219) (lf 7305793462074738245692) (lf 7852679219) (lf 7852679219)) (lf 107212048302096))) (node (node (node (lf 79791760605869320014209028) (lf 783705503086870544) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1062952877763674252) (lf 102262098165818) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15101255893) (lf 8117513225325939146764) (lf 15101255893) (lf 15101255893)) (lf 1056863)) (node (node (lf 10805715081) (lf 94565516541976) (lf 10805715081) (lf 10805715081)) (node (lf 1396146674501828630) (lf 105012487553032) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 1585337444088922144) (lf 846770192460890148) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3227941)) (node (node (lf 85837127663781805736280084) (lf 1008892085954936860) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107741) (lf 1062958376529264710) (lf 8389107741) (lf 8389107741)) (node (lf 136355080093864) (lf 891806192492920874) (lf 136355080093864) (lf 136355080093864)) (lf 3473761)) (node (node (lf 12282355847) (lf 11543642156) (lf 12282355847) (lf 12282355847)) (node (lf 43435743043599) (lf 8117450172732132589576) (lf 43435743043599) (lf 43435743043599)) (node (lf 2023543) (lf 891820486144081988) (lf 2023543) (lf 2023543)) (lf 878297595318222876)))) (node (node (node (node (lf 1597575) (lf 1135014320159031342) (lf 1597575) (lf 1597575)) (node (lf 128105521160329) (lf 100067235512366) (lf 128105521160329) (lf 128105521160329)) (node (lf 102158438020456222141603906) (lf 6936642381429482881036) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905775456441) (lf 990900777458040902) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13624500363) (lf 9150359758868735950864) (lf 13624500363) (lf 13624500363)) (node (lf 7583670289) (lf 123152819290184) (lf 7583670289) (lf 7583670289)) (node (lf 9224371956933029675162) (lf 6936777493816350752788) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1056893)) (node (node (lf 85771907383428) (lf 917528) (lf 85771907383428) (lf 85771907383428)) (node (lf 991289) (lf 909832138022010900) (lf 991289) (lf 991289)) (node (lf 1990851) (lf 1044936275599491108) (lf 1990851) (lf 1990851)) (lf 3506491)) (node (node (lf 8117414155484147122316) (lf 92366493515816) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 680003) (lf 6567707497755597504520) (lf 680003) (lf 680003)) (node (lf 13429788191944845590572) (lf 1062947376379822130) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3482023))) (node (node (node (lf 9463472261) (lf 138551552344136) (lf 9463472261) (lf 9463472261)) (node (lf 1053944579064422538) (lf 9150539919346505515054) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 51132995625029) (lf 6789167508031340363788) (lf 51132995625029) (lf 51132995625029)) (lf 16846315707)) (node (node (lf 702640716170477700) (lf 119856431841296) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 102266796662930) (lf 138552827412566) (lf 102266796662930) (lf 102266796662930)) (node (lf 123709890978005) (lf 8117414150532183326740) (lf 123709890978005) (lf 123709890978005)) (lf 3293443)) (node (node (lf 18143619751945) (lf 774704902646890524) (lf 18143619751945) (lf 18143619751945)) (node (lf 11585104750433446215706) (lf 860288695306485802) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 129757943210180) (lf 107759924707364) (lf 129757943210180) (lf 129757943210180)) (lf 3162439)) (node (node (lf 1237135) (lf 6862972516317008347180) (lf 1237135) (lf 1237135)) (node (lf 47834058006599) (lf 909801896485879816) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911055) (lf 8560181064089500958776) (lf 16040911055) (lf 16040911055)) (lf 3383707))) (node (node (node (lf 13355901063) (lf 1008923977362178134) (lf 13355901063) (lf 13355901063)) (node (lf 7315234829) (lf 123157516910646) (lf 7315234829) (lf 7315234829)) (node (lf 990909030104334484) (lf 7305757406889440149516) (lf 990909030104334484) (lf 990909030104334484)) (lf 141304224653533)) (node (node (lf 13892706439) (lf 837761893560287256) (lf 13892706439) (lf 13892706439)) (node (lf 7852236857) (lf 1135023662652325972) (lf 7852236857) (lf 7852236857)) (node (lf 794719) (lf 8117477200926966628372) (lf 794719) (lf 794719)) (lf 3490073)) (node (node (lf 14698111123) (lf 1008892084880998428) (lf 14698111123) (lf 14698111123)) (node (lf 499771) (lf 1062954527768805432) (lf 499771) (lf 499771)) (node (lf 66528037642281) (lf 8707691958588081111082) (lf 66528037642281) (lf 66528037642281)) (lf 3342675)) (node (node (lf 15100813469) (lf 11543314476) (lf 15100813469) (lf 15100813469)) (node (lf 12175328519692063694914) (lf 7748461248061741924360) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577880275) (lf 882808888842813500) (lf 16577880275) (lf 16577880275)) (lf 107214597963800))) (node (node (node (lf 79174032212100) (lf 6420169578360718196752) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745452175) (lf 12483166266) (lf 11745452175) (lf 11745452175)) (node (lf 136354475983060) (lf 765693303332306964) (lf 136354475983060) (lf 136354475983060)) (lf 14093889000144529899614)) (node (node (lf 10403094675) (lf 1008901980485435416) (lf 10403094675) (lf 10403094675)) (node (lf 12416639155) (lf 891817738707189768) (lf 12416639155) (lf 12416639155)) (node (lf 2105569) (lf 1044928579017981988) (lf 2105569) (lf 2105569)) (lf 3195179)) (node (node (lf 103914386186389) (lf 6715389554328785485864) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021021) (lf 1044950575089516626) (lf 139100906021021) (lf 139100906021021)) (node (lf 8255266859) (lf 8707908131370195288106) (lf 8255266859) (lf 8255266859)) (lf 3162467)) (node (node (lf 126456052433064) (lf 9150512896649229615148) (lf 126456052433064) (lf 126456052433064)) (node (lf 13893197967) (lf 7453376393276635529224) (lf 13893197967) (lf 13893197967)) (node (lf 16712130803) (lf 8117513256112264724548) (lf 16712130803) (lf 16712130803)) (lf 1008913529384468508))))) (node (node (node (node (node (lf 286725) (lf 107213927022636) (lf 286725) (lf 286725)) (node (lf 3825541157) (lf 9298113870836938735660) (lf 3825541157) (lf 3825541157)) (node (lf 15101190289) (lf 8117513223126915891208) (lf 15101190289) (lf 15101190289)) (node (lf 16577880247) (lf 990899677946413124) (lf 16577880247) (lf 16577880247))) (node (node (lf 2885787659) (lf 756683907067609104) (lf 2885787659) (lf 2885787659)) (node (lf 385069) (lf 13825065032) (lf 385069) (lf 385069)) (node (lf 16644833492) (lf 891794094777729044) (lf 16644833492) (lf 16644833492)) (lf 2056439)) (node (node (lf 12013756563) (lf 100063074762776) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 1004384090159480844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942187) (lf 882803388063301668) (lf 942187) (lf 942187)) (lf 3244337)) (node (node (lf 103914654638229) (lf 9297933724652820332584) (lf 103914654638229) (lf 103914654638229)) (node (lf 1135011022429847708) (lf 129755190820972) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 15906726059) (lf 828760195756130354) (lf 15906726059) (lf 15906726059)) (lf 3178857))) (node (node (node (lf 1089541) (lf 107214866546746) (lf 1089541) (lf 1089541)) (node (lf 102816082665643) (lf 954858784151896110) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410953392339) (lf 666609718449569804) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712016057) (lf 990902976481296458) (lf 16712016057) (lf 16712016057))) (node (node (lf 9887652997286160605194) (lf 8264925050528321617936) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11216124825265393434640) (lf 116562057658446) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 68725987057755) (lf 801722105317441556) (lf 68725987057755) (lf 68725987057755)) (lf 1056881)) (node (node (lf 116558702747780) (lf 117655261069336) (lf 116558702747780) (lf 116558702747780)) (node (lf 136901614297257) (lf 105015306240036) (lf 136901614297257) (lf 136901614297257)) (node (lf 7047258181) (lf 909830483788398628) (lf 7047258181) (lf 7047258181)) (lf 3440961)) (node (node (lf 221207) (lf 119858042454056) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 7748299118475156291592) (lf 1613893) (lf 1613893)) (node (lf 1135037413930598572) (lf 846777892800528440) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3424633))) (node (node (node (lf 13221666949) (lf 14631329882) (lf 13221666949) (lf 13221666949)) (node (lf 7315234859) (lf 1135002771931398190) (lf 7315234859) (lf 7315234859)) (node (lf 64327135158293) (lf 6936777489418304241676) (lf 64327135158293) (lf 64327135158293)) (lf 2072701)) (node (node (lf 1171471) (lf 927820695592353808) (lf 1171471) (lf 1171471)) (node (lf 4094107699) (lf 136354475212896) (lf 4094107699) (lf 4094107699)) (node (lf 139103053766813) (lf 7748515297854340235284) (lf 139103053766813) (lf 139103053766813)) (lf 3178765)) (node (node (lf 10330428900450345598984) (lf 9150368772665060474908) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001394393259) (lf 860288695843356722) (lf 138001394393259) (lf 138001394393259)) (node (lf 15638257863) (lf 990907372917112868) (lf 15638257863) (lf 15638257863)) (lf 3244363)) (node (node (lf 2214830105) (lf 783720900679024684) (lf 2214830105) (lf 2214830105)) (node (lf 127007486173319) (lf 7231889363602151653384) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584211049) (lf 945857084602859576) (lf 7584211049) (lf 7584211049)) (lf 878287698908119056))) (node (node (node (lf 40133852209157) (lf 123158389456992) (lf 40133852209157) (lf 40133852209157)) (node (lf 103915460059277) (lf 954863184077553718) (lf 103915460059277) (lf 103915460059277)) (node (lf 16577650899) (lf 846753703544717324) (lf 16577650899) (lf 16577650899)) (lf 1153060609606910140)) (node (node (lf 1140957193) (lf 783720896249823256) (lf 1140957193) (lf 1140957193)) (node (lf 7852236837) (lf 1117015860944175200) (lf 7852236837) (lf 7852236837)) (node (lf 1827035) (lf 945837293393559572) (lf 1827035) (lf 1827035)) (lf 3490077)) (node (node (lf 51129237069837) (lf 123155772080156) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107771) (lf 891820491177246788) (lf 8389107771) (lf 8389107771)) (node (lf 108807456308923179341512744) (lf 8707709972986590625834) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3539287)) (node (node (lf 3020234789) (lf 1116987273641525292) (lf 3020234789) (lf 3020234789)) (node (lf 129207314800843) (lf 7231970428395444469768) (lf 129207314800843) (lf 129207314800843)) (node (lf 1126035163082014898) (lf 8707908141265799938108) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 116561319460888)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878301994572759086) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 1008900882047959084) (lf 57727112224777) (lf 57727112224777)) (node (lf 15034073232) (lf 8707908112678497615880) (lf 15034073232) (lf 15034073232)) (node (lf 2039929) (lf 7748542346939895201862) (lf 2039929) (lf 2039929))) (node (node (lf 10403029131) (lf 6715389541134645952528) (lf 10403029131) (lf 10403029131)) (node (lf 925743) (lf 917576) (lf 925743) (lf 925743)) (node (lf 138003542139083) (lf 1044916484390027284) (lf 138003542139083) (lf 138003542139083)) (lf 2023615)) (node (node (lf 1946361877) (lf 117653516124184) (lf 1946361877) (lf 1946361877)) (node (lf 8120639543) (lf 891817738975625228) (lf 8120639543) (lf 8120639543)) (node (lf 1990885) (lf 1044932977064558628) (lf 1990885) (lf 1990885)) (lf 3408183)) (node (node (lf 103914386137229) (lf 819747495990444072) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564847) (lf 6272523563778688778248) (lf 1564847) (lf 1564847)) (node (lf 16846250155) (lf 7453367409167124955186) (lf 16846250155) (lf 16846250155)) (lf 3178861))) (node (node (node (lf 4630585349) (lf 1135014320964337722) (lf 4630585349) (lf 4630585349)) (node (lf 129205167038635) (lf 117659421818926) (lf 129205167038635) (lf 129205167038635)) (node (lf 133605361377491) (lf 846753699786424332) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615675) (lf 8560280157574954451026) (lf 8389615675) (lf 8389615675))) (node (node (lf 95117487743115) (lf 100065222246416) (lf 95117487743115) (lf 95117487743115)) (node (lf 7718002739) (lf 117661971955796) (lf 7718002739) (lf 7718002739)) (node (lf 68725718605853) (lf 8117396136133673811988) (lf 68725718605853) (lf 68725718605853)) (lf 17249018081)) (node (node (lf 5838921751) (lf 756690504137375772) (lf 5838921751) (lf 5838921751)) (node (lf 136351858475176) (lf 108864469516324) (lf 136351858475176) (lf 136351858475176)) (node (lf 7315693605) (lf 1062952873400696868) (lf 7315693605) (lf 7315693605)) (lf 3547567)) (node (node (lf 1319063) (lf 138549740404776) (lf 1319063) (lf 1319063)) (node (lf 11953940565910645915652) (lf 666607519426314248) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 138554371768492) (lf 8117450199120411656248) (lf 138554371768492) (lf 138554371768492)) (lf 3187075))) (node (node (node (lf 9597689991) (lf 16913031292) (lf 9597689991) (lf 9597689991)) (node (lf 33538124898317) (lf 12214403126) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327135043605) (lf 7231952416195958210572) (lf 64327135043605) (lf 64327135043605)) (lf 114852675792889672658419772)) (node (node (lf 9731956875) (lf 1116971880479064080) (lf 9731956875) (lf 9731956875)) (node (lf 4094058517) (lf 138555109113976) (lf 4094058517) (lf 4094058517)) (node (lf 139103053717661) (lf 7453376399873705295892) (lf 139103053717661) (lf 139103053717661)) (lf 3375377)) (node (node (lf 6107144219) (lf 819740901605031964) (lf 6107144219) (lf 6107144219)) (node (lf 138001260044443) (lf 1044940128856637490) (lf 138001260044443) (lf 138001260044443)) (node (lf 16577781959) (lf 1062977062656868388) (lf 16577781959) (lf 16577781959)) (lf 3359055)) (node (node (lf 2214797329) (lf 7822239236948668891180) (lf 2214797329) (lf 2214797329)) (node (lf 1035945575395639430) (lf 765686711228645384) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13577380161132323242088) (lf 8707908139066776682552) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 963877532305375248))) (node (node (node (lf 79791760605864921497911300) (lf 1135043458626453624) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103365704237196) (lf 1135007169977909302) (lf 103365704237196) (lf 103365704237196)) (node (lf 16577650839) (lf 8560181039900245147660) (lf 16577650839) (lf 16577650839)) (lf 1153060608667254972)) (node (node (lf 88520417976457) (lf 927836086473162776) (lf 88520417976457) (lf 88520417976457)) (node (lf 11363716799950966112276) (lf 107764958093380) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1585337444088922204) (lf 1044916485195890708) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3490079)) (node (node (lf 51131384569869) (lf 954848890426392604) (lf 51131384569869) (lf 51131384569869)) (node (lf 1024061) (lf 945864786217418822) (lf 1024061) (lf 1024061)) (node (lf 136355080093924) (lf 7453376411968333201450) (lf 136355080093924) (lf 136355080093924)) (lf 3375457)) (node (node (lf 15503581353) (lf 117659287601196) (lf 15503581353) (lf 15503581353)) (node (lf 1053962173196812426) (lf 8707709954294892953608) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8121131093) (lf 7748524331441874059332) (lf 8121131093) (lf 8121131093)) (lf 13087146008)))) (node (node (node (node (lf 1597573) (lf 963877534318641198) (lf 1597573) (lf 1597573)) (node (lf 12416524425) (lf 1135001672419770412) (lf 12416524425) (lf 12416524425)) (node (lf 50033618231379) (lf 6272559594774731063308) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872528070710259417144) (lf 8117513257211776352326) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13624270987) (lf 7822194185559232315408) (lf 13624270987) (lf 13624270987)) (node (lf 7583670313) (lf 116555749425224) (lf 7583670313) (lf 7583670313)) (node (lf 138003407790235) (lf 6936741465019331723284) (lf 138003407790235) (lf 138003407790235)) (lf 2105473)) (node (node (lf 5704491029) (lf 14362001432) (lf 5704491029) (lf 5704491029)) (node (lf 66524279136281) (lf 801722103908155412) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892547) (lf 882806686598234148) (lf 1892547) (lf 1892547)) (lf 3359035)) (node (node (lf 8117288054694580748428) (lf 954855485617012776) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 565315) (lf 8559919828922833928200) (lf 565315) (lf 565315)) (node (lf 110016824881924623630630956) (lf 909824989048946738) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3285391))) (node (node (node (lf 2483200005) (lf 117660831105096) (lf 2483200005) (lf 2483200005)) (node (lf 1053944579064430763) (lf 136351119769646) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8929206032956583854226) (lf 1044912086343516172) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980599003) (lf 1044956067614490716) (lf 16980599003) (lf 16980599003))) (node (node (lf 95118293082253) (lf 79172353982480) (lf 95118293082253) (lf 95118293082253)) (node (lf 133603213631667) (lf 136353669906516) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718556701) (lf 7305757411287486660628) (lf 68725718556701) (lf 68725718556701)) (lf 3195139)) (node (node (lf 14429642887) (lf 8264898035527627112476) (lf 14429642887) (lf 14429642887)) (node (lf 67624059232299) (lf 129755190755364) (lf 67624059232299) (lf 67624059232299)) (node (lf 15906709733) (lf 990899676335603748) (lf 15906709733) (lf 15906709733)) (lf 3260741)) (node (node (lf 1269903) (lf 1008898683024703528) (lf 1269903) (lf 1269903)) (node (lf 125357547602052) (lf 846751500763168776) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449731119) (lf 7453376419664914595896) (lf 7449731119) (lf 7449731119)) (lf 3416479))) (node (node (node (lf 1171591) (lf 1008922877850550356) (lf 1171591) (lf 1171591)) (node (lf 7315234853) (lf 116560447045686) (lf 7315234853) (lf 7315234853)) (node (lf 14832804037) (lf 8707691942095406694412) (lf 14832804037) (lf 14832804037)) (lf 139105067180253)) (node (node (lf 11745222795) (lf 1008892084880637976) (lf 11745222795) (lf 11745222795)) (node (lf 7852154901) (lf 1117005965339525198) (lf 7852154901) (lf 7852154901)) (node (lf 1135030266232520860) (lf 8707754996888236507156) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3408153)) (node (node (lf 12550643867) (lf 10469572636) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 882810542673657912) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 62129454243913) (lf 7231952432688632627242) (lf 62129454243913) (lf 62129454243913)) (lf 3162451)) (node (node (lf 6509830161) (lf 9150404810258172526636) (lf 6509830161) (lf 6509830161)) (node (lf 57729259986953) (lf 7231952413996934955016) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986896947) (lf 8117450201319434911804) (lf 7986896947) (lf 7986896947)) (lf 1135014318145765392))) (node (node (node (lf 92918464454791) (lf 9663873040) (lf 92918464454791) (lf 92918464454791)) (node (lf 129754989961356) (lf 116560715481146) (lf 129754989961356) (lf 129754989961356)) (node (lf 16711868629) (lf 990868891620835340) (lf 16711868629) (lf 16711868629)) (lf 1007735)) (node (node (lf 720655664502898824) (lf 1116987273641295896) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1396180759429439538) (lf 860285394489851912) (lf 1396180759429439538) (lf 1396180759429439538)) (node (lf 1843421) (lf 882798990016725028) (lf 1843421) (lf 1843421)) (lf 3309861)) (node (node (lf 85837127663780156267462668) (lf 1116978477548830748) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107741) (lf 108864469893190) (lf 8389107741) (lf 8389107741)) (node (lf 136355080077480) (lf 8560199070791429079082) (lf 136355080077480) (lf 136355080077480)) (lf 3490145)) (node (node (lf 15503646895) (lf 136350985551916) (lf 15503646895) (lf 15503646895)) (node (lf 12322920488879339913230) (lf 8560172030501967134728) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8121147479) (lf 8117477227315245695044) (lf 8121147479) (lf 8121147479)) (lf 107212853280796)))) (node (node (node (node (lf 1204363) (lf 13087719478) (lf 1204363) (lf 1204363)) (node (lf 127555698237576) (lf 8264961095818015064110) (lf 127555698237576) (lf 127555698237576)) (node (lf 102157552558725185994768402) (lf 7305577262904345001996) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130745) (lf 8707908146763358076998) (lf 16712130745) (lf 16712130745))) (node (node (lf 7453250302387237781643) (lf 6715398548333900709904) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 335889) (lf 1135030259721961544) (lf 335889) (lf 335889)) (node (lf 9224371956933029609626) (lf 7231925398996240449556) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8658034801)) (node (node (lf 954848892909928580) (lf 16643981336) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120639513) (lf 1004413777510744084) (lf 8120639513) (lf 8120639513)) (node (lf 1089999768121016514) (lf 1062950674377408548) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3522875)) (node (node (lf 8117414157133615890572) (lf 1134999473396187176) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1614019) (lf 6789068426640514777096) (lf 1614019) (lf 1614019)) (node (lf 13429788193594314358828) (lf 7231970454783723536440) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3539313))) (node (node (node (lf 10000343173) (lf 13826023502) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 1008901981559586862) (lf 1417261) (lf 1417261)) (node (lf 64327672045651) (lf 6936741460621285212172) (lf 64327672045651) (lf 64327672045651)) (lf 16846250203)) (node (node (lf 774698310208405636) (lf 123154966773776) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 133053390700723) (lf 123159932829786) (lf 133053390700723) (lf 133053390700723)) (node (lf 139103322218715) (lf 8560136008302017871892) (lf 139103322218715) (lf 139103322218715)) (lf 3318163)) (node (node (lf 31337759285257) (lf 94568469331996) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399648939) (lf 860290894329774122) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892455) (lf 1044943972181000228) (lf 1892455) (lf 1892455)) (lf 3211591)) (node (node (lf 1564823) (lf 783720897994670124) (lf 1564823) (lf 1564823)) (node (lf 47833655336967) (lf 1044909887320260616) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040911023) (lf 8707755016679445807160) (lf 16040911023) (lf 16040911023)) (lf 3408255))) (node (node (node (lf 1630343) (lf 1117010368419266646) (lf 1630343) (lf 1630343)) (node (lf 33538124849165) (lf 12214730806) (lf 33538124849165) (lf 33538124849165)) (node (lf 1761367) (lf 7748479264659274694668) (lf 1761367) (lf 1761367)) (lf 141304224653501)) (node (node (lf 13892968591) (lf 92363808899096) (lf 13892968591) (lf 13892968591)) (node (lf 3825508373) (lf 1008923971792142422) (lf 3825508373) (lf 3825508373)) (node (lf 778331) (lf 8560199058696801173524) (lf 778331) (lf 778331)) (lf 3522841)) (node (node (lf 12550627467) (lf 85769423749148) (lf 12550627467) (lf 12550627467)) (node (lf 4094124077) (lf 1062950674377728056) (lf 4094124077) (lf 4094124077)) (node (lf 62129453998121) (lf 7231970447087142141994) (lf 62129453998121) (lf 62129453998121)) (lf 3359063)) (node (node (lf 15100813457) (lf 954857684640268332) (lf 15100813457) (lf 15100813457)) (node (lf 12175256455500754599946) (lf 8117396129536604045320) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577880243) (lf 8560181066288524214332) (lf 16577880243) (lf 16577880243)) (lf 107214866432024))) (node (node (node (lf 92368171745412) (lf 85771570872336) (lf 92368171745412) (lf 92368171745412)) (node (lf 16040452267) (lf 136351925076026) (lf 16040452267) (lf 16040452267)) (node (lf 15034138836) (lf 801722100888141844) (lf 15034138836) (lf 15034138836)) (lf 2105595)) (node (node (lf 12013707411) (lf 95665028186136) (lf 12013707411) (lf 12013707411)) (node (lf 12416639127) (lf 909832137216704520) (lf 12416639127) (lf 12416639127)) (node (lf 1843361) (lf 1062942977795899428) (lf 1843361) (lf 1843361)) (lf 3244331)) (node (node (lf 103914386186381) (lf 774711499716657192) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100905906333) (lf 115461539659858) (lf 139100905906333) (lf 139100905906333)) (node (lf 7181262891) (lf 1044928579823796266) (lf 7181262891) (lf 7181262891)) (lf 3228003)) (node (node (lf 126455515512966) (lf 7896161321232462676012) (lf 126455515512966) (lf 126455515512966)) (node (lf 16040714439) (lf 8707754990291166740488) (lf 16040714439) (lf 16040714439)) (node (lf 16712130791) (lf 8560235113882099269700) (lf 16712130791) (lf 16712130791)) (lf 1116999920441557020))))) (node (node (node (node (node (lf 90119) (lf 13087637548) (lf 90119) (lf 90119)) (node (lf 2751766537) (lf 8265105209906579554348) (lf 2751766537) (lf 2751766537)) (node (lf 1835214) (lf 945830696323792904) (lf 1835214) (lf 1835214)) (node (lf 16577781975) (lf 8707908145663846449220) (lf 16577781975) (lf 16577781975))) (node (node (lf 5033271307) (lf 92368640737296) (lf 5033271307) (lf 5033271307)) (node (lf 7583686701) (lf 14227767368) (lf 7583686701) (lf 7583686701)) (node (lf 1794139) (lf 909808493555646484) (lf 1794139) (lf 1794139)) (lf 2056431)) (node (node (lf 14161240211) (lf 1116992771199516696) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 105012755988492) (lf 1515577) (lf 1515577)) (node (lf 106994141370981130044981282) (lf 891810587452260388) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391797)) (node (node (lf 103914654638221) (lf 783718698971414568) (lf 103914654638221) (lf 103914654638221)) (node (lf 138551150084252) (lf 129757338304620) (lf 138551150084252) (lf 138551150084252)) (node (lf 16040943819) (lf 7231970451485188653106) (lf 16040943819) (lf 16040943819)) (lf 3211625))) (node (node (node (lf 872488965) (lf 13087752250) (lf 872488965) (lf 872488965)) (node (lf 96218878664843) (lf 1008901980485648430) (lf 96218878664843) (lf 96218878664843)) (node (lf 133605092925651) (lf 765688905285795852) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153058410315186360) (lf 8707908148962381332554) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 9887652997285959254020) (lf 783705507516235792) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1466419) (lf 119860592590926) (lf 1466419) (lf 1466419)) (node (lf 53332555816989) (lf 6936804515414115024916) (lf 53332555816989) (lf 53332555816989)) (lf 1056865)) (node (node (lf 1237015) (lf 123152819290136) (lf 1237015) (lf 1237015)) (node (lf 12416630952) (lf 105015708942372) (lf 12416630952) (lf 12416630952)) (node (lf 7047258149) (lf 945859281344233508) (lf 7047258149) (lf 7047258149)) (lf 3473729)) (node (node (lf 188431) (lf 123156577386536) (lf 188431) (lf 188431)) (node (lf 11953940565910847266882) (lf 8117233999950018412552) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 130307833233580) (lf 7305793459875714990136) (lf 130307833233580) (lf 130307833233580)) (lf 3449251))) (node (node (node (lf 882786900221427845) (lf 15033983072) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 33538124898341) (lf 9298276001523035996206) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327672045637) (lf 8707664920497642422284) (lf 64327672045637) (lf 64327672045637)) (lf 68727732019293)) (node (node (lf 3154255887) (lf 954842293356625936) (lf 3154255887) (lf 3154255887)) (node (lf 3825623077) (lf 138553498501216) (lf 3825623077) (lf 3825623077)) (node (lf 139103322218709) (lf 8117450179329202356244) (lf 139103322218709) (lf 139103322218709)) (lf 3244301)) (node (node (lf 10330428900450345582600) (lf 9297942725255005323292) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 138001394393243) (lf 882810542271004722) (lf 138001394393243) (lf 138001394393243)) (node (lf 1908967) (lf 1062964968028782628) (lf 1908967) (lf 1908967)) (lf 3260747)) (node (node (lf 2214830097) (lf 9150368781461153497132) (lf 2214830097) (lf 2214830097)) (node (lf 1035945575865442498) (lf 7305676339897124077576) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584194665) (lf 8560280143281303289912) (lf 7584194665) (lf 7584194665)) (lf 878297594512916496))) (node (node (node (lf 40133852274697) (lf 1117015865977405536) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304812884139) (lf 963870383332311094) (lf 130304812884139) (lf 130304812884139)) (node (lf 14430134423) (lf 7305793435686459179020) (lf 14430134423) (lf 14430134423)) (lf 1153060609606779068)) (node (node (lf 10035172900632860393480) (lf 819749693805658136) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7852236821) (lf 1135030259722092640) (lf 7852236821) (lf 7852236821)) (node (lf 1827031) (lf 8560280123490093989908) (lf 1827031) (lf 1827031)) (lf 3522845)) (node (node (lf 33537050976269) (lf 10469900316) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 1044942878508122180) (lf 68723570860061) (lf 68723570860061)) (node (lf 108807751456828358694338600) (lf 7305793452179133595690) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3277149)) (node (node (lf 88255274378863047984037892) (lf 1135001672419442732) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1053962173398212802) (lf 7305757404690416893960) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8121131123) (lf 1044938475428446268) (lf 8121131123) (lf 8121131123)) (lf 117660831105048)))) (node (node (node (node (lf 1106053) (lf 878304193596047406) (lf 1106053) (lf 1106053)) (node (lf 3825541129) (lf 9150593961442522431532) (lf 3825541129) (lf 3825541129)) (node (lf 15034073232) (lf 1044909888126124040) (lf 15034073232) (lf 15034073232)) (node (lf 66528306077753) (lf 8560199086184591867974) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11476770955) (lf 774698305577123856) (lf 11476770955) (lf 11476770955)) (node (lf 7583686673) (lf 16643981384) (lf 7583686673) (lf 7583686673)) (node (lf 138003542139035) (lf 1062930883167944724) (lf 138003542139035) (lf 138003542139035)) (lf 1958111)) (node (node (lf 46731190542357) (lf 7516782616) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655849) (lf 1044940126306500620) (lf 3825655849) (lf 3825655849)) (node (lf 1876163) (lf 1062947375842476068) (lf 1876163) (lf 1876163)) (lf 3424567)) (node (node (lf 121508719730837) (lf 100066832859176) (lf 121508719730837) (lf 121508719730837)) (node (lf 499769) (lf 6936606350433440595976) (lf 499769) (lf 499769)) (node (lf 15772246187) (lf 882803391284674610) (lf 15772246187) (lf 15772246187)) (lf 3244397))) (node (node (node (lf 1409392645) (lf 589859) (lf 1409392645) (lf 1409392645)) (node (lf 102816082649227) (lf 119858445107246) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056162730178) (lf 882782497342259212) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8255135803) (lf 8707854110164899299410) (lf 8255135803) (lf 8255135803))) (node (node (lf 95118293049483) (lf 819734304535265296) (lf 95118293049483) (lf 95118293049483)) (node (lf 63225610002451) (lf 119860995244116) (lf 63225610002451) (lf 63225610002451)) (node (lf 68725987057749) (lf 8560117993903508357140) (lf 68725987057749) (lf 68725987057749)) (lf 141304157634784)) (node (node (lf 12282159251) (lf 92369446043676) (lf 12282159251) (lf 12282159251)) (node (lf 16644513960) (lf 111063492804644) (lf 16644513960) (lf 16644513960)) (node (lf 7852564549) (lf 103361878130724) (lf 7852564549) (lf 7852564549)) (lf 3178821)) (node (node (lf 1319055) (lf 8265096200508301541416) (lf 1319055) (lf 1319055)) (node (lf 125908377182341) (lf 765686706262540296) (lf 125908377182341) (lf 125908377182341)) (node (lf 1957999) (lf 8560172056890246201400) (lf 1957999) (lf 1957999)) (lf 3219847))) (node (node (node (lf 10134560903) (lf 954876383787122766) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964941) (lf 963870381587365942) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832804051) (lf 7305739392490930634764) (lf 14832804051) (lf 14832804051)) (lf 114852675792889672658288700)) (node (node (lf 9731956871) (lf 1134986279256981520) (lf 9731956871) (lf 9731956871)) (node (lf 7852236851) (lf 954876378217087054) (lf 7852236851) (lf 7852236851)) (node (lf 1135030266232520916) (lf 7748524305053594992660) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3440913)) (node (node (lf 6107389979) (lf 102265050841116) (lf 6107389979) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 1062954527366152242) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2023655) (lf 127551134302244) (lf 2023655) (lf 2023655)) (lf 3440975)) (node (node (lf 270361) (lf 7896026213243641315372) (lf 270361) (lf 270361)) (node (lf 8486466157489704943750) (lf 6789203534629336137736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990771) (lf 1044936276405190712) (lf 1990771) (lf 1990771)) (lf 981891930814890000))) (node (node (node (lf 79791760605869319544422404) (lf 702640708586242064) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 129754989961386) (lf 12482838586) (lf 129754989961386) (lf 129754989961386)) (node (lf 135804116164759) (lf 8707754992490189996044) (lf 135804116164759) (lf 135804116164759)) (lf 1056891)) (node (node (lf 9731940489) (lf 963864884028997656) (lf 9731940489) (lf 9731940489)) (node (lf 11363716799950965997588) (lf 860268901815189512) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 12987084341976450695200) (lf 1062930883705405460) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3178789)) (node (node (lf 85835946946058649289785356) (lf 9298113862040845713436) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094009373) (lf 990900782491205702) (lf 4094009373) (lf 4094009373)) (node (lf 1117020816129425576) (lf 8560181056392919564330) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3408225)) (node (node (lf 12282306695) (lf 119858310889516) (lf 12282306695) (lf 12282306695)) (node (lf 8634058124478159274122) (lf 7453367386077380771848) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8389566549) (lf 8117459212916736180292) (lf 8389566549) (lf 8389566549)) (lf 136352529055768)))) (node (node (node (node (lf 1138823) (lf 1008913530592428078) (lf 1138823) (lf 1138823)) (node (lf 15637881001) (lf 9298276000423524368428) (lf 15637881001) (lf 15637881001)) (node (lf 50033483997203) (lf 6567707499954620760076) (lf 50033483997203) (lf 50033483997203)) (node (lf 13872528070710125199416) (lf 945864781184254022) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 11476885643) (lf 7895981161854204739600) (lf 11476885643) (lf 11476885643)) (node (lf 368657) (lf 1135023662652096584) (lf 368657) (lf 368657)) (node (lf 9224371956933029675210) (lf 8707628896098669903892) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8658067577)) (node (node (lf 117108525670547) (lf 14630469656) (lf 117108525670547) (lf 117108525670547)) (node (lf 466985) (lf 882810540257738772) (lf 466985) (lf 466985)) (node (lf 1990891) (lf 891813885987192868) (lf 1990891) (lf 1990891)) (lf 3391803)) (node (node (lf 8117414157133615939732) (lf 963862685005971496) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 581699) (lf 8707493781512778776584) (lf 581699) (lf 581699)) (node (lf 13429734148749317144620) (lf 990889782341763122) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3441009))) (node (node (node (lf 4630683653) (lf 119859854393416) (lf 4630683653) (lf 4630683653)) (node (lf 1053937981860438154) (lf 138550143057966) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8929206034056095482002) (lf 1062926485121433612) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980598971) (lf 1062970466124005468) (lf 16980598971) (lf 16980598971))) (node (node (lf 95118293049477) (lf 116557896908816) (lf 95118293049477) (lf 95118293049477)) (node (lf 133602945163411) (lf 138552693194836) (lf 133602945163411) (lf 133602945163411)) (node (lf 12839492374438441861204) (lf 7453331363877431509012) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3219847)) (node (node (lf 14429905047) (lf 6420241642551826022428) (lf 14429905047) (lf 14429905047)) (node (lf 11584825526706189451290) (lf 12818743332) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15638241477) (lf 1044942872669356068) (lf 15638241477) (lf 15638241477)) (lf 3293509)) (node (node (lf 1564827) (lf 9298167911833444024360) (lf 1564827) (lf 1564827)) (node (lf 1026937276495052932) (lf 882780298319003656) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943823) (lf 7748524324844804292664) (lf 16040943823) (lf 16040943823)) (lf 3539325))) (node (node (node (lf 13355835527) (lf 1117009268907638868) (lf 13355835527) (lf 13355835527)) (node (lf 4094009357) (lf 117659958689846) (lf 4094009357) (lf 4094009357)) (node (lf 14832803989) (lf 828739305035202572) (lf 14832803989) (lf 14832803989)) (lf 139105067180221)) (node (node (lf 13892706443) (lf 85769423388696) (lf 13892706443) (lf 13892706443)) (node (lf 4094107685) (lf 1135020364117442638) (lf 4094107685) (lf 4094107685)) (node (lf 1135028616763703452) (lf 891794097865015316) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3424537)) (node (node (lf 14698127515) (lf 954848888547246108) (lf 14698127515) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 891817741928415288) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66527500755017) (lf 8117396148228301717546) (lf 66527500755017) (lf 66527500755017)) (lf 3227987)) (node (node (lf 794657) (lf 102266124582956) (lf 794657) (lf 794657)) (node (lf 57729259970569) (lf 7305739390291907379208) (lf 57729259970569) (lf 57729259970569)) (node (lf 8255332403) (lf 8560172059089269456956) (lf 8255332403) (lf 8255332403)) (lf 107212852920344))) (node (node (node (lf 92918464454789) (lf 79172353589264) (lf 92918464454789) (lf 92918464454789)) (node (lf 1433647) (lf 117660227125306) (lf 1433647) (lf 1433647)) (node (lf 16711950551) (lf 8707908114877520871436) (lf 16711950551) (lf 16711950551)) (lf 1007711)) (node (node (lf 5570207763) (lf 95662343831576) (lf 5570207763) (lf 5570207763)) (node (lf 11437512781245968695318) (lf 860288693024784392) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 17248821469) (lf 891806189405683748) (lf 17248821469) (lf 17248821469)) (lf 3326245)) (node (node (lf 85837127663781805736230924) (lf 1134992876326748188) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 103916399599773) (lf 111063493148746) (lf 103916399599773) (lf 103916399599773)) (node (lf 7315742795) (lf 909820591002435626) (lf 7315742795) (lf 7315742795)) (lf 3514795)) (node (node (lf 15503646855) (lf 138550008840236) (lf 15503646855) (lf 15503646855)) (node (lf 13893198023) (lf 8707745983091911983112) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 8560199085085080240196) (lf 8121147447) (lf 8121147447)) (lf 13087506460)))) (node (node (node (node (lf 1597579) (lf 954870335600754742) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 819750797209681966) (lf 1400875) (lf 1400875)) (node (lf 102158438002440724053245970) (lf 7453151215494289850380) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17249018089) (lf 1044943972986585158) (lf 17249018089) (lf 17249018089))) (node (node (lf 1155085) (lf 783705504831881232) (lf 1155085) (lf 1155085)) (node (lf 925737) (lf 136347495825480) (lf 925737) (lf 925737)) (node (lf 9224371956382669815962) (lf 7305712375291212873748) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658034785)) (node (node (lf 116558702747794) (lf 16912449560) (lf 116558702747794) (lf 116558702747794)) (node (lf 3825541145) (lf 1044940126843371540) (lf 3825541145) (lf 3825541145)) (node (lf 1876069) (lf 101162854842404) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 270363) (lf 113260972589096) (lf 270363) (lf 270363)) (node (lf 1630403) (lf 6936642379230459625480) (lf 1630403) (lf 1630403)) (node (lf 139104127639725) (lf 8117414170323392626744) (lf 139104127639725) (lf 139104127639725)) (lf 3277173))) (node (node (node (lf 13221568645) (lf 14227767331) (lf 13221568645) (lf 13221568645)) (node (lf 3020251173) (lf 9150593962542034059310) (lf 3020251173) (lf 3020251173)) (node (lf 51132995624981) (lf 8117333081340843999244) (lf 51132995624981) (lf 51132995624981)) (lf 16846250171)) (node (node (lf 774704907479523466) (lf 9664593936) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 133053122240658) (lf 14630649946) (lf 133053122240658) (lf 133053122240658)) (node (lf 123709890977949) (lf 8707709960891962720276) (lf 123709890977949) (lf 123709890977949)) (lf 3211529)) (node (node (lf 84626873552489231146975240) (lf 95667980976156) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 103916399648923) (lf 882810541734133802) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047274567) (lf 1062958370958917668) (lf 7047274567) (lf 7047274567)) (lf 3342663)) (node (node (lf 1564815) (lf 95669054717996) (lf 1564815) (lf 1564815)) (node (lf 98531217785703672605851654) (lf 1062924286098178056) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040714415) (lf 891813889074315320) (lf 16040714415) (lf 16040714415)) (lf 3441023))) (node (node (node (lf 1122313) (lf 1135024766928781398) (lf 1122313) (lf 1122313)) (node (lf 59927477723173) (lf 136351656640566) (lf 59927477723173) (lf 59927477723173)) (node (lf 12618104422856248672278) (lf 8117414146134136815628) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 141304224522429)) (node (node (lf 1187857) (lf 11274616856) (lf 1187857) (lf 1187857)) (node (lf 7852204069) (lf 1117010363386036310) (lf 7852204069) (lf 7852204069)) (node (lf 778327) (lf 8707773011286746021908) (lf 778327) (lf 778327)) (lf 3375389)) (node (node (lf 14698111115) (lf 1116978477548503068) (lf 14698111115) (lf 14698111115)) (node (lf 4094124061) (lf 105015709433912) (lf 4094124061) (lf 4094124061)) (node (lf 66527500509225) (lf 7305757423382114566186) (lf 66527500509225) (lf 66527500509225)) (lf 3424599)) (node (node (lf 303139) (lf 963864884029227052) (lf 303139) (lf 303139)) (node (lf 12175328513094792527882) (lf 8560117987306438590472) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846315731) (lf 891816088097570876) (lf 16846315731) (lf 16846315731)) (lf 13086818328))) (node (node (node (lf 92368641532038) (lf 702640714223419408) (lf 92368641532038) (lf 92368641532038)) (node (lf 131403384971407) (lf 138550948364346) (lf 131403384971407) (lf 131403384971407)) (node (lf 136354475983060) (lf 828743699055018004) (lf 136354475983060) (lf 136354475983060)) (lf 2105591)) (node (node (lf 14161191059) (lf 1116988373152940056) (lf 14161191059) (lf 14161191059)) (node (lf 16577405111) (lf 1044940126038065160) (lf 16577405111) (lf 16577405111)) (node (lf 876645) (lf 93466273333284) (lf 876645) (lf 876645)) (lf 3309867)) (node (node (lf 121506572230797) (lf 94569274638376) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916332482716) (lf 1044956072647655516) (lf 103916332482716) (lf 103916332482716)) (node (lf 16040960235) (lf 1062942978333311018) (lf 16040960235) (lf 16040960235)) (lf 3260771)) (node (node (lf 126456052383878) (lf 8265096202707324796972) (lf 126456052383878) (lf 126456052383878)) (node (lf 13893165199) (lf 891787500795248648) (lf 13893165199) (lf 13893165199)) (node (lf 16712130775) (lf 945863681672626244) (lf 16712130775) (lf 16712130775)) (lf 1135014318951071772))))))
set_option maxRecDepth 524288 in
private def p26199 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d763dd875c8e9b1eec3a647158f761c52385c7bb0e151e0e3ca879e8ecf1e543b347458f421d12382c7a10e091b1e3d086c68ddb1eb437646b18f5a1ac23aac7ad0ea919ee3e1867a8f031ef433d477f8f8219ea3bec7bf0cf51dee3dc867a8a0f1dfc283476d8efa141a376c77b0a0d1bae3c185068dd31e0428341a98dda06a2370c6eb03511aee37481a8801b1aec00646b58d6a0032358c6b1001913c60e584db09e21dbc3da86e1029605cc3d9862d0c9e1db43dd871505aa0ce222fc4df08bd118626f846087eb13841fa43dd87320f721f0c39907c10f6e1cc83da88430e6c2104f1d89b613ba276c4db09d90ede1ce83b69e37075c7804ef387123bca092c4e502493b661c48ed89dcb0e8c7724ea98aa23aa274ec3a11d3939e61ca8e789e33014c7424ea187423a821dac39d076910ae272842a9e2f010c72c4e53898a394a730c0451cc1100e2748402892f139424b43b3873a0eca1d8c39d07610fbe1d083ee87d30e841f443e787420f9a217c3a3085d0d5e1c4835686a30e241a8434f87120d3a21bc3a3086d10c61d18430879b0e7c1e6447189ce11c2182c38b06090f2e1cf83ca878f0e7c1e343c9873e0f221f5c3a107d50fb61d083ec886b0e8c21a449f89ca127a24dc4e5093512662728498893b139424e4e45874239121e7c39f079d39f61c58e7c8e93010c3a44f1582823c4e3b886d78f4e1b5a141c1f903fe152c1414f118e221d8e3bb87628e1f1e9c3874f0f80aa0702786c225069d3c2e0aa81929e13115c08f4f078a9e151c31343b78a720eda782c693050207021e7c05d0aa20f3a781c0d901aa008a1d5c39507553c0626d86a709dd3bfe31a84c50ccd3bf60e4835f029605ca77dc44d088a37f277cc15f1def03340e04ef583961de40b986e78e5a1b9a779c63706a13b5e76b8d33190610fc69a44f389b613ca778c15100451e963d387a49ddf136c0e584b109dd3bb62a3856e9dd733ac70284431c613ba633f86850cc53b9e0a980af0325317662e8c1b088631621a9c38906a501e602880788e031c7c3804ee581fe10d2771cedd1dbd3b861618023045e05741aa4edf80a207fa76ec54f0a961a4a76dc22506a13b6631b83529daf3b5c644843b19153b5e22484431a8910ce1d184329dab1e2c360c76b0d813b4e1cf854507953b462a381fa86ab0e241aa4ecf871218dc1aa4ecd82aa0662765c58f013608e2764c6970bd6193a763c5250acd3b162de85b90a393b0e0f080850445397e1278085073215f472f81e10112088a760c52b07591cde3b5873698173014605844117e53afe28885130c853af6285850d0c8539462a88e509d7704540b94eb98a6a151c7514eb78d360e4a336c0b5015e19b402a80229d6b0e5429583a88c433a8c35486928c37186c31086929d6702241104eb1844e08a41f64eaf93e2164c5634ead9d5a14c42968e0a9d5b34e42948d3a8d7f1afc3984eab805a0ea2754c2fb1ca10ade0118133056e0c12753c4e70b5a008c0a881c09d4b1ed43704ea38c6618c428e40c3927a129c4f740bf817e00440614ea181220faa74fc635098a19a274ec09107d910ae31c842b09353a6e39487758eee1dd274cc0411cca008a74bc62f029e0ce274ac4e50712190434943b5808a0ed20cec5e302120afa0cdc19b03560672749c1e70f5f01b437886bf8f5e1afa748c78f0de53a3e3ae87bb0da53a3610681e69d1719242cd4e898cc216a2743c209047e079a742c50f0a120f2a741c5770b2d3a0605c81790306070273fc7330f1f1e843c740ed830e03b405c4e7d8c1604dc1824e7b83ce15742cb47438e861eb43774e798a5e00dc22683ac9cef1d0c3d686c49ceb1854739c6db0eee1ea2738c1290bee0be430a870b0f761e8a092c6350935047e0928013023d0206040825504a62e5a040cb8b04b62efa03fc081001e01fa737c56d1cdb186430f86929ccf0e84733459d85fa166602c81fe89ff167427f85989cd7399408d4e698aee166a733c58f01360faa732c0fb01f20702731c38d05052e2627485bf080519b60bc8183015e070407c8b888cd719ac33e866c971302ec011817903062e223acc5ad03811cee3d687428d671acc39d46f98f5a1be235cc6b90eb11e1e29f83be8d6f1adc3c345038ace140c2f8473d8d6e1cf2730c39d08b20eca72fc3df0dff1af437f4e5d8b361d0c3d6878c8e930e7429b83b48d7b1af43a44e5b985e14dc61a4e59873a0ed237ec7a10df9395e3b986d18f361b4272ac1d9016206522d6c131026a008a2d4c5ad0a1616a2099c133025e008a729c63502ae126a728c05d03fd393e38a87bb0f61393607e82be9c9701d403b8022920f0c6c1848319120d310612a8253047e3102724cd5104b630e2723c1ad03660662722c15302ae0fb2721c01b0a2a0802720c1af036a06626c2c2fb0655079e0ef81e69a03144c15a82008fa70b143e98d84988b311461682d318c91f4e3e98d2f058e362a162cd0105b60b1416b8d109033211420a88428fa70b2416f8d028f8f1f1c40c828b0fa536167208d019b0a0b3c1728d009b0b347c1658d849c83344c6c082d31b4938fe18c831b0fdd1f1e14682a30f8d38f6408828d109138ee02a8b8980b20702454c28d054622a2017c02f1712009c0158c12971300bc5cc8031171100be014802f006a2e2a71cc1d70725) (q (ReplayFast.packedGroup 6 0x114422a90370402065428885130a8e0fb4161840316962a9c5448a6f144629345458955150a17e4096814f0c5e07242da873d0e221dfc1c88fe6954f06c40db819516de2db4820848912c52a261dd83d5154e2dec2448b7e91730ec402f9035037a06fc0d8868d08a211c448a8f171512019c07a88b8a0832c3458c816916dd1cf627080cb03511ad639e86b4a07f08cc59c503d846a2ce281dc3f12073037c2054b4b96362cbc1688b4aa06f1a240db845108aa126a81ac38b071a40ce2a8805d040140c62888017040140be2c18e9ca05b09bc060502b810e1bd436480a6a0530fdc733502788c6409602983cca04702242be83e0a04313d423e501f88aa0eda80ec1090bc60b0a80dc5830b45406629b9002a0130e241c69008a02f0e241c68f48a02b06341bf50138a42171c2cb5011810a029a807c4f509b1403600e8120a0171b1c3795009811e08ca802c6f10d6e1bcc3c7852704aa171c80250078c1a0caa802c5970a02158a800c3d50a7e012c1e04ec787a214fc7634329a0020ca2801c03f1cb14006341838b0d1a0c9c3134fff87160e347fec05103f13fee1b68eb69ff318b43bd4ff78e161c8279dcf3b03cd17762f085dc881313d42044f8580463c0c7c24ff59cc608a40f6851c9fe716142d14ff18bea04ac2304fef82c2190424d4e718d3239c27f6c0cd019e008a7f5c6a71fd307542794fe78bf204b417c4fe5825617d422f4fe39f6e03027f0c6f70dd526c625989b09fbf14cc1d54fdd9fba084c1038d1a9fbb2f7c1048bb29fb713cc7ec87130ef13a660478e989f970c547e54fd9862a04a42fb82f89faf096c12a8c349fab096c12a8c2a9fa731541298d1c9fa335341298c769d5f3abc5614fcf826e11c27e6c5f50c213f2e0948fbc9f9305440c94107820e040c0e04fc7884a120a7e2c403080d3f0e0cc8ecd02a608e27e0c1290256295a7dfc011002e01f27dec69f1e7f074479f4fbb801e005c0604fb9839e0db434d831907253ede1c4815503813ed60aa83549ec7019c7b14f619a023d827c7c12d1f1d3ece0c28e649f633e643e94faf8e2e1c8a7b4c08f1ebf161411b4ebb86f63d7a3bbc1551db11b8e26581db1d9915d60a684ab1d7515ce2b985090ae91b860aa8f688dbf16fc75580dd0eee07ac0f680e3879a100a070c14b038e038c0b780e101ca1b8436b813e81c71b8c36f86d70d76038c09f4fa19f42056c15d4fad84ce16a27d5c2671f533aac2054fa780ce05127d0c19d1f420af27d2c58d04713e8e0a083390e2e1b527d0c5e109353e7e01e807a9f3b013403d4f9b82a2045c0ca4e9785523a5a7cbc12d1f2d3e6607e82ba9ce33c74738864e9f2f137c2fc82a905ee3e56389867a9f2710dc22d4f9187460e8424c4f8f8bf20bda0b2c6d102ca039a7c6c01902353d0e2f7811519d53b06760816e8e9f3d0c3a74f8b8dae1b827c4c6e70c9d3e1e02080b889e312cc2784f85844e398a7c1c7150d760ce409382a706093aae06e8eaa9f031b2c39c4f7f8d6e1cc27bec6890cd13dee04d82369ef339940904f77807e0eca0b8c1c5021e051c76081709eeb055c25f81989ee703f409042b384560aca7b8c6e50e513dbe34387b69edb07cc159c2b300453dae0a881531c953da61128ece9ecf02c47534f4b82963d2a7b2c15102a6008a7a5c3671e953d8e09481449ec30c0415f4f5f82aa3b3a7aec151022e065a789c4f31e26051a7adc67f0d0a19a23c9c6cb0f253d6630186928bbb17743494f578ace1adc3784f4f82aa3d3a7aac05300f53d4e11287b7036a3b3a7a8c6991e393d3e11287b71e9b1a1c1aa4f4b8c5a0cea7a4c58504693d1e0eb86a709e519463288f458f2a1c8a3a0c7410ee53d0e3af84609e8307540338f3f89e63c4c0a24f3d80860eca79dc6f70e713ce61c98eb302893cde320849e9e6b02cc0568022857318ec0ac82b906ad3cce06887b7844a398a373c6e70f6d3cc611d82709e5f01440fe4f2d8a8e07f2795c53907613ca60ab849c9e4f15441e64f259d22166a791c1610c821272790c10f02e53c7e394877509e53c360688e629d631a9c7584f058122030277cc63509393b6e2d883bb07e93b0675286d49d671b6c3944eb1863e38e2755c5bf1cc53a2e2a38ede9d0f14dc1d84e818d721cd2738c7950edd0136026804f0381003600686e88f871a643e0c4b31e391efe5cc844517811c7638e87788f7b04242f182c08ca71e54329466d808219b23ddc38d1e091ee60208e80856f0e2c15b45038a46140a277c69f09dd1ed62948e8a8f670c5473847ad87123c323d3c4e51df11e861c68eda8f3f0e54760479b872a3aaa3c3c57d1d651dde1d08eb08ed70e5c3c340ed807603b23a9c6a90ccd1cb62938e8684470784111422183c208821f1c39907c50f061cb83c087bf0e641ef43a9872a0ea21d3c395074d0eb61ca83ac883f0e6c20f43bf872e0efa1e1c3970785106e1cd841a88470e6c211441d87361072395c72d0e551c76396871c8e271cb438946dd8e5a1b720d4c77703511b963bb86e48e3f1ddc3a946db8eee1b6a37bc71f0ded1b2e38f86ca8d871c7c361400d8ed600323b4c76b0ed11b263b586c88f331e6c3cc47518f361d423a0c79b0e811c0e3cd87028e131e9c384475f8f4e1d7a3cac7b50f651c5e3da87168e0f1ed4383477b8f761dea35dc7bb0d75) (ReplayFast.packedGroup 6 0x2f257cc5790b352bde312856c95eb1cac3d54af38e6a0eb2577c01701792bb6009801d01752bae1d68e7f0b2d2a9e740841e95130e241c080b507051ed629a856c8f170fdc205478984c2079a396c5790f690e467488596859301b476a8564858f14fc2b242ab80a23e7a0c7c6491cd101be1c8818f059201bc59b82c70555170e28b823a80df0b241c5838d1da2080c10c90350b861cb429782df165a2bcc58883d3005a04f4226806f0d7e0eaa2e1c2c90b861cb616f8b2a8b870e2c1c685470402006400b8049001e3b441018217043240d42e1852f0e5a1e242e980df0f160b7c0728b068f170e241c580bb031a3ec23c4c3d305be2cb2396c2df15e5174e01683ab0d7e01b22e1c43902410e5613a826d0b0a08ea164c38b071a3b4410b8b5507160e34768821704322bdc5938039040640d45ab83d30a661bac11e823f05922cea194c02d0d861ce41d442c987120e2c1c68235206208ca0c7c391031e0b24293852516550b265b385331665063e1c8818e83f714442d141f99ce605020f1c5831d41063e0c781e280df012c037418f8f12063c1ca8b6a831f1e2481a838b03f22ccc5968b2507a20b24593832915e600b459b85d305aa0b3c5888b29031e19143308b31088e0eac39a8783200e17c20c7c38907060e040b1818f031a08f41338b31160e2c8c22381fb07550b261648b3683f73e0480841f983f60aac16381f8872f003c00c8120865308547ff41f9865200e481a8b7517062d7c29f83d103f20854581804b16250ca6101838b04120c9c5ac42ab8f122d420fdc0390f1240d416982df168a2d245a683d103f2080c0fd86f50de21cdc35b83ab0bda3b1a0fdc1e70e5a08f480b8b3883f30e2c19441e383f61e241ca81e315de2cca0f1c789206a0e2c0fc8b2d166a2c941e885d305920aac5938af303c6080c19441f98f1240d41c5838d05a600e45a48b4f07a21e2c0fc8203151209540f3439596560b4c5a341e3805a2bac1e8853f03c60e541cb8b2f16da2c8c2bc86ed0e5e3ad2155c6830d1a3ffc10a8b270c4e171c3078a9e83f70aac5c185c3206a0e241c5838d16ea2dac3c48b25169e00e40fd85110f1607e41018a8903ce08f4125903c9513080c29f8b428f1707ec288803907120e3400b805104762bd459c820d162e092c0f341fb80720e241c5838d03f60804101801700a22bd458b81e7047a092c81f478987120e2c1c685d7857a0aec28985d5803208022e1cb6b206a175a155c2ab16ce2ccc2e18aff206a2dc41e98b3300722e0410382550ba9170e01c8b811ffe080c12a81e70dea1b2439b879f08720e2c1c680510402144c81a8e430d1206dc2e184f516fe112421d8b1f16f600f477280ff023a1274011807b02c6024406f80a9161d170e34881bf080e104420180df01de2db45878b410563021405142af81de0ab627a841085570abc15882ab15f23ffc10a82c716a90aae1558b011ffe08541638b5a85570aac01c9035055a080c7ff85c315f61acc1e8872f07511bae0f386f50e6e0ea2156c039055a40d412a81e70de21adc2e385650baf0f445ba45c3a06a0e2c1c681f903f63ffc02480170a222bec57e83eb07a20fc43b542ab80720e5415681e30aee095415586e90dd61db439b86f70f1e39ec1d442ada06a0e2c1c6853d0a7e08040288afa85570e241c582ad05562922158c2af206a0e345958af3165a2cd41e88fff0a7e080c2e385650f121e3c1588b2f0aee28cc142859685632db45918579048a165a157d03507120e2c1c685c3040608340fc81fb16562cb459a8049002e144429e802d07ae08ec59182af165e0fac1f8876b0d661cbc3cd42af8af20e540f18389071602241d4872f0dda1ac415882af1491170e81a83890b862d945968b7300720f5c1d487390dee079c16882cb047a098458c8b63202a2c322eacb0b03cd170e5538b2b15d62cd41cb85c3165d0e5e016853f07aa012c1cb81e30aee0ea439787390e621acc37686c31511170e0168aeb0a7e0f54025839703c62db4591857915da1e2c37485650ace17642eb85d50d3a170c3bf876307521cbc39c86b30d860f047f2806e95db0f545764b1787aa2c2e37a8aed8e6e1e6a553c3d500960e5c81a8691037e00ac5be8aed16d22c2c55386f5167e1b045b6806d080640e2585c38903ce0b44165823d162e2d841bf8261031a2c2a5becb7d07aa1e6a5bec02b0a7e0f5402587390e621b0c37b86b700da079c14d856496df14fc1ea8b4296db0e241c68b4b8b1e026c11d4b438de21adc2e3856496271e6c1c587390e621b0c35b806f0ace0c74306832b16bd2a9e29f804b03c615e412581e70dde1bd437886b30dda1b04544c6b70ed60f042ec85d70baa01bc2b285670b623f9434e87630efd0e4681a83910a3e14dc29c838d071614240fd8203040201441c4850b002e143400c82c31512003c1d98b13154e2cb45a482d316e92c4e5998b8315df0b4c5a64aa787120e3411d8aa716462d0c1698b38954f2a9c59b8b2508b20b545884aa783c214fc1cb802b154e2d445c284510af2092c5be81e70bb23f82553c2d308b20ba45894a8996062bcc1698af487230e441da8e59007e2bbc57982e916052a162be83de9173228414688be8e7b14441f543919172137c81a83890d2206fc0d881b707160e341da8f171cb20ec400780110026))) (q (q (ReplayFast.packedGroup 6 0xfec1fc8b751c36171c27a841101ea076423e841d08ba0f7a152c2a51c4a03941de42a58aae039427a83bd1c260f2c1e683fd08ba11a42e383bd16ee2de4152827707be058c05080851aee08ec11b837704e90f7e26c84d10c8a106c282859487bb143458943bd810e028a0c5c6230d2500362868b17077a1434285851f0a1200341ee83df03163244670820d04c20fac0f383f10dde1acc1df83f719ad062e285851f0a12062c64383eb042610f4645841907e21e1435983bf07ee321220cc51f161e13d464284191665062e106826103ce1bbc37a86f30de21b043c786b70aaa10f466d86b309ea155c66683cb079a0ffc23585c70315106e243863508461a4c005841a8ac7133c0ab84d88317336c209818b0ac61654322859b899e13640ab849e8317336c0c585950ac7140420c856283172c6c58e86450c96133c26c8cb7091e062c0e0455787aa012c1df806d07e2037c204455587da0fac106826103ce1bbc35983f1077e121c3aa843d0ba21554211845d079a40846684555841a09840f386ef0d660fc41df84e50dea1b2421e800b07ee334458c848d07f213d4072841b0d26107624285ff08f9106e050816309b21aa424243df99de323c66f841b07d61bbc1f886b3077e0fdc66a43dd87ba33bc64783df0afa325c20b8c8f19de0b94160833d197d0f7e20d86ef0e76077c2e8808707361bb429f8cd507960fc41ef441b841a155420bc2d319450f761ee8c91087a322c20b874b0e761b2c3c68577010e096c2cd80a70c8a058c80744178aee021c1cd8b4707c20fc420a84170796321429f83d500960f0441786b487bb021c106826103ce1bbc37a873b0d922d1c81d80a2801b143428f85091846304c612820d07ba10f43778c21001a2dbc60e400d87960f3422e846b001a0fdc60f44198c1a1212006c3f10eaa1cec2e88577001a121c1f1800b0845003658283ff09ea134420881d905a63edc1608c168013142c28f8509004a004c008800f07362c8c00683bd0012308c6098c2503be17441ee86ef0d661cec3aa8419183e15dc376853f183a0f2c1e683f108ba107c00583de88330fb41f5848707e2106c1df845d079a30721eec20d0a1a147c17282d303ce306c60b824b08323052004c50d0a16147c284800919de323c1ee8b3919a90f7610685d107960f341f8845d05a6328c2aa83dd0dde337c3aa841d07d90f76043820d0aaa1bbc39d83dd090e122467484f50eae0b9465f455583ce09741248cbf192e106619e82c08013142c28f85090736002464885d1167232141e583cd161e0fc422e8c870aee2d1c543883f0e8e1af43c186b90dd2106c2ab8487091217c455a8c8b0c8a11dc2674009841a09840f386ef0d66002420c8ce107d60fdc1f883bf19ad1066106826103ce1bcc3c786f50d921bbc39d81df0736021c2bb8b250aaa10641f04009841a09840f386f30f1e1bbc0ef839b0ba200242aa8b390eb515562bb86ed0b2e1554543475b8ba2083413081e70dea1b243778755199a0f3422e841f00161c023abc4cf09a20dec160470181ca028a004c5d1041a09840f386f50ed21bbc3aa86b307da0fac24383f10842106c004845d079a1dac23e84eb09ea334432484b6883b121c20d43bd97322eb428682d305be2e6c58f8b9c801b1434285851f0a1200940098011001e03dc20e85d10eae0ba45df8b8b05ce2ed4006875b0e020b545d882c106620cf459f8bae801b0e6c20f842108ba121c1e683ed17722eec29f80870aee2a1c41f83bd00191d5e2868b3116820ba42e880f716860b542848b450eae1d145a443bf8a7e0f5402583be9693142454383d51a0e0f2c58783f11a122d1e043857707bd2d1620f845d079a2ce46834b4385aa343a5a0c50905d2174407b850d05ce0b8415f82c116821d6c20f845d079a2ce417d8d1696830cc438082fb1a3a344c59f833d19e12cfe2bc824f1d852ce61ea8a8696632ce45984b3b85f607fa59cc2e905c20afc17d8c2a96630b541748c28883b1434009841d18722cc459bc2d118912cce29f83d50acd2cc661c8b2f85ba2c7c62b4b2d880a0f2a20ec50d002610746a882dd1ba20b4458f8d9a883b1434009841d17822cae1688bd105ba0afc17d8be2964b021c35880a300c62a1a20ec50d0a16147c2848013001e10745924b2788ba11f2592c0f7150e0f546a083cb079a0fdc1f8845d1a86021c2bb83df0e8e1ae420f85d91a220fc415f82c105f60cc468f82d91a5e0cf467f8e5f07ee350a20ec0f7004a004c008800f03be098410681e705ba1bbc39d875505a20b8c592800700962cac1e583cd07e2117420f841d0a0a121c1f683df164d2cae6df8b1f1b252c9e6e18b1f1b292c963aa86b3004a004c008800f07361ac40428087164a0afc1608a8707aa2c9c1e6845d083a121c1f682fb1b852c9e6b9833d1bbd2c96008800f1b2a0fb41f5848707e2107422e83cd1b261dae1ea876a964714340098b1716462c4e6a7801305a20b745898d9905f6373a591c0130a1a0ba416a82e11a1a346c58fc2fb057d2c5e6768c8d05a60b7c58b8ca105f632ba58bc2d3057e3282589c2d1057e3662588c60b1f9d2c3e285850907ee0f2c00b83ea961b021c2bb8e5d07bd1b8e1bd86e2961700c40158b90960f01040918b03803a0302580c6a107262bfe57a861095fb1e8c30a4afb803a) (ReplayFast.packedGroup 6 0x142c1998cdf0d0233fc19980a50d0e192c4c2838f0cca2e6c68f49858d021a1c6958665142a26144c0856b1b2a284a4c2c3171a25192e34080a50d0e261433289f70c960e3c68f49858d0202943438d2b1a26199471c89850ad6285a71cce391a5d285e18d8a16983b0fe473344098d920ef213fc50b0a121a4465080f509d203442e040a985462242052c6870d02199413f84090c96096434386810cca27da001c0a900060292204c409042e353a204c259183a09646c9427f8d0e1a04332850b0d1e34ac69785371a4210241228c1719e62cbc04782370b7e09fc721821b176a0a647298aa1052e0f4c4678d2301e23b4c007805b1fc5394e32480a71a510ca601683289c870a64508c291135128160298ed2881314dc69083071c4a086c5da802d140a28544f185ef07a610246918b0f1a4928162e48bb50a1238e44f383d31a460ff41e384631a4e1104502847314222dcc0eb8f1e9c731924694828d137e38ae2df80a6930b0a7c4c2488185460a7c4404329865201b2712c9f31b270a7c4bf43339a5a0ccc6c94e1386a604047254ddf8d3a17dc6e8c5cd0c2a1e943cb4dc38ee61e642e64d0f8c4a15ca67fc50b19fe343a6ccc31b063224a2307cd2f0c1e344a6cac5eb06363692687cd0f1a5a364e1c78d1c9aef09f42e04d0f8a160ccc67fcc4919bf09641228c1719be33ca199c50b066634b460b824119fa337e047827d046d0cce5c3833299ab023c05e4b878a1a142c2848687170e0bec15f801902b2080413e8354866734b4286850b170a33f45898d0f0666275a4ecc35b13b133360778c751947005c03d4ca1835606d407a4c9f82020afa63ac0ef007602f2638c1d9032531262e389f298870fe47504c1f80a60f2a1eec3dd075130761b68a14982f305c12c8257186d305e616825b1a5930561fe8f189733142c2848b98977703445d8c1d901e92e6e3258a14973309f40fe8017046d2e1e343835106a609f404b8236970b09f411a4b839d8a3fd25c0c1d11e250ade28d82b6963300dc58c4b7f841240125bec0591ec12dee7eb8fd096f307347b14b77896a3d0a278c36509e12dd67ff8ee28f1300c43c44b0d8a5639a2277c3771e9d136e26d84ee8af314cc586424f849e15e23adc02b0eb52c2e01c8b0a8dc30de437047c383b63dd23c3c1cb0f8507860f0878696e71a9c71c4b7184d23da25b7c4e51ca52db61c3815506ad1dae292876a96d7010c7824b699fba08141088bbc8af30214110c5790441048e732812296cf128c78d4b65807a04822a1c5410a861a4a5afc4c316bd2d8e2fb82f696c3023c0458e6296bf10940ab849a96b71454287856c96b315241e54b5780ae07025aac05f041e3f725a8c1d9019e07025a7c447089a339a5a6cb4d05a60b4466b4b4d993e0ba46c94b49969236641748ca096930b4c1688cec968b177416044e989d2034c0e04b41839e050259fc12d0bf20c24154845f1e223e3a59cc39f0aa23a8a3f3c7e70a3921be0e481d3039e21ba59bc4150956338a599c2a905d92cc62db851c965f023c11c4b2b8d021a1c3314b25839605ca591c69f1f992c761ac819296370cf41824b1988860eb2396c03f0e5916ae28b850d0b552c5e04782368e7f1b0c39f4b1385f60af2586c03907512c1618c8aeb828220fe7598392905f1b2c15847bf8062149c129820903cd1dae1eb879a8eb7149c74647578a4e079a3aac58504711d1e3ae84608e5b0854382c05100f91bb602283b68dd303f416046c58f4a1df2271c4e309d2101a35ec62709051ad62bb848907b51ac627384e9084517c629c8f168bb311541d84595849e1cb22b2c0391e760eb22abc4590241155606f840e8a0b075c353862b094a0db47fd8f450c9d108e02983c8883711841ea8614883319040b08354881315dc2958aea87c7017479343dd9efe15921d7c3af05a60b545cc43af97360ba45d8400980120ec21cdc635092d0a962c285a680c7160c1f540618a2207f2006c58f07d90026021803f008a00940098011001e143429c83af0a6e0024006844500c22cac3df4061801e00440098025001a11141ee806100c631e212fc37d04e9018e222851f087e30e428585090a1a018c2ec8b2f1891018e63a820d00c6079c37786b30dea1b042ab8c71079a11743aa80f70846121c1688c4904be0b8c632425f89ea1d5a031c23d0496097c6218c6504720cf459b4061801e00440098025001a10fc22283dd00c235446a58e490a16147c0318d4307d60fc41098b0f09ea35041ea804b077e1cfc361806d01be1042031c0630d8a1cec5a383f1014f13d42034063810e0ef405380df02c6102427a84d907e219145864061801e00440098025001a11141ee850b0a3e142410682a500c238ac1f583f100c6079c37786b3077e0fdc7104063802208f412e82491bd235fc11c833d05a2366a030c253010e111421f8e37041a077c07b8025001e0e6c0f386ef0dea1cec3aa86b10d821b240258e2107960f3422e846900c2018c072807280c70fc40258e21010e2e145c38063014213d41fe816309a21364243841b0a0a0f8a030c10f00c20282152c00f0022004c012800d088a0f74106851f04c2079c37786f50de61acc3aa86c10d921c143c782a487bf2d1c81d83bc854b111421f850b0a3e142415283eb07e20efc28583eb07da0394272851f161e)) (q (ReplayFast.packedGroup 6 0xe437541d3850e074a0eac27d033d074e0f281d31e32226414586cd1389039e0ea84f31cae039a366c03b03d601ea0e9c1e51e32226414589c503a608742a9856b03d2284c4e986a10f6623ca0e9c89913c6027c2df89f911e60c1c06481d30b5e019c07386cf0d9a1b4436b874d0ee60fd41dd8a0902863fac5068473022628025e8c1e906552236151888c867f041419f4b8583920dcc75b4b5596aa03d24c0d02112f22602503c031140e0ac258dc0310006281e80581e68e87189429d43af9ae20f546bd41e59c4a02940f28e25053226a20cfc983179635ac1e98d70827f043409f4177875e2eb41688bd082eb1d0c1f0414782ea067c0bb4143828e06840a14881834a05ca2e5c479023d0a6e4be829b110913c67e7888113020a7444c43298d3213c217cd01500ba16fc5ac40b98a161424345805104fa2e1458d8200814b0be419480b9014a172c5038e7500ea086461b850b0a121a04345827d170a1704100833d1cfa101435e5007890a120c227847081730ca407780a501720ca27fbc24519e12e660ac8e4a940f0be45038b99186d3b4e0948f38940f0be419480ef1f9d24963508f388653172c17c83290a12281c10e85530a6e020461b898304fa40f481883d3124a3b4a503cfcf04fe07745b490208653172c17c850b0a12281c101821d0a6e260c1949031162e3fda194c509130614dc28f827d200e40ec820804b07a63f8c06f8328a06f0a64142831b14853f4614c8fd0940f0be45038537202214245cc89831fef401c81d83d32081396e6a68bbf07ae34e261bcff7186d172e81b8f4f0b95249612d8e5a924324941dd89209e73073c79c5043850a28ca6a0c4550765341e6a08c8505aa341a81dd03b1a71410667b82451a7d3f8e14c8fe29f3b024405e40ed852e233205ccca3007602e465186910d1e00ec0768f9ca07f096c617503d9862096c69f45cb8b9640da7e7c2991f9d40ee1228cf4a0630a64818503791e240da2c9c5931521408614c9020a0230a6480850379cea0be40528299060e0d642858509206e170420290399ca63f5a81bc50913060a6413e88a1151940c61428a289e2705841ab4a079e26281c17c502185220a144c5501580ba07f2503ca0720230a444cd46bf8d7e01ca789c29905f139d614382f896f317dc73a8b78850f0a1c7898fd0940f14245cc89831143401c503824519f60f5467b428785360a1c78988a0986f33f41218c36a00f2efc802c245175d3fde12d8245184d2f061d78bc09dab1a840e78ed49feb394c56c4a158d0e1a0450a4c0f825604a45334bff97fe303c1e88bf89fcb016c23583cc867f0cfc160429393360a4c45a4fe3852e22d27f0c97315b22ddc5734fdd83862e6a7ebc28514793e060e88f809fa30a5c14288a69f0317dc094869f1f013f3e14b829111113e0627987711eff1b5c38787a516c6050416a86109eeb33245a78cec96d316fc20342ef822617b41774b5583ba101a17cc2f913e527f65aa8b6887831a5c2f5861085f30f0417c89fd0432364a17cc0a5078227f41ac8d930ad63da417c4eb586360c244ea42f98ad60be468e4e919a2a3ad45d949fd93fa3a447b18f69920e07a4472831d1d353d8e340868b0c4d3d8618c887093fb3a4418c89fc817305f405c4f4f8436343a7a1c1291e7d3c9e28483d3130634f21e0c3c111e3085c68748ed89ea198a1e0c0a50b960f02396c4731eed172e396853a878314241e085c70b96260c69e8f271a9e23b477148ef88aa3cf2476c5bf03d2172418383590656273447683bb11de11dc72988f0939b073c1c98b9b0e4a273c36b870f02820b5408989cc9e4f171c2e48359051a26f40f48d4f13920c1c47481cf02520e4c39286d70e1e050416a82f293070ff402e83ca8f0b02340be80c08b970f042e38bbd13fa172c034897e8b970a7c4be43c19a9a2efc2e5821313060f042df83fd140e26121e0cbbf1a9a0d64285851f0a1217040f481eb16b234fc503804b13920cac29f83070c1a159c4748785039e1acc1c983c10e4a1c3c7f349839a9a2efc109850912f225f42df8a070ab20f5c1e383cb130634e423a8f1f801e0eca78cc64b1e2716fc2054a079a9a281c5df4f118546223a651c01119450a864be82a1111d239614688e49da73c4469c4ed193ca0a3418989bd03d2272217cc5c90a6e34541018bb31da60be476845d38096174a768c50b0a3e14242e0864b07fa037c68b804b07a60ca217cc5531da217dc17c86149da72ecc4f28e9b07a616fc0f58ed31a2d3c465df83d31a7e0ff402e8ed29e0b0c8c4f24ee3851a26fa76acfd91fee0e4a768c5bf03d207ac76989c91d6b0f4c68b4eb3851a0c444e381e913a93a6e14689c69d2334742e38d1a9d1b13d42b147418e8213ca17cc7a30f561c2c39582f903420e4a73dc3430471281e1ea8d3e93ff073c5cd49fd853e23624e8c6910d1e0afc15e833f020207024e7c12b0252273c23b89d0939b27fc23c8477139a3e3c4fe49ff93a227fc7c78475140d397e1dd846090e30a8c4384979851a0a7c4bc4e5d834a05ba729c1d7173538e6348868f031a39aa13fc27f1b2b06ec07a4cff87aa0f5c6f84cdf9e363a6c5b94b9b8d4e3c7c5b94a179daa01b250ac4c70cc5261614689bc93070a7c4c1489b8b7e1032445c2a31135192e14682a311150cce0838436814b) (ReplayFast.packedGroup 6 0x142c750827d126e248447a8ebb11d225e44b583bb157125ae5688ad315022b3c20a8b3e91eb0d641bf896b06ae052409488f492d725ac1dd897091eb043447a49c794a2298c4e38a66939b2da403549c7877624da4e2c3bb0bea11824dec90514d225341b789fe937707447ed4981969232324bcc6870d1e1a0434587bb093e040c09c451f8532147a49bcb4d1a0d23d60e28ec1028123a6046850f01623bc244cc69d1ba1224e01a8535043a2f44035451f8a3e27ca3ccc4f50ccd1d360f4832b0439147e28f89da8dfb04a47f381130e221b6c5a046eb86d6394a35ec1a707e9147e01a85350a7201ac0f585bf16b207a410e859116d216a447586a509d60c1c34386810b5e073c19589cf09ea199c1ac83931e721c9c4e687990b9a0f5c1ea8df2862715645e6406b833e01ac0e9cfd10c9622620cfc981204225e414489c480d70c4c28480350a16170429a821d060e101403583fd0b520a647eb81d30402067c1b48fdc833f067c13f41d3860e1a1c340868b064a0bf4803866706b2394a0c7c3d707aa34c2035c509006a142c2e08535043a0c1c202806b006a074c29c850b0a1217042d48535043a10140c7827f033e08041928e9b0ab22ef47938d36833f1a443438681033d063e37d83070b22142c28486870b5e070c0d581d90da2156474d83250402005c11b828d031d0c4e81881e5930a278a0e9c1d304a200d429a821d060e142c28485c1080a0a6481c41d38a1614242e08405006a14d410e83071dc601ae506806b1ca5067e007801700b20304274878502fe199a05cc5590da1029601c83ac806b074c0cf80b91126029401a823f04aa079410a85bf01be080c28f821703d609f43758b591af60c4c0158d710096285c163419f833e074c28580a5006a094c12a825101de318c6208235067a311c1698c78833f029401a8253047e09542858509033e40c41898b1713061d32189c509179635ec1ea88e8833f142c28485c1014a00d4129823f04aa14dc818850b033e2c5c5cb8c6b07fa31ba0cfcbcb1ad60f4c1fe8d708173224c0528035047e09540e981e50172067c0e980350a1614242e084051fad02e60e98893014a00d411f825503ca02e40cfc6fd043a14dc2b5827d03d2356c0cf8a5106262a7a05cc4eb0d02074c052803504a608fc12a825103ca1424345903111ea01d449b820101de318c62080b9026e1af249bc253047e09542b58937206e315249bc50b162e356c16f8d7e91eb142c284821d0a6e067c58b8b9718d6260c637419f8a12067a474c9831ae1224e14c8034907f399409c47bf808238e23bec34903811cb62fb83150c291bf613e80ef18811b463518dc309e5194e7c581408af71a9c79f43af839e04341b5883f028500d601a89f2844304140e04035806a079410a8220866b194c391424f8d463cfa110c1e50d021a2c110856b0c4d08860e981e5006a037c10180a50b5e08841d78ed111d227940e7828d0d4a03bc4de824f04fa07a42e389c90da22d7462a8d5b0bee1c2c38787bf0e421df437783930af60cd437c8ec2875f0794052822103a600d406f82030a1614241d780ef182a1bf420285c104ee093c2e385591b7a27ec1e883bb1b621cb450546fd80be080c14686a5049e15644e388f5141e07a479f812913a9093e285851f1b9a314c3c480310dde1bd437c86c9049e0ef46ac8dc104fa3dea1d7cf6903c908860f28219006901ae1ac8b8713b100d64f9806b03a63b8c2df80d1006a2d520eacfc7090901ae0e980df03ca080c052851f043a154c29b856b00d63b444f2828d0d4a26f40f489c903aa0a1c5ea41d58056079c37a86c10f6601ca035c06b03a609fc0d78ee30b7e2d52035c509014a07944c1821d0ad614dc0e980df0406142c28f8c431dc609dc2df827d03d2101c03581d51d6a2f520eac27d04ee142428f803903ce1bbc37a86f30df21cdc3c7822103aa0784601422184422c340f089d313e9088675a8bd880d7080c01581e70dde1bd437986f90d821cdc3c78221075e012c03586fd1b5207846aa43af9bd607846b3422184060f4c1d7889303c208846da80070dfa01aa449cd6d1ae62c3444989f49007114c23846fd86463aca37dc28d1385179e1ac8664806b02940f281d3042e00d22b3c16102b210d21d7c3d309ea0eb470c84471c41063e49b89c2806b0a3406f8203137e142c62185091306147c13e83af0b8e00d4015856703ce1bbc37986f90f1e179c6b78d7507a635a402183b31afa11540c78d788bcf078470783d31bee398471482e919b900d65e48c0103c21be437781e7007200d45fa8e611751159e01581e70dde1bd437c86c100da012c6b781e11c1d0ebe2858c4303be147c1d7880313761bac5fe8c0d180615f429f81e10df61bf435b876d0ace179c60843af8a16310c28f83af17fa30341e88bf71cc230441748baa875f00ac0f386ef0df227e40f083ae93f3389c1ea8e10937700ac0f386ef0dea1be4360806d009635c40f08e10926f24dc0eb8b9b06b20d7c1aa89ba8f5f00ac3ad83d500961eba0e9c0a503a6102c2df8fd10b7e27e444cc89905162712637c3d318dd2f3634e87b29413006403d49f98152310413e8fd093a72f345e285e90f3d224e2f483ac8ee70a8c449474d98ee2e5c1ea8c6e8dd709f45e546d191d23f644e446cf981a381c1e98e1c850f)))) (q (q (ReplayFast.packedGroup 6 0x19364028c03052226a45658323039e0dc475b87250f4a2acc4e785f705df07a452e40ed8df6300c2df880501da0c7414b86a1039e231446789c306e21c94391875f0e121e943ca88b511d2232423988c70bd2273c33a864d04aa0bba608c12b0bea303e18e8a0a8df7300c5e6880515ca2b9c34b83710646073c1c987250e461e5475787a50d2e1bea606cae503d22e1c5344c03853220125fac035142d013e027813897b309541298c2288bf117c2384bcd89d62da25e0c24519e52eae7ea8fd2972f095411f8c96970f04a42fb8f7e8edf12c43b74b738942116a5aec36b0ae9260e2a48982969b15042b84b4983920dac1c94b3f885a17924c0c4af13012cc60a686ba95ff144c28b85c095fb04341b58880883704ac2fa81cf0d420dcc75b8f390e4a1d7c3d2841a910307144408392911b073c35086870d0204a44468b4095d7043c0e78373096a3adc440c7250e521b5c37288808dcf05cc3738ec883f304a42fb81f892730dac1ad8938900b20144f94adf86da26e256ac15d046d2a6634c810d15312b4e1918fb90bd62bfa568c3591371271e34b89c6959f06cc09249c78396271a54fc5190b811d66348868f01ea02c40be80ab0eb12a66259876e9503010408d4a6b8afe1692533c589162d292e34386811495271e1ba89c68edf071478e87710ede1b5c7528881910205024e3c4b30bd6271c78e47b19ff218b41b387b10c9d298e27a8cac900b20147714a518a8215b24e0c28d1381292e3328a178afe169a4f3c5bb1661273e34b85e90c2120164f98b69100a11e44758b69006a273c2dc85a711d9273e7128b6909d620144fb89eb039e044c7dc83190e4a1b5c0a081e9139d277e6de8dbf09ea19246dc49c9863227e2402c0351c4a2da450b89f511d620142ac869d0b7e27a4191861708e627b2402c5b90b4e3c1440281cf1d8a28544f3847313be07a44e484130e4a3fea50bc9f511d61a7471289eb039e0c8c0f489cb0bee04a45054a0f9ce62d02446c88d0cc9185e30b88e893f3073c4fc4a0b822617b40fc49fb86121baa4fcc10d06d62baa4f2c3a30bc61472404c8090a3927660bf80c08b9b17340bb45f9807601f2209c5f9025a1a1c345875f0e1e104a4eac1d1021e3c54777475d9a7a0f4c69b46178bea1d7457e445f884e1212209c45f1f1e104c15385e48c27185c338861293a717d430a49d1806a169a4e6c285139923b6340868711d9273614b889e938f1dc43b787a50f2a184433a8ec8938b032c0a2c12d0289270e1b883231d6d26f63d287950df526e619189fe8df717ac37d4145877617e40a2498585220a144c348e589062394242498186da337a4bcc72b1f7125c634c8f3e866b1a5c7dc836d0bd60cd24b5c36d1ca52486228847091eb1a2c4c1820100b211c2472c4251621226611f8bca912f310461b488d8dae21c61ac872507251e9e028807a8f3b131479441f983f218423cbc33d04691dce3a3893707aa05da3a8c10d022625b23a7cef51e39051e25081468b9b084c10385cc8e8f2d242e6c9810b9a353a39fc04b20021cfc036417782ee2f0237dc64d0cea184236ec6dd185608fc61d46dd84a6090c67842a18ab2377a14dc2a1052a0a6a2e6c2d505d234320d1c5f91f2a3f9a01ac035034623d20a2c74f07e900d601a81a3123501ae14b8876806b01ac01a85350d021a2c36e81448a3f2dcc56141458ea20a5c0d1806b00be05147e880ed0b7e3664207851f124a04a43b988ae8a3f0dc428f88ce828b1d440d1806b00be00d434386810f2e17342d4879d1b32051437d8666828b16fc0e783590f4e2a7c56a8adf02560eec0a28f390da619c43a347a786b224940f48c0e8f3b07a4239887103ba14242df8c1f01a201dc03a805f0f3a049c0d981310f4e2494564487186460c4453547a78a1e1434343868106b20d741b786671dc2132c1a989508f3b143c28686910d1e1a2c23881071c961e9c21a45cd8f2e1d440d1806b01a2017c24281e90b9a2b945358311025215ea2e6c79d06461a1c3408a69025224941ac837106de2b9c2e689728f3b1a3c19189ff0af63f2c1ae8127137a292c0ec8fb68f2f1d440d190428ee707a47e8476181e613a23a8c1a313e51bf609588e90da33a3c0a2464b89660dcc66f45cd899a199a0d1c2991b2601ac02f80350a6a1a0434586d10dfa192c2df829905461dcc2e6888b0c4e0c9423b8307111a225c78881a310e1173637e806b006a017c35285910b5e0a6478885590b9a1e7439587970f4a1b5c4388f61039e050c30b82e70725192e7e8864a8dfb1b4403580350a6a142c28486810d1610142e086dd05323da44ed859103d216bc4fa8559113217dc4e546dd842a189a0d1c129077617e423087610eca1d4436e8edb0346051237dc4c709011b4614c828d0da22da44e146d1806a14d434586810da2189c183832500d60a343528b6900be23947a189b88da300d42c885af16d2261437d86d11d3501ae03586fd11eb28444f948e982562712449c12916c51bf603582991b251b462ac81d70da1147e343868106b20dbc33384cb10fd09fe34f89ba80d701ac2df840b006a01ac29a821d03d2147c0f585bf16b2224c3408281060e143434389cd03ba11e423b84f504fe16a433387bf13a2271c474890f152a1bf454c48e98a1a0a0434386810cce27443df809f0b7e) (q (ReplayFast.packedGroup 6 0x15ec2c8828500ee01d402f85af03a202e47e588f5066a2862440c0b500be220435188d717020df408581130336133451d4a1d89d22762462ca27118925de10a8284866b2b4405a81d90d0e09b419a894491eb049c79f43359d9a05541a982b309420cd441d48d78d46074427987790e56291a462c57b050a017c2d788d70d3a164461181d71189235e4408b4315c1231605c89ce854321c4150828d1439179e348868f020208822bdca4b123600d447a8977050a00d447a85e70af62e64462457b850a292c01a88f51b32017c3438127036606ec2bd8fbd10ca2a8c1ac835b04e6235c541457b8af62202525ca27006a23d44bb8a4b080d291e1468fb9148d292e52582850bce2e64093805f15d23ef45634b9983b21a44274815302a238f47254ae9806a179c06981d911ea0a1402f86910d1e22043518f3f024e13a47db8c0c92ef1014462494d845602724a2c6910d1e2a7c6018ef6925705745cc48d78456384a2f3c8f50bce101401a88c584e216244ec47418d4a0e4a2f3c28500be25143a08d990bce246c35089b91845179e3458035050a23d44a28741118a1a1c34085e6918b3664462892b11ae23ea495c05f124a049c094894d04e209d41c1833d18291d0651389450d3a1d0447d81d709e61de4395892b15d20d644bb492b83ae23142db4741850a251447a803512562ba41ac83790e81308e1d78940982b0854182474180be1a4434780eb01e61d040e08c0d84e2300e04b8a9e95d31a1c340866492570a144a288f500be00d407580f30d221a3c138827506b20e0c1a1892a928b0a1402f888111d225145a18ae9179b366435383ae95d30a14474888100be289c570c6a317012a8e4af8e5311f526ee565864b12cd257e02f86910d1e03cc495c1c10e83049c49243d98e820f6247ac0ef050916de3508392850b16dc2bf82850b7710144ec4285890a120c2db85bb138623fc2bf80350d16276410e80d307fa0c1c535828508be16846c287730c9b21c44628e528b7716dc01a826b016a15fc2c886910d0e1a3c34085af01d203c44ec89c30b7610141fe821d0906121418388f50746113c08386671e6a07bc326892b0d462a8c47b895f13762862495c1d715d225343508fdb11af235c325892a9547075c05c8ae112890bce09482f292bf2a8c325895e94730a3451c4bcb851a28d25a1c8e9021a2512520c28d148129b66a88a699686323a532c2b314ca2a7a4a6ca6d129a192c5344b87809600ac7494b3180b21af2575c31d138d2ba644089450c962ba2570c28d0c96291a56bced514d12b1e1468a30953f162411d4a518a6e2942535c1d9016a03d2532c01d058124a62a483c691ff06b46ca48e991fe24a23dfce5310e116de2db81dd006a1a44347840511d226d43df89d9043a162413880e9020e3cd40f7832a94330a3450c4a3b851a28ea51fcda5194e0b546c047bf930616dc20284f503ba00d44ec85110a161624138826f01d23c5c3df88f508b6120247fc28d11fd23de14688f6944f0c6c18c891c8b6f289c0788a3f080e16dc2dd8035015a1214241869114d609bc47a823b07461144233842709d229941a482170fa529ae1ac8a2701e228fc20385bb006a02b405980b5013e1214241869111ea0e8c233842909d2052401181ef120e394c44088fb12821a84086895094cb14ec4f348f5962223d251fc3fd080d117e345845e944f121424180350d1609c413a858913b2034c1fe8a2701ea143c0d681d9200e11c41428b2b08a210a40238a3f04560e0a527c91b14970a3447c48fb91f6249a51fc359004607bc4838a3f0c9b22044b28a5b158e193448c4a3f920e394a513c68b01a60ff407a81ad08bf11c422f83a313cd23ee14688fa944704ac0948a4e942b07bc15b495386b60dac1b68952942304ac4fc49d98a961702438c8711535273e546828d1445270e29a8a50928b25141468974928325044b949b58d221a1c34786810a86294428585c092830a344a0497799be1284595495183920dac5a48f7102dd251e1b5835b12a123a628a8a9e918b2314146836b06da251a462c36b06da25da450c58707d522667028e3507a2386a446c0d3080d2206572828d147d21c61468a268d7b152c100429b811a022c0e0429385360a4a02bc057079511862fa83bb0d7a1182401c08d13b11ec644c8bbe8ecb162411b475f914208fc12a8d7b1ae20f545e54759812e07023a8c5f50f611bf60bc80c0850b200c2414035900a0a1460180351465106e191841a8df70c8c57546e796621b4a326c10d038a1a5c2f581f8852318ac256814d0dcd03b663d8245191d00d601a8c03123500d601a80ed0522285c50a8c031592300c01a864d01da0a4450b81dd01a2201434386810646284437d851b0dfa07a43a884cb0cd212043ac832b00ee33345d5475186461d7c4a6875111191d7e191810f111a297237ec36906461a840e783930e4a07a45c38a648df72124762429181da300c5e68805006a2b9414881cf0d420c8c4da8a4b181a21c2326cc03100a0a5c45f437186de043c255888081db300c5648035100a300c53586fb01da073c06885bd0b7e1a84191864d06e22b5c5508473078e2b8447483bb0dfa185c3b2805f07ae1cac5aa83931e2e09646f8437188e60c8c1b881cf1d6e1c943d2875f0d422a3455c85f50256118430a83d51e71) (ReplayFast.packedGroup 6 0x284a44ac8c705322252551caa31c112df625485e91dd5011602283b296f316042d24b63899a19aa5a1c5450ae115be29a85110b02186c2b74b25840e1e22164c04b0b8e1484109853f07aa0b22571c57704aa404a50ac56318e213624dbc5390b4526ce13e8a1492e72b8c57384ad12e524d64d989b7095a24d2499c4b112652c0e0808b7c94cb16245324a1d8a6628724c0c5911301224e18a88928f1314b43c4479d8c6a1e7257ac55120292bb62c38c428eef0dec3bb4aa798a6313c1e88c4c85f3152c17c4a218ba203dc55343fd87fa2d624c4c29f051a2622190ca2106420c7c48e4ae98026006403e4ae181de09d256ec92f06be26421f3c58707cd28a629a85a6930f261c14f828914512b561448a3295a300fc80f4ac78a72400a50ac05114292a8e719844319d92a16220844d19112a0e06880f494cb152c6bb4a5191be0c444c74a4b8a920ff42e04a4797260f445ca4a4587ae0f4c70f408981122a12521c247171928f6223843b180d24ce2518932947709345d74a358a5e353a510c8df063a26aa50fcca9196211046554a1d8a5614946a64a198a4e14b42998e06942b152c0fe4a0b941611342218dc4941736cc2228daa940f281c5d08ba508822eb2503ca07089a110c6034a0797f211145f849f980262c0a2a0c54113bf14d42b84987930e0a344cd49d98abe1574564476584fa1d9235fc79b005a1afa4ddc2611e49233e2f188ce936b14c44a149818a563ab24bcc897100925de2538aae92431214490848283f30c540fc497599c61104663495f829a129c59242878a660a1a4a3c47109051e6634386810f3125161e98c6c9287092450348fb9de62b5476c48d583ae073c0e488d488531214214848291571a9479c489d844a0de4137471d8f0e1c747a548818e122cca43dc37d1d3d21de5f180e518ad039e0738ffa8d23161c1fc83e68d1f1a4434785890476300c04981c0834b2d8c0d283388a0b0a8c455445f8982198a19ac5e9095e39c2073caf5078102e63de8b10815f02bc05c803510f616ec22f887701ce0df4282833503b61b8c26588fb033114160e687c7063a3e0444e850506fa1a1c0aa8353056a220413a48fd88ae121247dcc0304d921ee47d80b908be16ec43b831d0d420a2c4a183af01ca21ea47dc2a310ed23de25a8f208f831a5c3e048a5898e199a44fc0fb02392276452889c85230dd4148487980ce13d45d3457b85fa0872057c0af017200d434386810af60cd407384cb06fa199a073c0e711460a8c073c0b908be21e445f85bb113e039c47ac5eb0c2625e43d548cb8a9623d22bdc0b90b7615ec22f809f10f522062a588f690f70c7435088808af702e42dd8879013e1a8422f857b10f522ee3d183c091570a2c522457b90de15ea43fc57f0b45039e2ac8872815f232c05c845f01ce02ba282c2a305162e6c1ad8a2081cf0c7404f80e6815f22ec05c87c708be232c01a86870d1621fc05b80af10f214141be88ab03de2854099830503e2299413788f78afe235e2d0851c915722ac46b487f8172117c0e888cb0d3e027c43c887e91af087402886bc917702e422f88cb013e0c1c0738877817222e2282c69f113e17ac56989810a0a17d445d887716be22da440c2a3051622044a148a58546229243fc87b0af70a342bd887f0e5204344fc836b0dca39722f3c5e70045232e46588d691eb1a443478b311e1e0802474c03b0f4d235e05c88c091970a2c51a48c595da2a02455c8c5042e22ac0f780b9006a1a4434787c70b760adc454845f063a019c5f18bb305d20b4c5ce8bcf01fa19b454048c5817221e405c89c314a226d44628217115607bc2dd88731152232a467c1090869232e343868109ea0ff4331889f0bd6277c464cbe307a636ca43cc319063621e2462c0b9082122ae2a980b908be16ec455889d0d421eca455c323056e0a8c14586a116f2287a454c03b00f5039e07382b6913b227445748a58516287a44ec28d1139039e34f80671e82069c07348a3851628ca44fc8ab051a233a15bc2a3056d21ee453887b0d4a220608689f9034a2542439c873116921de44088a2866b0cd41518876866b0cd44654881851a232243bc28b147921ce146889e8b7716ec454828b148516ee45488cc88bf117c151828d10e515ee5a4887e88bf21dc14588fc866b0a3445242b7851628a2150c19908ae064a142c3d1126d02e62bd857f0b760a142bd85910b5e23ec47481d7123602e447b4285850a15ec2bf85ba850b0a142bd857f00be00d4150833503b202d46cc845f12ee220435082b7024e06cc0dd813711ea2b742fa895f039e2b4c505835915ce2b642668198856f076403b80750d221a3c345830513b2034c2748fb70bce054c15b82c09103076402f869115ca21ac7b586a711ea287222fc8c505090cd619a8285054215ec02f80350d42366422f8c23042a2314440857f00be1a44347868b06f203bc47a830513b209b4069834901e60702462c0750d7922064a38e5288bf0a141508d99066a1a8402f89bb18450cd6150828512ea2b9402f8bcc85430a142bd8591006a16bc4628a2711020cd42d0837d11ae0a84241840707fa04dc22f48d78d3a00d405a81d90af615fc142805f0d1e23d44ec826d01a63edc4a24335850a25dc01a857b138623145138881066a21c452085590bd6373a19ac69d006a))) (q (q (ReplayFast.packedGroup 6 0x383c81280dd0b7e1434745813704621edc57482c111e20c12118c4f115ea062c5a185730a8a40945028e8b1c1e037475585bf1f7e142c11c86b1071a04dc07984e90efa0d3430d83048317062c03f42119be226a20c5c3e31ca22bd415a8ea9031632aa102ccbf1a5a0ba46f4418b856a2ee43588af51ace0f8c17c8e511d5615347df8137071a188c349858d040a08e4079818a840b2bd45dc8eab05f20e343588e510a9a0ad431186930b1a0f8c23a84631d52014c1cf8d670bf2101403e803f007a04dc2a88205042236a41188d71080a25b40cd4761859a0b9465242cd859a32441678c7c859b0b341738d10856b2ee41f18e51026e2bd41c682b50ec1134e4998934856b0f8c7288e7d1772014c3588af51ace0be475585f9080a01f401f803d15d23efc102838d03560d2448782c1168a145c286823915b2134c242845b0cbe0ad256cc5a315c225b61ac89a711be075c18c8b9a921f1df43de464b86c2337a1ecc65b0caa1a4a15ac2750cb61aba102c29f040908c623a85630d52188426986930caa1d0a108c551073e0ad2102c39f0d622bd46b38bb90aa20be4728854d07c604dc03f805300fa00f401f846307b211d411884051f7e3aac1c68d990382081475486230d26163411c82b50ac625b45594205977201fc02985f91ace36641f18e51026e2bd41c686b1038201f401e803f08c60f6423a840509a6158c102896d0336248c56c835903a20c7c5cd42058c9608441028c8d05c2353a325ca0b121e2b62269c6a918a90ad63108dcf0e8508c6755838d1e6608c415a818b83821df41a6818b141d0ad620281d9056a283c18386230d263a5431b84d31fc2192c4b6ced704122a8a15ac2b50696147434986a90b5214ea487ca0b0c972b6c325896c87b30f8c2318bb900fe014c202807d007e00f4728854d15ea3aac17c8551071a1ac41cf848507b208c465582b50696147434986af08b6196c29d43d995922ee403f840515861a8402f83b903ae0f644878a7306b626e270fc3f700c538762ed84349c330ddc7854e13925e192c4d6454d8a9a182c812494d82ba25322afc1cb094e1d3a1ecc55f07b1384635486269c1f15342ff90249c0f16341a2823a9ae326844d68b77125d1246248845a977b2ef46b84e058afe160434941fb8a1207ea463c533118d37c615188869bd70e0c1364ddf9d8a14742c28e628efb0c043be4dd192da2b643258ada9b9f15441cf85a10a3a2ce42f24dc58afe16147864dc3853e0a7445f4a1d8f1e13fa482c3091209286650c8a1d1a72148469b48c780723cec1d5488b918e0a64445490586322412451c8a3117d36566ca8352914f099c7af4289853e0a2414e88a69b83034c06683ea8da304ac3688ff0801300241d94dbf8b0a09a45974d719ae234ea6dac22d0c7e0d5a6d4c1c11b3303cc03f406187da362c0304d958b1612341f64d9387ee2ee26c5c00d1d560fa26c0c09507f60fa239ec48700190f2e58783f71cb2003c008873d079535fe1f883be99370b4c17282e91935329665282d105c6362a652ccc10596329205cc0b91cf91ebe10687ae9afb14d42d144e789ce3d626bdc5dd058535e628685a2995739f40f4832e943f0044621475983b2065a1b2c675067106961b281a4846708cc04987589417282c50f4ab599562ad26bbc7e1004535d62c183ec9ae70a3452e41458b62051256ac5690ad6147241fc83f038126264c48ad5135135c65de8d8f05a2332a6b6c5330a4e36ba51ac525146935ae28483cc84431444285856c825f0e2c0978221141f180418249d38d4204ac50789d29ad33d940c949c58a5a0e443c4440988121bd24dec01d0022046a45dce6516c922062da89c488431a6c18d8eb70e4a26f4391430d8ba210820d2c30d055217dc31688bb0e161c540d2471991021c626b3caf501ba2ee26acc77702aa3b340cb80411ee51b9e37381409a8b044c0e881408b7b0e342de86929a7b076405a819882bf15141e3415b82be056a699c64f1e8a16da1f2c6390a3a0f9424e4d3182c2343632083529a0f12d47c488f682b7056c01146518ca20e4a66ecf71072533360b08f36995717b42f78acc8c7318e431e851c97972f2c5644c9d81320fb264bc03f1ea931ee0218091017531de28885a68ddb11643764c6f803207bc15d43e18aee0f82636c38b0c021a4a006c09b00192ee602e8bb898ab17fc3134afb80262bea5e2ce3b04012ef662a82e905a632725dbc5f11cc206523aecd671ad20f545e2418f976e063c3ae4bb98aa20f2a5dbcbbd176e0f445dc4c57868a3e9262acc8305aa3412627c5dd0579176e2ef85db0d25313630186930bbe11c2623c43d1a652ade2208d44956b2adc2f58ab4988714e472c4c4181aa398a61dc54703fd30de34b862d1e96393c3274c29842a01fa611c2171dd9303631b8356980f045c08c8f028bfb17f42fd851c91af167c46b4c03877a39dc5a34bcd839a3e9a4c5c6a90cc501ce60982d5185101c60ec8c710cc20652000c073000201c2444c319075d220e441898b05162222494c3c712522e662a6869290e70adc43948c9919236fa441c2a3051a220a5cac6350cc52e4e21d84471c652e36028802295472a8c77d8f74970312a420a8e3093c7333c70a84491bd923362a3856c912b225415182971401223e7f1888f0546278a463c8cd052e) (ReplayFast.packedGroup 6 0x199a1f9c5af09ba006c00a8021003e35dc0d08841073e0e841d187f7023a05340e2810f19b20fcc66743c18e2611840d083c11081118641884610776210a230c4f717122c8c425839f07420e8c70684f51c2a16bc24584608b5f071c1d083a3104e333442244f78b8a20c433d81c710960e741cf83a10746209c4268ccd0bd221145ad84a909ea22621e0c3c1103113962ac8df6891f0e7c1d1848f088e110470a448f873e0e8c70b843b1c350f060e383a1074633344134367857e2c4423d42b58d0a199a0e3c84b06ce06841cf83a3056a071c25f8841108a17a41e08b11108613d45c041c7838e1fda15ac1a110960d9c42082b5108d0f064258367034a207215ac62d03ae0ad20e3c16303421a744258021073a00541d181c709ae0d9c4228841023a2df21b3c69d1099071e34e81c70c5a21320e3c5c507420e8c1b381c70d0a13d424b436787420e8c33e84f7092d071e34e884b03420e7c1d083a307823e4424f84a10d0e071c276835f109a210441e86970bd2138461b864f043e1e5478688110b6a1b143c08b110c29071e0a581a10d3a212c010801b003e005442688410f921a5c1b385e9038e341c6bb43c1873e0e8c0d98471036e13941e084a1091e1a4c2d786c58d3a212c0d0884d1082210c34b85e909be1d421e0c1a10d3a2d6c0b1884d108220c425a83c08d3b1a745c485c48d3b212c42284dd0c5e11843bd462b90621f2442081630042006c00f801500f635dc08e810f10f11186010801b003e00541cf83a3109220c434e8ba50c5615643b1871f08c2210c588881d1aee17dc362872c8eff0fc4205477b8b8a1c4e351883d0db7278c3e346a3880a20f233dc1a1108118ae34e839f07462e943bf85f50bee21ac42146158bee2072308c9e3173517160d08484878300841ce8015073e226408e893483430684425439b821a257a0d0c39b03420e7c1d183c1162215f413f881c8783120c1cdc3c108e6210a0d0c3c103420e7c1d18a0510b62c4441087eb062a1a8c432885107361fec2e286db0f5218542ac88388b8b1fac0e2839f07462c444108129021a05021cdc8210736218426e8a050a36008415f8777105218bc154867b0e26224a2d9c4cd08b513b61cf83a110bd0e6e260839a89b7076405a8a82878315f40e786a102560c742fa84df08ba06841ce83a309061aac263845b02162c145a089d306b20d6c36986670c5218dc3bd85c510550a2e0e281cd0f8906860d083c1101621b43f8831d102a146c010839d07461a8442e81cf0ffe136c22d810b160a0d641ad882d02aa34f43ea828b053a206c40087ad03d20afa26dc1cf063a205425084c910d2337c26d87710dae1e940a082e70c210f060d0886d0fe20c7440a839d07461a8442e81cf06d21ffc1c98b050e52042c3ba845b0942132478d88688343068428d850f0a32145471f87ab0fde1f6c34b83c10f4613b43f584730fce137c2d9877b1ff218aa2d9c5b30fd913b63ed83c10f521dd434b89c70fae1ac43f484a509d91eae3ec8e3f06da3ee439286d70fba1eac3fe47dd9f721c943d2869b0bd63f3440647d99c7e1a6c42e462b8c561f720d0ce3f03421fbc34d8b728f571ac442b886310ce129466f41a18d2e17ac3ec89e312d617d47e68ad30f521eac3f187630e563fec0d08e5f121525ae28d850f0a32145440687e708e625ac3f5480d86da17ac34b839d073e0e8c56981cf0be619d469984a108b6042c582812708e2210a3ecc6970fb22b4c2fa85f710192dce7dc87250e521b5c3ba885d0ffa215c358886710c6129478d485d80420e7400a83a302c62bf408d8b7290af10e41ce83a310ae116c239810b10ba04ac5a047db8a36143c28c8515073e0e8c2fa85f70fce2c443ed46b189861ac2502c39f074617d42fb8a049647137c26e88588fbb0e841d187dc90470f541eb8dec902b0e7c1d1812b0252208a308c69f073e0e8c3088b230bee208a406c39f074620345888814902f205c1468864980b0e7c1d084070822217e069840290a316c42d9885113c6205a063c0c9018e217a42bc85709921ff22bec0210036007c00a8d768447021c124857d044506e60dc86928acb14cc2b24391805614b41c881e6979f14cc0f34ba58b6616c442fc81113c620f2411c8231622217a5cdc1d90042007c28c80151d762e6c11b84cd016a048470c4b9b803e146475d837b02aa34f411b43f387e6194a5c4c4bd07352d0e64d8ca495b70bfc0ff4ad985a22f3a3eec7e9199a1f72412c3a107462094666883694870e7c1d18129025628164108b1110b521ae588881c8d47281443386a310d5281634e869f10c924ce5c78a4317150e6e1d083a307351fe63fc89330fe912fe25f86b093c716fc1cf83a101ba100a4b6c1b3035a065a49ac39d074624d4222cdfb088a331a49ac39f074624d41e88e150886334249ace2d0886339a499c7d700360e7400a87c500f6019c427890f17e6110c5d3490f887e10ec5d0484f873a0e8c5d28c0508922fc240fc39d073e0e8c6f78ded087e330a409c39d073e0e8c422883d108610541dd89e28d63055c7c84361873e0e8406380c906c115361cf83a3025204ac2a645f981ba2e222a6c81f1622214a1b0c84f1712204a19acdfb1e5638ba182c5df085d0be670989a6856b0d8419a42319f5e2e120c5caf5031615cc2a28a051686)) (q (ReplayFast.packedGroup 6 0x1f2e2928b188f93007411c47c7801e3e323e2c24b15f10e4612a820707211f0618b831911b90f8601e811a861b151c2b8400b87c2002c186477b839e1dea3d6c28d15851eae0e78918894f0c2452d44a5894e25a42528962894f129c2598ac08187030c4f844a3894612c44bb44a392c6128c4b047a98a2e14342d347a38a72169a3c0c00f15dd124621a86310ccd12361d983b1001e3a1220fc48d09210c7618e88f4882f29a4174841681ef03dc221841e8ef704ac582476387da100a3b0c47902411d4602d8b568e9f026c2c782368e331c6474b473f9a5e0b5468140db81b6008a396cfbb01e9102612980e5005610245924347868e0e0a37ec6350cc9023604686fc8a930df40cd431b8a922e62073c31b01cd005600a8dde8e27005446b46e7802a2b521f2c01507c918e600a863882b700540ad46db802a35a236cc01517191b5600a8c068d8b00547b346b1802a3d922fec0150bf9179e00a85e68567005415946a3802a24aa34fc0151ed51a7600a89e68d3300547c24697802a3fb233dc015170519b600a8e988ca700547b6464f802a3cd2316c0150cd918ae00a8eb88c4300543104615802a3a9a308c0151d4504ce00a81328b5b00542d645e9802a392a011c0150045147600a851c85131c94390870f0e2a0a222bec57d1c910f9e7338d8b07ce3102039c0731871171613e827112f116d6129825518d516be74184ff1bf219246fa457d84a6095463c41b9836e06e22a6c3791ea5146e1ac876088bf18d422f44f78d4213da28cc039179d14562998a3486e3023c1b8450f86462b5a0e5c1cb0e9d13de1918a1089db071447b4293847a0a4a25fc31915f9123e1ba8a988347137c0d1448b87aa1cfa230c323124910560e287c087e707245ae43cf86223b521d7ceab079d0eae417874a87471a6427943a1981a0dfa1cfc479065d0e765e08d2c86cb30b41218cf2862b08fc1298c3c8517378c69482d31b110a261b282f68423076c264819483f3151c10c8ede82e7118c1f1416586da25a208ec2891105031e24f84990c6a136203ec36d06d625ba010cdc30421007e00f8be507aa375a00fc3d307a22faa00dc52f0755005600a82991091005600f83af08ee11e427a80c700fa05cc1d784f5018e007c00d801500f601f420284790042048423b8813108101f6424801f0036005403e86a508ee07e428d802107420e8c66684971f220b043428629036630545d28843104e3e5c40e40c7875e201c00f847909ea11dc06384bf02e604740b24173802a0084090839d074620d43ef8833106e044c20a8cc519c6111c6724165802a0084090816510820e7408981730516019c3e684150f9d0a2e4878ba682e70e741cf83a3109e333c1e98cc482cb007c28d850f0a320e7428a839f07461f943f387e9082a0c54427862510462a8a063c015003e11e4010812109ea11dc28d850f0a3214541d184610916031c0b287e50fce045459b87e917122ddc3f84165803e11dc0fc828b021a0fcc429854d0f96137c0a0806702e61b645d381650ca50fce086801f08ee0fcc5c4848f10b216d43e6448f87462cdc42243f3873a0e8c5038b7707e5031e00f847909160054010812108ee07e41d188350fbe20cc095828b021a2cdc0a08837104a1b545c480c706c63a9447b883a88c313d4418801f08f204764208405002a007c23c8021024211dc0fc839d0746204c7c881b51416281c3128aa307aa04721d7c51b0a1e146428a846110121fac52183af091e13b40688816891f13dc42443af875e21543f58a43109207e400d801500be01ec07980ef0d4a272479c87fb06b20d6c150815510510ebe21c8849003e008400a839f0746123c42d8b110bfe20843f5812108e204a40d981ad03760ebc27684f785461f42276c84914d61a944e487fa875f1fac42481f90036005402f807b01de1a941d78f39163a1fea247c439164d118623086db081d11fe1ea8da688c321240fc8e53051a0db41b5835b08c211fc20389e30fe61844407447f90361ffc41680d109dd11864028c04850b2ef4142874687e7019c3ea43c183b20a821b8c26518ad0d9e5eb83d117bd0d861e983d71b750c560fc839d073e0e8c6db8dab07a62f6a0fcc3190fc1047600f847900420054535811d09ea123c40f41c78d0e199a0d0c3d71add031e0a7814b106e1fd435884bf08f9007e00f80c70fed007e0e38827004206842be801502c6047418a81d110961a7c00f839d073e0e841d18ccd1082134408784b119c6331c23f8441162207e440e4315803e211a0b9c0c506c1031e27b81c7104e1ddc00f81a10a3600841cf83a306cd007e010801b003e00546bb80c7073e0e8c1e08b1109ee071c42581a1104e21042d7881d0c6e118426e85f702520c543fb81c5021e12ac0a681410ca61b4c36a870b1d4a0bdc0b982a706b23bcc1a981b308e21a2c276883d0196204411286a106e2201a063c39f07460f0458884f7109606841f984cb108216bc40e87c905161fdc26e8129062a031c08786e687e720c400d801500f60fcc27b81c7034200841ce882710821f242308067023a122c487810f174d16d62558067174d122e0108015023a1fe21f9c3c1073e0e8c58884f7038e212c0d080210036007c00a8827108216bc40e8d7702520c5423087f707e612ac351862a88c318dc355837b0996) (ReplayFast.packedGroup 6 0x24c14981ed074a094c128823d111e0f441eb8c5b171e0f8c155902718ba0e3e44a847308210a4e129825105260f441eb8c5b03162e3a18ac7a318b109161748e4d1835090e01c82090a7e0f441ee421b812608f410d8fa9012509066e285a6843737144e88f0c8127086c1218093071e08f460b82450482096467e8b35062909160498c1704860e3c11e8b291a5a091418a8cf28437090c1c79021043640c404985351076090441a8b710be22ebc41883d3107233da41dc2430a6a0e3c810821b2062024c5da883516e217c441883d31a4620e62a28af6906b024c1218535047a0a941b248278532410a412c04319a9090e1b480930486305c11e8d2d048a33cc58b850b104a3c5c4138d20904b024c1218c17106a090412c8cfd01de08f44124837809a01ea41ac0930486305c07780930486305c11e8d2d048a2094679482384021fb40aa8fba903f090412c8cfc8487208c049824316e217c44188835048233ec40f8bae906b208c049824316e217c44188827906640c2411c24301de208a121c093047a20b41b28f5f0022209c621824304ae2e2c40f8c2e8487209c1219030904f08f404983651ebe0e3c10a8fbe87bb14941ee436586ca090412b8c2690472734049823d10462dc42f88831104e20cc1208cfb07ae2eba419cd2b07ae2ed2413cca318e9208e049823d105a208c121824104ae309c5c58f5f07ae00446218c2e8487024c11e8c2d176a090c1eb8cf31a42287c7af4823812608f44138093047a30b4121882319e520c6690824119e920b669582571869209e12082571046309a30dc50904010c565338b170a16163430d8c228127024c1c782172041024e1288255104e3794049831501de2fb411e823f1aca2c5c2858f17103e3762413c23f04a2024c5b88d630be2357418a80ef1786207e1eb9030862b024c12a823f04a208f418a8d651bca2c5c047850b1e2e376411e89cd07ae31d45f64315847e09445b885f11ac635744e683d107ae357c5e18053103d024e413825104a63184128825304aa318c11e83151ebe00446218c59012e024c2c28b0920620f441eb8c5b171e03cc0e08fe50a12169a413c25104a60954631823d062a3d7c0088c4318b231844e683d719462e3a410c2fb20650e3e416838f1062209c410823d162e1634285851114ce2ca43ef4831904208f44138b170a1620b41c788311e2e3482413c82d10420e3c11e8c171ebe00446218d21104e20c6416838f10662ed4695821d106120ce7e880ef047a20844168c170b0a28a4410823d105a305c7af8097012600441c78b291fa234ac0798c4303823484818882b87a220ac691482d847a2084419900914ce2c5c288850b0b1a1f7c410823d10662c5c285838f04aa20b45b88bed043a37944c283d71e2e3762419c25304aa20841c7823d18c6209c1c78253105a0954631823d10423d7c0088c4318b22e3c10e8c6110630f5c4c2482d9fa203bc12a838f04a6318c11e8821105a20be29a82a4905b09541c7825318c640c41c78fd1047a20847af80110126318404b8b0901e6310c0e08c5907a2316c415c5511fc920a623483e2904f151c7af85850a6a005c04b82350a3a340431d8352904b00ec66a482399463d7a170c2e11a5d20861c79021104233cc12282431a5a30b42f88d21104608745da85470a6a2ca411e90310ea20f4c4128d2290473f44410838f19e6090c0778c2c90430e3c11f8255062a359441085f11aba208c5e185470a6a2cf411e90310ea20f4c6af882593061f7a411cfd1071e03bc18a4821871e0c54810821d00a203bc40fc8a906291db663b856c8e8b1f8c10046bf853602f235cc23d0b510e3e1c786b904a2090412c825719e234745b88c2a8d73344c11f825504a6354c6d18b711895174608081388a5309541228cf88a0f00c41de41758aee05d2249c5dd057d0fbe2c583ee8733124c0dc400b8a5215dc1cc84890ba21db428387450d72002a0aec15d02b2008a107c13d041e1afa40ec3110646297a40dcb6d06a120660ec87e48e7f2d0c39f8c808edf044c18c86a706d61dba40bc22f02ba3d3473140158a72005240ac69309c60ff2052c5330149158602c80550381042608485e3163d0a56292853f1d8e0a542b04813869207023eec03d0fb92046408881319ca111c6624813887610f4665481192ea33aa09fc1c9063204fa2c9c9db0b262a32407c0f10cd920363158d7c901709f454f480983821ac43ee47518a6a18ac5bc44e389c61d4218dc4e30635201e2718c4e9003138c70247ff89c638721ecc4e307b11df6271877c8ffb138c41f47fb89c63de23fcc4e31cd908ce27182328fef138c6bd45bd89c616f23fac4e3117504be271812e8fe7138c62647f189c62d1214dc4e30535176e27185da8fdf138c49447ed89c62f122b7c4e30add1fae2718c6c8247138c09147e989c62d422a1c4e30a85177627185dc8fcf138c7d947e589c63eda336c4e30cd9041e2718106809b138c02647bb89c61eea3dcc4e30f711f8e2718edc8fc3138c5ba462d89c618b230dc4e30c35188627186208fbf138c73747dd89c639aa3edc4e31cc91a4e27186928383138c0e0435f83920d7c66e8efc8667138c2ed83328fb3138c0bc8e6a8faf014410c8f2c8fab144c28685708fa31bc435b82c68abf05342af47cf8c4a308a3e6c261050d))))) (q (q (q (ReplayFast.packedGroup 6 0x1d540e08599803a04e214bc00106b20a5c14c85988e07070424087fd02721b3e083845a8d8711b424145a5871a08e42d685a48d6b1f9c0c2817b107517461a180970ea916961a181c08a4b07a410e838d00023c34281c37107b9110e32b865d0d250f76195839d8c3a188c349438f84260f721b2ca0b11290c0609489c8859b1fe43da42938d9e33fc5fb83d117f906863ae829303422f1a149c3d107a62f22131c429128d09662fe8626803f007c1808dd284373284638420f852e0d9209dc6010c4d03de2a78ada812720c42d2407985322412035c29900d5016603781c102661fb201bc6a90cc9006e27e804c800308f407b8001073a006c412821b01260e3413d80590a4a04ec1078d2d1a4200dc12c854700f22ed41e98d2302e63f946c98bb91a4e34941f884430f3e1cbc39d86b51a5205fc05f4259843608f407b8001073a006c412820f1a4204ec4748832841f04ec000823d01260e3407b801b073a09ec02c8525104a086c12c8d39041e01e45df83d31a7e05cc1f18d4708860e3a107c21b000208f407b839d0036209409d88e91cb504ee7f1801b81ee03c4077809301a200041ce808f04360e3411e801b02762ed410787491a420f4c69188f100ba344c3368525027a094614c891a841f03bc5da80f11a5620cc1ea8d211a46010c107413b803603dc07880ef01260344000839d011e086c1c6823d04b22efc12887491a720f4c69f88f100ba04ea128c0ef177e03c46a68e5b07aa010c69f820f81820f8c02e86c4803703dc07880ef0126034406f8001073a086c1c6801b0e9240440f582170cda14941288d13176a34b4690852b041d094607b80010436096400d80f1012603441ce838d202207ac10b813b8cda347416c85248037000410d801b1a5a34ac2e38a8c803703dc078809300020e7411e9011003604ec058829282770e3406881eb0cda07a413e808f01821ac436281c1032e0f8c2e884031b2a3b2a00dc0f701de000410d8259177e0e74049838d01e2034480881eb0cda14940148d4d0426037c5dc8d3f009601b436187390036010c50c879b1a71006e000839d01ee024c1c680f101a219b4047823d0182029c3588758800303dc049823d0036000463a8bf516c1006e29a8251142e3aac786840a800303dc2f88591013e086c049838d047a2fd42d48b610c8a1ee406f80d11e1a194c166821f19022ed46908d2b1066098c01b8213202234bc381821d089a006c39383070e721cd439886c30f061adc0008503027616da3dcc5a90822102c05e80bf03b6132c75580dd008225b43f28dbe859b03dc049823d17ea2d842d485f104360e340688dc51e1a03c432985a71b7e14243078293031e20d410d82cc8cfb11a434941898d0a19f4313417f831205fc0e0439d8436207c1ce47a39b8a1e8a329c0f1101d183e068838d016205543bb87e50ca615842d685d08a4b086c647825919010d9614c88be80b3023c02c8f86852b1a2c34086270069095e306832e81ef024c07b80d10436305c1b28585047a094441687a304ae30b46178295171603d41eb81d905270a641494295843608f460b83650b0a1e8c12b8c2f012603dc0688251105a0e34079829507a230c40c583e308d614940e042958436095c6168c392022085416d8c2a84af08f410d8c1706ca16143d1809304a220b412b82951a4220cc2e7c29915190a5610d8257182e2b1c69080f701e6024c0688365071a08f414a83d11056348c0e0818b0a4b025c3518754852b086c12b8093182e173c6918ac71a4200cc29283a90e621adc14a9011042a183a2e7c18b03d208544858a4d0622344a149c36f12b903de10d8c1706ca161411e8a2901ee095c10d8c1706ca161411e8c3505262e2c7f183d70f4630ba149c21b01ee095c61a8c171fc62b1c61783d11862014c7cf8c1318520b6461540f784360d9460b8093047a03dc128c5350b0a0a4a07bcfe30436305c69580f71a460f541e88251176903de10d8d2b1fc60d9460b8585047a01742a883e308ba03dc41987a31a4103de10d8c1704a2086c60b83650b0a1ee428e85cf1f3e409c6408d270f963a0407b47b98436305c29c8d2f1a423e7c8138c811a4e2a145108e7884a32b1c69040798076086403c421b8f720954128823f04363594049825318c608f413d838d01e20814407c041101e02342b047b984aa094410d823d04a6318c11f8d65012609ec1c680bf040a016604787b903060164336483b827207022ccc3cf115d0c066ee83d717cd09166d282e9194d086e10d8585012608f4122853505270c542d24245848a086c6df8093052603442c2838d047a03bc2d480f10b4e142418081eb043a203c2cc48359fca204a2ccc23d0f5220f2180c83b036616641808ed8848b086c2c2823d1452091218ac38d04fa151c41a424584a2094c63080930436161411e831503d209142d34315843616141298251047a20fc5c7901107ae0c5241fc25104a6062c62d901107a22b1c62c483d96860d240e08101163d20ee0478093071a08f43f281c101820d240208b42907308241038bea906b15b4418c5fd0c410a4e11e8293043636fc04984f103d216a405f8afb0eee1d463d482be8527086c129825101260e3411e827d0526318429a82ab8ea2151c3ef4293843616141298251047a0a4c18a42458a1a31941228c448527) (q (ReplayFast.packedGroup 6 0xc3a41cca91151e25544858a8b0523071414845e785ca0b3c685431786320c5c46f421390722ed41098d2a887f10fc2f38dfe90c309c419e8274897f178c2b387bc88c31a8425f42998532394c230891890bb0aa40a5828890b736b46dc83d317b921665a58dea90af17dc07341a5834a247242ac30906322402429cd13040e2f4a329c6530381214608281c08e3b2464484891f0e3a234a422c0cd10891e4e1de87931d050c3e1878902909f394c4d3484d819a08ea424c1590c9d1fee03787fa8ca31a6c3284231953a256c118884890971a8c2e7484992b63d2c53846cf953e005c35e46c389d6128436184a489ab056c01184d50d9d173e04b823a888b3bac2e78444908f041c3ff48459c0e09c240dc0f301d607023fcc81b0ff1139e273869288430db42104843831e024c171801e86830d0415e43e981320fa2420c00f0ac2200c3c2866a907f15840fe483d815602c4011483b927a0dcc4fb483581621ac212ac15704a920661c38819070120ce14289dc904f0c7c18788e690370dac49d46698d0e19a212ac1b70372055412a43a187420e1a23dc60b08f5204e46c831112f51f8e03787e28ff3394c4f047cb8332066c01e86b08edb34a45f4820d1bc11bf61248bc2849b30cc1268cf8848f09741238c3e86df26c4498435d86ba0dbc4a746c383aa126232ccd6118be0924694465382b63272247c92d11ba267424789988947013441d449f89462af455884ab12c9113e24e849f089e10ca31fc389038118860208122865b04cc19645d38b1a1a4a2abc38906921f2a297c18918aa1fba287c6fd09b10e161c58137102639f21a1c5ff0271069648f8909034a240a14cc91d158a25c4566420f8d2e2ec2000c001041d094e04b8e7a84a3010c22d40018002390a120c5810ff108fe29785331302354209ec3570c76143a047c937177a05dc2e98937177a0f4c0bb408d8a8e1fb2035c44719510006000806b0a6a08f4120882680e7010404640358a6a1db2000c06b043200d411e806b104e03441c68001176201cc5aa85bf070901ce01a882701a203d40ee81e904a100d6035821900d6000411e8827071a00d43a486250686101c0538479011e196411f8073027a094c14c8922811f0dc404787650ff10d0e1c68eab0b7e0dc43fc4035904e03441c6806b000208f401a8f0d03d207ac1b886210e920884597834309f615f42ab86928c430004413823d006a3c340f5806b01a20e343a480f10ca608842418485165e0d0c3a686c308ce206c12d845a80e701cc0c68b06870b15ac30c85690c421fe41c2863b0c7e1b9a416cb2b0c4120ae6d88be107a636f240fcf070c4e1804100481b870e2a24362c0ab0d89203e099832a8f97070408084928f73190478942559002190a11fc2551ab608fc68e425584aa3fda3d8c29b0181166600b85988f4714545de4291821a0a420dfc5db086506c60d881bf01e91e6e25289728f07129451844e389c60f323afc1d903291d7603786570cba1e143ac406b80d6209a3acc7e30fd917562ea82be8cb31ec412a900484b7196412d474d81e203a40e0472780f21a4a366c5111dbd1ae646f810d125d14a62948a4707ae251232fc4fb0d2518e635487ea80d701ac7214609873a0cb2302c7e303fd14a66338c6907aa2e42226c44d1a6a112c69d444d889211346a5425384a6112c2248e0b04aa34ea129c52904a638da2f3c4491021173e408844d1dd5139e27386070a3916d64608875079e22b22d2c345073915f627e84f508e61c0a2abc48109fa11b40e045258bb6116a287c63f0a39140e31c8b3e86cb03b42f78cb0852b041c219425b8cbe1a4a128c251103a0a52076c0ed0892112c6d940ed9b5a11346e54093812633245d483d319a5024e04983d707a22e8a049cba107aa330a03cc6090c0a1472039cb9701d901ae049806b00e601e2035c06b0a1e1b32040c58b0d2501ce10a806b8a1e024c1c68001047a08740f48503112e1714035888f0102188c1ce857d068a315c4038011003a155c1b2841705d2096c039406b83d2143c035450383d208742878093071a000411e888f0a4a09f4281450f8b4a024c287807983d201e45d5450f842a143a2d2c0ef0a1d14967558bb90ebd0a5600083590532394c14a408196f602041eb85b5207e396a287c0930a1e171411e827d0d0e07ac068800101e22da44768381070e206c05880ab0bcd143e10e81e901a20e34000823d0a4a2ec41c3837f065618dc1ce436597b2304c12d8c8e852f17fc3494295924e143c5724253889a112c70140938e9a2b1c04982970eba07ac0f4874d0b9e23a411e807b00f200f412983e308c611d41b24093852e1d740f581e9047a0a540008f0d0d72197462a809306fe076439340938e9a08f43ae82951e1a000419e86b906f6173c0f6838d052e3714049853901a2197462a83e301e61f7414242538b4a094c55345a59a2a346c1e88d16852f07a42d2806b847a222c14b806a8b4b08f43d1823d00021d7414a8f0d0ba203446e2874d03d607a41c686b90cae1974330869301e607043ac807701a20e3411785a50e051d7610a874c8eb311b4393474d83d607b410e85cf047a1d343ac8539142e0e34049858107391d661c680010eb208f42d4865707391d6613e85bf16b2063c11f81a08e632ef40bb83d70e8d1c9e1c6827b0ba2) (ReplayFast.packedGroup 6 0x1a560fd87ec80c702540314375925e0dd44d645c1803e01bc34640db8b821a4a06bc0d701b51a364008a4b0d25071e34081c683ef066c7238e41023207dc40442b58cfe0ad2172c51b05ca063a332c477065d194e008900c8b831f8c2e046418b421844333463f9a42361c1698dda8bc33e6472685e11f6917ee15e818a860b18d418242cf859e1902298c5150a62149c704443b8bf610ec31f46418c822a5c4ab84ad1525192e5f48dd507ae3782320c76d1a52231c6ea46079726181a31fcc471a75181e6fe843d1c1117ee6a58ab71a69179e71a8e01088238b22efca3d17e210f45fc436f86de26ba248ceff0921159e20c88cf06a20d3c2ef85668597233c20c87bc85170b2c14545e388323e8221dc44708763522165c5e71a960b2c6cb45d38d0a1a2c34684e68b2f160c64e458d8c7e0afa2c5c58307f6194a2aac09b069608ea292c58b1d41060e0c186be87530ea42cb451b97fe29146f983d51c1112fe2c6834b0f921fda045c08b0805126e5e980e5189511fe80e8641119d1126308866486cf03f43f8436188920d841b3438f87ae0e3a040c0811d3911be23a85251f25113680485d3165d11266d7847f17a90ea673f83a8888b02540e0443f88ae1362219c5db085d107e08b869887d311bc14a43ad82020afa1ccc3f10aa90d962b0883c867f2ce43494245848a344a160c10105810ca61ad836d14fd0b3e54b837312ad056e0ad83e88507253401141f9822a044c46941ad835a0b941658d8e835b34ec1678d048317146c39f416586d605920c3c1b30359013e03f80ef009d05860c3817d038104be01181018202214205cc2fd1011013e48c8847025e02e43ea857315d2013c27a8477086604ee4608111888a2044225843e817302e4193812f09f601fc5748edf1e0e0c8408840b980fe04bc0c5804f09f604ec197847702c20bec05c828511ba266c4cb851b0d4a044c3bd413b850604ec2404161825e13d4027818b05f602e40b08878825f04bc0c5807f009e11f47a781f905070a0c73e412f809e11f40978987009e01fc0c582851ffa0a0e1c5813712222c42097c38d009e1214574841d00fe062c02f8329064e0a0c3138f630d2a1aa476f8513057e02e40978f33050a1f04325888309420d920b0c44904120582097c04f064e11f403f8001102604bc2338a0a86530e340278485083a11f403f80f301d6062c09b8b11103612fc73e862316d20e620b0c44d190a0f4464140b9850a22ba027c0b908f2013a030c32911c1013e03081f901720eb4574806100fe03ac0c58f6308ea013c0cf8161130d060634686830c4d0586142819d057e0aec22d850d0bf60e2443083d9102d013e03080b9075a2ba423a804f1ec6062403f80f301d60e3414184a311ee3b7c35485090a260afc0978f3302c2205c5704161870606040ab8f92825f1b343e94061831602e47df838b080e018430f833f0fad018603f80b9075a101c075818b1ec6100c3008fbf1c221c140078061083e04bc0cf89871e5e216414281fb10c104be03f80b90c020eb4382800f1f7e101c075818b1ec6100c030841f01e604bc23a8e111cc60584799838315c2205c28682c10fa5107e0ab88e282c3209c3be81611a62238c1c343ad9f7e02e43128623064e101c1c5818b05f60cfc1428986867f3aac2fc88f7083e362a194c32911a104464c486ff0506089415d855b11b502e605c832f087201fc27a83210ae6037c000855b1176371c6298caf1a3636bc0b48d6d00061b1c0888733075902e60c5807f065e120c24d80b9080e0cfc7fe8eab0bf23b7c006860703aa13045678470867f0cbc0c5807f0936101c24180b90d5e3ff42fc87bb083e1f8205cc0f301d60e2c73e8137162202e42f1881b067e09b2471c4c30ebd126e197849b00fd02e61c280b88937067c4028f0d090603cc075818b080e100c413800d070a0754320816109361f8426086ae91b732bc68d82d11b050ca646d832911c50b566438d4305aa342248cc03d0e09211e01f870487330e644234911897e206a40bc40703f6406c43f9025080518fe08281010c7e0af22adc55b13b226a42ac89aa8b0f02041f644499eea112440b40818b0e0202487c1d91c311eee76f82830fc2089475f45bd900a0f622cec5bd0b3a1eea47bc05113661fac30242598b42096247ac8d71af923b665e8d2b05d2379a224cf75169e112471a48e78d52096246cca95051a2892393c38b0e4d170e698800c8693201478642c38692170c16146cd90361b3412948279d563b2c2fc4813904e204a46bc5110a1615c2325c64b053e1a944c689991e862372325caa11536192c53948c193420a7c55948bb92360a7c46f48af952a0a7c4ca48998aba3742449c1550b9d014e02983fc9107294c4418a9c9117101c201800d1a622d2a441cf43122121e64c9886d853e2a32435c29f158521a63288ae68adf15bc514483b8c6e0e522adc993151e156c54648179c12112c700480d8a1231da141cfff00a23ff406882828a2f145c6bc43af875e2bd237fc0011c4907860f086ff204506b60d6819286d30da441d45818b0220323e2c52d0f890d062f0834081ab035440b486780723f7a2e8c2670ba121960e78b0490c70dec6ac477d87161df22bfc261138913162628b948adf15fc2b7480580022012171c2e305ca32c2187ca51063e))) (q (q (ReplayFast.packedGroup 6 0x284136811d0212031c3d6801f0f5a0c9465081b103f6145c20386c70402034c0ec801912a60afc1a986871115031e1928585023a32840d8810909b611bc12a827d12a6168c00f83dd07ee0f8c0b98ebd08ea031a050c26d0b0a04740d881090b421aa43e48428810b134c1b74047865e04240238267075e09ac08e81d5047a080c1958d8503d202bc29481a1010a063c58580df0a3614c40f386ef0dea1be436480a102c60e0c19887b904460b4c08d8d81068e36441e98d8c8237058c5aa84031aea004400e811b0e610ebe02382670ace04741358ca103620d640ea8591060e361402c8bb91b260bfc20280d30d5e2ec434683830c521ee432886c319bd01662b39032808f0cbc08e804701d203c405980ad03aa07ec05a87bb0212016403781b30fb20cac0f7864f02b2254c00f8bb9080a13542424047865e07543dd80af075e09b4084801f0f760cac08e88ff036216140f782ff008e13f427a829d02c9011e2c286af11ca120c24287f30d26003402343af84da07543dd832b023a32840d881090b220c1c8148bb910420bfc0b9840501a61abc5d8868d0c5205941d78f090e610ebe3258499094a194212acf33044a3d320eac11d03aa09ac0d88254852f0ba40494255865e0cac17f81e9015e110a0eac32f0b3e16845e880af06560e2c03c83d9084e07c427d8640823b0474312811d044235f408e8535052e270c11086570cba075208ec4bd023a12f412a8109075e063c2098325082207ec100851b001e0064174876101250ebe25e8255052e099c3d6841108ee0eba1a3cbfb18020f445f742558212104c12a84bd0a3610642dd4255865e14f420583ff082212f42858a4b08260a5c819903505fa0bfc27e84fb03821a4c12a83468a7b104c2d18411097a40cc81a82ff09f6200225ecfab052d104e14b8267021216842cf86570cba0de41be841108163aac2098479023e1e0c3984413823a02bc0ea4297852e343c10b8297852e047420984330211104e25e8411052e13f427d841304ab2ee4819903513060ffc2bd82ff0a2e09540e0441388220a5c41083e308e6104a25ec10908220a5c355859f0b4210a6214843385ca007a214ca4b20662ce439342979f52042420882970852139c25e82690f86102c219828a89cf08947d444bd92a6007c219c66507c510a61c685a10b3e102c2df832f106207d41934297882210cc214838d0a2e102c75585bf01ba09a411281e90cf61f0c75e86df06561ab414b4433821210442148433081511be11289531772007a219ceab044a07a44a9801f07c611dc1954429871a16842cf86ab081616fc0f686110cce139c25e86de883317ac219407d92a601f420c846e850711cc7c941d58e4e0caa023c48308e2075421484530c86011c34b82828a0b03a47e241098a0a343c0844505842e0422274cca10fd910ee733826c872b13d408842319db20e52084c23104d6042421d8281139d10ee4398fab046110ce28288c2859f1f9411d42318462273a165c1dd00de328434a429d83323b342e7428183ba2a0a118c23102120a0423c832705f6104c26d829c85030cbc118c10903d20cac118823d050211e42198eab0596136c20542cb823e104c16585e302220b3a219c10903d20cac356806f04621874400847904d2089413e8807073a104c3e185170c85104e08f818a850313d408442318462104c13582670cae0cbc1938639130e3aac1408b550539104e11881090d5613d4320832703ea261a14ec79b053a0a7c45a428b9d5600342fc423182121aac2cf85a1046209ac13386570fc6273c0378eab03d20cac418828116aa102a118c10909ea08c403782030d5608f43208667038e144c29e81f10c6e18d4589832b0c1a11e423b828b0866236430385df0876149c7ab875a8463168408481e903da184419584f50ea5083e45982a31519042627486bf04ce09a42088413041e042410f8307044a08c4113826903620d2c1974413882613a6084898688271afc13484110362087c18384db044a089c24282310697168420385bf073a18d459c8d750bf1042635f841102120d2c209826704d2083c183864c841f32841078c708827087c18384db044a08c64a98e530461042635f8269082223fc6508267090a0c9420987ad08fa10742eb84710212062c1a98d3101fe18ec21a441386961afc208851704ce136c112811f1626062a1a5c6bf04d2104447f8ca10362161413383070b42101c06984e914d6070c3eb8427064a1f2423a834b038e1a7425088710f7e3c041b587711292104c4ac434ba066222c1ee834b0f051f5e20886bf04d2101c0698a6b0b4223fc0d8858504ce12142fe811f08fa1f243d684710212062a3e4c1ed04fa20c23b6c76d1c011eee5e8832e8f5b0c94819441f8232107a2ebc3950bae194c0c5412f80de09ec0f58227025d1e8e05b80228f372214151899a8f070bec2eb44d581d203c426a874c81f72a0407d88c4884f0cbc213848481f703ec389c0f90e99109e2cf85a10656120c6c2807903e21c4c21385e48efb1eb4518476d9bde1ebc5f9473f8f46023a35fc4071d56273a328c8d50d7e194452088688e673aac0688b548acf3aac5dc407d80fa254c2b381108e0b111c65945e58e2618442f246cd899a15220d7c1b5035e064a363c3250fd91afe3c1828d0f35083e08b8119041d) (ReplayFast.packedGroup 6 0xbe19a87ad005e0b4219ac00906b200bc08a840517720b4606f80010239045600085e50e8e171c16840098012045423c8009022a147411682c984e2034411283830d52117c23a855516a904760bb8747126e1ebc1648a6c822b09c419581e905fe045408dc32b060e07a41ac85fa822b077420280f514ca211432f40098a3a09c411e811b022a152c08e8281044a0e0c01780df0b121aa41d283cb001212341f183f10bfe1a4c12d81730c6a127c19a8c731806388a2c4c407051618d41ce454b9e3e0b9208ec1150f5a0c9428e811b194204740ee85610bad047613885a51696217c20341158a3a046c13888ff065607a417f811514ca162452584051241045619582ff03d214741388307022a0de41a2811c822b09c41ac8ca107062d2c12d8ef9022a077435580f5108a1a4a08ac49f022a322c6108ba719b61024674451d84e223fc65081d917621d7c1be84db084e0334422868f0bbe14443f686c705fe0eb4349411b8a7609c408d83250a3a07b4114822504fa20c41c1451d8a7609c41ac8ca1060e40cc30d868b1196152c2c481dd0a3a11f4281849f0f7e0454049461b84e2169465083830d5208b40ee80f5108a1d62116c359060e17ea08dc32b03d202bc19582ff03e207a429d8271060e186c29d8379045a0d1408d461b86b20e0c30886930d5617ea307c111082d119e233829482370e74195811b0e4d181e0008ee313e517ee729877c825b288c486812d1201105e00084168bcf13d428745e591e628344dc8a128a1f143c268411599be04522f1c57311ae14d42a088f50bfa0f622efc4271e61174e00081e486a30cf41a843cd8a5a26ec3c4431b86360f32224c53b0891125656e884e83731db469a4115928204542e940998806026424a81b8828b04445438aad156629540a28aa48baf186c1d845d394723fd22e7c967051a24fa2e0c111011d16f62ac86128b7704440c5826500b21cfa046c08d043911364f889cb13f624f220bc9c114010b864f882e119bd0d36804861d0c460e741a6844c85a3105c6cd8d5105a233ba11fc23f1d5906fe08381be8b4f0174011459d9aae34641258dc88b370e841a74495892a0fb20dfc29515fe06fa2c8c77312f915f631a83ec8ac718443a9444b8ab2112a050c101014115561f1828a83cb210c0f244f98d063df21d6c4f90d5d02861d68aff01410b7e1b0818f05be146a24bcfef1d9608e431e849681c714e42d38a17101a310c2c1800f01c514f644680f48a63099447f42c383820404161452f831a23120d6c1ad0c7d148e1c085fa89272bec25f40a18142124a227c4cf0ac6166c231844e830702fc02081828a2b16f408844d591720a8c45144d39002036a25fc041024112f648d84a5854621d221dcea10875126608b82d688df2e7c65e820d1901112e30385e6888b167c41842598b3e196c12c41ab836e06aa21ecfb104890b0e04b82c288671aac45244298b1e1552213c0b5121d106623c857c882709ac3ae43ff8156183a1dac38910450e3e0c0852e801710f400541ab83561f62126c02d071d091e1228e4d0fa505b6123824d0cb105ae0b4816d02d630621aeca3b17690b9e35881988543194c0a982a085c7046408b802282d3329c6cf816918950b861ae8938815302a44f942db8b0a23ec7a442bf851634c441342bd897e1a4a082c2bf057a041476742d98b2e11146ba4247848e196216bc06f0c59091612282d705b20b8464042d985b60b646484245848a0b8c68f82e718fd0b7633f85d285af0b7416b82df19810ebe2ef8c0a86df07b4320435182020aea1a5c539076a1b3204ec15301390b4e46182a315950ae6023853905a5064e023819305710b96192827d0d79064e29c819307610b4e2d185850be209b215cc32f008e14e4037832b05fe07c415c85a30236200215cc32b05fe0bec15c80470a720b2e22885e485733cac023429785720e0a12ac1eb0d31088e376804683fb071c43f41d5888607ea0c9c47908210476349811b89f61aba084c44b0e09004e0098a08818f14c428a8d3b0a4634da050c38905750216817826c80fb1fd40c94057842a013a023c047009e0854023c0470a6a1f3a023c047023a015c13581b1194201f404281dd050203d40fd80cf0d8e07f2042c07d00ae011c08e80850142099c135873313110286192826b194223fc0d882670e6607ec28b84070402034c00b80190fd20afc1c183570f7236d43438762810b099c2b387ad131101f608e805704d6099c02381090d52195c1bc837d0e66262419287e30f0608043e3873080af011c08e810900ae09a405a80b301e203a404281fb0142101403e8477078e063c4c48405078e1ab4786868b0d0e11e42ce889f052e146a03ec6ad0a2e0c945dc806f003e03ec1d68953069e0d440ac868709ea01f2042c11d00ae09a4050808513121e6478640858142011c354808503da13d432040a180ae09a42038eab1312021602381090f5a10ca02bc11d0212031c04281dd080a03d40fd805708650216063804701422624050826d023a3284084830709b609544a9801f20520f8c23a8463023e403c24c88ed0c96044444c8084818f011c050826d0b0a047465081b10212168435485fd018e077414080f5019a08ec31b881505ca1702063c047023a06c44c482270695028608e83250142031c14082ca818f)) (q (ReplayFast.packedGroup 6 0x1408d804500ba031407d81d915060c94047880d09d103ee08d80050f8e26f4022805d018a0c9404787a91c9a023c2d4880d064a328476c82010eaa1cca047c047014209b42c2808f0b45031607480f101f605e43ed836480bb001408d8045064a047402e80c5101a07640a240c5800a011408d811d00ba0dfc19287a91c9a16a432b89bd194203142cd405d82360c94133873300b9011608d8625025e07640bb8a83008a181a096c12d121600945464177825e0764002804101d206ac05587db0ac2008a022c12f03b202d429e812f016a328453580d3008a029c69e4045825e29ac067811b01a611dc1e48005016a328447f8177008a136c192837d139e063c28d85ef020904be08d8325000a04bc2e58001089904be00280fb04ea001407d812e83231a943bd412f823600143e3811f137a0c9413882c91c0e0b941ee411b842e046c19581e90c0d046e0028223025e09d409780050236047c329839706fa29ac26d837703221abc13888451016062a0c8c0050236047c097837709b629ac1cb865304e2211440584fb031505de3f48a6b019a0b8a08dc1770235063e51b8aab157622045304177800a04bc65088ff03ba070406680cf05c60a042028439047a080c138884514ca2ee47338e6103161aac1d6817683171a4c17f874482ef031c06f849d10720a4c0c7851b0a522c2c0f385650dea1bcc0dc86c90f1e192428385af09ca2b320b0ca010ab2280a0adc9db13d627d422589f2828b2a0c274413d899619aa097c005008203a407880fb03560704055880e823b063407d41158582062a083c2830901001610b8004820b2acc1468a2a81b735ac72c40c58eca0e72060cd731435028629c804680b7016c09c402980863c5c79e87850a1211cc271400581820bec06080a1000a00a43d4880d0ba900a600280290142030419585a90f521aa4082827d0c3a0af2060c029031502860148005008e0ae4047832b1b0a07a42f88c4319420044118408f8a72176478b8c430ac61d4c00881ed107500be1468a368053001404785a90182001404787a91d120284650875f005200bc00b8019114e2c7c1d040a18052001404780f10b520284060c2ff100a110a050c02f001e104a014c029000a023c0f4832b0b52195c1d28732805307ac002808f03d200a420380d10b5203c43d4858d1d5616fc2e88dbf08861d343bb832b13f20d0a047c00504ce09ac65080470e6601740f8853905f604f417f80290a7a3cac0ec82cb07050176023802f001e310a017c6bd0402153c0ea4029800a00a402e808f005e20340ee84e905f6062a047c02f080a17c45dc85d280bb0014014802f0f52077406881e90b1a062a017c1dd008e17c46218f2b150609b40088585047626dc31b84328053001420280290b52197432b802f09a60bfc30e832a805f101400280290b52195c0f48335065500a60ee826b008e32845418f2b042211e4023853904ce0cac6c281f105fe04f41c1865d0cae167c06d40258d4a2192004c39508b6105a002c00901e203a410180df005e10145dc8005004a0c94356805d016211e41d980c7005207ac41e810702020e54047402981620ecc063840501e203a4050818b015602c40b081910b5a00a202ec4051772017406084f508f219ac79e8369003e164c10240c1870e0e041a2405d8d5a101407880e9014203140c54025800a00bc00480f1065615ec0f7874d053620d46c284051772030401282d0800b00bc00480050d5a0c9405980b5080a2ee407880e9040613d423c84770c3a0ecc29d80c7005207ac0f6867b0c9e20b402e81010315017613282968053037c05081bf0b81001600480b3047a00bc20280f101d20cac2bd81ef0e9a193c0ad8107080a2ee427a8d8501be05dc3a3811d126e001401580290a7e0b546488c8b1912002c647402f822a0024017832500ba15447f2805913060d343a6405d805e188c192811500ba002407880e9025e101c11680ab01e2051400081e51e2e142428683b50a4505160788144825f00bc3118325022a017400480f101d2101c097822d9d56209c13e8557057d04be7dd86bd0a0a00045b581e4822b002405680b3016a017407880e90406037c01783250c3a188c08a83e30b4e118c23a81010766143c2dd411584de02cc0788115025e062a08ac26f01e203a408a8b310586062a08ac0e90d26222c2148504805f00bc02ec00901e203a4116811500ba260c1f186c506fe0e1c31b846b08d2118c1ce87b104b609442424115845a0d640048115064a1874311834107022da41ce43818d0e0dc47864345873a38ac4c5434181e203a41a0838110320ed459885110a0a3a5474e434181e2031405581459082051208acd85022908b60048265080e3aac116414584021af43a285110afa1412062c37f1f760e1c31b874480130024650834103ba101407a8a830ac2031401783250d5a1d6423c84f508ee175c0a2847f03150d06004800104ea3284638802f064a0d140f683070c3a188c3fc834100b2260c15e818a868311241b48341003d11261a08448868b00bc3d683070c4607941a0c3410cd60da43358e531d5e08121a0c4550bcd00be6c2818a801300246c282fb068200bc19ac805073900be6c282710a3a21841c18c6f16261aa417285dc801332840048335005e03445d8837f07420d141d2c27d0739) (ReplayFast.packedGroup 6 0x20b204ac15f071d02460be80738816018e0da8072806b102c01a8479144d00d600784cb006a018c0ab8151144e11dc218811080c7002400784fd0d56132c0ca8e5501de02ac037874d02660c3c04683810cc500d618c8912801301bc028865706fa1aac00485350a86285c3ef40098996003c031806f00a2195c1bd837d003200d43ce84fd0d56201422180090f7a176c23287ef086e0ccc21781d701d23e6a004c05106fa2014031837b001e13f426585b30222002444a8dc51e1a36fc047c253032901ae0768a6300d632c2031c051003213f42658bb7158e05f4650840a80a3003c27e84cb032e06d40db815509fa1aac33386310229006601a800f09fa1aac26580510336065c0da8063016e1ac42d081fd0031018e00784fd099601440cb8155036e06d43d4811480a3101401a879d001e1aac265837d0cae1ea402881b5036e0544031808f08e6038c141408f8f523cac21a8111156622dc1478a2a80c717e42df867d07c501463d4840509fa06545db8afb050610d4020c111112900d600784fd0996160c7228195032e2edc81780911d420df41bd8b6f1c3e101451487bd03ad003e00780410b0600d427e805100c60fac00887fa80a3010435584cb00a2144c3d4837d0c81014600783fb00de003c02085831c8a00d427e81c108ce2dbc32983ec8083003c020805100aa0df405a827280ab0d243034041801e0104028c6ab001a3a7c43d837b1d95010600786ab099601045b7805109f23d6c08e80811c8209cc73181d280a301045b7800f0d56132c1be880503a6198c7558e63012a0fba020c0350d56132c0208ee50c62198a020c6ab098900d608b84cb001e114c5b780350d56014433186891dd201041be817b023211e423984fd1b02161c0e08017027202e40d34051801e132c2298b6f006a01041be817b08b211e423984fd1aea1a446c08017101a01441c6838b040101466ba80170e06110c18182d8808313f4265866b0b2e066201ad02f031a19aa00cc641078a100a007c035008216842cf800f00aa1aac24c82d700de006407f80f900a1010601a837d0279003e01a837d04ea00d41be85a10b3e132c27e819902a208c40db8e4700aa1aac020800f0232014624082dd08e20ff419f4041806a39841be84cb09fa06640a88153036e1b8c020810b0d56048417385a708e610cc02886410c5607dc047835b149229bc1848360811f007c096405589fa11e42658863006a0df402086ab038e199c344823280830df42658e61008e19aa01ac14f006a0154020817b09fa0cac1c5832f018e023c00b80cd0171031e1c580770235023e1c581331036046a020c08f008202ac195838b026606aa047c40509fa132c0cc8e4100e707bc5aa4055806a13f435584cb08f20e5c02a86670d1201cc0cc87cb1941015623b800106b2042c0c8404d8362001201ac14f09fa01bc02a81b3037600d423c8477072e0bf43fe403580aa06ec0d984cb029e01bc27e808f006a06640208493017a1e0423980b90b3100d601a81b3099601bc27e818d065e0cac026857a811f053c09e832b0216015409b835904450156265806f09fa015408c8117011e19ac0bd81c101ae102a047c05508f2053c047839f03e20caa047c05508f200d408b811908e613f421c814f030606042658e6100de0c1c275864502c61ea420586e901ae20240e0801702f61d540e384030772409404789db11d622444f689f5039a019c368408f818e03ec0b684b9035a1d9c0168af280ab053c1cb8f9f0ca6060c0c084cb1cc201bc3ce818b0c6618c411c8ee500aa225c4ed88eb1122023c4f540558c661a1c34284fd0d56132c0008a29101a102c278815b064a01520c5c3970ca60604265806f09fa1aac333866302f61d540e0840b1d5610040c54183831a124c0c18689086506061c481830dc5053e35584cb0302053c0c681c70cce1a2431b823386ce1f4a0c0c6ab09960d640e386670d1218dc1b382c4829f09043d486e30dd20604085814f1cfa088a0a7c6e3048206043ce810b120e088c2398653029e1d5436e42238002088a0c0c2410d560604514861900de20020c0c24104b6195c0bd835908f213f41cb84771cc2042c3558627030218043fe831b037608cc16f812c84b7132c35582b500de2004514862680e701cc25f8713092509460c486628483090423b810b099619ac1ac8001032327b4475819113e5069e0c6837b06b2042c51381a708e60942120c79d021604f41ac818d048211cc51382519756088e4fa89ed044623aa120c37b034f0d640858001029f289c4fa88eb13de275c4f586a10bda073c26e814f0c5e1c641c988651602272c39081a70be63e0a119cb651036004a118c6ab0996114c2484099806240ac04c422d8406013c4fe422382561a84432421980de0012108c6830d12199a102c0ef000a0cb43a641ef8d3e013a026c04d1f3e06520cec19d1fde3e820f2c66b18ae262a0ebc285111d0756094830b1a8906fe0958bcc835703a40d5874c83732b1c023418f83ae1eaa0bcc445048235f20bbcd190aca36b20a2c219009d04be2238564823b1a0433440998062079a02dc72f0e721cec3658b4707320ef202cc46b00b50156755805904021fb402a809881f724cc1ae825d0df9031627e85610831023e03383ae80bb23fc07a80d104650116067872c800b)))) (q (q (ReplayFast.packedGroup 6 0x144676805b00020a1c1e98cd70a8a3f9428c86f30f1e159421c80e9005a2c845868645009613d40bf84d88097006467780071996014c67540498062037c0018bad00b6001c665801919de14ac3e6894307a6326466b804b022900c6024803080b7082c1068cb111e233b2024c04919c2001c6658003175a00b400c8cef07ae0f4c6768cd70a8a0ab4675800100a6080c10585730ae21d0c65840538aee14ac0f385650dde1bcc39d878f161a0444254846307b60fc41e3404b803233bc00180a28093000c5d68007199600c41e9878b19ad00c6003804b1995000e0188c91000e332c00c8cef0a56000c675804900b6021c0298ce080b7080c03f4053800600646778c9104c20514676800719960a1c2b283d10222335c23183f70845012600c8cef192209840038ccb00720514676852b01be013c10181e70aca2c6c2e3811680070514676801919de13d40248ce10822029c02783f70406000c66b4049803233bc6488261000e332c01c814519da14ac02d857902322d1c1f8840f01be171c3c94019800e332c5908001192200e429980a503ce1bbc39d8019009233b403683d707a22eb466b80531b262ee41f1817319c20fc42348565011210e41ca81111932104415783d904ce2852036c00719963244025c001014a0a1a024c145175a14d4003801919962c8402483d319ae15142b6898302f101260a28bad0032012406f80e5081630941348eab056d01260008007199602946488145175a14d401c853303ce1bd43608b2100da012402585470b02335c1fe87de8033006429a880516420aaa00cc0a5192200040038ccb050e00640038ccb19da20140008b2107a2335c1f1817308d216a470883d90a2a116c0b04019814a00040038ccb164200640278bad0ade33b41eb897c814b3244103820901fd00665908019042a001204cc3f7183d006600c8c25000222440728215175900662d4840b0822006405f40078132001c29b8e5900221d241d881451642151c2b6845508a2187c23a861919d633942088407194202942c3855519c2122407cca2f051a2afa052c42b07c9028e2048bac8133001c29b83b108f22332003c101175a001c018cc2501de23a2003c101175a3244018809f19da2b1c677826101321e2437786f50e761b2407d80f919c2335c0018101175a33bc676803f0b8e27cc138809b00261b62001c53f19221e2437886b70de61e3c37a86c90dde1acc13080310a4e037c05280a30006326400385c716fe399c16384ff1236106c1f883c281f704045d68c91158e33bc04c87890dea1b24377873b04c200c41ef4099820203ec5d64087810e1e240ba857704c2026425683cc8233149c3a5873b0dee1e343ab855d1d05040608c8c2519da17c467785c70202324208ccced0002009c072811919c2021c05186c90dea1d6c648411999da039400083cb19ae1ebc64841178de612d450e4115a0523382080c00100d60e440288cd70aee332c1e58ce081ff2eb40a28cec81f7080c02740f987960f7c67040ed842a0862071c5fd0905036e18c890a81af180c2814085801a0212028c02d00a1031e037881a817b010c7ce40b982aa17841a740b7800a0872055c1010fee057425140a5806209241584095884a12ec7f740919ede1e82047c36b06b6253a046c5d9008d022e10b808e81031604166407383260872035c527041a1d6c1ea87d080a30f5c2e385210002093428083a880831dfc1df4035808202d401a404184be003e028804111d201440048041001e00ec023859f0b421e9c01e86cd11ce1212028c00900a20104007803b008e0df405a869f1a7a31c412c88fc80a3013c020c009082200240ec80b50a79003e007837d04ea0df45b18f3c8077002401a81d9016a051429e400f801e3caa01ac009082100a61ad8e96801f17c41a540098012003c27e86ab099600a42028035033606542a481530cc6315c75581d2806b00a401a84050012003c35584cb0cd62cac331837d00de18d43188afb05061ffc0204035880a002435584cb00a23cf4021837d16563ba4331847308be02f43c0868901b6020404540298012003c27e86ab099600d4028837d06f62cac33186890c6618c4039806b1e7a1d24021817d0052102c23c874d007603a40558e63058204cc102808d045a00042c8406b8996003c27e806a811f14dc1864073801e13f4265837d165e023a031c35b14e900d6028840b006a0df4004800f0996018c0be806f0e9a03a4055807305fa0caa039c6ab08f211dc595866303ca398c182860e80c7003c27e84cb00c6065201ac00f09fa132c01a806b80e6065201ac035001e132c0be806f00d6102c3a68e55015604cc42a406b86fa05f4037803b006a0dec004800f0996058c03589fd043a264a035c0910ae611e4035800113b9024610180b709d61914110806b047e2cbc04a84b90ece1cd41d38d15012236c204ac59d02ed024639a879110ce031a01ac37b06fa002400784fd099613ac3228163006a02440ca806f012a2ee401d836110b620ac1108e9100d6232459784b90ece1e4417487c5192500ee27e803b01de20da04ac00f099613f40488195006a0dec1be80090d5613ac322816308ee025405c804f10560d8442d8e9111ae01ac59784b90ece1cd43c880a5018f1f146aa40b9899601bc00486ab04a202de2b585690c32) (q (ReplayFast.packedGroup 6 0x242036c22504d9018618c8ca680b7016c26380ed0821016e192821108f2085400b8410800b1684023819320060012029c0b5003e1d7a026c5c31d95009e0138700803700fc0778c7b1c8a01ec00d8410809714b404340498a563a0a00cc4af003101160ec86c4807b190433540318a26035a011c0b506fa007200fc69f1941007613a801504d900660e88f50802f00141934015803a005c0ee80150032099c1348a830372145c02781e9048d00662d48015802e077400e80d1071a00f406f85850d5600644068a290f52005400f804f080a03d402284f5165a399c6df89f90cda18dc79182830cce10d419e83950b9a1cfa00fc017003a00641c68585145202dc03a8077101a03443d480150d56077401e827d00ae07a4596824704a6110c40d80c508da0fa409180ab072a00044194019802e1aac0ee801d04ce09a454184f506de013a00bc01d04fa00c400b82691942008c00c82250b4203441c6803d0b0a2d5402d831507b2007c473822d0642125200fc5a1008e0ec4197845108ea04942aa401780620074000880500460e342c28a290032007c00b81f30eaa18dc304804a803f008c01880190b0a28a400f8ca100020124025c22d12fd0126406801d100a00041c6803d060e03dc59d83d908863b647658ef901860b8200fc01d004600c401e80f1003d008e2c285a9136e011c00e822504ce16144db8001007a254c01181f503d2277c1168061048a3c2418c804a8047008c00e4031803a013c02b81e90062008e1338022806316a400e827d01e62b1c00e804f00ea01dc068838d007a1614018805b083a20a42d08407104e217c14587dd045e162c260845b020617a2018c04f003a034402b81e901e603bc0a28001071a00f41ec8e11088600c449e8eb50fba014a018c01d0047089421e40198032007200fc045101a09a41c680ef0b0a28a405b8dbf0c6e03c4068827d03fe18e4241832f070900661c68585000a006410e401d803a16a42c2803d003a099c00f89b7008e13d421f8244803f00742c28d7d003a161401889b7009e099c011803d045a01b40c48f63009a1fac1ba8af50d5a007c024404d807a00741338023006216144db830f045a08f4026406d845a08f4190804d86ea012e6cf8d9d1b4a04bc68940318046099c01e85850096008c133803d071200c407580f30fba0912018c01d0b0a35f410e4023803a161405085a2803b2dc42c28031003a1684133802300da01340238e59002208ec31b8753065d01b600e80230062099c2d0803d0b0a01b431b804a80db1d4c4c488cd0439008e00e8267006200f42c28145009e2b1c425807700ea011c15a8e110046012e11d89bd0489008e15a863704560d4c581866700460acc355903304c50076152804b0b0a08dc7df821500da012c2c282370062007401e807107c20912038c5390a1a161411b80970e9e3be47a48637003a005c80b865d0f2e0f843a28e7d020e120a036c04b0b0a08dc0a28f490c6e005c80b86a9066a207a029c16b02d231440b38cac809720bc0cf9017016d00c601e804b00623c24330838b00a6013c02ec2150489014e2c28a29016e067a018c04b0716196c32a866116e200f42c285a100f2014c27a803100b9014e02585850b42196c32a8727028a2b44027804704b202ba025cb71009606dc0de80c70361012e025866100a6115c22a80470489017647f868d200d016e16e80e280a7012c2d0858500a60b742fe848080a713d40258f2b008e0f6401e858509a211f424282590bc61b9c2168c1d199a1b3a025c585046e0074330875105b500f62c281d9007a003c0258b71112608dc7a4807106f63b3422b8652809700f400790170012012c0298655099a09f41ec863908f5014e02580d1007a003c80b800903b2161402d865704a60dec0e08dbf026e120c31c805d028a013c1928f62809700f400790170096014c02d86570cba0dec3aa80170c09016e01e800f03b2161402d8fc280a7014c0ec805b87fe36fa029c0d1001e405c0ec858515063f0c0f7807503821d7c35a846d04fa110a025c0d1007a003c80b800903b2161433084cd1452012c05b807700ea1a7c23e81c10d8a18541508186809700f400787a90cc2034480b804b1b7e02c40bf8803193e3b62025c04f177500f67d6803d0b5203441c681d904d229ac113804f0bd21f6c7e4403d83b21614449804b007a168c0fd85a91afa0284535821d109a0e2441f404b8b0a224c5b88fad078100f65b881d90b0a00f47d684f5053900f601e83b7028a2dc40ec8585090a11f4029804b00b60074066809b00da08d41338047053a06247b18517080e113c201406d81360e2411587e5199a16ac233405b807a1ac40278b7103b2161445385e904761b6c07e8d0c807b1614008803d1ebe109c11d405383b2005c0678135059d012e7d68b7103b21614267829c80931f0424740318b4216140188ac7028a011c47340318b422dc42c280310d0e18d431b8611010a08ec00880cd18862d54023885f0a8a239a018cb71036216142d085fd0d521a4c3a98031169a00147848244806316840468258805b161400cc5350629001e352869b1595000e6488003175a0064677800719962c8402d8049184a0004028828719da0f4c66b8545005a33841fb8aed0a4a2c3c3ef402d803233bc0018bad000e332c0188049184a) (ReplayFast.packedGroup 6 0x21ac75584f3043e08943bc808f0e3a1cac7584039801a03443db8f0d04ca023c109402f800200b614f89f280570084015847900de264c027800d000225fc14081dd01a229ac49788df1342188479e810f012611dc1f1402b8042013c00680d1000225fc535831705f1007e00f802700420004712800d1e1a087c02780d10d5215345358317011e00ac4d488df125e264435281c502960e4c390871506760cdc31487eb0552263a015c00d0a9a013c0688a6b011e27f414f896714f601bc0a5829f12360034786821f073a18a431a833b157e1c6c37283f307362acc23c886a803f007c013cac9053e26aa00fc00d0b7e20147b1801f0b42011c1d8802388f2101a00fcf63060e2014343898b006e12841ac837d06f213d424a8cdf10d5007623989a28033058c08f8011156a000a008c163021a07e4489400d801a2f2c3508a4f039e007400c801118220412008c01d0032004452784d5001a2f2c3038989003e13dc2e7401d802200345e58a4f064613543038989003a0414239877d0dd6173c00fc0b503b20df4266801f0331007652781cf001a2f2c350801d018217dc0948c0e803b004426a8607003a008c2e7401d80de00444c4800d015e182c00e84b109561df435586930c6a03e2008c011005e2b2a00ec00d17961184527401b8bda16f2008c0110efa00345e58adf149d00460068bcb149e073c00880190bea039a00ccab9051a28b2008c00d1796293c22e80110b9e1bec2398104802300345e584d5139e293c0e78323080a037c303898904060db42f58421063a3ee407385c70e4619d433c8a3315521e5476480cb09420044085805280231c9439486d70f4a1c7c0a1861307ea0194245400d8c0e135400c802309aa0044146891b00362ae409584df0032073c18c860712ce04341b5801d0efa11e408f800d13922d041bc866f0da629ec38a814b0d7609e419d401d82561a9c4e4401b80321354008828d1236181c23a8ab30046259c3b784770ef90066008828d12362b2c7dc87290eea006c55c84770efa006423a8ab280370044146891b15963ee439286d706da073c18c812b1ca61df40a0811308f22aca008c4d511f2073c51986a5000226fc18c801b07261ca43ba8f470efa1a9423c8a2b02261dec008401b86da0dac51b8023127d004623b8a2c8017002c65e801119661d240058cbd002232cc60d801b20322e7a00dcc81005a32fc5928c81040e0044659800b197a14dc00d85d91975006e0088cb3001632f4379878f0dea1da40168cbf190200340258cb71d0e10e420884eb000619242ca84b70e7a3252005cc81002232cc006802d197e154c0058b9f08de006c65d801d18361e2402586ef196e1acc1e580411969007600d8cbb1902002c5cf802b0aa611bc0168cbf0a5a0044659801d0eae1bbc37986b30f1e3c5c28580030c9239a465b83cb1d4235fc65a401d99020044659800d005a007465f401b805a32fc2e38553001611bc640802d197e006c65b8577004e15fc60d4027802223bc659401d847a092c4128c948037002c5cf8c81002232cc006802d197e0f2c65a806b047a098405e8c1a801700446598003007e32040168cbf1a8232ec33586490016306c130827513ed002e0378c8103be00b465f80111966400c001801d196a14fc01f8d4119763ddc2288cb9001632dc285801a803b0044659800d192d0046640801d197a00445cf802d197e00042e382090486146465a86f30aa202643c78049196d00760088145173d0046640801d002232ea00ec001040e1594223800280230ab4006c00d005a00445708b9e802301bc006801d005a09bc0088cb3190200e465f852b047a037c10385190dea1bcc39b878f004e32f40268cb50a8a40a465b879f161a10e43228fe500061d340848e8d197501361e98b86804f00b465f801100a232ca008c00d002232f429b8f1700390046006823d01be00b465f8c8115c22e7c3d7875b196a1bcc1e5878f15c632da006c00d196600046408011197a05145cf8207050e0f4c65a8cb30aca05cc65c844100050046000802d189232fa006c00113e600040168cbf0b8e32f40a28749043624f460d8b9f0a6e172406f88eb13b639640348c8100221e244bf852d08121bd44a18cb70d923254026800d0e9e163c0138e670116151c4f2849703d2020c2028ca70942072c2534033800202a2016c0330be2306c29c8ac7173e039401680558002224400a8054805b2e7c64082071836039400e826d110e3fcc26a802d00e500ce659805d196e01ec019807f0816008426a85f903d207b4812821508ee241c653407f802a03bc136805480670004203841107e2037c00a80ef192a306c0448033075501ee02e8cb7196600045cf807b080e10441f88015192a02243a5873b0dee1cbc3b58cbd0a6a0c341018519190101ee5cf8cb300f600542028055008e329c06d83d707a632f465a854502be11dc3da407b881613547558585041e0f5c65e802d1af90176659805d173e01ec03f840b07ee32d41e9820e80ff160c2028dc103c62d5203dc4070822034c1fb83f9002a398c03d405d99660174203841101a60fdc1fc8015028a398c03f405d8b06017400a84050876015202ec05d004101fe65a8cbd07a2273a03dccb507a6273a030c10d00c101e61128e6303d61a1c036884906a901c6112834f036a))) (q (q (ReplayFast.packedGroup 6 0xca01dc359002a00340008003005a023c01c836b127900e60688078806b0c6400a800d03d20c24481402d80de003400180d1002a0764017802d006a29ac20380770d3e206c2df82550fb604c40298555098611f201ac00d002a00044f988eb13e2272c0f5806f02520c440ec800d01a200041278f4700be1dc4541870f008a3f9c4f6402d800600b40178015001a037c0008009000e00d44f988eb00aa272c0f581ed062200244fb89db080a2cb44f485b108ee029c4f683bb034636f43238db8806b01bc0168479001a0054001802f03b2034453580b500ea1a7c03e840508ee1ad40538052805f00540f4800c805b01bc006800301a200540168009000e00bc53584ef00be1a7c40d812703d200241948a271e720692017c015001a00044f988eb13ea276c2ac81e90f66272a016c003002a003401781e9005900be037800d01a2005401a8a6b09de017c34f881b024e289c1948298805b000447589cb13e209fc4fa402b85462972001c015001a07a40018359097a00b4017802b117e22b445881cf006300c43a0402b806600ac01a82d3005e00b425e81cd0546297453d8ffb00630aa4392870f05e500ae017802d00060d6425e8027021a00ac1518a5d14f604a40a582a901c20a243398b488057009c437802d00060d6425e88bf005622b4458885d0e8100be01984e70019008615387b88007005400681e9005a12f40108027021a000c019800d05460dac52e806116a604a446280e100da29ea010c4bd063200cc01a8003054600bc003802100be00540068ed305dd00be01980350006008400a800d0652089427781e90172036445481ae800700cc001836d06d6230c01a887c800712f4015800300be0c6445588be8057005400681290055000e25e8319117e1a940198003004e0dac5a480610e42231438a826d002a003410f82251162052c19b82a9005707a445640218006009c25e831906d6008403088c509350086001802706d612f418c82a3021a21bc00a800d0042089453d814b03d2297409482a901c20a2433983928043000c013836b097a0c64151810d10de00540068eab03d22aa452e84e1019204a40708a7b06f2001c0108b49023e1ca40d4840d029a2afc3dc84bb0339008625e8003004e0434010402792ce0a8c43e4021802a00340f4802d0006001c25e8021115a0c0443e4021973a12f4033820e8007003426d803505a60084013802b003a17bc001402b801a136c25e8113003a009e00684db082201bc01a8027001a136c00a81e900560ddc0d283590b6a00b401081db041e102c0338eab01ba2e741a88ad9176500ae013800d09b600540f481eb004200d401581db09923b9c7ae87a3033500ae037802d001a1abc206889b1d5608941948807147d009e006847909b61042010c06f002a087400684db0042009c0f481eb006a00bc1ac837702f606340c28f990072398c3f386b5038208a40188a27005616d2018c015043a00340f4856b0dce00c42058059051500e60378015001a07b413d808104e100be017827b017210f2017c7b7087900b64828319094900ae55a8876804f16fc53285b9006a136c10e8d7d0b8a14bc137402180de005400681e903d61b5420f82e3093213bc34385bf14ca02741f38b5f0d6a10f200ec01d1565007e1b5835b12ce1b8453d401d854622da00ac0150c1a0c8400e802d1ca61bfc027801d001a101c20880d31d5629ac112808e803b007c00a860d001a008437f80d103ba013c19080f514d602cc056855b0ae621e400e8da1011e08942b383610be240b200ec01f004200340ee8879002a18342b9855b009e101406880f506421bfc132826b13fa159c6e689a911be267c1b085c90c2e007479e401f84ae0056010802709ea1bfc00a802b003e051400680d114d600bc0038038804f1bfc00a802b003e051400680d114d600bc0038027007300b40e4803b0f0d009e0378039003e051400680d10dfe29ac01381dd08ee1d243ea8479052a188409d4039802a00ac00f8145001a034437f8a6b005e001c140818f005a00e478e803b8ef21cac1b98317072500e6016802f096600aa017c039125d00b643589a680572b2c14f89ac802b007c37f803b001a00ac4d486a5005a15344c88015094224bc18b86b906bd005600f80210dfe00ec006802d0a9a023c2a38f0d004e005401589a90d4a24bc0a286a9007a262c1b886350d720a044d2855f134d00b6010802b13521a9400f86ff007624bc00680d10b7e0c5c35c8b4906d61ca437281450a822d54595809f028d00ae00f80210dfe00ec0a2800d01a2009c01c829f12360c7c01585bf06d615045468b55113a2cac03489ff013e29ec250886b029611e40b88ab2805701bc010829f12360c7c00f86ff00760514013800d1e1a15341148547011e20c42868a8d00d200ac5f1885317660ba42988b9d0f8e1ba45078c3a8057009c312801f804e007c010802b005a00bc01f4039853e259a017c06f005e007c010802b005a013c00680d103ba101423c82811772188479e80ad0072228413e804111a6242c0088092808321b40068277000201a404981a1068e078424384d7021a259c4b489610aba12a4604402f803e00bc015402d809e003400084db005900fe0158021009e0034017803f16d200e201fc021009e00ac017800d01a203d45aa81c3000e) (ReplayFast.packedGroup 5 0x14008800b14be13dc52b40058022002c0018015001a0014009802503d2252c52f801915d60a4452d809514b1009600a800d03d22922009c00b002a0034009801783d2252a009c0050022004c0058023002d00160018004802f052c00a800d170a1ca43ba86e509da07a452f8a55082a11cc52d4013802a00340f4881c8023004c005c0230006001c006800b11a6247c0e483091692005c392872912121c2438786e5044a3f9c48a801108ea215c48e40118022244c2f7857505da008448b400b8252008c0058003000e003400a81cf06220e4c392870f004e27240124027844a3ccc34381eb05e60a9c1ab86a302b2193c65040238016005400683590072023a001c023001a005400580410c8a000c012c08f11a6259c4a781cf063200c2011c00d002a07a400680150016010452480231295002e013800b0c8a000a005c02f001600ac0138165000e12f4086812910c9002e25e8027117e00bc4568165021a04a4012400592d2000e0068037001600141bc80d500da02ec0018043008e2272002c00b000a006e01f88b0801700dc0058a27000a00540068041011e29f453d8909039216dc27b872514ee1e943758a7908e629bc00d8a74806f002c0b28acd001a00540f48a61079e247a005c005007a002c0b28a7f05a60034112830903923ccc5658007123e1a1c3a0810d02521c9436b870f027e0bcc02f82a706ae0524650809f12a1002e00a800d001600dc020c379007100de53d89090d4a0c02005c003001600dc01fc2a314f500de1bc8637032600da005c003097a0434458837906d6002a01ec02f002a00345248a6106f200e401588ac800b00f4002802f0047240c017802b115a2974352814b021a0c644a8809f001a2224375805f0502296a009c015001a07a44814005800a0724184814b06c600fc154802300261c82011c363004616dc48e403f85521c3438587170e420ce4337839280470aa41b1814b002a080c0e2810d02520c2c144803f0e1a008c38b80e10cee0ce201fc2f70ce22d22002c2a906c6052c00a8203000a000c06f8017038a0434094830b00460bdc33a8fa280470aa41b1814b0e221c3437287070e2e05bc59982eb136a0cda00bc2a906c6052c48d81c906121d0439287210e1e004e38a83390cea0bd2002c2f1000a01bc00b84bc800b0c1c15482f106c6052c08681290512001403783070026005e02b801680270714198820f0046019c0708af1162a004c15d40238e8222fa002c015004601bc0024023801a047c354845f08ea1554011400b802a002c02d811e807b0d8c0a5802f14c20c24154891f02520a240038b48807700ec019c01501da)) (q (ReplayFast.packedGroup 4 0x27b423b89f113aa11d44f540058002000c4758015001a27d44f981e913960c4c4ed4003800a003400a800317a200b2002c003002a0034003800b000e0c1c0028003001a12f40e78fb905a60024370800f06b6007c15188b0801f1d0428f4007805a000a002c00500060054006802d001612f2002c0050e4a1c240018015001a001c008802d001600741b681130bde003c1764011800611e400a800d005a002c0088ac3054622f2008c007039e1ca43ba83a2801f000c00682a70552006c1bb8070800f00140038003002a003401682d30017034410a8a6a800f1c8438a8003001a00241be86e1001e1aa443d8b63000e29e40148abc800f1c9436b800703aa2aba003c7210e2a1ca43ba8b6700c63a5c53a40058e521dd4017800312060014530800906fa003c3548a5b10f62d8c52c8b6714a9001634d87290eea1c9436b802f000a22b452681bf1fd2295c23b8a5a800b000c00a800d01a229ac10a802c8007000c005802f1296298401a8b850022002c002802f129607140018a610046003439287290e121b940098a49044a0c64086800708ea29542f7857505da008452c4007801600bc4a580110006001c7e089c880271b943ba8003001600140178a6112960044011814b09da29547a3847914b500160058015001a005c00a800d03d2) (ReplayFast.packedGroup 1 0x30066005400681e90002000c47589cb0252001401689f3007624f40e286a506221d04392870f1fce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26199 : (runProg 6 (evenMask 217) (s26199,get4 s26199 0) p26199).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h38 h76 h82 h83 h88 h90 h96 h100 h102 h104 h108 h120 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u19 := (R u83 Z917 83)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u83 (R u65 Z853 65) 83) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s26199 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4252,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u83 (R Z969 u81 81) 83),(R Z5400 u120 120),(R u83 (R Z969 u81 81) 83),(R u83 (R Z969 u81 81) 83)⟩,⟨(R u104 Z2013 104),Z6860,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3051 127),Z7763,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4768,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u83 Z1174 83),(R Z5684 u120 120),(R u83 Z1174 83),(R u83 Z1174 83)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z7042 u82 82),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z4981 u76 76) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u83 Z1381 83),Z6022,(R u83 Z1381 83),(R u83 Z1381 83)⟩,⟨(R u49 Z2514 49),(R Z7215 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3525⟩,⟨⟨Z707,(R Z5205 u120 120),Z707,Z707⟩,⟨(R (R Z1548 u90 90) u96 96),Z6702,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2731 113),Z7567,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4456,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,(R Z5451 u120 120),Z1046,Z1046⟩,⟨Z2108,Z6897,Z2108,Z2108⟩,⟨Z3115,(R Z7796 u122 122),Z3115,Z3115⟩⟩,⟨⟨Z268,(R (R Z4804 u38 38) u102 102),Z268,Z268⟩,⟨(R u24 Z1201 24),(R (R Z5787 u100 100) u120 120),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2348,Z7104,Z2348,Z2348⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5033 u76 76) u120 120),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u32 Z1412 32),(R Z6166 u122 122),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u49 Z2542 49),(R Z7238 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3614⟩,⟨⟨(R u15 Z727 15),(R (R Z5278 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6738,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2797,Z7640,Z2797,Z2797⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4596 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1078 24),Z5505,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2144,Z6944,Z2144,Z2144⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z298 u102 102),(R (R Z4874 u38 38) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5810 u38 38) u102 102),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2380,(R Z7127 u122 122),Z2380,Z2380⟩,Z3357⟩,⟨⟨(R Z588 u44 44),Z5098,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1480,Z6338,Z1480,Z1480⟩,⟨(R u113 Z2621 113),(R (R Z7264 u82 82) u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3656⟩,⟨⟨(R u79 Z757 79),Z5320,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1789,(R (R Z6763 u82 82) u122 122),Z1789,Z1789⟩,⟨(R Z2855 u120 120),Z7664,(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3885⟩⟩,⟨⟨⟨Z146,Z4696,Z146,Z146⟩,⟨Z1095,(R (R Z5624 u38 38) u102 102),Z1095,Z1095⟩,⟨(R Z2214 u44 44),Z6989,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3223⟩,⟨⟨(R u24 Z356 24),(R Z4933 u76 76),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u26 Z1304 26),(R Z5861 u120 120),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7151 u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3452⟩,⟨⟨(R u79 Z660 79),(R (R Z5158 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 Z1504 32),Z6494,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2668,Z7440,Z2668,Z2668⟩,Z3721⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5378 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1896 u38 38),Z6827,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2956 113),Z7727,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R (R Z4088 u38 38) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4300,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z983 24),(R Z5405 u120 120),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z6878,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u127 Z3062 127),(R Z7767 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4781 u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u32 (R u24 Z1187 24) 32),(R (R (R Z5755 u38 38) u100 100) u102 102),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2300,(R Z7047 u82 82),Z2300,Z2300⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 (R u26 Z1395 26) 32),Z6058,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R u113 Z2525 113),(R Z7219 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3566⟩,⟨⟨Z712,(R (R Z5213 u38 38) u102 102),Z712,Z712⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6713,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2739 113),Z7584,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4500,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1053,(R (R Z5470 u100 100) u120 120),Z1053,Z1053⟩,⟨Z2113,(R Z6904 u82 82),Z2113,Z2113⟩,⟨Z3124,(R Z7816 u122 122),Z3124,Z3124⟩⟩,⟨⟨(R Z273 u38 38),Z4811,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u26 Z1236 26),(R (R (R Z5793 u38 38) u102 102) u120 120),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2354,Z7108,Z2354,Z2354⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z518 15),(R (R Z5054 u76 76) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z6190 u82 82),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u49 Z2546 49),(R Z7244 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3618⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R (R Z5282 u38 38) u102 102) u120 120),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1735 u38 38),Z6745,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7644,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3863⟩⟩,⟨⟨⟨Z88,(R (R (R Z4612 u38 38) u102 102) u120 120),Z88,Z88⟩,⟨Z1082,(R (R Z5589 u38 38) u102 102),Z1082,Z1082⟩,⟨Z2154,(R Z6970 u122 122),Z2154,Z2154⟩,Z3194⟩,⟨⟨(R u15 Z309 15),(R Z4891 u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1292 26),(R (R (R Z5814 u38 38) u102 102) u120 120),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2387,Z7134,Z2387,Z2387⟩,Z3378⟩,⟨⟨Z618,(R Z5117 u100 100),Z618,Z618⟩,⟨Z1490,Z6414,Z1490,Z1490⟩,⟨(R u113 Z2632 113),(R (R Z7282 u82 82) u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3668⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5342 u100 100),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1813 u100 100),Z6790,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u24 Z2874 24),Z7683,(R u24 Z2874 24),(R u24 Z2874 24)⟩,(R (R Z4016 u38 38) u102 102)⟩⟩,⟨⟨⟨Z161,Z4720,Z161,Z161⟩,⟨Z1112,(R Z5647 u120 120),Z1112,Z1112⟩,⟨(R u108 Z2223 108),Z6998,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3227⟩,⟨⟨(R u104 Z383 104),(R (R Z4942 u76 76) u100 100),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u26 Z1308 26),(R Z5872 u120 120),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7168,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3460⟩,⟨⟨Z689,(R (R Z5164 u38 38) u102 102),Z689,Z689⟩,⟨(R u32 (R u26 Z1511 26) 32),Z6562,(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨Z2682,Z7450,Z2682,Z2682⟩,Z3747⟩,⟨⟨(R u83 Z948 83),(R (R Z5382 u38 38) u102 102),(R u83 Z948 83),(R u83 Z948 83)⟩,⟨(R Z1919 u102 102),Z6835,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2977,(R Z7732 u122 122),Z2977,Z2977⟩,(R Z4104 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4336 u38 38) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z988 24),Z5414,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u120 120),(R Z6883 u122 122),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u120 120)⟩,⟨(R Z3094 u44 44),Z7774,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4790 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R (R (R Z5760 u38 38) u100 100) u102 102),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2338,(R (R Z7052 u82 82) u122 122),Z2338,Z2338⟩,(R u127 Z3261 127)⟩,⟨⟨(R u26 Z473 26),(R (R Z5020 u76 76) u100 100),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u32 Z1400 32),(R Z6102 u82 82),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u113 Z2530 113),(R (R Z7226 u82 82) u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3578⟩,⟨⟨Z717,(R (R Z5249 u38 38) u102 102),Z717,Z717⟩,⟨(R u32 (R u24 Z1624 24) 32),Z6721,(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,⟨Z2753,Z7597,Z2753,Z2753⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4556 u38 38) u100 100) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1064,(R (R Z5477 u38 38) u102 102),Z1064,Z1064⟩,⟨Z2131,(R Z6908 u82 82),Z2131,Z2131⟩,⟨(R u127 Z3151 127),(R Z7839 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z284,(R (R Z4840 u38 38) u102 102),Z284,Z284⟩,⟨Z1254,(R (R Z5798 u38 38) u102 102),Z1254,Z1254⟩,⟨Z2361,(R Z7117 u122 122),Z2361,Z2361⟩,Z3317⟩,⟨⟨(R u79 Z551 79),Z5066,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1447,(R Z6218 u82 82),Z1447,Z1447⟩,⟨(R u49 Z2550 49),(R Z7248 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3633⟩,⟨⟨(R u79 Z745 79),Z5297,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6751 u82 82),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u63 Z2814 63),Z7650,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3873⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z4636,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨(R u24 Z1087 24),(R (R Z5614 u100 100) u120 120),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u108 Z2164 108),Z6978,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3201⟩,⟨⟨(R u79 Z334 79),(R Z4904 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1296 26),(R Z5825 u120 120),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2396 u102 102),Z7141,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3395⟩,⟨⟨(R u79 Z645 79),(R Z5135 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1495,(R Z6446 u122 122),Z1495,Z1495⟩,⟨(R u113 (R u83 Z2636 83) 113),(R (R Z7292 u82 82) u122 122),(R u113 (R u83 Z2636 83) 113),(R u113 (R u83 Z2636 83) 113)⟩,Z3684⟩,⟨⟨(R u15 Z765 15),Z5348,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1821,(R Z6817 u122 122),Z1821,Z1821⟩,⟨(R u49 Z2920 49),(R Z7687 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4036⟩⟩,⟨⟨⟨Z166,(R Z4735 u76 76),Z166,Z166⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5668 u100 100),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2241,(R Z7008 u122 122),Z2241,Z2241⟩,(R u63 Z3233 63)⟩,⟨⟨(R u104 Z394 104),(R Z4948 u76 76),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1341,Z5959,Z1341,Z1341⟩,⟨(R Z2478 u40 40),(R Z7190 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3489⟩,⟨⟨Z693,(R Z5180 u120 120),Z693,Z693⟩,⟨(R u32 Z1515 32),Z6590,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R Z2696 u100 100) u120 120),Z7459,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,Z3760⟩,⟨⟨(R u83 Z952 83),(R (R Z5386 u38 38) u102 102),(R u83 Z952 83),(R u83 Z952 83)⟩,⟨Z1977,Z6842,Z1977,Z1977⟩,⟨Z2986,Z7739,Z2986,Z2986⟩,(R Z4120 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4360 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u83 Z1006 83),(R Z5433 u100 100),(R u83 Z1006 83),(R u83 Z1006 83)⟩,⟨Z2102,Z6889,Z2102,Z2102⟩,⟨(R u108 Z3105 108),Z7792,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4796 u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R (R Z5776 u100 100) u120 120),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2343,(R Z7081 u122 122),Z2343,Z2343⟩,(R u63 Z3267 63)⟩,⟨⟨Z503,(R (R (R Z5025 u38 38) u76 76) u102 102),Z503,Z503⟩,⟨(R u32 (R u26 Z1406 26) 32),Z6134,(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨(R u113 Z2535 113),(R Z7234 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3593⟩,⟨⟨Z721,(R Z5273 u100 100),Z721,Z721⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6731 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2777 u38 38),(R Z7631 u122 122),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4576 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1074 u81 81),Z5490,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2136,(R (R Z6916 u82 82) u122 122),Z2136,Z2136⟩,(R u127 Z3162 127)⟩,⟨⟨Z294,(R (R Z4870 u38 38) u102 102),Z294,Z294⟩,⟨Z1280,(R (R (R Z5804 u38 38) u102 102) u120 120),Z1280,Z1280⟩,⟨(R Z2374 u38 38),Z7122,(R Z2374 u38 38),(R Z2374 u38 38)⟩,Z3324⟩,⟨⟨(R Z562 u76 76),Z5076,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1470 u31 31),Z6298,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2573 113),(R Z7255 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3641⟩,⟨⟨(R u79 Z750 79),Z5314,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1765,(R Z6755 u82 82),Z1765,Z1765⟩,⟨(R u127 Z2847 127),Z7656,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3880⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z4676,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R u24 Z1091 24),(R (R Z5620 u38 38) u102 102),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u108 Z2177 108),Z6982,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3213⟩,⟨⟨(R u79 Z343 79),(R Z4921 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1300 26),(R Z5847 u120 120),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2400 u102 102),Z7146,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3436⟩,⟨⟨(R u79 Z656 79),(R Z5151 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1500,Z6482,Z1500,Z1500⟩,⟨Z2664,Z7431,Z2664,Z2664⟩,Z3703⟩,⟨⟨(R u79 Z786 79),(R Z5360 u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6821,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2932 49),Z7695,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4749 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1132 24),(R (R Z5676 u38 38) u102 102),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R u108 Z2280 108),(R Z7036 u122 122),(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1366 u19 19) u31 31),Z5990,(R (R Z1366 u19 19) u31 31),(R (R Z1366 u19 19) u31 31)⟩,⟨(R u104 Z2494 104),(R Z7198 u82 82),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3517⟩,⟨⟨Z702,Z5193,Z702,Z702⟩,⟨Z1535,(R Z6628 u122 122),Z1535,Z1535⟩,⟨(R u49 Z2707 49),Z7483,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3764⟩,⟨⟨(R u83 (R Z964 u81 81) 83),(R Z5394 u120 120),(R u83 (R Z964 u81 81) 83),(R u83 (R Z964 u81 81) 83)⟩,⟨(R u104 Z2006 104),(R Z6847 u122 122),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3037 63),(R Z7747 u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4275 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z970,Z5401,Z970,Z970⟩,⟨Z2029,Z6861,Z2029,Z2029⟩,⟨(R u127 Z3056 127),Z7764,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z199 1),Z4769,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1179 u88 88),(R Z5702 u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z7043 u82 82),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u83 Z1387 83),(R Z6026 u122 122),(R u83 Z1387 83),(R u83 Z1387 83)⟩,⟨(R u49 Z2515 49),(R Z7216 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3531⟩,⟨⟨Z708,Z5206,Z708,Z708⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6706 u122 122),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2732 113),Z7575,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3774⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4468,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1048,(R (R (R Z5464 u38 38) u100 100) u102 102),Z1048,Z1048⟩,⟨Z2109,Z6899,Z2109,Z2109⟩,⟨(R u108 Z3116 108),Z7804,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z270 u38 38),Z4807,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z5788 u100 100),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2349,Z7105,Z2349,Z2349⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z510 u90 90),(R (R Z5039 u76 76) u120 120),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u32 Z1413 32),(R Z6174 u82 82),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u49 Z2543 49),(R Z7239 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3615⟩,⟨⟨(R u15 Z728 15),(R (R Z5279 u38 38) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6739,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7641,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4600 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1079 24),(R Z5506 u120 120),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2145,(R Z6945 u122 122),Z2145,Z2145⟩,Z3175⟩,⟨⟨(R Z299 u102 102),(R (R Z4875 u38 38) u102 102),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1287 u81 81),(R (R (R Z5811 u38 38) u102 102) u120 120),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2381,Z7128,Z2381,Z2381⟩,Z3359⟩,⟨⟨(R Z589 u44 44),(R Z5099 u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1481,(R Z6346 u122 122),Z1481,Z1481⟩,⟨(R u113 Z2622 113),(R (R Z7271 u82 82) u122 122),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3661⟩,⟨⟨Z758,Z5323,Z758,Z758⟩,⟨Z1791,Z6782,Z1791,Z1791⟩,⟨Z2860,(R Z7666 u122 122),Z2860,Z2860⟩,Z3886⟩⟩,⟨⟨⟨Z148,Z4704,Z148,Z148⟩,⟨Z1101,(R Z5629 u120 120),Z1101,Z1101⟩,⟨(R u108 Z2217 108),Z6990,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R Z3224 u122 122)⟩,⟨⟨(R u24 Z359 24),(R Z4936 u76 76),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u26 Z1305 26),(R Z5863 u120 120),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7159,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3454⟩,⟨⟨Z671,(R (R Z5160 u38 38) u102 102),Z671,Z671⟩,⟨(R u26 Z1506 26),Z6498,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2669,Z7441,Z2669,Z2669⟩,Z3722⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5379 u100 100) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1897,(R Z6828 u122 122),Z1897,Z1897⟩,⟨(R u113 Z2958 113),(R Z7729 u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4312,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z984,Z5406,Z984,Z984⟩,⟨(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120),(R Z6880 u122 122),(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120)⟩,⟨(R u127 Z3063 127),(R Z7768 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4784,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R (R (R Z5756 u38 38) u100 100) u102 102),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2303,(R Z7049 u82 82),Z2303,Z2303⟩,(R u127 Z3257 127)⟩,⟨⟨Z459,(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),Z459,Z459⟩,⟨(R u26 Z1397 26),Z6062,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2526 113),(R Z7223 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3572⟩,⟨⟨Z713,(R Z5219 u120 120),Z713,Z713⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6714 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2743 113),(R Z7587 u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4504 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1057,(R (R Z5474 u38 38) u102 102),Z1057,Z1057⟩,⟨Z2115,(R Z6905 u82 82),Z2115,Z2115⟩,⟨(R u63 Z3127 63),(R Z7817 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z275,Z4812,Z275,Z275⟩,⟨(R u26 Z1239 26),(R (R Z5795 u38 38) u102 102),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2355,Z7112,Z2355,Z2355⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z519 15),(R (R Z5055 u76 76) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z6194 u82 82),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2547 49),(R Z7245 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3619⟩,⟨⟨(R u79 Z742 79),(R (R Z5283 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1736,Z6746,Z1736,Z1736⟩,⟨(R Z2804 u102 102),Z7646,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4616 u38 38) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1083,(R Z5595 u120 120),Z1083,Z1083⟩,⟨Z2155,Z6971,Z2155,Z2155⟩,Z3195⟩,⟨⟨(R u15 Z320 15),(R Z4898 u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1293 26),(R (R (R Z5815 u38 38) u102 102) u120 120),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2390,(R Z7136 u122 122),Z2390,Z2390⟩,Z3380⟩,⟨⟨(R u15 Z621 15),(R (R Z5118 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1491,Z6418,Z1491,Z1491⟩,⟨(R u113 (R u83 Z2633 83) 113),(R (R Z7289 u82 82) u122 122),(R u113 (R u83 Z2633 83) 113),(R u113 (R u83 Z2633 83) 113)⟩,Z3670⟩,⟨⟨(R u15 Z762 15),(R (R Z5343 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1814 u100 100),Z6791,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u24 Z2877 24),(R Z7684 u122 122),(R u24 Z2877 24),(R u24 Z2877 24)⟩,Z4024⟩⟩,⟨⟨⟨Z162,(R Z4724 u120 120),Z162,Z162⟩,⟨Z1122,(R Z5650 u120 120),Z1122,Z1122⟩,⟨(R u108 Z2224 108),Z6999,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R Z3228 u122 122)⟩,⟨⟨(R u104 Z386 104),(R (R (R Z4943 u38 38) u76 76) u102 102),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u26 Z1309 26),(R Z5887 u82 82),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2454,(R Z7169 u122 122),Z2454,Z2454⟩,Z3463⟩,⟨⟨Z690,(R Z5169 u120 120),Z690,Z690⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z6566 u122 122),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨Z2688,Z7451,Z2688,Z2688⟩,Z3756⟩,⟨⟨(R u83 Z949 83),(R (R Z5383 u38 38) u102 102),(R u83 Z949 83),(R u83 Z949 83)⟩,⟨(R Z1920 u102 102),Z6836,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u26 Z2978 26),Z7733,(R u26 Z2978 26),(R u26 Z2978 26)⟩,(R Z4108 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4344,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z989 24),(R Z5415 u120 120),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2083,(R Z6884 u82 82),Z2083,Z2083⟩,⟨(R Z3095 u44 44),(R Z7775 u122 122),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z232 65),Z4791,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1194 24),(R Z5769 u100 100),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2340,Z7070,Z2340,Z2340⟩,(R u127 Z3263 127)⟩,⟨⟨(R u26 Z475 26),(R (R (R Z5022 u38 38) u76 76) u102 102),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u32 Z1401 32),Z6118,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2531 113),(R Z7227 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3579⟩,⟨⟨Z718,(R (R (R Z5268 u38 38) u100 100) u102 102),Z718,Z718⟩,⟨(R u32 (R Z1629 u31 31) 32),Z6722,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2768,(R Z7604 u122 122),Z2768,Z2768⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4564 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1070 u81 81),(R (R (R Z5478 u38 38) u102 102) u120 120),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2133,(R Z6913 u82 82),Z2133,Z2133⟩,⟨(R u127 Z3152 127),(R Z7841 u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z285,(R (R (R Z4859 u38 38) u100 100) u102 102),Z285,Z285⟩,⟨Z1273,(R (R (R Z5799 u38 38) u102 102) u120 120),Z1273,Z1273⟩,⟨Z2364,Z7118,Z2364,Z2364⟩,Z3318⟩,⟨⟨(R u79 Z555 79),Z5068,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1452,(R Z6222 u82 82),Z1452,Z1452⟩,⟨(R u49 Z2551 49),(R Z7251 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3635⟩,⟨⟨(R u79 Z747 79),Z5303,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6752 u82 82),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u63 Z2815 63),(R Z7651 u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4652,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1088 24),(R Z5616 u100 100),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u108 Z2166 108),Z6979,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3203⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1297 26),(R Z5829 u120 120),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2397,Z7142,Z2397,Z2397⟩,Z3432⟩,⟨⟨(R u79 Z646 79),Z5137,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1496,Z6451,Z1496,Z1496⟩,⟨Z2647,Z7423,Z2647,Z2647⟩,Z3686⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5349 u120 120),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1822,Z6818,Z1822,Z1822⟩,⟨(R u49 Z2921 49),Z7688,(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4040 u120 120)⟩⟩,⟨⟨⟨Z167,(R Z4736 u76 76),Z167,Z167⟩,⟨(R Z1126 u88 88),(R (R Z5669 u100 100) u120 120),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u108 Z2269 108),Z7023,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u104 Z397 104),(R (R Z4949 u76 76) u120 120),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R (R Z1362 u19 19) u31 31),(R Z5962 u82 82),(R (R Z1362 u19 19) u31 31),(R (R Z1362 u19 19) u31 31)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7191 u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3491⟩,⟨⟨Z694,(R Z5187 u120 120),Z694,Z694⟩,⟨(R u32 Z1516 32),Z6594,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R Z2698 u100 100) u120 120),(R Z7460 u122 122),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,Z3761⟩,⟨⟨(R u83 Z960 83),(R (R (R Z5387 u38 38) u102 102) u120 120),(R u83 Z960 83),(R u83 Z960 83)⟩,⟨Z1990,Z6844,Z1990,Z1990⟩,⟨Z3018,(R Z7740 u122 122),Z3018,Z3018⟩,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4368,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1016,(R (R Z5434 u38 38) u102 102),Z1016,Z1016⟩,⟨Z2104,Z6890,Z2104,Z2104⟩,⟨Z3106,(R Z7793 u122 122),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z239 65),Z4797,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1198 24),(R (R Z5783 u100 100) u120 120),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2344,Z7096,Z2344,Z2344⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R (R Z5026 u38 38) u76 76) u102 102) u120 120),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u32 (R u26 Z1407 26) 32),Z6138,(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R u113 Z2537 113),(R Z7235 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3595⟩,⟨⟨Z722,(R (R Z5274 u100 100) u120 120),Z722,Z722⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6735,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2778 u38 38),(R Z7632 u122 122),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4588 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1075 u81 81),Z5492,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2141,Z6934,Z2141,Z2141⟩,(R u127 Z3163 127)⟩,⟨⟨(R Z295 u102 102),(R (R Z4871 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5806 u38 38) u102 102),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2375,Z7124,Z2375,Z2375⟩,Z3325⟩,⟨⟨Z576,(R Z5078 u100 100),Z576,Z576⟩,⟨(R Z1471 u31 31),Z6302,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R (R Z2593 u82 82) u122 122),(R (R Z7256 u82 82) u122 122),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,Z3642⟩,⟨⟨(R u79 Z751 79),Z5315,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1770,(R Z6756 u82 82),Z1770,Z1770⟩,⟨(R u127 Z2849 127),Z7657,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4680,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1092 24),(R (R Z5621 u38 38) u102 102),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R Z2187 u122 122),Z6983,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3217⟩,⟨⟨(R u79 Z344 79),(R Z4925 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1301 26),(R Z5851 u120 120),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7148,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3437⟩,⟨⟨(R u79 Z657 79),(R Z5153 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 (R u26 Z1501 26) 32),Z6486,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨Z2665,Z7432,Z2665,Z2665⟩,Z3706⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5373 u38 38) u100 100) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1892 u38 38),Z6823,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2952 113),(R Z7696 u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4753,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u83 Z1167 83),(R (R (R Z5677 u38 38) u102 102) u120 120),(R u83 Z1167 83),(R u83 Z1167 83)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z7038 u82 82),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨(R u65 Z437 65),(R Z4962 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u83 Z1369 83),Z5994,(R u83 Z1369 83),(R u83 Z1369 83)⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z7199 u82 82),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,Z3519⟩,⟨⟨Z703,Z5195,Z703,Z703⟩,⟨Z1536,Z6662,Z1536,Z1536⟩,⟨(R u49 Z2718 49),Z7486,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3765⟩,⟨⟨(R u83 (R Z965 u81 81) 83),Z5395,(R u83 (R Z965 u81 81) 83),(R u83 (R Z965 u81 81) 83)⟩,⟨(R u104 Z2007 104),Z6848,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3045 127),Z7755,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4176⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4276 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z981 24),Z5402,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u104 Z2065 104),Z6870,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z3057 127),(R Z7765 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4774 u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u32 (R u24 Z1184 24) 32),(R (R (R Z5753 u38 38) u100 100) u102 102),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z7044 u82 82),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z4988 u76 76) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1390,Z6032,Z1390,Z1390⟩,⟨(R u49 Z2518 49),(R Z7217 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3547⟩,⟨⟨Z709,Z5207,Z709,Z709⟩,⟨(R Z1550 u96 96),(R Z6710 u122 122),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2733 113),(R Z7577 u122 122),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3793⟩⟩,⟨⟨⟨Z35,(R Z4476 u100 100),Z35,Z35⟩,⟨Z1051,(R Z5466 u100 100),Z1051,Z1051⟩,⟨Z2110,(R Z6900 u122 122),Z2110,Z2110⟩,⟨(R u108 Z3117 108),(R Z7814 u122 122),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z271 u38 38),Z4809,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u24 Z1205 24),(R (R Z5789 u38 38) u102 102),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2351,(R Z7106 u122 122),Z2351,Z2351⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5044 u76 76) u120 120),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1429,(R Z6182 u82 82),Z1429,Z1429⟩,⟨(R u49 Z2544 49),(R Z7240 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3616⟩,⟨⟨(R u15 Z731 15),(R (R Z5280 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,Z6742,Z1712,Z1712⟩,⟨(R Z2801 u120 120),(R Z7642 u122 122),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4604 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1080 24),(R Z5507 u120 120),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2146,Z6960,Z2146,Z2146⟩,Z3177⟩,⟨⟨Z300,(R Z4880 u120 120),Z300,Z300⟩,⟨(R u26 Z1289 26),(R (R Z5812 u38 38) u102 102),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2384,Z7131,Z2384,Z2384⟩,Z3372⟩,⟨⟨(R Z590 u44 44),Z5100,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1482,Z6402,Z1482,Z1482⟩,⟨(R u113 Z2623 113),(R Z7279 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3665⟩,⟨⟨(R u15 Z759 15),(R Z5324 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1810,Z6783,Z1810,Z1810⟩,⟨(R u24 Z2866 24),(R Z7677 u122 122),(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3980⟩⟩,⟨⟨⟨Z156,(R Z4712 u120 120),Z156,Z156⟩,⟨Z1110,(R Z5635 u120 120),Z1110,Z1110⟩,⟨(R u108 Z2218 108),(R Z6991 u122 122),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R Z3225 u122 122)⟩,⟨⟨(R u24 Z365 24),(R Z4937 u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u26 Z1306 26),(R Z5869 u120 120),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7162 u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3456⟩,⟨⟨Z680,(R (R Z5161 u38 38) u102 102),Z680,Z680⟩,⟨(R u26 Z1507 26),Z6534,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2670,Z7442,Z2670,Z2670⟩,Z3724⟩,⟨⟨(R u26 Z875 26),(R Z5380 u100 100),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1911,Z6829,Z1911,Z1911⟩,⟨(R Z2961 u122 122),Z7730,(R Z2961 u122 122),(R Z2961 u122 122)⟩,(R Z4096 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4320,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z986,(R Z5412 u120 120),Z986,Z986⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),Z6881,(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨Z3071,Z7770,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z225 65),Z4786,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 (R u24 Z1191 24) 32),(R (R (R (R Z5758 u38 38) u100 100) u102 102) u120 120),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2329,(R Z7050 u82 82),Z2329,Z2329⟩,(R u127 Z3259 127)⟩,⟨⟨(R u26 Z471 26),(R (R Z5015 u76 76) u100 100),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1398 26),Z6066,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2527 113),(R Z7224 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3574⟩,⟨⟨Z714,(R Z5237 u100 100),Z714,Z714⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6716,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2744 113),Z7589,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4512,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1058,(R (R Z5475 u38 38) u102 102),Z1058,Z1058⟩,⟨Z2121,(R Z6906 u82 82),Z2121,Z2121⟩,⟨(R u63 Z3128 63),Z7837,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z276,(R (R Z4829 u38 38) u102 102),Z276,Z276⟩,⟨(R u26 Z1242 26),(R (R Z5796 u38 38) u102 102),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2358,Z7114,Z2358,Z2358⟩,(R u127 Z3296 127)⟩,⟨⟨(R u15 Z531 15),(R Z5063 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z6198 u82 82),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2548 49),(R Z7246 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3620⟩,⟨⟨(R u79 Z743 79),(R (R Z5284 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1737 u38 38),(R Z6747 u122 122),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7648,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4620 u38 38) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1084,(R (R (R Z5608 u38 38) u100 100) u102 102),Z1084,Z1084⟩,⟨Z2156,Z6972,Z2156,Z2156⟩,Z3199⟩,⟨⟨(R u79 Z328 79),(R Z4901 u120 120),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1294 26),(R (R Z5816 u38 38) u102 102),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2393,Z7137,Z2393,Z2393⟩,Z3392⟩,⟨⟨(R u15 Z622 15),(R Z5124 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1493,Z6438,Z1493,Z1493⟩,⟨(R u113 Z2634 113),(R Z7290 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3680⟩,⟨⟨(R u15 Z763 15),Z5345,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1815 u100 100),(R Z6792 u122 122),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2880 u40 40),Z7685,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z4028⟩⟩,⟨⟨⟨Z164,Z4732,Z164,Z164⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5651 u120 120),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u108 Z2225 108),Z7006,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R Z3229 u122 122)⟩,⟨⟨Z390,(R Z4944 u76 76),Z390,Z390⟩,⟨(R u26 Z1311 26),Z5915,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7171 u122 122),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3465⟩,⟨⟨Z691,(R Z5175 u120 120),Z691,Z691⟩,⟨(R u32 (R u26 Z1513 26) 32),Z6578,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R (R Z2694 u100 100) u120 120),Z7453,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3758⟩,⟨⟨(R u83 Z950 83),(R (R Z5384 u38 38) u102 102),(R u83 Z950 83),(R u83 Z950 83)⟩,⟨(R Z1922 u102 102),Z6837,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u26 Z2981 26),Z7735,(R u26 Z2981 26),(R u26 Z2981 26)⟩,(R (R Z4112 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4348,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u83 Z1004 83),(R Z5416 u120 120),(R u83 Z1004 83),(R u83 Z1004 83)⟩,⟨Z2084,Z6886,Z2084,Z2084⟩,⟨(R Z3096 u44 44),Z7783,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z233 65),Z4792,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1195 24),(R (R Z5771 u100 100) u120 120),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2341,Z7071,Z2341,Z2341⟩,Z3264⟩,⟨⟨(R u26 Z478 26),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1404,Z6119,Z1404,Z1404⟩,⟨(R u113 Z2532 113),(R Z7228 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3589⟩,⟨⟨Z719,(R Z5270 u100 100),Z719,Z719⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6728,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2775,(R Z7611 u122 122),Z2775,Z2775⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4568 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1071 u81 81),(R (R Z5479 u38 38) u102 102),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2134,(R Z6914 u82 82),Z2134,Z2134⟩,⟨(R u127 Z3153 127),(R Z7850 u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z287,(R (R Z4865 u100 100) u120 120),Z287,Z287⟩,⟨Z1274,(R (R Z5800 u38 38) u102 102),Z1274,Z1274⟩,⟨Z2367,Z7119,Z2367,Z2367⟩,Z3319⟩,⟨⟨(R u79 Z556 79),Z5069,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1456,(R Z6226 u82 82),Z1456,Z1456⟩,⟨(R u113 Z2568 113),(R Z7253 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3637⟩,⟨⟨(R u79 Z748 79),(R Z5307 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6753 u82 82),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u63 Z2826 63),Z7652,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3875⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z4660,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨(R u24 Z1089 24),(R (R Z5618 u38 38) u102 102),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u108 Z2173 108),Z6980,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3211⟩,⟨⟨(R u79 Z340 79),(R Z4917 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1298 26),(R Z5835 u120 120),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2398 u102 102),Z7143,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3433⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5148 u38 38) u100 100) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1497,Z6454,Z1497,Z1497⟩,⟨Z2653,Z7424,Z2653,Z2653⟩,Z3697⟩,⟨⟨(R u15 Z767 15),Z5350,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1828,Z6819,Z1828,Z1828⟩,⟨(R u49 Z2927 49),Z7693,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z4048⟩⟩,⟨⟨⟨Z173,(R (R (R Z4742 u38 38) u76 76) u102 102),Z173,Z173⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z5673 u38 38) u102 102),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u108 Z2271 108),(R Z7033 u122 122),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z400 u88 88),(R Z4950 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1363 u19 19) u31 31),Z5978,(R (R Z1363 u19 19) u31 31),(R (R Z1363 u19 19) u31 31)⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z7192 u82 82),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,Z3495⟩,⟨⟨Z696,(R Z5190 u120 120),Z696,Z696⟩,⟨(R u26 Z1519 26),(R Z6598 u122 122),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R (R Z2699 u100 100) u120 120),Z7465,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,Z3762⟩,⟨⟨(R u83 Z961 83),(R (R Z5388 u38 38) u102 102),(R u83 Z961 83),(R u83 Z961 83)⟩,⟨(R Z2002 u40 40),Z6845,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3024 63),Z7744,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4152 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4436 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5439,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2105,Z6892,Z2105,Z2105⟩,⟨(R u108 Z3107 108),Z7794,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z244,Z4800,Z244,Z244⟩,⟨(R u32 (R u24 Z1199 24) 32),(R Z5785 u100 100),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2345,Z7097,Z2345,Z2345⟩,(R u63 Z3269 63)⟩,⟨⟨(R Z507 u76 76),(R (R (R Z5027 u38 38) u76 76) u102 102),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u26 Z1410 26),Z6140,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7236 u82 82),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3596⟩,⟨⟨Z723,(R Z5276 u100 100),Z723,Z723⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6736,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2779 u38 38),Z7633,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4592 u38 38) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,(R Z5503 u120 120),Z1076,Z1076⟩,⟨Z2142,Z6935,Z2142,Z2142⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z296 u102 102),(R (R Z4872 u38 38) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5807 u38 38) u102 102),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2377,Z7125,Z2377,Z2377⟩,Z3326⟩,⟨⟨Z579,(R (R Z5079 u38 38) u102 102),Z579,Z579⟩,⟨Z1478,Z6306,Z1478,Z1478⟩,⟨Z2594,(R Z7262 u82 82),Z2594,Z2594⟩,Z3644⟩,⟨⟨(R u79 Z752 79),(R Z5317 u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1774,(R Z6761 u82 82),Z1774,Z1774⟩,⟨(R u127 Z2850 127),Z7658,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3882⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z4688,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨Z1093,(R (R (R Z5622 u38 38) u102 102) u120 120),Z1093,Z1093⟩,⟨Z2189,Z6986,Z2189,Z2189⟩,Z3218⟩,⟨⟨(R u79 Z346 79),(R (R Z4927 u76 76) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1302 26),(R Z5857 u120 120),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7149,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3439⟩,⟨⟨(R u79 Z658 79),(R (R Z5154 u100 100) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 Z1502 32),Z6487,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2666,Z7434,Z2666,Z2666⟩,Z3716⟩,⟨⟨(R u79 Z793 79),(R Z5375 u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1893 u38 38),Z6825,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2953 113),Z7702,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4759 u38 38) u102 102),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u83 Z1168 83),(R (R Z5678 u38 38) u102 102),(R u83 Z1168 83),(R u83 Z1168 83)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z7040 u82 82),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z4963 u76 76) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u83 Z1375 83),Z5998,(R u83 Z1375 83),(R u83 Z1375 83)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z7200 u82 82),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,Z3521⟩,⟨⟨Z705,(R Z5198 u100 100),Z705,Z705⟩,⟨Z1546,(R Z6670 u122 122),Z1546,Z1546⟩,⟨(R u49 Z2719 49),(R Z7487 u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3769⟩,⟨⟨(R u83 (R Z966 u81 81) 83),Z5397,(R u83 (R Z966 u81 81) 83),(R u83 (R Z966 u81 81) 83)⟩,⟨(R u104 Z2009 104),Z6854,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3049 127),Z7756,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4184⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4280 u38 38) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z982 24),Z5404,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u120 120),(R Z6873 u122 122),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u120 120)⟩,⟨(R u127 Z3061 127),Z7766,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4775 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1186 24),(R (R (R Z5754 u38 38) u100 100) u102 102),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2295,(R Z7045 u82 82),Z2295,Z2295⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z450 65),(R Z4989 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,(R Z6034 u82 82),Z1394,Z1394⟩,⟨(R u49 Z2524 49),(R Z7218 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3564⟩,⟨⟨Z711,(R Z5212 u100 100),Z711,Z711⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z6712 u122 122),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2738 113),Z7578,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4480 u38 38) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1052,(R Z5469 u100 100),Z1052,Z1052⟩,⟨Z2112,(R Z6902 u82 82),Z2112,Z2112⟩,⟨(R Z3119 u122 122),Z7815,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4810 u120 120),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1235,(R (R Z5791 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2352,Z7107,Z2352,Z2352⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z512,(R (R Z5051 u76 76) u120 120),Z512,Z512⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z6186 u82 82),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2545 49),(R Z7242 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3617⟩,⟨⟨(R u15 Z735 15),(R (R Z5281 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1733 u38 38),Z6744,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7643,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3861⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4608 u38 38) u102 102),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1081,Z5508,Z1081,Z1081⟩,⟨Z2153,Z6969,Z2153,Z2153⟩,Z3185⟩,⟨⟨(R u15 Z308 15),(R Z4886 u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1290 26),(R (R Z5813 u38 38) u102 102),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2386,Z7133,Z2386,Z2386⟩,Z3375⟩,⟨⟨(R Z591 u44 44),Z5101,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1483,Z6410,Z1483,Z1483⟩,⟨(R u113 (R u83 Z2624 83) 113),(R Z7281 u82 82),(R u113 (R u83 Z2624 83) 113),(R u113 (R u83 Z2624 83) 113)⟩,Z3666⟩,⟨⟨(R u15 Z760 15),Z5325,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1812 u100 100),Z6784,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u24 Z2872 24),Z7682,(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3992⟩⟩,⟨⟨⟨Z159,Z4716,Z159,Z159⟩,⟨Z1111,(R Z5640 u120 120),Z1111,Z1111⟩,⟨(R u108 Z2219 108),Z6992,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R Z3226 u122 122)⟩,⟨⟨(R Z375 u40 40),(R Z4939 u76 76),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u26 Z1307 26),(R Z5870 u120 120),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7167,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3458⟩,⟨⟨Z688,(R (R (R Z5162 u38 38) u102 102) u120 120),Z688,Z688⟩,⟨Z1510,Z6558,Z1510,Z1510⟩,⟨Z2671,Z7444,Z2671,Z2671⟩,Z3746⟩,⟨⟨Z887,(R Z5381 u100 100),Z887,Z887⟩,⟨(R Z1918 u102 102),Z6830,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u26 Z2969 26),(R Z7731 u122 122),(R u26 Z2969 26),(R u26 Z2969 26)⟩,(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4324,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z987 24),Z5413,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u120 120),(R Z6882 u122 122),(R (R u104 (R Z2081 u100 100) 104) u120 120),(R (R u104 (R Z2081 u100 100) 104) u120 120)⟩,⟨Z3086,Z7773,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z226 65),(R Z4789 u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1192 24),(R (R (R Z5759 u38 38) u100 100) u102 102),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2331,(R Z7051 u82 82),Z2331,Z2331⟩,(R u127 Z3260 127)⟩,⟨⟨Z472,(R (R (R Z5018 u76 76) u100 100) u120 120),Z472,Z472⟩,⟨(R u32 Z1399 32),Z6090,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u113 Z2528 113),(R Z7225 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3575⟩,⟨⟨Z716,(R (R Z5238 u38 38) u102 102),Z716,Z716⟩,⟨(R u32 (R u24 Z1617 24) 32),Z6720,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u113 Z2745 113),(R Z7596 u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4553 u38 38) u100 100) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1063,(R (R Z5476 u38 38) u102 102),Z1063,Z1063⟩,⟨Z2130,(R Z6907 u82 82),Z2130,Z2130⟩,⟨(R u63 Z3140 63),Z7838,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z281,(R Z4835 u120 120),Z281,Z281⟩,⟨Z1251,(R (R Z5797 u38 38) u102 102),Z1251,Z1251⟩,⟨Z2360,Z7115,Z2360,Z2360⟩,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R u79 Z550 79),(R (R Z5064 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6202 u82 82),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2549 49),(R (R Z7247 u82 82) u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3632⟩,⟨⟨(R u79 Z744 79),Z5294,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1758,(R Z6749 u82 82),Z1758,Z1758⟩,⟨Z2806,Z7649,Z2806,Z2806⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4624,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1086,(R Z5611 u100 100),Z1086,Z1086⟩,⟨(R u108 Z2163 108),Z6973,(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z3200⟩,⟨⟨(R u79 Z331 79),(R Z4902 u120 120),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1295 26),(R Z5820 u120 120),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R Z2395 u102 102),Z7139,(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3394⟩,⟨⟨(R u15 Z634 15),(R (R Z5129 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1494,Z6442,Z1494,Z1494⟩,⟨(R u113 (R u83 Z2635 83) 113),(R (R Z7291 u82 82) u122 122),(R u113 (R u83 Z2635 83) 113),(R u113 (R u83 Z2635 83) 113)⟩,Z3683⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5346,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1817,Z6806,Z1817,Z1817⟩,⟨Z2912,(R Z7686 u122 122),Z2912,Z2912⟩,Z4032⟩⟩,⟨⟨⟨Z165,(R Z4733 u76 76),Z165,Z165⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R (R Z5663 u38 38) u100 100) u102 102),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2231,Z7007,Z2231,Z2231⟩,(R u63 Z3232 63)⟩,⟨⟨(R u104 Z392 104),(R Z4946 u76 76),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u26 Z1314 26),Z5958,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2477 u44 44),(R Z7172 u122 122),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3488⟩,⟨⟨Z692,Z5177,Z692,Z692⟩,⟨(R u32 Z1514 32),Z6586,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R Z2695 u120 120),Z7458,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3759⟩,⟨⟨(R u83 Z951 83),(R (R Z5385 u38 38) u102 102),(R u83 Z951 83),(R u83 Z951 83)⟩,⟨Z1923,Z6840,Z1923,Z1923⟩,⟨(R u26 Z2984 26),Z7737,(R u26 Z2984 26),(R u26 Z2984 26)⟩,(R Z4116 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4356,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u83 Z1005 83),Z5417,(R u83 Z1005 83),(R u83 Z1005 83)⟩,⟨Z2090,Z6888,Z2090,Z2090⟩,⟨(R Z3097 u44 44),(R Z7786 u122 122),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z237 65),Z4793,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 (R u24 Z1196 24) 32),(R Z5773 u100 100),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2342,Z7080,Z2342,Z2342⟩,(R u63 Z3265 63)⟩,⟨⟨Z492,(R (R (R Z5024 u38 38) u76 76) u102 102),Z492,Z492⟩,⟨(R u32 (R u26 Z1405 26) 32),Z6130,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R u113 Z2534 113),(R Z7229 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3591⟩,⟨⟨Z720,(R Z5271 u100 100),Z720,Z720⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6729,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2776 u38 38),(R Z7629 u122 122),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4572 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1072 u81 81),(R (R Z5480 u38 38) u102 102),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2135,(R Z6915 u82 82),Z2135,Z2135⟩,⟨(R u127 Z3154 127),(R Z7851 u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z290,(R (R Z4869 u38 38) u102 102),Z290,Z290⟩,⟨Z1277,(R (R Z5801 u38 38) u102 102),Z1277,Z1277⟩,⟨(R Z2369 u38 38),Z7120,(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3320⟩,⟨⟨(R u79 Z557 79),Z5073,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1468 u31 31),(R (R Z6230 u82 82) u122 122),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u113 Z2570 113),(R Z7254 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3639⟩,⟨⟨(R u79 Z749 79),Z5309,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1763 u102 102),(R Z6754 u82 82),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u127 Z2846 127),Z7654,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4668,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1090 24),(R (R Z5619 u38 38) u102 102),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u108 Z2175 108),(R Z6981 u122 122),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3212⟩,⟨⟨(R u79 Z341 79),(R (R Z4918 u76 76) u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1299 26),(R Z5836 u120 120),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2399 u102 102),(R Z7144 u122 122),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3434⟩,⟨⟨(R u79 Z648 79),(R Z5150 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1499,Z6458,Z1499,Z1499⟩,⟨Z2655,Z7430,Z2655,Z2655⟩,Z3701⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z5354 u38 38) u102 102),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1834,Z6820,Z1834,Z1834⟩,⟨(R u49 Z2930 49),Z7694,(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨Z179,(R (R Z4748 u76 76) u120 120),Z179,Z179⟩,⟨Z1129,(R (R Z5674 u38 38) u102 102),Z1129,Z1129⟩,⟨(R u108 Z2274 108),Z7034,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u1 Z415 1),(R (R Z4956 u76 76) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1364 u31 31),Z5982,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u108 Z2492 108),(R Z7193 u82 82),(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3496⟩,⟨⟨Z697,(R Z5191 u120 120),Z697,Z697⟩,⟨Z1534,(R Z6626 u122 122),Z1534,Z1534⟩,⟨(R u49 Z2706 49),(R Z7467 u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3763⟩,⟨⟨(R u83 Z963 83),(R (R Z5389 u38 38) u102 102),(R u83 Z963 83),(R u83 Z963 83)⟩,⟨(R u104 Z2004 104),Z6846,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3025 63),Z7745,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4156 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4444,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R Z5440 u120 120),Z1023,Z1023⟩,⟨Z2107,Z6893,Z2107,Z2107⟩,⟨(R u108 Z3114 108),(R Z7795 u122 122),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z247,(R Z4803 u100 100),Z247,Z247⟩,⟨(R u32 (R u24 Z1200 24) 32),(R (R Z5786 u100 100) u120 120),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2347,Z7098,Z2347,Z2347⟩,(R u63 Z3270 63)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R Z5028 u38 38) u76 76) u102 102),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u32 Z1411 32),Z6158,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2541,(R (R Z7237 u82 82) u122 122),Z2541,Z2541⟩,Z3613⟩,⟨⟨(R u15 Z726 15),(R (R Z5277 u38 38) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6737,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2788,Z7639,Z2788,Z2788⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4593 u38 38) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1077 24),Z5504,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2143,Z6942,Z2143,Z2143⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z297 u102 102),(R (R (R Z4873 u38 38) u102 102) u120 120),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R (R Z5808 u38 38) u102 102) u120 120),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2378,Z7126,Z2378,Z2378⟩,Z3352⟩,⟨⟨Z586,(R (R Z5093 u38 38) u102 102),Z586,Z586⟩,⟨Z1479,Z6310,Z1479,Z1479⟩,⟨(R u49 Z2597 49),(R Z7263 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3651⟩,⟨⟨(R u79 Z754 79),(R (R Z5318 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1788,(R Z6762 u82 82),Z1788,Z1788⟩,⟨(R u127 Z2852 127),(R Z7659 u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3883⟩⟩,⟨⟨⟨Z141,Z4692,Z141,Z141⟩,⟨Z1094,(R (R Z5623 u38 38) u102 102),Z1094,Z1094⟩,⟨(R Z2212 u44 44),Z6988,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3219⟩,⟨⟨Z353,(R (R (R Z4928 u38 38) u76 76) u102 102),Z353,Z353⟩,⟨(R u26 Z1303 26),(R Z5860 u120 120),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7150,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3451⟩,⟨⟨(R u79 Z659 79),(R Z5155 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 Z1503 32),(R Z6490 u122 122),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2667,Z7435,Z2667,Z2667⟩,Z3719⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5376 u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1894 u38 38),Z6826,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2955 113),(R Z7704 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4084 u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4765 u120 120),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1171,(R (R Z5679 u38 38) u102 102),Z1171,Z1171⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z7041 u82 82),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z441 65),(R Z4964 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u83 Z1376 83),Z6018,(R u83 Z1376 83),(R u83 Z1376 83)⟩,⟨(R u49 Z2510 49),(R (R Z7201 u82 82) u122 122),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3524⟩,⟨⟨Z706,(R (R Z5199 u38 38) u102 102),Z706,Z706⟩,⟨(R (R Z1547 u90 90) u96 96),Z6690,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2727 113),(R Z7488 u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3771⟩,⟨⟨(R u83 (R Z967 u81 81) 83),Z5399,(R u83 (R Z967 u81 81) 83),(R u83 (R Z967 u81 81) 83)⟩,⟨(R u104 Z2010 104),(R Z6855 u122 122),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3050 127),(R Z7758 u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4188⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26199 ok26199)
