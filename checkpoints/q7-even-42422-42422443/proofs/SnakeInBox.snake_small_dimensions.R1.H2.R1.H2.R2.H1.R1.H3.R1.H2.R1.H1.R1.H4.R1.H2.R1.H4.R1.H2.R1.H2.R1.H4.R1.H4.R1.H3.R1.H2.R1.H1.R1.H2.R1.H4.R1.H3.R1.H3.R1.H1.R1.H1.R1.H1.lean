import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s28734 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539325) (lf 891810589734125618) (lf 57349)) (node (lf 2214830105) (lf 1080959579355742254) (lf 2214830105) (lf 2214830105)) (node (lf 1974417) (lf 1062954525352886292) (lf 1974417) (lf 1974417)) (node (lf 16577880247) (lf 7453367386077380771848) (lf 16577880247) (lf 16577880247))) (node (node (lf 1188963496839159812) (lf 12886237248) (lf 990899677141106756) (lf 1188963496839159812)) (node (lf 15839084684) (lf 1080963973643862070) (lf 15839084684) (lf 15839084684)) (node (lf 8120885333) (lf 882798991828877354) (lf 8120885333) (lf 8120885333)) (node (lf 2056439) (lf 76973599424524) (lf 2056439) (lf 2056439))) (node (node (lf 10035172900632860393480) (lf 963849490866470928) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524816023577) (lf 9150548947436481200212) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892547) (lf 945863680263340100) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 91266444738596) (lf 3178789) (lf 3178789))) (node (node (lf 3825410069) (lf 622616) (lf 3825410069) (lf 3825410069)) (node (lf 97926681115943859833552900) (lf 105012488208392) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16175177963) (lf 129755190755432) (lf 16175177963) (lf 16175177963)) (node (lf 3539277) (lf 7231952430489609371686) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1597575) (lf 89620666875928) (lf 8117450199120411656248) (lf 1597575)) (node (lf 1466531) (lf 1135012670488936512) (lf 1466531) (lf 1466531)) (node (lf 133605361344659) (lf 107758515421220) (lf 133605361344659) (lf 133605361344659)) (node (lf 140754200477880) (lf 666609717644263436) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10403029131) (lf 16644595832) (lf 8707854105766852788298) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 138550948364346) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510733439131) (lf 122608834625584) (lf 121510733439131) (lf 121510733439131)) (node (lf 8657969217) (lf 891794094777827348) (lf 8657969217) (lf 8657969217))) (node (node (lf 3422724115) (lf 138548129792016) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550665754) (lf 9298276025712291807322) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693605) (lf 909835982755938374) (lf 7315693605) (lf 7315693605)) (node (lf 3506479) (lf 882803388063301668) (lf 3506479) (lf 3506479))) (node (node (lf 14698111115) (lf 16643981336) (lf 14698111115) (lf 14698111115)) (node (lf 15503777927) (lf 891817738975625228) (lf 15503777927) (lf 15503777927)) (node (lf 16040943791) (lf 666607514862911496) (lf 16040943791) (lf 16040943791)) (node (lf 3293529) (lf 882806686598234160) (lf 3293529) (lf 3293529)))) (node (node (node (lf 4630814725) (lf 981874339434151964) (lf 945863679390810172) (lf 4630814725)) (node (lf 100616656707719) (lf 7084369475098456277038) (lf 100616656707719) (lf 100616656707719)) (node (lf 64327135158293) (lf 129755190755364) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846250171) (lf 909804095509233676) (lf 16846250171) (lf 16846250171))) (node (node (lf 9887797112474035109892) (lf 702640711807500304) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12550824083) (lf 9150548936441364922432) (lf 12550824083) (lf 12550824083)) (node (lf 12839492372788973043740) (lf 909832140035276850) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3178761) (lf 828743703081713684) (lf 3178761) (lf 3178761))) (node (node (lf 15944596496403) (lf 11274911768) (lf 15944596496403) (lf 15944596496403)) (node (lf 532543) (lf 122604673597448) (lf 532543) (lf 532543)) (node (lf 1108016365720617126) (lf 122608835002438) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3440955) (lf 111055640952868) (lf 3440955) (lf 3440955))) (node (node (lf 85837127663781805736230924) (lf 819740899189112860) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 99740291179273090748661770) (lf 122604942688268) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17248952557) (lf 74774575611912) (lf 17248952557) (lf 17248952557)) (node (lf 3309923) (lf 945863679390810160) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208302727) (lf 11678277678) (lf 120954064437308) (lf 11208302727)) (node (lf 12349415560) (lf 8855392014166615818286) (lf 12349415560) (lf 12349415560)) (node (lf 990909030104334484) (lf 891817740720455718) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153060609606910172) (lf 8117450174931155845132) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 9731956875) (lf 7084369458605781860368) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730988573316399126) (lf 1117010363385823308) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827031) (lf 1062954527768805432) (lf 1827031) (lf 1827031)) (node (lf 3195157) (lf 8117477200926966628372) (lf 3195157) (lf 3195157))) (node (node (lf 954848892909928580) (lf 1116992771199516696) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1153027620231119008) (lf 909832137216704520) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906726091) (lf 122609640210514) (lf 15906726091) (lf 15906726091)) (node (lf 3260741) (lf 111058459639844) (lf 3260741) (lf 3260741))) (node (node (lf 86441664369572614215221262) (lf 1134992876326453276) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 51132458639373) (lf 882810540257738772) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727597867093) (lf 7748434226463977652232) (lf 68727597867093) (lf 68727597867093)) (node (lf 3539313) (lf 120953259130928) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 90119) (lf 3441023) (lf 8117513246216660074546) (lf 90119)) (node (lf 4362346521) (lf 1116992774421282870) (lf 4362346521) (lf 4362346521)) (node (lf 50033618214931) (lf 105014500835364) (lf 50033618214931) (lf 50033618214931)) (node (lf 9150697582724241866934) (lf 8707745983091911983112) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 92918464454789) (lf 1135012670153392192) (lf 107759925002308) (lf 92918464454789)) (node (lf 26941189349391) (lf 136351656640566) (lf 26941189349391) (lf 26941189349391)) (node (lf 189124053745748) (lf 909832139498405930) (lf 189124053745748) (lf 189124053745748)) (node (lf 2023663) (lf 81367887282196) (lf 2023663) (lf 2023663))) (node (node (lf 10035244966473436856328) (lf 1134986279256686608) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 106115288719529) (lf 131955623329876) (lf 106115288719529) (lf 106115288719529)) (node (lf 1925283) (lf 1004423676336767044) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 97859890708516) (lf 3309861) (lf 3309861))) (node (node (lf 1269787) (lf 963883575726948376) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 1004384090159480844) (lf 1630279) (lf 1630279)) (node (lf 16980484325) (lf 7785480287) (lf 16980484325) (lf 16980484325)) (node (lf 3490127) (lf 93462515286058) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1335443) (lf 1335320) (lf 8117477220718175928376) (lf 1335443)) (node (lf 1315106069256880132) (lf 136350717116492) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8929206032956583854226) (lf 122608834625572) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 17181909176) (lf 76969840771084) (lf 17181909176) (lf 17181909176))) (node (node (lf 13624270987) (lf 702640708586242064) (lf 990907374527807570) (lf 13624270987)) (node (lf 62126769446929) (lf 963875879145537600) (lf 62126769446929) (lf 62126769446929)) (node (lf 9224371956933029609626) (lf 120959097602096) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249018097) (lf 1062930883168043028) (lf 17249018097) (lf 17249018097))) (node (node (lf 82814444134824463330082835) (lf 819740897712504856) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 855786745484361882) (lf 105014501302310) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15906676933) (lf 1004418178912763974) (lf 15906676933) (lf 15906676933)) (node (lf 3162419) (lf 990889780730806308) (lf 3162419) (lf 3162419))) (node (node (lf 33537051025429) (lf 837761900137103388) (lf 33537051025429) (lf 33537051025429)) (node (lf 13356277897) (lf 1004413776973873164) (lf 13356277897) (lf 13356277897)) (node (lf 8855513644349823500462) (lf 7231790284410349322248) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3440987) (lf 101162049536048) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10000375941) (lf 1134996726765027356) (lf 107759924707388) (lf 10000375941)) (node (lf 127005875364007) (lf 837765193303277614) (lf 127005875364007) (lf 127005875364007)) (node (lf 7852433477) (lf 7785406500) (lf 7852433477) (lf 7852433477)) (node (lf 68727732084845) (lf 76973598965772) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 9731940485) (lf 864783497096069136) (lf 9731940485) (lf 9731940485)) (node (lf 12416606357) (lf 9150666030031676768320) (lf 12416606357) (lf 12416606357)) (node (lf 139103053717661) (lf 105015306682418) (lf 139103053717661) (lf 139103053717661)) (node (lf 3293449) (lf 945837291111677972) (lf 3293449) (lf 3293449))) (node (node (lf 83418980732527781374738436) (lf 136350717116440) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1581247) (lf 74773166424072) (lf 1581247) (lf 1581247)) (node (lf 1621361843598311524) (lf 1004423676739420234) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3277117) (lf 129749620326436) (lf 3277117) (lf 3277117))) (node (node (lf 88521223348365) (lf 102265050841116) (lf 88521223348365) (lf 88521223348365)) (node (lf 1053962173398212802) (lf 860278798225293332) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255348851) (lf 74770817613832) (lf 8255348851) (lf 8255348851)) (node (lf 3228009) (lf 107759924707376) (lf 3228009) (lf 3228009)))) (node (node (node (lf 11208417415) (lf 13087719478) (lf 8117459212916736180292) (lf 11208417415)) (node (lf 10994736881380117200906) (lf 136351119769646) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1761367) (lf 945860936248999974) (lf 1761367) (lf 1761367)) (node (lf 140754468831452) (lf 7453376395475658784780) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 13892706443) (lf 8855256889685120040976) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669479) (lf 16107044940) (lf 135802102669479) (lf 135802102669479)) (node (lf 876647) (lf 107758515421244) (lf 876647) (lf 876647)) (node (lf 3375385) (lf 8117513229723985657876) (lf 3375385) (lf 3375385))) (node (node (lf 5838659603) (lf 1135009369000722456) (lf 5838659603) (lf 5838659603)) (node (lf 565315) (lf 945830694914506760) (lf 565315) (lf 565315)) (node (lf 16846250187) (lf 115456506323026) (lf 16846250187) (lf 16846250187)) (node (lf 3211591) (lf 1062970465587003428) (lf 3211591) (lf 3211591))) (node (node (lf 1564833) (lf 117658213859356) (lf 1564833) (lf 1564833)) (node (lf 12249124504285601103884) (lf 891794096455729172) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13724918087124272316500) (lf 828737102253850632) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3277173) (lf 7785480240) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 92369916657680) (lf 990889782341763122) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 1080966176425508922) (lf 12953329809) (lf 12953329809)) (node (lf 102158438020455122562727954) (lf 14965669924) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 70926621122665) (lf 945830696323792904) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 756683911430455428) (lf 14228676692) (lf 945864780378947654) (lf 756683911430455428)) (node (lf 91277957943850287122137102) (lf 7822284280641524072506) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 189124053745688) (lf 105014769909802) (lf 189124053745688) (lf 189124053745688)) (node (lf 1958079) (lf 81371645378580) (lf 1958079) (lf 1958079))) (node (node (lf 88520417976457) (lf 8855391997673941401616) (lf 88520417976457) (lf 88520417976457)) (node (lf 16711622825) (lf 9298276022413756923988) (lf 16711622825) (lf 16711622825)) (node (lf 8929278100447367282850) (lf 122608700686404) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309863) (lf 108856349163556) (lf 3309863) (lf 3309863))) (node (node (lf 6107389979) (lf 1117009263874179096) (lf 6107389979) (lf 6107389979)) (node (lf 12027736546106338197510) (lf 860278797688422412) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211023) (lf 129757338304620) (lf 7584211023) (lf 7584211023)) (node (lf 3277139) (lf 990885383489945642) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1409359877) (lf 92369916755996) (lf 945857084602859576) (lf 1409359877)) (node (lf 56628540203047) (lf 1135023665605214292) (lf 56628540203047) (lf 56628540203047)) (node (lf 5704933445) (lf 115461539381284) (lf 5704933445) (lf 5704933445)) (node (lf 8255135803) (lf 76972793561100) (lf 8255135803) (lf 8255135803))) (node (node (lf 7453250302387237781643) (lf 864770297587499024) (lf 120954064535644) (lf 7453250302387237781643)) (node (lf 1466419) (lf 1135012667535753280) (lf 1466419) (lf 1466419)) (node (lf 68725718605901) (lf 12818743344) (lf 68725718605901) (lf 68725718605901)) (node (lf 3162371) (lf 8117369114535909539860) (lf 3162371) (lf 3162371))) (node (node (lf 14161191059) (lf 954848888546885656) (lf 14161191059) (lf 14161191059)) (node (lf 9224227823600260169882) (lf 860264503768612872) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274535) (lf 108864469794886) (lf 7047274535) (lf 7047274535)) (node (lf 3359031) (lf 891813885987192868) (lf 3359031) (lf 3359031))) (node (node (lf 51129237020685) (lf 6862972507520915324956) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663051) (lf 1004423672578670604) (lf 1663051) (lf 1663051)) (node (lf 62129722695729) (lf 666607519426314248) (lf 62129722695729) (lf 62129722695729)) (node (lf 3178845) (lf 108856349261872) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1105927) (lf 102265857007674) (lf 945866977925742652) (lf 1105927)) (node (lf 8486285992611741450374) (lf 7822284274044454305838) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132995510293) (lf 860285396503117862) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329235005) (lf 828739305035202572) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1171471) (lf 1080956279210246160) (lf 1171471) (lf 1171471)) (node (lf 1458324) (lf 981897974504865868) (lf 1458324) (lf 1458324)) (node (lf 138553297944732) (lf 122607492825138) (lf 138553297944732) (lf 138553297944732)) (node (lf 3293453) (lf 7453367392674450538516) (lf 3293453) (lf 3293453))) (node (node (lf 10182981046451145187332) (lf 927837185984806936) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1581121) (lf 828737104602660872) (lf 1581121) (lf 1581121)) (node (lf 7315742795) (lf 1062960575552520266) (lf 7315742795) (lf 7315742795)) (node (lf 3440961) (lf 107759119400996) (lf 3440961) (lf 3440961))) (node (node (lf 720662262378037388) (lf 105563585773596) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8634058124478159274122) (lf 105013292957716) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 945830694041813000) (lf 7718199347) (lf 7718199347)) (node (lf 3178861) (lf 1062958370958917680) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1122313) (lf 864793393975787578) (lf 8117477227315245695044) (lf 1122313)) (node (lf 12550758539) (lf 7084387493895012302902) (lf 12550758539) (lf 12550758539)) (node (lf 135804116164807) (lf 105014501376038) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007711) (lf 8117477196528920117260) (lf 1007711) (lf 1007711))) (node (node (lf 7600842263877932630150) (lf 102264245534736) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925158) (lf 1135039055815114828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106994141370981130044981282) (lf 12818743356) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 8707854076080038838292) (lf 3490077) (lf 3490077))) (node (node (lf 12282159239) (lf 981890277923356696) (lf 12282159239) (lf 12282159239)) (node (lf 1614019) (lf 1004423672310235144) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 120953259155548) (lf 1941613) (lf 1941613)) (node (lf 3342663) (lf 129750157590564) (lf 3342663) (lf 3342663))) (node (node (lf 1564827) (lf 136349911810076) (lf 1564827) (lf 1564827)) (node (lf 16040714443) (lf 945860935041040404) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 828737106011947016) (lf 8121147479) (lf 8121147479)) (node (lf 3449251) (lf 990889780730888242) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 13087408144) (lf 101162854875192) (lf 1335429)) (node (lf 352291) (lf 963875884648546368) (lf 352291) (lf 352291)) (node (lf 120410819158163) (lf 122607894986788) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121131065) (lf 74774576168968) (lf 8121131065) (lf 8121131065))) (node (node (lf 2885804043) (lf 1135026963804553306) (lf 108859436630086) (lf 2885804043)) (node (lf 855780147877691534) (lf 12482871354) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 104576584825608357357961242) (lf 6375833648) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067569) (lf 6567806583544469602324) (lf 8658067569) (lf 8658067569))) (node (node (lf 720655664502898824) (lf 9150548910053085855760) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33539064487979) (lf 136353804124246) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258181) (lf 107764958265412) (lf 7047258181) (lf 7047258181)) (node (lf 3260715) (lf 6979715108) (lf 3260715) (lf 3260715))) (node (node (lf 14698127515) (lf 1080981565829988376) (lf 14698127515) (lf 14698127515)) (node (lf 15503843527) (lf 860285394758287372) (lf 15503843527) (lf 15503843527)) (node (lf 16175194343) (lf 630578718649188360) (lf 16175194343) (lf 16175194343)) (node (lf 3178841) (lf 945853783786012720) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2483134469) (lf 837759151358033948) (lf 1062950674377801784) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 16644374648) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 64327672045651) (lf 120952655151140) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980598971) (lf 828739301008605196) (lf 16980598971) (lf 16980598971))) (node (node (lf 42333143932939) (lf 9663873040) (lf 42333143932939) (lf 42333143932939)) (node (lf 11289920815357025861650) (lf 8855392024062220468288) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51132995575837) (lf 882803389875388466) (lf 51132995575837) (lf 51132995575837)) (node (lf 3293443) (lf 7305739396888977145876) (lf 3293443) (lf 3293443))) (node (node (lf 14161240211) (lf 95668786282520) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311901) (lf 666607518017028104) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911015) (lf 1062958370959122502) (lf 16040911015) (lf 16040911015)) (node (lf 3506487) (lf 1062950674377408548) (lf 3506487) (lf 3506487))) (node (node (lf 85837127537679366701088780) (lf 95667980976156) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 58829979623499) (lf 122604942589964) (lf 58829979623499) (lf 58829979623499)) (node (lf 13577380161132323242032) (lf 74770817515528) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3318163) (lf 129749620326448) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764852231) (lf 1376419) (lf 990907372917112892) (lf 4764852231)) (node (lf 101166412513416) (lf 11677564974) (lf 101166412513416) (lf 101166412513416)) (node (lf 121510330785941) (lf 105014501015590) (lf 121510330785941) (lf 121510330785941)) (node (lf 114852675792889672658288700) (lf 76972793757708) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5301739535) (lf 7822203192758487072784) (lf 5301739535) (lf 5301739535)) (node (lf 93694038668630720082395158) (lf 1080980466318344268) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778331) (lf 1004411580903374904) (lf 778331) (lf 778331)) (node (lf 3490065) (lf 8707745989688981749780) (lf 3490065) (lf 3490065))) (node (node (lf 10537312389) (lf 837769590141796376) (lf 10537312389) (lf 10537312389)) (node (lf 96718788228421268288176160) (lf 1004410478170505224) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8255266859) (lf 122609103437898) (lf 8255266859) (lf 8255266859)) (node (lf 3547567) (lf 108859436351524) (lf 3547567) (lf 3547567))) (node (node (lf 990879889489035404) (lf 963856087936237596) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 59929625469003) (lf 801722103908155412) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846315699) (lf 74774575710216) (lf 16846315699) (lf 16846315699)) (node (lf 3285391) (lf 111057654333488) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9739988966106397196292) (lf 13087752250) (lf 8117513256112264724548) (lf 9739988966106397196292)) (node (lf 8633913991695749628042) (lf 105565330604086) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 999917328870719638) (lf 122606687518758) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105591) (lf 990868890815528972) (lf 2105591) (lf 2105591))) (node (node (lf 26939175854089) (lf 9150449830861283524624) (lf 26939175854089) (lf 26939175854089)) (node (lf 1515577) (lf 9150566958536455831630) (lf 1515577) (lf 1515577)) (node (lf 1876163) (lf 909834889686761540) (lf 1876163) (lf 1876163)) (node (lf 3440927) (lf 1062930883705405460) (lf 3440927) (lf 3440927))) (node (node (lf 1677910037) (lf 1135012667535654936) (lf 1677910037) (lf 1677910037)) (node (lf 1613893) (lf 122604674154504) (lf 1613893) (lf 1613893)) (node (lf 68727060930637) (lf 1062972122370768988) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375437) (lf 891803990382477350) (lf 3375437) (lf 3375437))) (node (node (lf 1564815) (lf 864786797241565230) (lf 1564815) (lf 1564815)) (node (lf 8781650092016033906830) (lf 1004423673115541524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130791) (lf 990866690986704904) (lf 16712130791) (lf 16712130791)) (node (lf 3391869) (lf 882803391284674610) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 891810590539431986) (lf 155653)) (node (lf 2214830097) (lf 864791195288076342) (lf 2214830097) (lf 2214830097)) (node (lf 16107815056) (lf 1062972117538930708) (lf 16107815056) (lf 16107815056)) (node (lf 16577781975) (lf 7748515291257270468616) (lf 16577781975) (lf 16577781975))) (node (node (lf 92918464454791) (lf 13087801408) (lf 8707854102468317904964) (lf 92918464454791)) (node (lf 1933452) (lf 1116992771199696950) (lf 1933452) (lf 1933452)) (node (lf 5839167513) (lf 1004410480452206634) (lf 5839167513) (lf 5839167513)) (node (lf 2056431) (lf 81367081975828) (lf 2056431) (lf 2056431))) (node (node (lf 10035244958226898321416) (lf 9664299024) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12953526455) (lf 9298122900026426048596) (lf 12953526455) (lf 12953526455)) (node (lf 1892515) (lf 1004418178778546244) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 93462515236900) (lf 3195173) (lf 3195173))) (node (node (lf 2214797321) (lf 131948912148504) (lf 2214797321) (lf 2214797321)) (node (lf 15369674949) (lf 74774576095240) (lf 15369674949) (lf 15369674949)) (node (lf 16980484331) (lf 129749620686943) (lf 16980484331) (lf 16980484331)) (node (lf 3359055) (lf 882796790993616934) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1204363) (lf 107214597963800) (lf 882806689014251576) (lf 1204363)) (node (lf 160531180961796) (lf 116559507521612) (lf 160531180961796) (lf 160531180961796)) (node (lf 8929206034056162730178) (lf 122608700391460) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140754200477880) (lf 666609718449569804) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 11476770955) (lf 16912769148) (lf 990902976481296458) (lf 11476770955)) (node (lf 35737416622097) (lf 9298276008120105762874) (lf 35737416622097) (lf 35737416622097)) (node (lf 9224371956933029675210) (lf 111063492804656) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050873) (lf 909808493555744788) (lf 17249050873) (lf 17249050873))) (node (node (lf 5570207763) (lf 9150666003643397701648) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550600218) (lf 136355548954736) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564549) (lf 1004413780866187334) (lf 7852564549) (lf 7852564549)) (node (lf 3522863) (lf 891810587452260388) (lf 3522863) (lf 3522863))) (node (node (lf 14698373275) (lf 16912449560) (lf 14698373275) (lf 14698373275)) (node (lf 118211393151111) (lf 891789698409218060) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911055) (lf 6567707497755597504520) (lf 16040911055) (lf 16040911055)) (node (lf 3342681) (lf 909828284765110320) (lf 3342681) (lf 3342681)))) (node (node (node (lf 9463472261) (lf 10940022812) (lf 990899676335603772) (lf 9463472261)) (node (lf 127005875314855) (lf 100067235512366) (lf 127005875314855) (lf 127005875314855)) (node (lf 6241820741) (lf 129749620613156) (lf 6241820741) (lf 6241820741)) (node (lf 16846119099) (lf 990868890009862156) (lf 16846119099) (lf 16846119099))) (node (node (lf 9887797112474236461060) (lf 85771570872336) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16308986035) (lf 131954281152576) (lf 16308986035) (lf 16308986035)) (node (lf 139103053766869) (lf 945860937054306354) (lf 139103053766869) (lf 139103053766869)) (node (lf 3211529) (lf 882786895388966932) (lf 3211529) (lf 3211529))) (node (node (lf 15944596496389) (lf 117659019165720) (lf 15944596496389) (lf 15944596496389)) (node (lf 516155) (lf 860278797419986952) (lf 516155) (lf 516155)) (node (lf 13282196226605860044900) (lf 945866985240674378) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506491) (lf 115454224334884) (lf 3506491) (lf 3506491))) (node (node (lf 86322065875085) (lf 7822239228152575868956) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291233316286277107722) (lf 105013292859412) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 140753663541484) (lf 7231889363602151653384) (lf 140753663541484) (lf 140753663541484)) (node (lf 3342691) (lf 990899676335603760) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13355786375) (lf 13087653934) (lf 129749620686908) (lf 13355786375)) (node (lf 1400875) (lf 117659421818926) (lf 1400875) (lf 1400875)) (node (lf 120960574963860) (lf 1004411579695415334) (lf 120960574963860) (lf 120960574963860)) (node (lf 140754468946156) (lf 882782499758440460) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 9731956871) (lf 819734302119346192) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957927) (lf 14630469708) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827023) (lf 105015709433912) (lf 1827023) (lf 1827023)) (node (lf 3277077) (lf 909808495569223700) (lf 3277077) (lf 3277077))) (node (node (lf 1237015) (lf 864793387331960856) (lf 1237015) (lf 1237015)) (node (lf 140750441922720) (lf 909801897895477256) (lf 140750441922720) (lf 140750441922720)) (node (lf 15906726059) (lf 1062964973599031378) (lf 15906726059) (lf 15906726059)) (node (lf 3293509) (lf 115455700910116) (lf 3293509) (lf 3293509))) (node (node (lf 1319067) (lf 116558702215196) (lf 1319067) (lf 1319067)) (node (lf 59928551661581) (lf 882786897200971796) (lf 59928551661581) (lf 59928551661581)) (node (lf 112434676557187077582389332) (lf 8117369107938839773192) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3178869) (lf 1062970465587003440) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 155655) (lf 3506559) (lf 945853785262669874) (lf 155655)) (node (lf 4362346513) (lf 864793394311331898) (lf 4362346513) (lf 4362346513)) (node (lf 102158438020456222141603906) (lf 122606686879780) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2039929) (lf 882780301540491272) (lf 2039929) (lf 2039929))) (node (node (lf 9731907717) (lf 1597516) (lf 8117477228414757322822) (lf 9731907717)) (node (lf 25841409253391) (lf 138550679928886) (lf 25841409253391) (lf 25841409253391)) (node (lf 189121772027928) (lf 1004413778987139114) (lf 189121772027928) (lf 189121772027928)) (node (lf 2023647) (lf 945837291111481364) (lf 2023647) (lf 2023647))) (node (node (lf 79724190736521) (lf 113259361976336) (lf 79724190736521) (lf 79724190736521)) (node (lf 136901614297257) (lf 136353669906516) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990851) (lf 107759119401023) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 101158828245028) (lf 3326245) (lf 3326245))) (node (node (lf 3959660571) (lf 13825064984) (lf 3959660571) (lf 3959660571)) (node (lf 47834057990151) (lf 105012755988492) (lf 47834057990151) (lf 47834057990151)) (node (lf 1135039063399416036) (lf 14966227048) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3539279) (lf 7231925411090868355114) (lf 3539279) (lf 3539279)))) (node (node (node (lf 7158066364012550996100) (lf 1597464) (lf 909828286778523704) (lf 7158066364012550996100)) (node (lf 1315106069256880132) (lf 13825802318) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8929206034056095482002) (lf 111063492804644) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2056315) (lf 882782497342259212) (lf 2056315) (lf 2056315))) (node (node (lf 11476885643) (lf 92368640606224) (lf 1062964968028962898) (lf 11476885643)) (node (lf 1369129474381430800) (lf 12885524544) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 9224371956382669815962) (lf 122610311200816) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018049) (lf 81371645476884) (lf 17249018049) (lf 17249018049))) (node (node (lf 10134659219) (lf 837755296490422296) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372998078634) (lf 108864469721158) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15839568068) (lf 990900782491205702) (lf 15839568068) (lf 15839568068)) (node (lf 3195187) (lf 97863514603556) (lf 3195187) (lf 3195187))) (node (node (lf 18143888187405) (lf 864783497901375516) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630345) (lf 945860934504169484) (lf 1630345) (lf 1630345)) (node (lf 1974385) (lf 7748299118475156291592) (lf 1974385) (lf 1974385)) (node (lf 3473755) (lf 1062950674377408560) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221601413) (lf 95668787241006) (lf 909835981346619452) (lf 13221601413)) (node (lf 127005875298439) (lf 7822257252446690033710) (lf 127005875298439) (lf 127005875298439)) (node (lf 5704818709) (lf 14966226980) (lf 5704818709) (lf 5704818709)) (node (lf 68727732084829) (lf 801717706465624076) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10537279629) (lf 954855489643642896) (lf 10537279629) (lf 10537279629)) (node (lf 12349489300) (lf 9298239982621621616704) (lf 12349489300) (lf 12349489300)) (node (lf 138553297944788) (lf 122607492726834) (lf 138553297944788) (lf 138553297944788)) (node (lf 3326217) (lf 990873288056471572) (lf 3326217) (lf 3326217))) (node (node (lf 10182981046451145187346) (lf 138549740404760) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1564859) (lf 122604673695752) (lf 1564859) (lf 1564859)) (node (lf 1621361844068098150) (lf 111063493050442) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3350935) (lf 7785119780) (lf 3350935) (lf 3350935))) (node (node (lf 121506840682645) (lf 9150422815860589019164) (lf 121506840682645) (lf 121506840682645)) (node (lf 981897982089117834) (lf 1004393986301149204) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679251) (lf 882780298319101960) (lf 7852679251) (lf 7852679251)) (node (lf 3260777) (lf 909835981346619440) (lf 3260777) (lf 3260777)))) (node (node (node (lf 13355901063) (lf 1116992774085738550) (lf 891820485338775620) (lf 13355901063)) (node (lf 12550791339) (lf 138550143057966) (lf 12550791339) (lf 12550791339)) (node (lf 5839151175) (lf 1004418176765280294) (lf 5839151175) (lf 5839151175)) (node (lf 1056879) (lf 891789699013197836) (lf 1056879) (lf 1056879))) (node (node (lf 11745222791) (lf 9150404794865009737744) (lf 11745222791) (lf 11745222791)) (node (lf 100617327796375) (lf 16643981388) (lf 100617327796375) (lf 100617327796375)) (node (lf 942183) (lf 108864469516348) (lf 942183) (lf 942183)) (node (lf 3424537) (lf 945837292588253204) (lf 3424537) (lf 3424537))) (node (node (lf 5838921751) (lf 105558217064472) (lf 5838921751) (lf 5838921751)) (node (lf 581699) (lf 1004418174752014344) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 122609640308818) (lf 16846250155) (lf 16846250155)) (node (lf 3227975) (lf 120954064437284) (lf 3227975) (lf 3227975))) (node (node (lf 1826977) (lf 119857237147676) (lf 1826977) (lf 1826977)) (node (lf 1695823) (lf 1004411578487455764) (lf 1695823) (lf 1695823)) (node (lf 13724936101522781798484) (lf 7231952413996934955016) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3309941) (lf 129750157590576) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1106053) (lf 864780748316999696) (lf 97864320352306) (lf 1106053)) (node (lf 105563922071696) (lf 1135009371954053178) (lf 105563922071696) (lf 105563922071696)) (node (lf 120410953392339) (lf 105015306240036) (lf 120410953392339) (lf 120410953392339)) (node (lf 8658034805) (lf 990866691792273416) (lf 8658034805) (lf 8658034805))) (node (node (lf 1138699) (lf 14362632278) (lf 990900776652734534) (lf 1138699)) (node (lf 91277957943849737030778894) (lf 105565599039546) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1794139) (lf 93466273767466) (lf 1794139) (lf 1794139)) (node (lf 9445859000902036996286) (lf 747678905225494548) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 9731940489) (lf 9150539902853831098384) (lf 9731940489) (lf 9731940489)) (node (lf 136902151184553) (lf 119861129461846) (lf 136902151184553) (lf 136902151184553)) (node (lf 1876069) (lf 1062957277017636932) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 111055640854564) (lf 3326247) (lf 3326247))) (node (node (lf 10537361555) (lf 1135023662652096536) (lf 10537361555) (lf 10537361555)) (node (lf 12027736550504384708614) (lf 1004393985764278284) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584210991) (lf 5460866824533992112136) (lf 7584210991) (lf 7584210991)) (node (lf 3293523) (lf 97860561813552) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2483101701) (lf 107213659275292) (lf 990893080071340088) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 14362673238) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7852433491) (lf 115455096930340) (lf 7852433491) (lf 7852433491)) (node (lf 16980599027) (lf 76973598867468) (lf 16980599027) (lf 16980599027))) (node (node (lf 1155085) (lf 79169937670160) (lf 1062970466124005468) (lf 1155085)) (node (lf 32439284424723) (lf 113262583201856) (lf 32439284424723) (lf 32439284424723)) (node (lf 51133398229021) (lf 7785406512) (lf 51133398229021) (lf 51133398229021)) (node (lf 3187075) (lf 801722104512135188) (lf 3187075) (lf 3187075))) (node (node (lf 12013723795) (lf 10469212184) (lf 12013723795) (lf 12013723795)) (node (lf 35738222026781) (lf 630578720997998600) (lf 35738222026781) (lf 35738222026781)) (node (lf 7449927751) (lf 108858631249990) (lf 7449927751) (lf 7449927751)) (node (lf 3408183) (lf 909828284765110308) (lf 3408183) (lf 3408183))) (node (node (lf 51131384569877) (lf 7084333436405832597532) (lf 51131384569877) (lf 51131384569877)) (node (lf 50033081294923) (lf 76972793782284) (lf 50033081294923) (lf 50033081294923)) (node (lf 70926084186161) (lf 74770012209160) (lf 70926084186161) (lf 70926084186161)) (node (lf 3244381) (lf 115454224334896) (lf 3244381) (lf 3244381)))) (node (node (node (lf 2617319431) (lf 105564391891008) (lf 990902974870536252) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 105564793733166) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 64327672045589) (lf 1004400584578973734) (lf 64327672045589) (lf 64327672045589)) (node (lf 68726792364093) (lf 882782497342455820) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1140973579) (lf 1116985076229275664) (lf 1140973579) (lf 1140973579)) (node (lf 1507476) (lf 963886874261880908) (lf 1507476) (lf 1507476)) (node (lf 1135028616763703452) (lf 882810542673657912) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3326221) (lf 7748515297854340235284) (lf 3326221) (lf 3326221))) (node (node (lf 10537312403) (lf 963865983540641816) (lf 10537312403) (lf 10537312403)) (node (lf 35738222010417) (lf 1004403881100640264) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315742763) (lf 1062972121162809418) (lf 7315742763) (lf 7315742763)) (node (lf 3473729) (lf 1062957271447273508) (lf 3473729) (lf 3473729))) (node (node (lf 990879889489084564) (lf 9150449837458353291292) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 51132458688581) (lf 122605479002132) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577880275) (lf 990866690986606600) (lf 16577880275) (lf 16577880275)) (node (lf 3244397) (lf 108859436351536) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13745036271623) (lf 102265520750650) (lf 909834883848290372) (lf 13745036271623)) (node (lf 15772115115) (lf 837769591349788726) (lf 15772115115) (lf 15772115115)) (node (lf 118211661586583) (lf 1062954526560845862) (lf 118211661586583) (lf 118211661586583)) (node (lf 974943) (lf 8707773006888699510796) (lf 974943) (lf 974943))) (node (node (lf 1187857) (lf 864770298393133072) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 116562057658446) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892581) (lf 891820491177246788) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 990873289667346452) (lf 3522845) (lf 3522845))) (node (node (lf 14429642887) (lf 12885426200) (lf 14429642887) (lf 14429642887)) (node (lf 1630403) (lf 74773770526728) (lf 1630403) (lf 1630403)) (node (lf 68727060930667) (lf 122610311299164) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162443) (lf 828753594659766310) (lf 3162443) (lf 3162443))) (node (node (lf 1826971) (lf 138548935098396) (lf 1826971) (lf 1826971)) (node (lf 13893197967) (lf 1004418175557320724) (lf 13893197967) (lf 13893197967)) (node (lf 8121147447) (lf 882780298319200264) (lf 8121147447) (lf 8121147447)) (node (lf 3187075) (lf 7305793456577180106802) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 1080953530431176720) (lf 7305793459875714990136) (lf 1597573)) (node (lf 417827) (lf 12886278208) (lf 417827) (lf 417827)) (node (lf 133604958691475) (lf 12818284580) (lf 133604958691475) (lf 133604958691475)) (node (lf 8658034793) (lf 666609713080860684) (lf 8658034793) (lf 8658034793))) (node (node (lf 2885902347) (lf 16107462768) (lf 945866979402203210) (lf 2885902347)) (node (lf 1071961176664260774) (lf 1116994970222952506) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 104576584825608357357895706) (lf 107764957872176) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067521) (lf 765693307493105684) (lf 8658067521) (lf 8658067521))) (node (node (lf 1204243) (lf 119856431841296) (lf 1204243) (lf 1204243)) (node (lf 32439015923739) (lf 138552827412566) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047258149) (lf 107759924928580) (lf 7047258149) (lf 7047258149)) (node (lf 3309867) (lf 129749620228132) (lf 3309867) (lf 3309867))) (node (node (lf 12550627475) (lf 1117010363385823256) (lf 12550627475) (lf 12550627475)) (node (lf 13893165191) (lf 882810539720867852) (lf 13893165191) (lf 13893165191)) (node (lf 16175194319) (lf 7231754255613330292744) (lf 16175194319) (lf 16175194319)) (node (lf 3211609) (lf 97863514603568) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4630618117) (lf 864780749122306076) (lf 1062950674914705464) (lf 4630618117)) (node (lf 100617059377319) (lf 16912810108) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132995624981) (lf 122610311200804) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315739) (lf 76969840869388) (lf 16846315739) (lf 16846315739))) (node (node (lf 42333143965709) (lf 1116971880478343184) (lf 42333143965709) (lf 42333143965709)) (node (lf 12550856883) (lf 9150539929242110165056) (lf 12550856883) (lf 12550856883)) (node (lf 68725718556701) (lf 1004410480989077554) (lf 68725718556701) (lf 68725718556701)) (node (lf 3318163) (lf 8117396136133673811988) (lf 3318163) (lf 3318163))) (node (node (lf 14161436819) (lf 100066832859160) (lf 14161436819) (lf 14161436819)) (node (lf 1423205656064114716) (lf 1004384089891045384) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16577781959) (lf 1062972120894373958) (lf 16577781959) (lf 16577781959)) (node (lf 3522871) (lf 101162854842404) (lf 3522871) (lf 3522871))) (node (node (lf 85837127663781805736280084) (lf 8855220867485170778140) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 58829979639883) (lf 1062926485121916940) (lf 58829979639883) (lf 58829979639883)) (node (lf 13577380161132323209264) (lf 882780298319003656) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3514795) (lf 7785119792) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 1597608) (lf 115455700910140) (lf 4765048839)) (node (lf 12349415590) (lf 1135002771931103278) (lf 12349415590) (lf 12349415590)) (node (lf 117112149942421) (lf 882810541465698342) (lf 117112149942421) (lf 117112149942421)) (node (lf 114852675792889672121417788) (lf 7305793435686459179020) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5301723147) (lf 95667175669776) (lf 5301723147) (lf 5301723147)) (node (lf 93696104730989123407855654) (lf 1117009263874179148) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778327) (lf 1004418177973239864) (lf 778327) (lf 778327)) (node (lf 3522833) (lf 882786898610257940) (lf 3522833) (lf 3522833))) (node (node (lf 117108525670533) (lf 100060658843672) (lf 117108525670533) (lf 117108525670533)) (node (lf 96718788228421268019740704) (lf 891817738707189768) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7181262891) (lf 1004423677276291154) (lf 7181262891) (lf 7181262891)) (node (lf 3178821) (lf 990902974870536228) (lf 3178821) (lf 3178821))) (node (node (lf 270363) (lf 10469605404) (lf 270363) (lf 270363)) (node (lf 51132458688525) (lf 1004400583371014164) (lf 51132458688525) (lf 51132458688525)) (node (lf 16309182643) (lf 7231925392399170682888) (lf 16309182643) (lf 16309182643)) (node (lf 3375473) (lf 1062960569982206000) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1188959098322862084) (lf 1116994973108994106) (lf 945863680867319876) (lf 1188959098322862084)) (node (lf 15906201741) (lf 8855301946572114755638) (lf 15906201741) (lf 15906201741)) (node (lf 1108007568553951382) (lf 105014769352746) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105583) (lf 8707854071681992327180) (lf 2105583) (lf 2105583))) (node (node (lf 18143082815497) (lf 9298023783451228373008) (lf 18143082815497) (lf 18143082815497)) (node (lf 35737953558553) (lf 136353267253326) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876131) (lf 909834883244310596) (lf 1876131) (lf 1876131)) (node (lf 3473695) (lf 91262686642212) (lf 3473695) (lf 3473695))) (node (node (lf 2214797333) (lf 113254932774936) (lf 2214797333) (lf 2214797333)) (node (lf 11953940565911115702338) (lf 1062954524547579912) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 13429788193594314408036) (lf 120959097798748) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440973) (lf 909818389160394790) (lf 3440973) (lf 3440973))) (node (node (lf 1826959) (lf 95668786528302) (lf 1826959) (lf 1826959)) (node (lf 1974479) (lf 105013293416468) (lf 1974479) (lf 1974479)) (node (lf 16712130775) (lf 74773770502152) (lf 16712130775) (lf 16712130775)) (node (lf 3416479) (lf 7453376416366379712562) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 909824988243640370) (lf 286725)) (node (lf 4362346525) (lf 100066833039414) (lf 4362346525) (lf 4362346525)) (node (lf 1728595) (lf 105013293514772) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 8117450172732132589576) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731907719) (lf 1080969474624847936) (lf 990899677946413124) (lf 9731907719)) (node (lf 1433647) (lf 1135007169977614390) (lf 1433647) (lf 1433647)) (node (lf 8120885273) (lf 891817740988891178) (lf 8120885273) (lf 8120885273)) (node (lf 2056415) (lf 801722100888141844) (lf 2056415) (lf 2056415))) (node (node (lf 10035244966473436872716) (lf 1080943082922934288) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 12416639145) (lf 119860995244116) (lf 12416639145) (lf 12416639145)) (node (lf 1990891) (lf 990899682979577924) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 882798990016725028) (lf 3227941) (lf 3227941))) (node (node (lf 3825410057) (lf 136347495530520) (lf 3825410057) (lf 3825410057)) (node (lf 14295801989) (lf 122604674252808) (lf 14295801989) (lf 14295801989)) (node (lf 16175177957) (lf 129757338239080) (lf 16175177957) (lf 16175177957)) (node (lf 3408207) (lf 990883183661121574) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1335435) (lf 102265520603160) (lf 8707746009480191049784) (lf 1335435)) (node (lf 160535408844834) (lf 1376332) (lf 160535408844834) (lf 160535408844834)) (node (lf 8043744303020015894674) (lf 108864469516324) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712122552) (lf 76969035464716) (lf 16712122552) (lf 16712122552))) (node (node (lf 13624254603) (lf 16913031292) (lf 1062960569982451786) (lf 13624254603)) (node (lf 62126769446959) (lf 927847081589702720) (lf 62126769446959) (lf 62126769446959)) (node (lf 8191345281055680184474) (lf 122609103093808) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050865) (lf 990873288056373268) (lf 17249050865) (lf 17249050865))) (node (node (lf 3422740499) (lf 9298239956233342550032) (lf 3422740499) (lf 3422740499)) (node (lf 102816351084699) (lf 138554572243056) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564517) (lf 945864786217418822) (lf 7852564517) (lf 7852564517)) (node (lf 3244337) (lf 909824986230177828) (lf 3244337) (lf 3244337))) (node (node (lf 8043618171440365453450) (lf 1117024657037197336) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489704943750) (lf 1004411577950584844) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911023) (lf 6789068426640514777096) (lf 16040911023) (lf 16040911023)) (node (lf 3359067) (lf 945857082320945200) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10000343173) (lf 13087506460) (lf 107759119401020) (lf 10000343173)) (node (lf 127004935774343) (lf 8855256906177794457646) (lf 127004935774343) (lf 127004935774343)) (node (lf 7852499029) (lf 129757338239012) (lf 7852499029) (lf 7852499029)) (node (lf 9298289549712696230074) (lf 76972793659404) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731940491) (lf 783718703803252752) (lf 9731940491) (lf 9731940491)) (node (lf 16308920467) (lf 136352327729216) (lf 16308920467) (lf 16308920467)) (node (lf 121510733455517) (lf 1004418177570586674) (lf 121510733455517) (lf 121510733455517)) (node (lf 3227913) (lf 891794094777925652) (lf 3227913) (lf 3227913))) (node (node (lf 46731190542357) (lf 1376280) (lf 46731190542357) (lf 46731190542357)) (node (lf 516151) (lf 1004393985495842824) (lf 516151) (lf 516151)) (node (lf 13282196226605860044900) (lf 1004418179181199434) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522875) (lf 120952453562404) (lf 3522875) (lf 3522875))) (node (node (lf 121506572230805) (lf 9150404801462079504412) (lf 121506572230805) (lf 121506572230805)) (node (lf 99740291233317385788735498) (lf 81370236092436) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1990771) (lf 765686710423339016) (lf 1990771) (lf 1990771)) (node (lf 3178857) (lf 107759119401008) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11208351879) (lf 878307492667850806) (lf 7785480252) (lf 11208351879)) (node (lf 10994520702000933650442) (lf 119858445107246) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 117112082825364) (lf 909832139229970470) (lf 117112082825364) (lf 117112082825364)) (node (lf 140754468946140) (lf 8707745985290935238668) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 11745239183) (lf 8043600150440423374864) (lf 11745239183) (lf 11745239183)) (node (lf 135802102669491) (lf 1080983764853276748) (lf 135802102669491) (lf 135802102669491)) (node (lf 843877) (lf 122607895478328) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 8707773011286746021908) (lf 3293461) (lf 3293461))) (node (node (lf 3691192343) (lf 102259682131992) (lf 3691192343) (lf 3691192343)) (node (lf 1153027620231119008) (lf 1004413776705437704) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943819) (lf 1062972121699680338) (lf 16040943819) (lf 16040943819)) (node (lf 3342661) (lf 115456506216484) (lf 3342661) (lf 3342661))) (node (node (lf 1319063) (lf 8855392004271011168284) (lf 1319063) (lf 1319063)) (node (lf 59929625468941) (lf 1004410478975811604) (lf 59929625468941) (lf 59929625468941)) (node (lf 13724936103172250681444) (lf 801715507442368520) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3195253) (lf 120954064437296) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 155659) (lf 3539327) (lf 945853786067976242) (lf 155659)) (node (lf 10805813393) (lf 954865386858905658) (lf 10805813393) (lf 10805813393)) (node (lf 102157552558725185994768402) (lf 105014769303588) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528440393833) (lf 891787499989942280) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11342520453) (lf 13826023502) (lf 909835983359918150) (lf 11342520453)) (node (lf 61026049810471) (lf 9150666024534118629430) (lf 61026049810471) (lf 61026049810471)) (node (lf 1549304248285167640) (lf 945860936517435434) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2023615) (lf 990873288056274964) (lf 2023615) (lf 2023615))) (node (node (lf 9731956877) (lf 7896161305839299887120) (lf 9731956877) (lf 9731956877)) (node (lf 12953526441) (lf 138552693194836) (lf 12953526441) (lf 12953526441)) (node (lf 1990819) (lf 107764958167108) (lf 1990819) (lf 1990819)) (node (lf 3162407) (lf 4026925092) (lf 3162407) (lf 3162407))) (node (node (lf 6107144219) (lf 963886874261880856) (lf 6107144219) (lf 6107144219)) (node (lf 12027736550504854511682) (lf 76972189581324) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1957999) (lf 129755190820972) (lf 1957999) (lf 1957999)) (node (lf 3162451) (lf 882798990016872490) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1089541) (lf 136352529055768) (lf 8707773031077955321912) (lf 1089541)) (node (lf 1368103) (lf 14228455508) (lf 1368103) (lf 1368103)) (node (lf 1744981) (lf 111057050353700) (lf 1744981) (lf 1744981)) (node (lf 8389615707) (lf 909804095509135372) (lf 8389615707) (lf 8389615707))) (node (node (lf 13624369291) (lf 783705503086870544) (lf 115456506396754) (lf 13624369291)) (node (lf 1369155863667154990) (lf 1080969471202000960) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1810525) (lf 12818645040) (lf 1810525) (lf 1810525)) (node (lf 17248952513) (lf 7305712375291212873748) (lf 17248952513) (lf 17248952513))) (node (node (lf 10403094675) (lf 864776894657298456) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372998078618) (lf 14966128703) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892455) (lf 990900776048754758) (lf 1892455) (lf 1892455)) (node (lf 3227955) (lf 97864319909924) (lf 3227955) (lf 3227955))) (node (node (lf 33537319477269) (lf 11275567132) (lf 33537319477269) (lf 33537319477269)) (node (lf 1613961) (lf 1004418175020449804) (lf 1613961) (lf 1613961)) (node (lf 62129856946281) (lf 8117233999950018412552) (lf 62129856946281) (lf 62129856946281)) (node (lf 3490139) (lf 101162854842416) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221666949) (lf 100066833752118) (lf 990900775847247932) (lf 13221666949)) (node (lf 6715398561535624495238) (lf 102266258800686) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7852433429) (lf 860280998456541222) (lf 7852433429) (lf 7852433429)) (node (lf 68727329366109) (lf 801717707270930444) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537246853) (lf 963862688898400272) (lf 10537246853) (lf 10537246853)) (node (lf 1507506) (lf 9298276011418640646208) (lf 1507506) (lf 1507506)) (node (lf 121510666338460) (lf 1062954527366152242) (lf 121510666338460) (lf 121510666338460)) (node (lf 3178765) (lf 81370840268820) (lf 3178765) (lf 3178765))) (node (node (lf 10182981044251920580612) (lf 864786790262095896) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564855) (lf 860285394489851912) (lf 1564855) (lf 1564855)) (node (lf 1621361844068098148) (lf 111057654505546) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3375425) (lf 909834881834975268) (lf 3375425) (lf 3375425))) (node (node (lf 121506840682637) (lf 864776895462899740) (lf 121506840682637) (lf 121506840682637)) (node (lf 1053955576127045770) (lf 860280997248581652) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7852679219) (lf 891787497708060680) (lf 7852679219) (lf 7852679219)) (node (lf 3309929) (lf 945864778902454320) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13356032135) (lf 1116999922186387510) (lf 8707755023276515573828) (lf 13356032135)) (node (lf 11745452171) (lf 9150666020136072118318) (lf 11745452171) (lf 11745452171)) (node (lf 5839151127) (lf 990896932522786854) (lf 5839151127) (lf 5839151127)) (node (lf 1007735) (lf 8707754992490189996044) (lf 1007735) (lf 1007735))) (node (node (lf 13892706439) (lf 9297978747454954586128) (lf 13892706439) (lf 13892706439)) (node (lf 135801968418983) (lf 16912449612) (lf 135801968418983) (lf 135801968418983)) (node (lf 942187) (lf 120959097602108) (lf 942187) (lf 942187)) (node (lf 3490073) (lf 945837293393559572) (lf 3490073) (lf 3490073))) (node (node (lf 12282159251) (lf 927847081589604376) (lf 12282159251) (lf 12282159251)) (node (lf 614467) (lf 990896930509520904) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 120953259130943) (lf 15772246187) (lf 15772246187)) (node (lf 3260743) (lf 129749620686884) (lf 3260743) (lf 3260743))) (node (node (lf 1269911) (lf 9150566931048665137180) (lf 1269911) (lf 1269911)) (node (lf 12322920488879339945998) (lf 909832138022010900) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724936103172250566740) (lf 8117396129536604045320) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3342709) (lf 828760195756130354) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1138821) (lf 954852740864573456) (lf 1062947376379822130) (lf 1138821)) (node (lf 303139) (lf 105564391178304) (lf 303139) (lf 303139)) (node (lf 133605092925651) (lf 122607492284452) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121131113) (lf 990866692597579784) (lf 8121131113) (lf 8121131113))) (node (node (lf 2885787659) (lf 14362894422) (lf 8707854103567829532742) (lf 2885787659)) (node (lf 96218744414351) (lf 9150449853951027707962) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398278219) (lf 105015306240048) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105473) (lf 747678906030800916) (lf 2105473) (lf 2105473))) (node (node (lf 10805715085) (lf 9298113855443775946768) (lf 10805715085) (lf 10805715085)) (node (lf 1116998273120780456) (lf 9150566962934502342742) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7315726437) (lf 1062957271447494724) (lf 7315726437) (lf 7315726437)) (node (lf 3162411) (lf 115454224236580) (lf 3162411) (lf 3162411))) (node (node (lf 10537361547) (lf 981902372551442456) (lf 10537361547) (lf 10537361547)) (node (lf 98531217821735768159698950) (lf 860280996711710732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449731119) (lf 630578717038575624) (lf 7449731119) (lf 7449731119)) (node (lf 3342675) (lf 882803388063301680) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4630585349) (lf 819744752848519196) (lf 8707854095871248138296) (lf 4630585349)) (node (lf 10847144912193109418018) (lf 14631108698) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5704933397) (lf 122609640030244) (lf 5704933397) (lf 5704933397)) (node (lf 16980599019) (lf 7231871351402665394188) (lf 16980599019) (lf 16980599019))) (node (node (lf 15944059559947) (lf 954842291477086224) (lf 129750157590632) (lf 15944059559947)) (node (lf 11289920815357227327522) (lf 7896161332227578953792) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 68725718605853) (lf 1004403883919212594) (lf 68725718605853) (lf 68725718605853)) (node (lf 3219847) (lf 828743699323617300) (lf 3219847) (lf 3219847))) (node (node (lf 14161207443) (lf 1116978477548142616) (lf 14161207443) (lf 14161207443)) (node (lf 68723839311931) (lf 1004379691844468744) (lf 68723839311931) (lf 68723839311931)) (node (lf 6912794663) (lf 122608834904134) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 990893079265738788) (lf 3424567) (lf 3424567))) (node (node (lf 51131384569869) (lf 783712102170083356) (lf 51131384569869) (lf 51131384569869)) (node (lf 58829174317131) (lf 105012756545548) (lf 58829174317131) (lf 58829174317131)) (node (lf 13577380161132323242088) (lf 801715503818375176) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3277149) (lf 120952453562416) (lf 3277149) (lf 3277149)))) (node (node (node (lf 4764803079) (lf 11275624524) (lf 111057654333500) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 9150449847353957941294) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327135043605) (lf 860288695038050342) (lf 64327135043605) (lf 64327135043605)) (node (lf 114852675792889672658419804) (lf 891789696731414540) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1140973575) (lf 1134999474738790416) (lf 1140973575) (lf 1140973575)) (node (lf 1499191) (lf 981901273039798348) (lf 1499191) (lf 1499191)) (node (lf 138553297895580) (lf 882806688410271800) (lf 138553297895580) (lf 138553297895580)) (node (lf 3375377) (lf 8117450179329202356244) (lf 3375377) (lf 3375377))) (node (node (lf 117108525670547) (lf 981880382318559256) (lf 117108525670547) (lf 117108525670547)) (node (lf 96718788228421268288241712) (lf 882810539452432392) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449960523) (lf 111063493148746) (lf 7449960523) (lf 7449960523)) (node (lf 3506497) (lf 107759924707364) (lf 3506497) (lf 3506497))) (node (node (lf 990879889489084556) (lf 9298023790048298139676) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 59928551710789) (lf 801722101760671764) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577880243) (lf 74773770403848) (lf 16577880243) (lf 16577880243)) (node (lf 3260781) (lf 945866977925742640) (lf 3260781) (lf 3260781)))) (node (node (node (lf 13745036271621) (lf 954865386523361338) (lf 8707773037675025088580) (lf 13745036271621)) (node (lf 102816082649227) (lf 9150422830154240180278) (lf 102816082649227) (lf 102816082649227)) (node (lf 135804116164759) (lf 1062972118746890278) (lf 135804116164759) (lf 135804116164759)) (node (lf 115457138689183988937637950) (lf 945832894541742092) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 9346855575561) (lf 7822284257551779889168) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651826838) (lf 117661569302606) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925349) (lf 891820484734795844) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 1062930883168501780) (lf 3359007) (lf 3359007))) (node (node (lf 14429905047) (lf 1080969471201902616) (lf 14429905047) (lf 14429905047)) (node (lf 1663171) (lf 105012488110088) (lf 1663171) (lf 1663171)) (node (lf 62129722712141) (lf 1062970471157170268) (lf 62129722712141) (lf 62129722712141)) (node (lf 3195211) (lf 91263492030502) (lf 3195211) (lf 3195211))) (node (node (lf 1237135) (lf 9298275991627431346204) (lf 1237135) (lf 1237135)) (node (lf 16040714439) (lf 990896931314827284) (lf 16040714439) (lf 16040714439)) (node (lf 7986667575) (lf 891787497708158984) (lf 7986667575) (lf 7986667575)) (node (lf 3219847) (lf 7453367409167124955186) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 1116982327450206224) (lf 7453367412465659838520) (lf 1138823)) (node (lf 1368227) (lf 1080969474960392256) (lf 1368227) (lf 1368227)) (node (lf 120410953375891) (lf 14965768228) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121032761) (lf 666609713886167052) (lf 8121032761) (lf 8121032761))) (node (node (lf 5033517067) (lf 16107724912) (lf 8707809069770579001418) (lf 5033517067)) (node (lf 1071961176664260750) (lf 9298113878533520130106) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510733439179) (lf 122608700391472) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658034801) (lf 81367887380500) (lf 8658034801) (lf 8658034801))) (node (node (lf 1543675923) (lf 131951059927056) (lf 1543675923) (lf 1543675923)) (node (lf 94902964506261946789871642) (lf 136354072559706) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7852630117) (lf 122608700784708) (lf 7852630117) (lf 7852630117)) (node (lf 3359023) (lf 7785021476) (lf 3359023) (lf 3359023))) (node (node (lf 14698111123) (lf 14630469656) (lf 14698111123) (lf 14698111123)) (node (lf 15503909063) (lf 882782499154460684) (lf 15503909063) (lf 15503909063)) (node (lf 16175194287) (lf 630578721601978376) (lf 16175194287) (lf 16175194287)) (node (lf 3227993) (lf 97864319909936) (lf 3227993) (lf 3227993)))) (node (node (node (lf 2483200005) (lf 89620667269148) (lf 891820483057057852) (lf 2483200005)) (node (lf 96218610196615) (lf 1117024660258488432) (lf 96218610196615) (lf 96218610196615)) (node (lf 64327135158341) (lf 12818645028) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315707) (lf 882782497342357516) (lf 16846315707) (lf 16846315707))) (node (node (lf 9887580933094851559428) (lf 6715317483540607893520) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12282388627) (lf 9298113881832055013440) (lf 12282388627) (lf 12282388627)) (node (lf 68725718491165) (lf 891817741525762098) (lf 68725718491165) (lf 68725718491165)) (node (lf 3326211) (lf 828743702276407316) (lf 3326211) (lf 3326211))) (node (node (lf 7748434236364146507923) (lf 102265856147480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1423205656265465884) (lf 105012487553032) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 16577781927) (lf 108864469893190) (lf 16577781927) (lf 16577781927)) (node (lf 3359035) (lf 107756703416356) (lf 3359035) (lf 3359035))) (node (node (lf 85837127663781805736280076) (lf 9297942725255005323292) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 99740291233317385855918146) (lf 1062972117002059788) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13577380161132188991536) (lf 990866690986508296) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3162467) (lf 891820483057057840) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9597689991) (lf 136350717468792) (lf 120953259130940) (lf 9597689991)) (node (lf 11342758024) (lf 113261375242286) (lf 11342758024) (lf 11342758024)) (node (lf 121510330671253) (lf 882796792805621798) (lf 121510330671253) (lf 121510330671253)) (node (lf 139105067180253) (lf 7453367388276404027404) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5301723143) (lf 9150368766067990708240) (lf 5301723143) (lf 5301723143)) (node (lf 93696104730989123407855638) (lf 14362001484) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778319) (lf 105015709335608) (lf 778319) (lf 778319)) (node (lf 3391763) (lf 891794097059708948) (lf 3391763) (lf 3391763))) (node (node (lf 14295474325) (lf 12214255640) (lf 14295474325) (lf 14295474325)) (node (lf 106115624272032) (lf 891787499385962504) (lf 106115624272032) (lf 106115624272032)) (node (lf 16040960235) (lf 115461539561554) (lf 16040960235) (lf 16040960235)) (node (lf 3195205) (lf 111057654333476) (lf 3195205) (lf 3195205))) (node (node (lf 270351) (lf 1080949679992700956) (lf 270351) (lf 270351)) (node (lf 59928551710733) (lf 860288693830090772) (lf 59928551710733) (lf 59928551710733)) (node (lf 1126035163082014898) (lf 7305712368694143107080) (lf 1126035163082014898) (lf 1126035163082014898)) (node (lf 3457393) (lf 111058459639856) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1188963496369373188) (lf 1135009371618508858) (lf 8707809066472044118084) (lf 1188963496369373188)) (node (lf 1392780) (lf 963870381587398710) (lf 1392780) (lf 1392780)) (node (lf 1108007568553853078) (lf 860285396771553322) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105567) (lf 990868891620835340) (lf 2105567) (lf 2105567))) (node (node (lf 26939175837705) (lf 927820693310636048) (lf 26939175837705) (lf 26939175837705)) (node (lf 66524816023607) (lf 117661971955796) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925351) (lf 1004413780731969604) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 828753594659684388) (lf 3490079) (lf 3490079))) (node (node (lf 31337759285257) (lf 117653516156952) (lf 31337759285257) (lf 31337759285257)) (node (lf 11953940561512599404548) (lf 1062924286098661384) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13429734148749317144652) (lf 120954064461916) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3457357) (lf 91267250126886) (lf 3457357) (lf 3457357))) (node (node (lf 8191210140627507527822) (lf 954858789789138990) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1695889) (lf 81370840555540) (lf 1695889) (lf 1695889)) (node (lf 16712130743) (lf 1062924286098374664) (lf 16712130743) (lf 16712130743)) (node (lf 3473789) (lf 7748524321546269409330) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 548869) (lf 3408255) (lf 909824989048946738) (lf 548869)) (node (lf 2214797329) (lf 12215189558) (lf 2214797329) (lf 2214797329)) (node (lf 63227757764691) (lf 122605479559188) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577650871) (lf 882780300735184904) (lf 16577650871) (lf 16577650871))) (node (node (lf 11342520455) (lf 1116999922857476160) (lf 1062957271447568452) (lf 11342520455)) (node (lf 26941189349415) (lf 131953610063926) (lf 26941189349415) (lf 26941189349415)) (node (lf 8120868889) (lf 1004411579963850794) (lf 8120868889) (lf 8120868889)) (node (lf 2056383) (lf 828743699055018004) (lf 2056383) (lf 2056383))) (node (node (lf 10035244966473436872712) (lf 1116971880478769168) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 16711622839) (lf 9150566961834990714964) (lf 16711622839) (lf 16711622839)) (node (lf 1925315) (lf 990899676537126980) (lf 1925315) (lf 1925315)) (node (lf 3260709) (lf 93465468026916) (lf 3260709) (lf 3260709))) (node (node (lf 84626873552489231146975240) (lf 138546787221528) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1026937276495052932) (lf 860268902083624972) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16980517101) (lf 12818743400) (lf 16980517101) (lf 16980517101)) (node (lf 3457359) (lf 882796794214907942) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1597579) (lf 107215269134360) (lf 882806689819557944) (lf 1597579)) (node (lf 1315106069256880132) (lf 131952670539852) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8929188018558074372242) (lf 108858027065380) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140754200477880) (lf 828739301008506892) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 11476787339) (lf 1135043456478969976) (lf 111058459885642) (lf 11476787339)) (node (lf 62125695688721) (lf 954868679756578880) (lf 62125695688721) (lf 62125695688721)) (node (lf 9224371956933029675162) (lf 115461539381296) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050817) (lf 81370840170516) (lf 17249050817) (lf 17249050817))) (node (node (lf 5570453523) (lf 783712100156669976) (lf 5570453523) (lf 5570453523)) (node (lf 138001260109995) (lf 138555109113976) (lf 138001260109995) (lf 138001260109995)) (node (lf 6778560549) (lf 945864779774967878) (lf 6778560549) (lf 6778560549)) (node (lf 3326257) (lf 945853783786012708) (lf 3326257) (lf 3326257))) (node (node (lf 1286173) (lf 783718704608559132) (lf 1286173) (lf 1286173)) (node (lf 1630405) (lf 909832137485139980) (lf 1630405) (lf 1630405)) (node (lf 16040714415) (lf 666607515668217864) (lf 16040714415) (lf 16040714415)) (node (lf 3391835) (lf 990893079265738800) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221568645) (lf 1116982328255512604) (lf 1062957271447273532) (lf 13221568645)) (node (lf 100617059360903) (lf 7084387489496965791790) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241820693) (lf 12818743332) (lf 6241820693) (lf 6241820693)) (node (lf 2072701) (lf 1062926485121531916) (lf 2072701) (lf 2072701))) (node (node (lf 10537246859) (lf 837761899331797008) (lf 10537246859) (lf 10537246859)) (node (lf 8929061901273685835922) (lf 138551351017536) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 139103053766813) (lf 1004423675128807474) (lf 139103053766813) (lf 139103053766813)) (node (lf 3260681) (lf 909808493555843092) (lf 3260681) (lf 3260681))) (node (node (lf 10182728842672787832836) (lf 131952670539800) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 516143) (lf 860280996443275272) (lf 516143) (lf 516143)) (node (lf 1621357445551800420) (lf 990902975072010314) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3178813) (lf 6979813412) (lf 3178813) (lf 3178813))) (node (node (lf 121506572230797) (lf 7822257242551085383708) (lf 121506572230797) (lf 121506572230797)) (node (lf 129207314768011) (lf 122605478903828) (lf 129207314768011) (lf 129207314768011)) (node (lf 7986913395) (lf 828737101985349640) (lf 7986913395) (lf 7986913395)) (node (lf 3211625) (lf 1062957271447273520) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13355835527) (lf 12215148598) (lf 7453376426261984362564) (lf 13355835527)) (node (lf 10994736874783047434250) (lf 131953073193006) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120960574849172) (lf 1004413778718703654) (lf 120960574849172) (lf 120960574849172)) (node (lf 139105000063196) (lf 882782500563746828) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 11745222795) (lf 100065222246416) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 1117012562409111628) (lf 101717107859607) (lf 101717107859607)) (node (lf 942181) (lf 107764957872188) (lf 942181) (lf 942181)) (node (lf 3326229) (lf 909808496374530068) (lf 3326229) (lf 3326229))) (node (node (lf 5838675991) (lf 1116994970222805016) (lf 5838675991) (lf 5838675991)) (node (lf 1597507) (lf 945860934235734024) (lf 1597507) (lf 1597507)) (node (lf 16040943787) (lf 115461539659858) (lf 16040943787) (lf 16040943787)) (node (lf 3162439) (lf 120953259130916) (lf 3162439) (lf 3162439))) (node (node (lf 1319055) (lf 9298113862040845713436) (lf 1319055) (lf 1319055)) (node (lf 12249052438445024641036) (lf 891817739512496148) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13724936103172250681428) (lf 801715508247674888) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3228021) (lf 129749620686896) (lf 3228021) (lf 3228021))))) (node (node (node (node (lf 286739) (lf 89619861536784) (lf 990889781536456754) (lf 286739)) (node (lf 12953329821) (lf 12483625018) (lf 12953329821) (lf 12953329821)) (node (lf 102158438002440724053245970) (lf 12818186276) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147497) (lf 909801898499457032) (lf 8121147497) (lf 8121147497))) (node (node (lf 11342585993) (lf 1135020366734786638) (lf 8707773038774536716358) (lf 11342585993)) (node (lf 91277957943850287122169870) (lf 864793388137316410) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1549304248285167640) (lf 1004418177033715754) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 1958111) (lf 81370840072212) (lf 1958111) (lf 1958111))) (node (node (lf 9731956873) (lf 116557896908816) (lf 9731956873) (lf 9731956873)) (node (lf 16711688377) (lf 9150666041026793046100) (lf 16711688377) (lf 16711688377)) (node (lf 1597603) (lf 107759119622212) (lf 1597603) (lf 1597603)) (node (lf 3211559) (lf 107756703318052) (lf 3211559) (lf 3211559))) (node (node (lf 3959644179) (lf 14227767320) (lf 3959644179) (lf 3959644179)) (node (lf 12027664488512300269574) (lf 122604942032908) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584211051) (lf 129750157590623) (lf 7584211051) (lf 7584211051)) (node (lf 3195219) (lf 882798992432857130) (lf 3195219) (lf 3195219)))) (node (node (node (lf 872488965) (lf 138549404860440) (lf 909828287583830072) (lf 872488965)) (node (lf 30239724199943) (lf 1080980470076670036) (lf 30239724199943) (lf 30239724199943)) (node (lf 6241820755) (lf 122609103093796) (lf 6241820755) (lf 6241820755)) (node (lf 8389615675) (lf 990868890009763852) (lf 8389615675) (lf 8389615675))) (node (node (lf 13624500363) (lf 819734300642705424) (lf 1062970465587101788) (lf 13624500363)) (node (lf 1369155862660497424) (lf 1116998268757835840) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 68725718605909) (lf 14966128688) (lf 68725718605909) (lf 68725718605909)) (node (lf 1157563659344281792) (lf 7748434233061047418900) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 12013707411) (lf 85767007469592) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372998013082) (lf 14966227007) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7047274567) (lf 1004423676470984774) (lf 7047274567) (lf 7047274567)) (node (lf 3309875) (lf 882806686598234148) (lf 3309875) (lf 3309875))) (node (node (lf 33537050976269) (lf 1134999475544096796) (lf 33537050976269) (lf 33537050976269)) (node (lf 13289160840) (lf 990868890211549196) (lf 13289160840) (lf 13289160840)) (node (lf 62129856946225) (lf 666607518621007880) (lf 62129856946225) (lf 62129856946225)) (node (lf 3539291) (lf 107756703416368) (lf 3539291) (lf 3539291)))) (node (node (node (lf 882786900221427845) (lf 107214598897718) (lf 108858631045180) (lf 882786900221427845)) (node (lf 8486322024707362447522) (lf 864786791067549742) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 64327672045637) (lf 105014500917286) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329366077) (lf 828739304229896204) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 702640716170477700) (lf 11275468816) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12349489300) (lf 954876376337989708) (lf 12349489300) (lf 12349489300)) (node (lf 1135028616763703452) (lf 105015306780722) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3244301) (lf 1062930883168141332) (lf 3244301) (lf 3244301))) (node (node (lf 10182981046450943836164) (lf 95662612267032) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564847) (lf 1004400582565707784) (lf 1564847) (lf 1564847)) (node (lf 1925227) (lf 122609103339594) (lf 1925227) (lf 1925227)) (node (lf 3408193) (lf 990899676335603748) (lf 3408193) (lf 3408193))) (node (node (lf 121506572181645) (lf 7822284264148849655836) (lf 121506572181645) (lf 121506572181645)) (node (lf 1053962173196812426) (lf 1004396185324437524) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255332403) (lf 909801896485978120) (lf 8255332403) (lf 8255332403)) (node (lf 3342697) (lf 990900775847247920) (lf 3342697) (lf 3342697)))) (node (node (node (lf 7305658333200028598407) (lf 1135007172595253302) (lf 7748542345840383574084) (lf 7305658333200028598407)) (node (lf 15772016811) (lf 9298239972726016966702) (lf 15772016811) (lf 15772016811)) (node (lf 103367511432038389123694614) (lf 1004423674323501094) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1007727) (lf 7748542315054057996300) (lf 1007727) (lf 1007727))) (node (node (lf 13892968591) (lf 837748700628860944) (lf 13892968591) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 1117024657037197388) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942115) (lf 12818645052) (lf 942115) (lf 942115)) (node (lf 3375389) (lf 990873288862040084) (lf 3375389) (lf 3375389))) (node (node (lf 14429642899) (lf 963875879145439256) (lf 14429642899) (lf 14429642899)) (node (lf 680003) (lf 990866691188293640) (lf 680003) (lf 680003)) (node (lf 9224444023324234301610) (lf 120959097700444) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293511) (lf 7785480228) (lf 3293511) (lf 3293511))) (node (node (lf 1269903) (lf 131951865233436) (lf 1269903) (lf 1269903)) (node (lf 13893198023) (lf 1004413777510744084) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 828737105206640648) (lf 2023543) (lf 2023543)) (node (lf 3252619) (lf 882803388063383602) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 10939924496) (lf 101162049568824) (lf 1204357)) (node (lf 319523) (lf 954868685393788992) (lf 319523) (lf 319523)) (node (lf 118211795902611) (lf 105015708942372) (lf 118211795902611) (lf 118211795902611)) (node (lf 66528306077753) (lf 1062924286098735112) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5033271307) (lf 14631329882) (lf 1062958370959196230) (lf 5033271307)) (node (lf 131403384971431) (lf 963872580610654266) (lf 131403384971431) (lf 131403384971431)) (node (lf 104575551798932480008470554) (lf 12818284592) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8658067577) (lf 747678908983590932) (lf 8658067577) (lf 8658067577))) (node (node (lf 10805715081) (lf 117657408552976) (lf 10805715081) (lf 10805715081)) (node (lf 1531963) (lf 131955757547606) (lf 1531963) (lf 1531963)) (node (lf 7852597349) (lf 1062972120760156228) (lf 7852597349) (lf 7852597349)) (node (lf 3244331) (lf 120952453464100) (lf 3244331) (lf 3244331))) (node (node (lf 12550643867) (lf 14362001432) (lf 12550643867) (lf 12550643867)) (node (lf 14430101703) (lf 105012756086796) (lf 14430101703) (lf 14430101703)) (node (lf 16175194347) (lf 630578717843881992) (lf 16175194347) (lf 16175194347)) (node (lf 3539287) (lf 909824986230177840) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1409392645) (lf 878301993364799516) (lf 990893080876646456) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 16107503728) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 51132995625029) (lf 120959097602084) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980599003) (lf 765688909446594572) (lf 16980599003) (lf 16980599003))) (node (node (lf 42332338626571) (lf 963849490866044944) (lf 42332338626571) (lf 42332338626571)) (node (lf 11289920813158002606098) (lf 116561118134336) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725718556749) (lf 882810542271004722) (lf 68725718556749) (lf 68725718556749)) (node (lf 3285391) (lf 7231952420594004721684) (lf 3285391) (lf 3285391))) (node (node (lf 12013756563) (lf 1134992876326060056) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860061) (lf 860268901815189512) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911047) (lf 1062958376529264710) (lf 16040911047) (lf 16040911047)) (node (lf 3473719) (lf 101162049536036) (lf 3473719) (lf 3473719))) (node (node (lf 85835946946058649289785356) (lf 7822203199355556839452) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 43435877294091) (lf 76972794044428) (lf 43435877294091) (lf 43435877294091)) (node (lf 13577312605488510992432) (lf 828737101985251336) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3342685) (lf 6979813424) (lf 3342685) (lf 3342685)))) (node (node (node (lf 2617368583) (lf 119858043052122) (lf 1062960569982206012) (lf 2617368583)) (node (lf 101716168335497) (lf 9298023799943902789678) (lf 101716168335497) (lf 101716168335497)) (node (lf 121510330785989) (lf 1004403883113906214) (lf 121510330785989) (lf 121510330785989)) (node (lf 114852675792889672658419772) (lf 945832893065166860) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3154255887) (lf 6715398548333900709904) (lf 3154255887) (lf 3154255887)) (node (lf 65424633258007) (lf 14227767372) (lf 65424633258007) (lf 65424633258007)) (node (lf 1826911) (lf 1004410481391730744) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 882786897804951572) (lf 3457297) (lf 3457297))) (node (node (lf 14295408787) (lf 11677319192) (lf 14295408787) (lf 14295408787)) (node (lf 96718788228421268288241696) (lf 882780300131205128) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8255266891) (lf 111058459811914) (lf 8255266891) (lf 8255266891)) (node (lf 3522881) (lf 108858631045156) (lf 3522881) (lf 3522881))) (node (node (lf 990878240020267148) (lf 927827290380402716) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 42336231399437) (lf 860285395295158292) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846315731) (lf 1062924286098276360) (lf 16846315731) (lf 16846315731)) (node (lf 3342701) (lf 990902974870536240) (lf 3342701) (lf 3342701)))) (node (node (node (lf 9739988966106397196292) (lf 12483584058) (lf 909834884653596740) (lf 9739988966106397196292)) (node (lf 129205167055019) (lf 864791189114060854) (lf 129205167055019) (lf 129205167055019)) (node (lf 1108007568553951430) (lf 105014501474342) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105595) (lf 8707809035685718540300) (lf 2105595) (lf 2105595))) (node (node (lf 26939175854093) (lf 105562780467216) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076653868811560468630) (lf 9150548944137946316878) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990885) (lf 1004411581708681284) (lf 1990885) (lf 1990885)) (node (lf 3408159) (lf 81371645935636) (lf 3408159) (lf 3408159))) (node (node (lf 963870385950048390) (lf 1116998268757737496) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1728707) (lf 74773770788872) (lf 1728707) (lf 1728707)) (node (lf 68726792478797) (lf 1062970465587028060) (lf 68726792478797) (lf 68726792478797)) (node (lf 3244363) (lf 882796790993518630) (lf 3244363) (lf 3244363))) (node (node (lf 1564823) (lf 837765199477293102) (lf 1564823) (lf 1564823)) (node (lf 16040714383) (lf 990873288258060308) (lf 16040714383) (lf 16040714383)) (node (lf 16712130803) (lf 909801896486076424) (lf 16712130803) (lf 16712130803)) (node (lf 3375485) (lf 882803390479368242) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204359) (lf 1134996725959720976) (lf 7748515317645549535288) (lf 1204359)) (node (lf 1400995) (lf 1116998271979421760) (lf 1400995) (lf 1400995)) (node (lf 133605092909203) (lf 107764957872164) (lf 133605092909203) (lf 133605092909203)) (node (lf 17181909238) (lf 666609714691473420) (lf 17181909238) (lf 17181909238))) (node (node (lf 9597722763) (lf 16644333688) (lf 990902975675990090) (lf 9597722763)) (node (lf 1071961176664227982) (lf 131953878499386) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003542139091) (lf 108864469516336) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658034753) (lf 882786895388868628) (lf 8658034753) (lf 8658034753))) (node (node (lf 1812111379) (lf 136349106503696) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124558541550665770) (lf 138553095848026) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7315693637) (lf 909835989198389318) (lf 7315693637) (lf 7315693637)) (node (lf 3457327) (lf 97860561813540) (lf 3457327) (lf 3457327))) (node (node (lf 12550627467) (lf 16107044888) (lf 12550627467) (lf 12550627467)) (node (lf 14430036103) (lf 1004410478438940684) (lf 14430036103) (lf 14430036103)) (node (lf 16040943823) (lf 666607514057605128) (lf 16040943823) (lf 16040943823)) (node (lf 3277145) (lf 101159096746032) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630683653) (lf 927831143905607708) (lf 909834881834975292) (lf 4630683653)) (node (lf 127005338443943) (lf 1135039058768003184) (lf 127005338443943) (lf 127005338443943)) (node (lf 46734814781461) (lf 6980100132) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846250203) (lf 891789696731316236) (lf 16846250203) (lf 16846250203))) (node (node (lf 9887797105876965343236) (lf 7084252365015470014480) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16308953267) (lf 117660629778496) (lf 16308953267) (lf 16308953267)) (node (lf 12839492372788973043788) (lf 1004411580500721714) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3350935) (lf 8707691946493453205524) (lf 3350935) (lf 3350935))) (node (node (lf 1220629) (lf 105564391079960) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 74773166325768) (lf 1564735) (lf 1564735)) (node (lf 15503777959) (lf 108859436556358) (lf 15503777959) (lf 15503777959)) (node (lf 3391803) (lf 108856349261860) (lf 3391803) (lf 3391803))) (node (node (lf 85837127663780156267462668) (lf 7084369465202851627036) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 99739700883462732043010058) (lf 76973599350796) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194349) (lf 74773770305544) (lf 16175194349) (lf 16175194349)) (node (lf 3195235) (lf 909834881834975280) (lf 3195235) (lf 3195235)))) (node (node (node (lf 10134560903) (lf 138549740724348) (lf 1062970465587003452) (lf 10134560903)) (node (lf 101166412513416) (lf 116559910174766) (lf 101166412513416) (lf 101166412513416)) (node (lf 120960574963908) (lf 1004410480183771174) (lf 120960574963908) (lf 120960574963908)) (node (lf 141304224653533) (lf 7748515293456293724172) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5301985295) (lf 9297942718657935556624) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 1080981565829988428) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827035) (lf 122607895380024) (lf 1827035) (lf 1827035)) (node (lf 3178773) (lf 891794097865015316) (lf 3178773) (lf 3178773))) (node (node (lf 14295408773) (lf 1080963973643681816) (lf 14295408773) (lf 14295408773)) (node (lf 140750441922744) (lf 1004411577682149384) (lf 140750441922744) (lf 140750441922744)) (node (lf 16846266603) (lf 115455701016658) (lf 16846266603) (lf 16846266603)) (node (lf 3227973) (lf 1062960569982205988) (lf 3227973) (lf 3227973))) (node (node (lf 221199) (lf 1116978477548535836) (lf 221199) (lf 221199)) (node (lf 59929625468997) (lf 1004403881905946644) (lf 59929625468997) (lf 59929625468997)) (node (lf 66528306159701) (lf 7453286321284087955464) (lf 66528306159701) (lf 66528306159701)) (node (lf 3482023) (lf 115455700910128) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188963496839159814) (lf 105558217089088) (lf 945863681672626244) (lf 1188963496839159814)) (node (lf 1933482) (lf 12214435894) (lf 1933482) (lf 1933482)) (node (lf 9076798001593970114710) (lf 882810541734133802) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105535) (lf 1062926485121990668) (lf 2105535) (lf 2105535))) (node (node (lf 26940249612297) (lf 954842291477512208) (lf 26940249612297) (lf 26940249612297)) (node (lf 66524279136281) (lf 8855401042256591503444) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990887) (lf 945863686705791044) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 91263491948580) (lf 3522847) (lf 3522847))) (node (node (lf 1677893641) (lf 119852807847960) (lf 1677893641) (lf 1677893641)) (node (lf 11953940565910645915652) (lf 1062972116733624328) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788191944845590604) (lf 122610311397468) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3490125) (lf 801732000922091558) (lf 3490125) (lf 3490125))) (node (node (lf 1318945) (lf 11678318638) (lf 1318945) (lf 1318945)) (node (lf 16174932113) (lf 122605479460884) (lf 16174932113) (lf 16174932113)) (node (lf 16577880279) (lf 74774575808520) (lf 16577880279) (lf 16577880279)) (node (lf 3506557) (lf 8117459203021131530290) (lf 3506557) (lf 3506557)))))))
set_option maxRecDepth 524288 in
private def p28734 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11741c3431d86860c72190c34306410c8e1a183228933136424c446f89b611ba1dfc36d077d0f0e1b683c2877b0db41de441186de10428d2c371234946461a59190a1c3137c870436186920d828b8c21d22e1386e1b88e1aa2ff087c8bf5169869645a28bdc37722f5448e29f9122a2a7156c8a9512186ea4482894c5db2251446e1ba911aa343148487f511f86ea447a888c36b222143ce02590f2a1c70d3c87150db8696436a14dc34f05350a861a782a087f3138c1fc44a389be128a1c3c371070d0f461ba83d087970dd41e543c986ea0f22178c34d05e10bd61a682f485ef0d3417b433186960cc2195c34b06550ca61a5832884a70874129424f843a093a12ac21d04a910ae1bb842a884b0ddc212424d843a093223fc4e108fd11f6270847c88f7138423d42ef869a0bba179c34d05e5431607390c4858f08841634279843e09e21d2c37307490f361ba83cc879f0dd41e7442986ee10a223bc4e108ed11e6270847886bf0d241af435d86920d72255c4df0955129e26f84a6894b137c25244a989be12a2860c375218145f61b991a088470ddc211450f8a1e45f28dec20f228943b627090eca1ef0d3487b47f18fc617a2375c7f10dd546ee25081fc8def1bdc0f051b9807e0dfa8a5d14b06fd1cd63f88734a36f01940fe51ada35a17a28dac59d0b8546ce0cb81d0a36317a48d7c37f235b1d8c3f551ab824228228d4c20f06c5469e37287eaa34b14a41c351a380c201b41d751a180da14fc1d24633844218e431982c6a33f03ac073802a86ff0da41bf519d9d4a3ed40d78e42a33710cc22684491da5466631b84c70cc9109e1bb8426a32f0d3c07290e2a32b110483c519383761bce3ac86f2a32318e4195518f890e12044cb518d8b32165c288493ba31a24fc17e893aa31b0c0417f8a02a31701840228090a3133b6c21a907ea30f3bcc842843f215128261b4803f029a452c1bf44278bb6109a4a4ca09129146161bb837108c9460e0ca80c703a146062708603073a11f2213c13b084d45fe1ba856d0a2145f6280802104a50cb61a5832c9413287c17d8a08a2f704c42145179803600840485177808a05848bac01f012145ce0cf832ea2e30184129442389be1384211516f8a7a14e4349516d84d60caa15bc21b056d29561538a54a2d70ddc0988426a2d318e419643618d4e0d828b3c377084d459629780550a9201f48b1c7cd0d931ee436450bf8d1a1a2c85f516181ae0a42197c34b065d457e1a58639065d0a7e1a7829ea2bb0d24107835ca2b714642a44e7b853639ce2d285a10a2139c610c809504d139961d783f5074939867388e651cc20f5473d4e659ce239cc1e98e64a2b314641bf4e7387b239c67398e7107be39728abc3db07ae420a8aac03b22a1454e10c809d04d1454628f83808ec71ee43b1514f824600f422090ef229b43a40a646e58f721b928a5c7650dcf1d2c373514989fa13fc32247f78a7e1fda8a3c593068e0a9c06b828ea28b1a9c1b151438d360d5a8a0c21106c519a606580c70cd20194015513f8a3a44f60198226a2771474327857ea2731c5438051378b9a1134090814d056e1ca436f51358c6a1a8c349513386e6138c27083a4a26306140bf8eb6a25f05fc226814ca25b027413347298fe61ca2895cf530a3a3d52894c13b08550b761a282dca24f1b0c3ae5125806a0df2891c2e30fed448605283ca8e3b201438e46358c6a18cc2884251843a094288fc0a507991fde10e87f686cb0d241b2511d831a126a88dc0a5079d44662638666a22f0d2c32085970d25445607281d9842204620ebc1d703c60762889c4550242053a888c53500b60e4a887c227221b01ec885c7030d871fd436151098226033a269c64709a508a610a8701045118a6202845e8c4b18a433c8624a20f1f4c38251058c9a0f942bf51038d661d6a880c64d08a617aa87fc215007208aa87ec5510af943ee3af87d38fde1f4a87cc64f0bd543de303817505e51dce3b987f30eb543d63b987f30e0143ce28584f7070d43c62208123029d43be292822aa1db181c0ba847aa1d7053c874c7070dc71f6437150e78ee61fcc36650e583ce079414f868905e9438e2ce829ea1c318dc25350df86ea15b405783cca1b7190419550b7825a04ac0fe470da1b61c3214ec34f05391f6e27185a707f119a60e181c9018e07f409587da8ccf199c33b86688fb70874067802b0386072485b471380d600aa35fc6bf0e251dbe3dc876e8b7719d42dd8803100a1f6a3b3c7f30ee51ace3598766a1bb1d9c86dc7f30f891df63ef877c8e2b1fcc38a46bb8ede152435d87cca1b31da43ba479187b23f0a35bc6b70f21435e003800121ab14bc1c847c78a921ad635a87c6a1a7152427585e28ed31ad43b450d18c2a3922867c6150a911c3e38787f50e5543362bf87730fe61f4214cc34f0531432e3f9870c8e2f1fbc38b46d78fbe1b5a864c16f02e600aa863c17102da00aa1b1c34906c5041e06b82a3020d1fde036825286b31cf440287f681130d041ac40838106022401550c58cfe19ec136829ca18707940f681d4a18306540cc83cea17f07140e581fca17b0874010850104a9089e10a8226a17719fc33b8197065942e603290b780d207f246ec2a50552237270dc04b070d364e85b8d93005e00cc70d4d93a16e367c01c8d92a16f00c401b803d1b29) (ReplayFast.packedGroup 6 0x4a7651d929d12894a7e25e8800a53b26b45078201100212f4512529b84220d7294cc52706fd4a5e18786ab06c9200619b8800a52b0c0c1ae5293a18e00ac15e82f2a5230a7c947c67b06c54a360cd928b85820cb2944d0c908f94a1e108830d06b944562428b1aa143445404790a0a16b0bfc0b285f305bd40e694390390c3242d2943c6150c3a40ea57ec485090e2bf2942c3430c5e16443de527b82ea11fa850d11522821ab4072867b053e084493d914504de0d74181917109e6162c14150719cc2439483883e3214104e609c813503f94a0e2098476a50305740e8527f82ca059c53e527d95d626042438ad6a4f70a7414c867b0b4a0d94186830322e149e60cb832ea4ef0ea412e525d82d6497293ac3230e7e1d3a939c20b228e1a8438e874d06b549c6135832ea4df05ac2fa81e10e720b72936c0eb048e0a7a935c41308f508e60298238a4bf169c92f52698c5a196a92dc2a70b7127c692d81ba85df27c425e8aea82db05b4177526782ea11f2932c73b0ce9498e8cf829e894b0ddc1ba84a4a4c316342de525f81de0a7a92ec5f505b91e2e37a878aa4a70c241b286790cf6494a379c6f30379496e37887429003062c317880103794966136829ca4af0d0c39e86bd0642058c15882f2a4ab1ad4278524f84760a6c14c8689249d494e11d9251853e493e0fa82f4a49b104c87651cb81de472a925c0bf24931b4c3b252478d6a1d72922c04b2349490e02291c1005549068e08090a47f068c19651cfa39e0fb291ec089037a1bc43aa523ba4020dfa907d20f04d60d8c0f181e7241948e634191e6a46f1ab48a0523584c648260c59208832b064c0ca802aa46715c41415209866e48228a2c211228948c60cc81d4a45f1e9c3c2522d832e457a721c69b066a47aa720ce431c7a0f4c720522b8bfe1a4a914c3b3244f16541f652258baa1a4a911c20f24431ab41b1521f8a92487635a8702a437486c1f083db1f7d486e7e183d71fad15ae2b58278a4331904197521781ae164c8b6521584d6479c0f7915ea427062c19981bca39f473c082521181ae0a8c082520f84d619dc33d832f03de479a906d1e70d060cba905c18b241318bc191520784760bd40fa90e28b7b03440ef85bca40b08b412e520383be47aa900c70b0ec947fe38e86d4a3fb18c41d9849aa3f7431c17a51f98c8612aa8fbc22d05bd47d62c28510a3e70324062802aa3e312ac254841309a947be15180d723d547b602480cea3d702248ea8104a3cb164c15291e4a3d303948f3c26b053947968ec91e38fc216e23ffc5790d3212f40c6862d0766196c3ff849a9003196c379c6f3100147860c886310645477e0308250a3bb066425447ff8e961ffa147c71d051d476e344847c8b7b0c8c131829c8b6f16f433585b6a3b308148ebc6a10111475636c8754a3a7039414e51d18c6e12a23f0c7570fc1473e3c186d4a39b167414e51cb8b4e0a728e4c6b70ec1471e31684988b6b16442da51c58ec61bea8e1c20f06c9470602e805f03f946260f087c0a2db04142dc86db0fc1458600e8090a2b3148c8d851578c5a1fe28aacf0f0a463c728a8c0e70531453e01f91b0a287167414d513784c60c8a334c0490cd144be2918228a1a7145c8694e7b869e39ea896c21b226d4496019910ea23b466c8c45113806244ba880c51d2201441629290f8a1df147488250e587ba455a86ac3e322a9252601a915892770d1c8b0480d869e45b2405c93b129120261a09142900f08548a7480586d24542401c36922491fee2ad912c8ff3136488e47f583d243923f9c36b21a91fbe01e90ee8fbf149411347bb807e444a3dcc5f90c3d1eb635186648eb3146c1134223842a088a1adc34106b50a3e1a3828e84d3086413442678432099a1e2c36d0789041e1058106871b0dac1c6439386d60e4a16fc34505bd08e610b8238846b085c11a4237842e08da119c21704650a461a3829087830db41e042e1868a0b8216dc34505b50b661a282d8863f0d0c18f4293868e0a4a112c2150449099610c82648573086c15c42b584360ad21abc34106ad0d561a0835486fb0da41be437b86d20dea1c0c3690701103e1b7840e871f0dac1c7439186d60e421cac36b0729102e1b7840a881b0dbc206449789b2125a24dc4d909350fb626e83ec8deb1d6437a47578eb21d5a3a2c7590e891cee3ac873a8e471d6439146db8eb21b6a0f0c7bb03c11bc63dd86f08eff1eec3bf47898f761e223a5c7bb0f591b663dd86d88ddb1eec37640118e960042393c74b0e4d1c2e3a5870a8da71d2c36946cb8e961b2a35cc7b90d711e863dc87a08da31ee436847938f721e4a3eec7df0fb91e1e3ef87868e3f1f7c38f41298ff604a23f4c7fb0ff11e9e3fd87a68e7f1fec39f47bd900a1ef235ec8050d791e9640287a48f0720143c1473d900a1cf2398c8050e611f663ec87e88f6b1f643da479f8fb21e7a3a4c7d90e911ece3f787b28eef1fbc3bb47258fde1c92367c7ef0d9d1e6e3fa879a8dff1fcc37f46b18fe61ac23c6c7f30f1919d640686748f87201c33a47c1901619d23dfc8090ce91ef6401867489e31efc27846ff8f7a13c237ec7c309e11bee3e084f083c31bf40f046f98df6078237ac6ff03c11b7637c81e08d7b1bd40f041298dba04a2008c6bd00211ae635c80108d631ac4008422b842a147411551bf809a)) (q (ReplayFast.packedGroup 6 0x2e601b8d3102fe02e403e84e522152e662968b99017234c25e6c61f062902e60bf805506d600dc216807d0d821acc1c9846b1aba4ba405c8cc8973313fc01b842d17322f343848758979b015401b86c9175705fc03e4b9986960d340bf8b99197a0b1c08d92d0973304849684b618b9a2ca205cc215024202e43ac82270a4a361a05cc7010e121ac437280b9029d02de62881f706960d34346834f070e004c00a8017005a0134023804b04aa13f427f852d04f22d841e683cf07d60ff4249847d22ce02dc5c38bab17422cc40bf846b086a263205bc68d03ee11f48b3834b069a0b1c62c836b016e2fec59b8bc3179a2f5c5f8851b00aa085404a81270d72089a05bc36b22ce02dc04a8b9918b62cf205bc36b22ce2d1c6468b9908d610d405b890c98b70dac04a822317321c045b386b308d60e3262ccd3117ce309465e8d250a3604842e88435044e10445cac7930e112d861a5834d058e07dc3468b9516c20db404b8c5918b62e646988c85184a32f428d82190ab6089c23e870122ce1bfc2e88d2498b70db41a5834d058e07dc3468b3d168e2dd45a682150ab6146c23e822722ce1c045f68b6698b30db41a5834d058e07dc3468bfb17862f345eb851b042a156c23e822722ce1c045f88bed8ba21bfa5ccc05506960d341638b99181a304c10c81210d6205fc360807c973301541a5834d058e08545cc86b30d620e4c0918121174f11a48b38cc297331c049564b6197da347c6448b61185633041b58219012a015409086b925592e565da8b8717422e645d38b3117162e541b5821b0242015404e87590d731ae43844c51869a0d3c626c53f00da0952604cc090c3a18646c34c0999ba18546714b91807a05f49684b43869a0d3c1e483cb09fa007412a4b018ac2446a144c28918b631dc9718c0918e2146c5808c6d088a18542f487ed0e162e4401983ad16852f2600e80ce97231d646044289960231b41448bc918121a1c1a581f1069e010497a83df07c20f4c6398b9118ca158402480a5223609e42538c4d25d2314496f87070e92318406781a718b20c6419d865118ed31866048b0118da4bd41e98c6507c22e441ef8c730ac2010496f87090d92447c1f78c6101e6044c5a1805500f54bd65808c6d25ea113c63b52f598124806020852724012c065808c7098d3061403e4c4f87de437a580cc4f18d20a245e48c0903ee19fc346847b25ea316c22e8c770c3e0e9c30a843318c211ac58052f58a36010421892efa476089a627cc090a360a245e48c4f237e316c02082270e121d8c97752f18a5e0e32627c28917921164604851b09ee45ac6278c5b0082089c38487631812010428d92ef86fe112463b4c4f83ee1a341d3847c8513313c14452d7893a446a937c09701810a26977926f0e0e1f64604803d0e121b940a792d718ee0a2497185eb0672316296bcc090a3631c2937d2ad181131560c0814c85130a2462c4c4f889a31da594c615089a17a2144cc77181231c428d8c55007a089c38387d90e121b94380878d25de04fc594834b067e0d341a7834925c60b4c16882f905624ba463490f10882103c0d781a9035a17ac8828b91066e31cc5388a4704f649bc6268289189d31566388c770c2a3024638851b25ae089438387d90e121b445e48c55062231dc97182c918a231641a5834f06922a542f285e906320cdc327842d189a274c639856304f605648d282791722316c04980af007203041eb8c64a5af2f2462a8c7725c60b246288c59181231c428d834b069e0d24978822525ae282c384870706321b443ec8c4d0bca17a42b1827b066e10b413c8b91002a024c0578039234a030463283d718b54bce38387d90bc94bc630a8c76929b0d341a7834914820bfc4a64c5598e2315433f868d069231dc310861704b6287a971c5cd25c63142977c123024231a49748c50a5db17a4975c485081d4ba61a5834d25cf04ec2ed82c6a5cb15842c552e386960d342e285cb058e04ec63452e18fa615ea96fc22318114b7656482ff14f54b5e6398c590d0e19fc1a492d718ed4b6e2e6812125b60adc39787290dca1f8c0a683010bd14b6e17e82fb25b305348d385e8a5af198c3278a20a5ab16c42be4e718aa639c2969c6cf0e094af629492bca5a305348748758a59f14bc966c05507254b2e01e814d21d2089a964c67f0d1a189a963c52f22b54b162e88127081d4b0e11392c18bd24afe3ec8706a57b011c1c352bb8cfe1a3430f52b9869a0d3c95bc0610499496e2c9925a8f7b0d0c31787bca56b1cc43a651eb8d42082c15491eaa4030dec9008226a567087c10e829aa563107c23f52258d52170a2ecc5d924494abe317865aa4b300ac8cf9258a55b00f411152ab853a0a7c137823f0a214aa606f9226a54f19e434485c2a54b00cc29292a380fa442e88582268e2707f409c8712a53b1a8c31140e181c2038c015528fa3aa0d6a850c18b153f18bc1904a878bea05ac16f46958422039434a928f05391a56108929721424514072821f04c6028c9439291045a48dc34a80cb0192483c1b1835d0cf20c0c28787f7253a2c8c59289ef153e267c9518a86a53b4a74593857915d54a7695289a3253a432488a52a58af2276c54c8a7f13024a8e19b920b216a4a8639a8740a53b4a844d14695a28a428405992870196483c10883630d2a4a72950c47d2229) (ReplayFast.packedGroup 6 0x4bc011852d09fa4ba42038c31178610fc01f837f0eba1ad42a385b1181d101e1b4821500821d6438087090e0616b435987630d6a49541bf837d0a8e2d9c2ba83cd16621bfc1f58407071933366288cb7197a304c66680410eb214bc38186b50a8e16c464a4ca78b5a089a5b6c2b116da34345d3cc3d174e329c5ba4d31814609e2653cc3d0082360411387090ec6200c1ea8d4b19ba09fa5dac4fd0a5a447c1f58390974f01046c0834d069e42f410e81f703e2018412a84fd044e1c243b1837d07be0f8c1ea8d6f176a352c02180a50226446c01580cf093a073c09e4b6d974e311c9688b6d1947344c64d85b118f732241124b6d98a201045b68b7b1a6e4ae412b8ce10eb21c0c35a8b978c3a4b1a5b6c04125a249545b38cdd16da154c63d85b119192db692a8b6717a217142e88b3096cf01049688ca2966301041a6834f172e2d9c11387090ec60df41bf83df07c610b45b68d3116612e5e02092d1069a0d3c030825509fa089c38487030ec61ad42a385b1194e0df41ef83e319524b5c5cb4bd180820da4968821b17a21bf2968cc51069a0d3c296852f04aa01845ad525587aa489e02082270e121d8c1be50fd87aa43f25d3cc51174d487e0208c51044e1c2438186c90ec61ad41bf921f0b62327a90fc34d069e151c2a6852d04aa0144243807c968f00d4297805507aa0df43ad87650eba1acc3658b46a39f0e4c6a1c48500f934c624e80a508520f3c00f84fd04a933be01a852f00aa1dbc3648763072601f4241837e8b5b00d4384876310060f8c1ea85ac972b14bc02a803317292fd60198bf48b5b14bc02a87010e121c0c35986c90d6a1fcc03e807b0a8e081c06c85b10b5a473a671c0330e021d6266ec34b069e330e2b680af04f1328e113870319461ad463ec5b10a8d2e9e68c8d3d188e01045d34bf597a21d925d3c52f00aa2e5611387010e121c0c35986c9168f1ad41c9807d090a152205bc28918a20d2c1a6834f016e13cc28984f509ee14a412a8051003a007c0308279058e2d1c1c18b951a7a361c6678c471b1a32441b5852f043600cc2a982270e021acc37f83930ba211a48b38d66972b0d2c1a682c7069e09e45ca8cbd1826332463e8ccd06d614bc10a80330aa6089c38086b30dfe0e4c2e58ba6972b0d2c1a682c703ee1a3410d85cd08fa459c5ca8cc317ea10cc6924cc38c2a0d2c1a782790a5e31dc2a48c0d19821f125cac5cd1a6230f46ae803308d610cc0938227172a103a660c52f06d61acc37f87f30ab6154c1f583cd1aa12d363808224968f2e045bd8b5b16ea2cf45a38b4d0aa60dac2978615042a173492a8548991b1d64644d21d0a8d31de297854918b31f3c5fdc70b18c12fd66988c25197a34f401985cd0c2a17a495f8758970f2e1c56e446f8c3e2baa05bc0b717ea11ba4c2c985122f245c5414bf58cfe1a345ebc61f170d2f463858758970f2bac2428980922f0bec17f8aae8f9713fc163446f816e1a341448c5103ee11f456e40b9a34e444a05bc289016e0eb405c842d122e11bc5c38b3716ea2e0429785170c2a15243e287cb0f1a1f645b08b4d25d22d9c23581230b96103a5b0c51716c12e1e1b580b7122e10b434381f100aa4aec5e88bfb170e301429785170c2a15243e286b30fe60e4c1f5846b17e24ba422b8bd717ea086c2e68c710dfe12a42a7911e97a30154216803102fe01f4361870318b200c402a817f00fa1b1c37181ab17a24ba46678121029931ce1c98c6d881e316e35b876c92c3146c3cbd21f0eb111be1448c5116b60a246288be702fe00c4698868d03ee11f4216867f069a0d2430f8d3d0a2e18544cd896112ee17d40b58c5b080a4ba42378cbd0f2e1cec96d8a8698b72f9c0bf8d3d1a4a201c6124917816e0eb42168c510d0e19fc0f8868d237e116c30f84a7122e316c6988d3d1a56349428b86150b9631b462887ed0e1631846124c718a2e15243e587d918db178c2588b1c98b707c434384a718b635742358d871ade19fc3468c5103ee11f4343866519de194458d4c5b80aa19fc346861f0a5e316c6b3846b07261dc43858c4718c300cc3ac4c5b8a5e145c30a85490f8a1acc3f9839307d611ac5a18d4307662c7248bc67f0d1a187c0fb847d122d31666c387df18792f4602a807d0d821acc29781ab072611ac6b34bcd8a36152435dc7cf0e16089205cc28901720eb405b845b0cfe1a3430f8c5103ee11f435d891796b62dd45c08b670c2a22b62358b188d7702cc62881f903d2046445680fd193e32b46538cb100aa14bc23585170c2a1aec1c948ad8cfe1a3430f8c5103ee11f4190c91f1172121448b40b9851202dc1448c5101722fec5f383ad166e00bc02a8bc317a2146c07e910e85c319fc1a6868d06922f320d5c5170c2a459205cc3ad051202e45ba8c5116b614bc01b8b3d0a36089c38186b50a9218545c040b9806e0a2421680b902fe316c02a807d0d821b1c38a86b30dc63164630811f023a0544059833f035606bc05d88ad18da0b843f98c3c85c3137406f859518ca1be439087390e861e1c14982e1244e19b4190915298db07e40f4834d023222ba632c4dd01be0782456c1f903d20d3c08c88ac98c300dc0a64c59806e316262dcc5118493166090807d0d8e1b8c0a64b99915e0bf445840b998a20d341a78b9904aa014405c817f006e01f436187030eb1))) (q (q (ReplayFast.packedGroup 6 0x2f446068c31087a172c39385e9129a303a393c7ed0e4e1f8c0248bd1181a02dc34381f10fce156c61580a51602129c0e780cf01e62f7460747e78e2a2f4460687e7016d1bee2828bd1181a4ba4618843d0b9602dc2a986fb001a306c32785eb0fc61c543f3cc2504cd1bee2828bd1181a154c9748c31087a172c60d864f0bd61bec3f387930fa61044628913a8df70da405b82170df614c461e4c5189260f5488d8c2a984b0a1c6074c01a19608da5f6c2ad17da148c60f4bed988e0ab615685270a4a34625dac43518a90ab65da82ad17da112c5a14bf5802e008c0674bf1a20a4afc1154bed8082089c384876325d22fc4218837e976b0ab45da8be097cf172c87c4bb5807a4ba467f82270e0e1f64380878d0246346422085cb25da201a156cb6d0a0a13dc1648bb51736334c02482250e021c1438a872517a231fc67380b7055a03cc64d8bdd850e0d4c15542ad99362f4463f8ce7016e085c33f828706a609fc3fd82ad19f216ac58080a50b1646640674bb5a5d22ed45a1494d816e0d4c143894c855b0a1c1564bd186960d3c6984bb5889210c46b346178c2e17a25d3c04124761d625d0c0410eb22d6e3848763166f112c1bf4b2b86960d3c2b18d30878712541e14949844a200e883857c8f9701ec8b185468e7714bc2a3461182460532306c34b069e15d22efc50504f116b6090812318264ba4618458f806a0dfc893807a8aeb0a0c13e856304f1101e0e7816085131b242bb40b7816e0a2415ac2b50a36146460f42b59a1a149c61e4289816e0a243e582b5080e34322acc7350db91516130880a880f010411387090ec60dfc2248d86867f13f42c542b5851202dc3e58215080e2cdc5d383690082089c38087090e061acc39486c90ec61ad42a28803129210b422a844f087a16b45ad915b0a8e183430885df0dfe163c15a8055239d0ad617c828918a20cfc595857517ce32141648559197a33ac33a83190e760ae415a812505bd2d6e628834d069e14b4297825517ce34ac0098051003e327c0b0807b01fa073c5d045ad98a216b42978d2525d20b322d6cc0922b515163e5834d069e16b4030854504aa13fc5bd45ad98a22d6c30a85ac974f089438186b50512314405b8cf3170314bc8674b7b96f60b4a5a1c04125dd2cde59b80b71a312cde1448c511a7a0a2405b87cb0082089c384876306fe112c14480b70f9616b42978041044e1c243b1837f0d921c043598b4317022cdc2a2861d17b92e065d3854517012e9e5c0834d069e018412a84ff16f70b345b6c34b069a2d1e09782c6968701542bb848307252cf615482a714a11f2e60f87cb187a2d0c59e8c51184a2db45a38c1696db31442a283ae96cf158488f4b3d987a1f343b18b6717861f1462386b318a2309429783690d0e07c41a6834f089225241bf837b167a000401d90d700c215141c98b8b04aa305c23484ff176a185c8b58c2b09560ecc5834b67807e0dfc22a8c4696873144612852f06d20d341a7842d16862cf4030854504aa305c5a387c50f9a1acc3b1837f000200ec5c58bb518562d9c01f8bc296cf0d341a7806104aa13fc85e821d069601140ab802b058e304c10d80a3181a156c37f85cd188d2d1e9638617188d2d0e2978055085a0da44a4875b0d660e4c3ae86b50eca1b2c01a8d43258d1f2e6288c25187a0d341a7860b259215141888b3d049a093c3e580350026007400f84fd09fe304c5a1842d06fe311c3b085cd0fb217a25a1c34b069e09e4606821b00aa14bc1b48b430eb61acc1c8839307d611a41e69167185630c42ad8bec96870da44a48803188e113c21e8455186e30c45e1842902c212740e78c2b07ae2e2a598c455235516b60208b47044d15de02a807c82fb00f40be92a28aeb09ec66e8ba107ae347a2a2c2572571101e2038c510aea33cc6868c1f1a2614bc2a28b55006616b4113454598a233cc29792b904ae326c66985b10c2e089490e85448aeb101c62885770b9a2cc42ba8c251a6e487c6288d3724aa2f445b3855319ba32122bacb310aea31040208b4316f64ae412b8ce1044e185c5a3c7030d6a4b1a5a1c0410a5e173410d836900aa338c5fa86b30dfe0dfc1be8391089e10f41f583b51aea358c6a8849d168515d659885cd0aea2db459e852f04360da45a38c2b19ba30342a98cef0df52db6348867f0d1a0d3c1a492b904ae170c6078c170c4216c430b8a6d1592023c151892296630ac45d34577880e15dc61e8cc900824ba45b68d5c8aef0da46288b31184a32f469b821500824ba469285cb087a089c38087090e0e1d8c3ec8949100a17ac96885770dfd2cc666692e9166231046b1804116db10f49774b31a5d214bc1b4834b069a0d3c2ba8c310b9610f4598825509fa13fc1638023025e09e45e18c0d007e08642a991c506fd2cc61b4834b069a0d3c028801d003e01841638b3d0a0a252413c875b181a086466047cb86960d341a7824d049e007c3e54575808208542978369044e44bc38487030ec61ad41bf837d258e151c2ef85750dfd101e6288b6d1b0e101c0308d191a7a2e046238d8d006a329a203cccd069a0d3c12a852d080e328c60f45ad8e061ad42a385b11935101e1a5834d069e095427f82c7025e4ba46288b31080e309469285ad17cd2cc66208d63180216b60208759087e48ea203c34b069a0d3c12a84ff058e) (ReplayFast.packedGroup 6 0x15c5bc8035085a12644a18d4f07ae2ee41e98d731b16148c0fd84df08b2073c6b084d10b96191c1bf87610fb2178c242898880af1eec68884991286353c1eb8bb907a635cc8bd8d8509be138c089840312a61eec688921d085a362c29181fb165a138426b84df17fe11948c2803f080a44a41bf8ccb0eb61d943b087290fb2015a3ddc49909be138c9058bb92242353c56e8d8507b235cc8e287bb075a2de256ec4e30932137c9058bb92242353c92283ad16f22b743dd8d72a41707ec9058d4f07ba0f6c6c28d7324362ffc1d6817f16f1482e8d58d9b1b0a0f941d68d730f762de256ec1fb243a05fc24a8bff1a6a35823ddc1fb08ba1d160bf8bfe8b9f1ddc615449988de07ec270849888df19f4345846e8933121456e40578b9a1b9c29183690f7604842f585e9040206342e782b9056e12d424c833702ca1ea43d787350e8a1bd485a8057241548760fd867d0d16137c30f8b1d09c2137c2428b12a34f018c899498b88aa10f44c58bfe884b137c9228425099613346888647034e148c2f591a70f75486e29491bea4070f5c1c051cf8166435e0f581f309be435a212c4e109be10b422a84411a2235848d28017084934d622d90ea995f138426f84e307960f24011850508552f5e22e84cc9333137c27180af0ada0f424c5d0eb1ac107ee0fd8bd71332366c6a784e31315266665784df1332191c26581fb1a6a36124ccccaf03f626646c291cf240634d68bd8d1108ae358423583a71a69480e4cc86850cfa198c4c351cf933232bc8e2c4df09961a1433e8662a357137c27183cb0792005427a8386a2f7250c1ea8d4e9333366c6a784e322f6262e4cc83b3131545ee0fd8bd78cfa1a2c5eb515b8b2203648c4515389c2137c85e514d87c20e0289dd1a70bd544be0ae81d2995f19f465786850cc9337e17982f5057e090c2884caf9ae626644d184b11301266626f899c932b24cc4ce84b513451886342867d0cc907ee0fd8cdf0cfa13843458d8b0c4218644cd498989c2137c58984e315ea2b74890913a92a7073c2c384d09287137c27191211b362ee41f18d8483f713844a1868f0cfa07ec2e184e309c2262426f89951b3645320fdccaf09c21a3c0fd899922a62ee48978b7904ae0a7c4a982a5061a25ba8a9c4e309c2262426f8995224245364be913b8766353a897c0b303f613840f58071023203f445b5107805e03f4720d10b0101293e5278bb90a322f042248615220e39048d8510789c2137c2e285cb175a43e6098842a949f2ee45c4803f0a32112c1bf87650e16293c5c750eb89c2137c86650d783a21332866c131084942f61bb91289c870b5415b4b93974a45f45c94e4180822e3a6cdc4df09c615841e44d81897a02ec101869906720aa4901923c9adf190c0d1832e9ac70ce419b89629aa3486c72045cf8b9e18bc15c4d43843a096a69ec6a90c4d34de1bd8d2ba48e151a594c51716511e4e02d82368787025c1ed83c28e5f1e4c3974d258c2a122268fc1af21e1338631b84a2900f085422085cb0246201c67087ee99df43ac1134ceb8ac20f32670c7010e0e1e343ec92ec999b178c664c5790a85330610a87ee997b13f41284ca78ada0f3a651d21d044d327e27683c4990b025c1ee80be98cb132c0cc84d498ab132c26a8c51833212aa615c0970aa230aa623c7070fb22ca2620c52f00aa0e4261bc2e304a508e62988238986314bc2a44c2b87ba0f02612d14d2341305e1f1837c98271a0433c8662981b181c93d4bed812e15441ee90cd07812f7601c80331b352f46138819f065116b609382b90b5a089a5e1c49d22f52e2e020929896b70cdc2f5470f885a1cb22d6c7290e0108d62d68701044e139c27282b70e1e08d22d6d0cb0e5216b25a1c02304f129462938a4f8082089a3e0cc650f81292e020852716b6089a2a7c3d50aa215fa118c0b7042e0d2c1a78231045e1bf4358854f012609e2524c2ad05a11f5600682b88e5b149c5a14717855a307c5c58c1b1826291c5e18c470a4617342248717181a33745958bd1185631042a783d50c9e44ec2f587d90fa91c5e62384490a46012460d8687069619fc18c87170236049c618872d1492073c0ae86651539292660d83190d0e0d2c33f816108b21994550472d86960d243288c37039e11644e3833915211c5e18c85cd05721cbc39687290f261c5c3f185eb0c9e19446208c3722a630ac5808493093a10446184a47827e0b423a3c7290e8d25362b8827e8fcf1bbc0de4099a35e17aa02bc2170132015c008471b8416390a35fc6bf0ec916b611a84eb056d0ab61568c47055a4ba45f68b8b183e16b45b68bc306960d34163811b186210f42e586fb8df617a401f871b0ec20dfa38dc03f0dc61adc975814c8df700fc21e91ae8b5b4ba4618843d0b9614145e88c0d0df631042d6871b0bd61f8c3c684110926446c615809d0ab61f9a38dd2e9186210f42828bd1181a0b1428580b706960d3c60782871836194461b871b013a30ac580894d066a0ce452584c5136125361a5834f0692291c5288337098a26ca38dc0b7050e0da4110821706960d3c1a4871b148e0cdc4d981cf018e03345e1802b007e053c02886b10dbd1c6e05b828706a60cd419c8c1704ca0b2438d8bc30dca00fc0a7472786960d3c1a48a4f066a29222d6c6fb18824ba400685ad17860b2460b8c1b0a0a)) (q (ReplayFast.packedGroup 6 0x138c66c917d18ad1bf65fd86fc915b1c043ef47d189c2138c5c9479784ae45c2307c4e109c6183a3c5c6cb0ee11c8e02992a28ae711ac58a44d7949e2e7a269c113231511be0028b890ae6300c02b84d717ca2f1c0208c0709a6137c28d84e108de0dfc21e8bf30da70ddc89482d088df137c5808bef06da146c10a846f0eb61b4c37f44d7800a2e242b98c03180e134c26f8b0117de015c237867d0d164914216861f074e18545758beb18e2135c5fc46d38ab609ec5e74573800a2e2426f84e30ae62f1c10a8723180e134c02b846f0a360db427886b50da50f4626f84e3014a0f42391c5510aa62fbc4cc8bce8da711bc63e8bd28ae744845f744d389c2137c2e585cd07232fcc85e8bda871718542f140c38d664442060c5730a8502fe923837c800f014c8924005800a366c002899901660a02002c057071602fc00282150a3600e400387bb238a1c243b1842d08ba0dfc67e8d1707ba154404b861b09a610b422e8722800f030401c80570a361eec3848763000e186c1c88d451ab210f41bf40c180ae10b490d80390a3603041bf87650e161eea060c0390a360eec68e86150f2d00161c580bf018200ec3698004800f186c90d8d0300ae19f4345861f1a3a185421984231321001602b868f0cfa170c30d8c45186a030c28a803b000e001467e8c9d077615441ee92d50fa21bfc2e58d1c818700bc2708c11168216c41d48c2908d62c5a060c78b188a0e2c05f921b0182308c45680c3185d03061c580bf01821b4c456c3d7185d1fc6923837e8da7486c61140c1871602fc90d8c23185e0e2c02b86d30a2e025c06046d3817e0e2c02b868f0cfa1b4c2e1921b1ab2347404b851907ae03062c384df0996134421681a70702492406046d3871602fc3c58c451ab21b4c1eb80c28da7486c68e40c380ae146404b84e30186100c21680f324960e02061c0570a320e443b286d301851e2e2b880b305051c8e1b687010e121d8c9018d031a3a0eec2e586fe89a7137c38487050da21f4c060857f034e134a33ac53100a608da061c4df09c6133420181a701e6030a314c4e109c601540298d3b22fa31d230dc45921d5183e298852f0aaf302c8be8c2887230f5c1be40bf87162fbc1c8855717ca015c1eb8097017e185460340bf97ca00ec02b851906fa1d7435a87650da611bc27185430b56100c07980be8aaf02cc02b867d0d16301c86b861f0c2a135e22b895308d62fca1c8cbeb07220e9c5f243918716473c02b8bef07ae00ec28c846f085a0e043ae86b5219e301a1c5c38b17f20e445f7446f89c2138c298852f179645f45f5439187b6301c02b867d0d16187c30a8aea87170e2c1c884d70aae0f6c237455787160e4426b83db1a6a015c30a84df1ad6125457144d780ae35642aa861509ad155633e868b0c3d135e69a8d4509c20e9c4568d228813138427185310a5e319c8be8d2287871e2c1f643bb89c2138c298852f18be45f467b43918716015c33e868b0c3e0e4467e8d1d0c2a102462f83bb0a62085c30a84450a2e0db424a8d0309da262c2e283c28813347430a84450a2e0db427084df09c645f467b852f077612546818377225213b465d898b0b8a086c1e1c6ff0fe10eee26f8b1c87231a2c33e861f0716015c1c886150c5210221c8c057072214c429789428723015c01d8519088645343ad87671ab20f0c3ae86b50eca1b2c35983690d1619f430f868f09c2137c204861b0c1e18746728acf026213b427f84d706ee44a4286838919a2086c37f839118f2468c1d7804504ae49648ef439189be44441c884850776267226bcb2f2196015c26b89431a82085c37f855b0aaa155c33a872322660eac0288b850a8e01ec8a38236959f137c22f8d6b092a2c12314c51909d614c42978943159e113c3144acf807643ac21691ad2299250e27084e318f245f46a0440987c200ec28c836909c2137c2048d59088645343ad87670786250c1bb912919a2086c37f8ae71317138c1dd8afa9287137c22f8d6b092a2c1a276c4e109be43e21e1c4e109be13b42e283c321f235aa204c03b0a32113c8a687610fb21024314c45f16151026227851909c2137c098842b0b8a17a21c5c05709c2137c6a48d7f012e145c1c5842d1286102468486291ab60ddc8948cc70b9a18548d846299a92025c1c580571afe250c314840980ae35fc28b867d0d1634d46ad861f0c2a1d141b684e109be138c4a9846b1a5e45f41d48c6f16e2085c02985490f8a1ac42048b1c92a7138426f84e3162a2bdc1d98ae0928710b43a28001000600ec0178d0916e234d41d48d5b1a5e172c2358c7287170e2c01d802f1a120eb45b8438b9afe43ac6ad85cb00ae145c6a4809712a6250c4c48d09087a0f5c27084df09c62b4c56a8acf070210241dd838b0eb5262602691a492a743ac6ad8d7907ba35fc02b867d0d16187c219861515b5250e10a8c3a8e8b138427185310a5e0f06637917d1a5d0e2e3b3836d07821ac437f805107161d123ddc51b21fd1d1629691331a5d126626f84e322411096359878d081e103427583b30719108e58584e115f90e4602d85350721015e27084df1b1612643dd8d111286148c8bd8d4f1b0a0f4c1eb8d731772015c4c584cd0996069c0e7864717fe00fc0fd8d6106ee44a42118ccb0b8a10920fdc5cb227643c202bc1fb00ae2de43a287bb1a22) (ReplayFast.packedGroup 6 0x1a2420a85dca2f701240b0516386ee0dcc23b515184420ddc2ed851086130c24929823b0fe9453e186835ea29b0e941d75147843e0874622513b882a11da89cc51122531054876510b81e207f2850c47d214211da884cb4d21f348bc5bc431f8c5e0c7a316c62d0be92cbe05d8339165d43c617c8260a1d705d417b50d78476096a543c207119d1e2e02a92cf0f1601ea388c7110f2517d61a285f524ca2a1a86ac2bb05a12a3618082fb1519433e2648664a14305bc214505384760c1412d503f857645a27afc2bb22d207b417b4f5382ca0b72633c30d18cd01de88580769c8714bc4b04c6b98d61cea720d0b702ed370e1c1852a9b1700cc7204d85826e07f26b9ce171c1e0f746ce4d619c02370c705860f1b51356629a8394900b0f544024d4f8346066c2144d458066318402a910c9a83328c39d46bb8d761cea695c17505e9300660087009a530c341304d1fa5c21c123c9c5350f2534468528e7f07ae421a379c205067220220edc7a70e9d07060c686f324d106fe0df81db038133de341867b0cc533be22a920099b3105c0154cc7998e2c8a629cc531ebe3d4c1e98f68999701b41284c7b80d231ea386c5310cea1c342a34c758d3e082463a4cc7933e121c5844cbf875611f263ec06100be0bda3b7d1a304a51c46388876f222131ee173825298f30f741f64c75a16a4ad41ab4c738c323dba638ce8f02fe36fa605c3f121be302a637c1f5023131ae8b1807a98cf08441b24c638b4e100a62fc67b0d12187a62bc3f121bd133e21684ce98a7314c7a783d91e99314e1ea83df1eb5311e0cb832c988b039414c4c37852e16a2612c1e303de0462605c5a922a20f32601c20d03a12ffe1f8911e97e7173409082b897df34ac1be4beb841a04625eec2a70a8d19a610e8668929314844a445ad8ba216b25edc03918492f5e959925897a739cc9554bcf854e485a286c5ff0a192e9e28c8ba697971a848f24bb9841647ba5dac44916592b568c78ad4974300ec9014b938a3246e25c8c0371a3d153e28f854e97130aa49394b7981be48a25a6c19123f92d1610592109093149c424424182e20902444c04117b921f62ff92b090e30cdc850436986d243523fdc2190ff52126020837c907720ec438887d06662122438c335067220e241dc87111120cdc41d4b2f81b2082c40491d5020107ee22081fa965b148c1bf4b21893a0f3a286c50d0a164324015839f08f92c76303926685bb17cc16e4b1984d635ba58ac0a3013e0a72583c023002e04540e680ce960b06642534afb8d121a0c2ee918c95ef1a4434484e102e611f4573c06703f9090612082f495c30c1c188824e846f14c411b48a9840a082c10488a895bb2b741ef83d520a52b7682183d9207d2b564d084831631167e2cf851095a71a8c30f4acf889a112c68e4999840a484a4c5c2fd05f626820fdc03d03f51fbe35986ff076a31023e8c5cd056d1e5e23592c48e8b00f46774617a48a4712307c2150fde44e43fd45578ede1c221e8c3d10a071384271855687a30f444c580330a36089c4a1851b07761c0c35a90ce89a743a456d417d8a362e44005817c8933146c63d4409807a089a1e8c4090a02138427189430a2e12641e8917d0752317c30a844915aa302a24cc4e109be172c2e68a4f2252183a1e8cc29042a318c03089430a2e1024281850109fe13f41dd849909a6001423787d1008a13b41e88a4f1a460dbc37f855b190e028c015812f0c2e183a269cc29128600f428b8c47044d12663e285170776433a204d1a71852134c307851b042a454c527836f234e0eec3cb8c8708121f4424c8d230ab6250c2e586ff16991026269860f0812254c28d9153149e001401c87448f2f134c307851b22a6293c8d38c6300c208743cb800508de1f44022812f014600ac1b88cf70082089c3848763133210c41c049999332348c1e98d2f039e27b602180a322111e5e269860f22a6293c2048953007a146c3a2c2270e121b94342c1231769134e15884d30599185e10d89991a460db411287010dfe154413d8d3a89a7469c61484d30a360eb45d08cf689a7318c12b800508de134c3e84409a34e1022307c4e109c62b4a211d2bf044d0eee1dd852f0a62250c30a868b0cfa187c4d043bb8d1619f430f8acf0c2e14bc298852d08462b741dd813f02fe1e5c232898b07521026631825700c230da1ddc5310a5e2b74527868b0cfa187c56784231286185434284df000a11bc3e8860f02ba2b841dd845d09321d143328409092a2bac4f684bd16412b8630a84e509d62b5256ec52f0a62250c30a8acf09ca13ac27084df06ee44a43cb846f0c1e34d456a83ba8f2f14bc29889430c2a2b3c27284eb0bd21f8c39486170a5a05fc4c58add07760ea46318cbf0f2e04847214add8c2a1394275914e95b700f40a64acf8a5e14c44a1852f0a6210cc222844d149e1d1430d846e8c2f14bc2988adb149e185c21989428c2f14c42978adb149e254c567860f08de00143e884e509d6137c5d383bb093210244a186170fc61fb43c6870b044e000c20884950e8a073c5eb4adb959e183c23785310a5e254c30e84e509d634d48758943077610b456ac04123612b4e65f917d18a52b3e297853112a60604345867d0c4e18744d04a4f89c2138c635917d1a51185e27284eb0c2d262e27084e316be45f45a2495389c2)))) (q (q (q (ReplayFast.packedGroup 6 0x20b247dc8fb066a0ce44e548fb93ea0ccc55148f9a4ca361247ac56507e20f22478c6910d1e159c13c92ef014e07f2473ca61055223e2330c4c30cc12386730907121ca0f941f0907491af087c13e429391ea0a4c2df8282918705740eb481b8e7a48d238fc579255d1be629b85a88c5b206c46b45978d0619ec332868924060b0c95885dc852719ec37c91a912ea0a4c4b98a6d11710a4e4ba86f9019a031c33d91a90b2e0a4c1828b98852725d433d86f92352165c46188f50b36031c06686830b1a0a4c316827b0b0e161493c8a4505f21c7c04388e1231a00ac0a9888691c322041518860910f0b14168471f910e23dc485892111ce23c410484dd0be60cd43de874d162d18b614989750cf61be48d4859711ea166404380c7019a29bc47081e309f64a4c01545979032218c1518882852723d42df88f5158625d447a859b0df219ec8d488c30b2e16642c6871f0c5a247c14948878d3e221a149d11f0cf646a406386830b1a1a24964825d04fe008403292db00da4b5449188fb032e21941968dc30526295c23f491f81b2035c52e462d94f20a8c521429384ba08b413082f90526294c52e8a6b14ca298c34f84dd0c591c7e46d890b11ce037c149c25d04fe08b413190b505261c7c39b48c394aa247a3f3c043019d1be633d914f12ea230c47a859b01661a245648ac3167a1be417c8a45165e25cc5598aab158e2744549820709ba036425e818b066e18bc92b87e6965f0a8c18089568df32f249648ac300e2166c37c8b2f12e51be65e492c90086033c56180711592166c10380b3042648fc0b18b2f1566294c4e88a9309ba03641a3818b0df21b5c0804b2f854626e45358a59165e297259eca55118725d446188f50b0e09fc0518ac925a9230e4ba88f7123e22e4461892111520c0419c8b170eaa1bc446180b31592240c47884bd13312b265e486832592010c06780a301420cba537cb99060a1a44347827f043e4b540cb92930056470412e92551591244659e8911157122fe1048201117d298647c82a314dd24461518a6091eb244433d914e91b3236447a491192ea247246cc911054a23626c2c55d0b1523ee34886830d1e066425481cd03f9237e46f88fa9ab31574698c5890a212e666a1868904822916130825b00c248ea40dc81b05522912565cd8500552b26348868f25b646dc12a4ac38b0e33da53dc3971639295e09d84289037206c53d4a41a60a09fa492c2bb24520cb247ccacb054e295a470c68311c123a602d8d588e230a1c38848e1a56a249246bc8e111ae23a2475c8eb17320c0417f88e091d723e445d82fb11d5206e1538a409027206c1528812948b0a8c52248d7854a235a1d1c3a300dd2496491827e91bf237c15289249247087c69888650a21247648e892305524c2a48ed309123929b6151895694ab29a41518ac492472b0c1518a6691bb248c46e8ac9054629b246ec8dd14a9248e9838922a6170a9c529530991b60a9447b530791ba23e28d8c6892362167a96ec27f06c6028c0f192dca60b028c06753038262117a012c019004a033a980c39b00dd2f260098bc8a5ff054c0e84963821636148f94929925a0bf4494495992c60bf44ac4823904e0bf441148878d2e2b1a436c88705f621b24bac08f12e94bf615d8bd0a5f7098c13e52f99b0a0b4297bc2bf05993616348868f02663612058c27101614bd63508356a5df02ac96a4b178d3e0d5a4bac9750b7e2c5a976c9d115260cdc56342ef85de2c9a958c4cd08b20b42633c13102c12c8e341867b0986199258bc97513e315741fe92550b51267e59189f1133d25d6200867b12ea319c92349f1890a2c5a4bac3fd24ca47544f886910d061a3c33d868904ba08748b785110ace0a0406480c5251243244ba5247a4924ac42429246a5d714dc1d252e3854a29aa970d0cb0471106620c84aa93ab27342bc89d4883312a420c84d4a5bf038c03752dd8d060cb496a497580da087429b83730d221a3c34483fd0b5245f42b3847b0502043408a813923e5257e4af82fd12e92a3654692dca21b00cc8868222a5b701a491d52938d0609fc94592d48483090494952d58ace09e24f7c9ef13a14b4610680cb023131be0f28c6e82e3038c0b8806ea4cb13cc93252c984ba0984182923aa56b159c13f52b1933e25cc1528956a513458c94452ab8be218c293dc97304022742939c21f0501491e9238a629ccb399429b83aea4cf0cb413c52558a7209724f7d25513dd499627a85a8a4b31a6c5935255854a26e2929c4bd096a2b8a20dc6830d12142c2ee841b0055475628091d4a4771a44341868f0cf648ea925c565079949265918ac5054a29a2923cb17054a2afa91fc6910d1e48f6050809f03f948ee8b78254a45f0aec8b4922983da0bca90fd15108c933661bb8cd8a43b008c0b05217890a298a909c487156d484602f8176988f13743de48658586311a413c82705fe21922d0c68902ea168460683731ce60874905c22105ed16862d085a50d120ddc8a88e73043a0bda4f8c4ff0a0a16a2318c4dd169a18c44f847478e8e0cea901c2c3247d47f66308557259d47be20a847aa3cb078c1b151d58a0e16a28e7c39708ed471610e822105e127c63d387c290e321c419b818b13e146e6019910d18c146c61cb913a8b3f168c2cf51ad85860cb28d3c6910d1e42dc0b051a58d06) (ReplayFast.packedGroup 6 0x1ee2044c20b01110a462ca92a906aa0a42874d28f0209051e01e822721d2051a8ccc1e703de032c60192ff02b203828c7c4c90ccd45ce34186770b851c8633b86810c3d0d563c4872082a31a848f1835482970544001814aa2ab085402986b98d72088a635c0550b62145463549a9866a26a2632cc65180613520d8c1b1036a3a728a3c5290b1544ee0578cc3251600aa88ec9ab14420cdc50549c993924bb2128c29704a13d4e22a872c9a573f1472283d71fb12cde0188b3683f714940fd493584e245ca2b3c5671269332e293915498f7073c8ea48bf840e22fa5ffc5ff23dd2ed6353914e96470bfc7a94aa38bfe44ea4b1c0351769219631e886490fb181c69548278a7e332a389c56517fd1be60b7887c87eb0dcc38943c389ba0f0a1b0c3f51e0a1a0c33d86650b0e209c1fa86f921ca02141b086910d1e1a2416682d3025e486c0878113022e0eac13e8963101641c45918aa3233207140fe817708ee176c8504b238d221a3c3448c7b1646116423b8177248e07f4136826b0349258e37c8587104e43941b0911d12c62b0c51c511d8d0619ec33286f905a6486c2c3836112c641c67d68f0b1f423d66224872c9587186430e8fe8913f11345ed46f995861be2449c89f105212144494f55a40611242258eaa8df30fd437c8f0582260a0a61bc615186d36ee0558325026e06924e2c9c51ce51be68a286f892cf28e4519848512891be617c88270d122b4c18a86f912c71a2456983f5104e0eac58e924710b6451c07285a507ea022c042896312ce36a6136827c8df315c43448ad307ea0eac58e86f9133d364e33d86830cc9358688e919b089610c47764c7b808a469a128c06104a1129e0f684a693ef1ecc3af40c381861d6a4d3c9f7134e0ccc4fc45978b2e38a261bc523007e11548d785ec87eb10041fa4b2f81ca046257ec333153114e629c824e8df3163438c8aa314c216a62d0841b965e2b121fac41b05060fd42ae86830cf60b4c332921b0b521be2536d1b7143516a6341867b0cca12b41fa82cd21ca209c8a2841b0d1231bc2ae83fd04fa437c61285890b1a16941359151095611ec2d48b868b43168459e49fd857646424c6c48314650fd620d83f5050516a650d8a37147228ac5078a33146a0d0434e92aa87eb1a24569855d083609f41fe893511ae31bc2c49145104e26342d489fd07ea1a2423e92468b53451420d827d0aba0ff449a898d11ae162441389fd07ea16a429691450836263461282c91806364c41380f30d120c547af8a6d1b6637546ec8ab38c2a2582536d071221a2c2c78649fd862a0afc5368e72931b106c63788270d12463a49ac539186d0fd629b83f50b511ee62d091d68e332b5457e45a18fc22aca2cbcf3d07ae3d021b0c21106c1106e2008cf70836162406588270d0619ec34482d30cca486c31185a11269143e4fe8a17054a28ba20dc55d07fa09ec20d8c450b5219ec3dc893488371a44086868f022a209c29c8c7b03fa15741fe85a9050a08745ff827b0b12032c06280c9228a191c07986830cf61a24332841b0c160c1c28787f704a61444028801f0b8a165c0d284c3094249140b0847f0e3236a46dd872d1ac11c6688692290e3200d48ac8f591eca3a44235817f13191c667aa87191e0948a688e919b08623d9220dc55d07fa14e42d4821d0196168420d8247062925764ae8314a44f148c7b74f059e0a1fec7a65129824610fc5044d5985a62a8416649358d0619ec331827b188a24d42ae8665228a209c37c921b05a60b4418a82211ab11be61d783fd0df1356615f82bd1ab247cc29b81708e33179c3ec87189ccb0b4c4aec2e305a101de01980768b4314e453691a31cca043408a825304a225742d091290999455628f85191ed9370628d85210a4e421a128c53904a136ee6dd8d9f1b8200fc8ac4e118a622582705c03522b1380e8aa85250a4e3f226d5c58919ed36a67018da91b5610f46d84e039c06115421f8e109c07382c2208e02a42717342f552039f92113474f51d58092116463351bb8b9617aa8dbca37054a27fa8c7c2f706292c2e50d89ad0666283a57ecafd1615439633d86890c45433e2909124959708845655075807e11548ac507180aa014c7bc4a578bb6295a774c03d1b5139862908226904f209c67b4cdf866621e2530ca6124f524d61fe91d4925324a449a498b958a484c4b9495d8d221a3c8768175237524a6180892892170824414482d9316242c180895c9047208c4164b999dd210f476a49f190d22234422888b10f2225c2f984b30c61209e4f8882704fa0a5c047825c967b1a841ad4b2f957e12144b94afd95fa263a564c527244d0bf617e830112b5209e4f891470b4a023c06480c504f6311411e8a6d12cd208e4118301104d2ace35085b895471a0c33d90ce93e3161c04789f0954304bc0b04a938de206da544c66d064529d657e918f131d29be18291c519bd258e348868f23e604444b190b705a129b61b98371075d2986104820512652726530833506722722530caa1066627ca52ac13b08c9271613582c3232124d64e282fb1269291616382d093eb09ac13f49cb811e09624bac29704b1259e34186890056356416282d102621772491d26b09a1247e13592789217262c544486d92ce0bec53a4419833a106220dc0c501920dc41c38e7323e60b1420d482d90da)) (q (ReplayFast.packedGroup 6 0x2e6e2268de68ab305942ac8b229037080c05d8bce900312f440081bd0ae21bbc40d827e97230bec15285a0837b062c19b81bc838312d40e04a2191aa0aa45104b71850e19d25aac4e1245527e62c391b493ab176416349c589ee162a4decdab138926ee2338b2108c926ce2e5812325b126c60478260934b06640ae820d03a5077654689a4821301148eb41038206077408449a7888e1114755479187aa1e424a4c33323b2062c93a43138d560c4c1af48038d560c3c1af47d58d5a0d7a3c9c63d23591c9e10892968e3f1a6438f45d180a6163e28c858e8aff4a8416f42b7824e0ada27cc51b04490d4e2b083ce856b39040fe42b394ae0b32155c23524e50a86293851b2045099628c9226846f00e411392d3017908d628484fb0b1508ce28384f90b1508c610f82a0845f43b43fb4223963a209c43e41b5a31a170a0d7c1af04fe307c64d81b517360d3c1a58cc319f206bc68983dd0aa2085c2d88d0c842f148440191a0836b06bc689834f0696330c67c855106da02cc1568ce7183e292465b8521044a1c043858729036a085c1ec8d05039e27b45aa803318f633fc2e8822e842f326c0d78d130a42089438287d306960d244a4857f054a191c3298d05039e275419b8a8e836b307c67381af1a26148411287050fa60d3c1a58cc319f215440da87270afd06d605b8ce7016606bc6898a49069e0d2c6618cf9045a0d241ec8d05039e269c4f6825c835f339c64d834b069e08cc5b8856304f609e45cd8235183e00e45b882230e021c24381870b0dca1b4435a8237196e06bc10b81a7036a3414394834f0696330c67c836d243a116468c8cff0a4a1734117c12704620ada10bcc1f00720d3c1a58b71198633e404b80b7017a0a9c68682b50a62151a0d7c34f06962dc46618cf9012e0db405b821703d20d341a48be1230606bc09080bd0d620a8c11789be846f0d2c1a692e7059233fc68c8b9117c108d664d823316e209ec5cd82d3183e00e46698235196e0ac4166423586960d349738b6d19fe34642e2843324f508ce64d80b7183e339c116834b069e0d241328c7f1986158c13d8cf904f22e6c1b68097046a08cc669835304b627e211ac039069607a41a7834917c2460c0d78223136626c419a82ab137a0aa42c389ba84672e6c01c80b7059232dc11b8223046a1c0400590cb046508de5cd803904461c048658729056608dc2e68d18856702dc01c82230e02432c3c98cf3056645541d58b5485571c1439287090da20aac19980bc846f02dc15c800b046e3432132cc1f04c609f405982ad196e0c6468c85250b9a089438087150e521f541324b71816e0a1c63f48b98412082c45c41b3947a198a0d8c1b11c3a06cc71d436986d230ea1e0c0fd18d50da602b8bb106d2342427183ad08062dc407983c123712ec65d8851b00ad2ec62d5805706d234241dd85470f8a1f3c359870b044e3184000803d16e22fe41d48d351a5e356c235839286d32ec42d5836916e2149c02b83bb195732246304bb186d22dc41e085270082138c887840286d3149c020836900ae0eec11387030d6a151c2d58ba189c6044c201436999562dc41b483ad1a110da65d880390a4e089c38487631af22e841b48d489af311246bf436986d2366c6bc4cab9afe14945d883c10072089c38486c900f603f465543c189c2138c029805507814c6e23592ce8847149421191baa633048c22085cb08214c5e29492e4a62b012c0675313833a04f263bc51b18ed30066008226a6231ab42e1530f8bf611da986c20d01960752982c1a1260949560219254a617068c321832ca61311345fe5307809a0e1a982c19d00554bc622484450866341c24e8d00878f104c551928308f21a0430181ed219214441e384aaa3f3068c8fc463f8c7618fc28852ef8a4a10e432891baa5db316c1c751c98a464722964c0ad079d4b0e00c802902c1487600a921ca56b012c05280cea56311146835235a3ea2d72692d1f5246a3492957c55f0ac2128a91fd23f24ad4aae6308c38a527318461947a38e161e8a947c44d16710efe01d83bf0ee60df2945c5e90f361f921e2cc611841027626e84d9013a156c1e24cd599720b2466a51e3a452478c25f4d2589b6349293dc6191dc90efe26e84d9077d499622c8bc2897f136425f51c9887a0dfc8e4925789b2136c2e5840aa4ab029401544bf8c9a12fa91fc78d0f3148d63cf876ca453137426c85510779480e0bf848aa3eb137426d92f0a3df1e7c24543bf812e0efa206c4d909b6048c20651e38ece1ec28ebc1310055063e02a838e81371c5404d8269031e1ac215bc5d1056d4756353835ea36f00cc067910f81e6443a5fdcbfb0ee146be327851d0af50a4606f8290a34f16048fa4ca7815e329a85cd0b904a9466e301847ca1cf094c17486929dcb14949614ed99de23b641e98ee481d703ac12947d18bae174c34946598bfe1a4c2eb847e86b31a5c317920906b21962397c5cd024e1f44397840e9a63054c0ac919e990b17e42fb8510947b160c6984a1f8622098250ec6ab061e470a500cc8521ce30aa468c2a9167902062fd847c80ff0204000807e918b231450088d105462872488cfe508863f2246cc91111b114ee29d8692918b287c15482a51189287e4fc82a71191234e959802b233e018414f47b9943e234c1548a3c8543087415043558416) (ReplayFast.packedGroup 6 0xdcc1bb915d23520c3433c825318fe11fc4704309837a220c37783090606457441946ef906e4574186884e894b0ba412941bd910612944fc81bd10d20c2442d41bd9056483c40c88a510f212b468c888d031605941a2820309ba036435e81e10dde1d0c0de920901664bea4fcc8830d4e27e46974da383c60d92285c20f25291296441850b094935fe450869d11392386450882b090a2252285d2231a5d129644180270036033c252450786e20ddc22f44a58506238468c8d7f04661ab42ce920f069e142c01085070a0248843ea81e303ce07ac25290e30c8a439a470cda306e20dd46da88e1111536d61198dab8d5a453a6d1cd19050635fe2c384029af31a9c8f291689ab739f470a80fd1fc9352615d82cc9a5f100c68cc5a706e60dd407783f89a2707b40f281d29a1b17ec8b147db81de1f6a684d0bb235134160c9815303a533fe10781d299f30c0c3ea44bb8976276a679c2a91435339e32f865d0d25248e49184d48fa31f442144c9b993628da671c2bb05ed02c60cf80b099a7334c716803b1e99334e01c80411cb9333624f8644999713cc2c54cc98aba157c3494cbd872e259a425c85310220a8c4254cb7a47a442a64dc8cf054e27fa438c87106c531fe0f281f525210cfe279833e98d709ac13e4c699ce614442b1829c987719dc2ee4c1f8aba158c8e94be1928a28e42438a2c95ff497c9258afe97b3112c77a4bd582a60b4257fd0df0535251e2428afe915722ac49f82a9128d2f0e6e08ccb22552e6e92f90de96630aa450b416f82de11ea56dd01f0866409a4d9cedb088a3b5220cc41909a122b62918b30806f141401b489f86e60e7489c487183ce0a7a3ebc2bd21ed107e1b9839d02de11ec20f85108f1f3cdc30a8f3a8def054c06746e7818e4872368c59d0525178e141859b814609fa08fc1a9023e053a0bcc58704fd04760bc811d15b513c6218872c8927166c975441181ca0a7a1e0c6a523690dbe8a5814a845f181c8754149893a295a01bc26f1cf5002611787d7006e0f8c7908f9523421c2436886c90e021c54290803707c605246ed802f07ba3fd41f280fd220e01ec0bf81830012015405e8ff3189e3fdc7c585b10aa639c4438857a8513014c634414987c600dc1d58ff31fee14bc14481490f9d0a2628a85470b623e5211bc1a7046d08be385803707c63fdc3dd8f2082d308bc8be41498e16052205ac435016905268d08f208253437c14040f5879e03d465e40fb805e0f0207acca723960f2a060d1ef0ed902a605483f3079500de0a483dd075a00dc8028ddf200e3c9404ac61518ed00de1d68149006e03047598da3012a3abc98d8bfb1d0902560a48055005e00dc1f28eb117b22f541b58405093a329c7428e99042a02542a98d4519c62fec35880fb01ea026c967816902521bda060c3ad02920e241ee83e5009a03048088de3201e1474007900908b604c41c384f7183d03060a491bf08ba144c27a84f7178603048058f2b113e404c01c805508d610cc2e588ad0d661e341c7840b07d6124c1e440c1875a0524144800f1e5a379c5fd931a801f11ac297836b0c2a10cc2e5878f001e002c1c9876d0d661da43ec87c509e203042f142899e4e378463b86152019052601b83dd07ca0a2428a83ad074e37747568fff1ff646fc22e84f720063c8c30a8c610e0e1c0c3ec86b50a9a15e4869843317863ff201bc149006e0a261d39000806f0f94144814906de10b401b8515075a0e9c6ee841120050dbe1b7845718d50dbe1d38ffc82930a24216803706de115c37389b317360eb40a48de09737048c3c7c5cb0a5e14742358615081e1e3c3c686b50fc633324d9d00b016a227e1d68de48dcf0a241b78457085a403405a84ef875a379a1b7c3e520220f944d983e5051210b402a8f2902fe147444f414987823e6205ac17f02460dbc01b805508d62e6c27784eb07261dc437386cb0022052405a8078973705fc091803700aa11ac2078c3b0f2926ce1d68de2913f330403b870901761b940a544118c2a05fc4d9428987ba0f945cd8411002e046c011838709ea0a240bf8be1113e401c590901097c33ca45908f24851310445cd83a7023600dc0bf8be1086a0a225f0cbe117b63caa208cc9b08222e6c1d38be120163cac0bf812317b52f8601b817f17c23c8c793805508d64b3c091877118771b9c3658149017601e2208cc3b08222e6c1ee9167176211a463f4c3b88222e6c1f28cb72012459c2348c3a996f30ec2358c6b874e3ffa60fd16708d231ac5d88c1f1e5131ae6358f24993710445cd803707ba0f940bf84350512459c2348c3b176231fe79283a7200a31ae8fe8ffa98773ca41d3900f183f47f47ff42899e4e0e9c8058ffd18c20a24384441197360f741f2850509ee0e1c00a8411089a10d41d39007079e307c807849d2015307e28283cd079e0fac60f849d2021307e7938ffd17f32fec620441189ee0e1c00a85050b8a2e6c1ee83e517f20e9c807900520022c841e683cf00aa402c1f58493024611ac976841097f32e6c0bf84f7070e005428285c507ba0f945f08f291e4a0f3c1d384931e462fe45908f2697f3048c2088c5b26352f8628a803718c21c246c586e50d9202ec03e800b02912e6e5cd83ad074e37946ee852f1b6a14846f391a10c2a1c1c38187d90d6a33242f64b9b875a2e6a5d8c49d0851))) (q (q (ReplayFast.packedGroup 6 0x1fe4013857111022f2c44d402782f200960e081971a860be410f827f11ae2114118834704420c141888191037e1a6c19c880105ae20ec4108847106a190c195832902ca17cc420862b031213640138025107d0b5e46b821f04fe06fc19a847f10ed06fe059823110de20bc453820902ca1a7c2f981bf0196207c151835b0eaa1b645a241bf908a08c41a38221043e20ec321832b06522264315818909b2009c4478025804a0ffc11a41919146087c13f857111ae1a6c0df880110121d3c16b87e90cae064432d42d78442087c315862f065621da0c8c8d7037e2004404874d0e7a08c41a382210c960b4438d84d9096212bc40782d703220c6c1918821108e20d40b28c7505161af2407c47f10791c6e46b81bf10021c6c321847f108120061058209101e032c410471b84420b440df82d70e3620d443585e106351c6e11082d10e36211c222831a8e3720243a886eb04420b4409f821d0bc20c6c4108165030e01c412e431b91ae02cc11880cb02ba205406b82a30e350b5e41c882510f605742438874837f087c46b80b30442081437987550de206fc25e82d1027e06dc0c4818b065221ca0dfc221148e06fa0e0c8451101065e4228853032e21141188347050a088410e821f10be21440e0869b1002212c4088f7519323e247c980d7041620ac146831b0eaa1d340f087bd02c60b5c2f782f71099200646b80b30d36032c42a8831040a200242bc90b1101213e1ec8e048383217c19a8850832f217c110821f0652065c42281c110a60ce441841c1908a088410f8329032e190c429885710621a6c10281c0908b211411082cc908b0c3442c436583ca0d9241bc20f246108c6430821d043e311443082310806087410f91429067210c199887690570cd4044423181de169c11841c1843e09fc13e85710166070223fc221043e11fa411c0cb11ad05e610f81789033087c3fc802504f91fe610f9145246e08d413f46438346190a3e0c221043e46423d5c6810cf2368c19647a9802226f23d3c30d22b91e560e78787814a47b23c2c9a71d491bd6224843320f110be2228443085e41fa0d8c1b12339190e110821f0c860cc2377c02511ad18c65178b311195165618889b08ab31aa430f4507820e47fc49d42f58bfa0bd2280cfe30f223f5a24bc6810cc911b68408e6307b641ca1b8c3430d3a0dc21bbcadd20ae411c1e9905e86eb164c2dd43738602082446843718b2218c21b3d0dd18610c7e1b0841086131e343f191ba859f08340658b2e8467098c158831e837b1ab48e1416786021bca06dc2bb059d009e2ca87c0803740843968f3480230ddc00d80111a1a0dc441588a1090e117c448401b912a004428388228023036c44a88230022009c1b8801b06e60ebc08981bd019d036e1b9837708f2458c33c801101b61a241ba81f50d0207b4255837306ea0fe406584030b86073c2c391850995036e8b1868106ea0ddc1b9847903da12ac33c801109a2036c8af827b0cc5036e68680270022006c06784011afe458c33c914114c2220c1b9837708f207946068309016612b406d875506ae337c42240db8de221144cc887880432b6c22484312061004600888230022008441988a0804300444458021056212b406d84c90986225c422818d09b6059c166888d061e1e9c44140db86e2004444580db06e608cc1d7862508020c448bc40db86e20dcc1bb836701b611b41ee84971cbd0d9e1b9837706ce20dc1eb8e7708d639b224bc46b1cb511b61b8837306ea0ddc3c240db87c60f5406d436786e20dcc1bb907d08d641b206ec51b0b59036e1b9837506ee39a42358e6e8023222c1b9889522c61a241ba837708f207d41fc81ed0d0212ac37783451a1a303401080111afe140423681a709a222840d3837506ee12ac158888d113a16448b489f08023008444a8559034e0dcc8b1868906ea0ddc23c81f507f207b434084ab0dde343425684cd085a20ac450816306e20dd444b888d0766334c0c684d904020d141b380110f521eac3d787350f0e1bd485a92a901b208b44319197103100460c6821b0ff2125c3378127258a0f0c3ca80db01ba00422acc46d0a031404415446d86e60ddc23c8845112207940f692808043156444a846d004221140de8890906f0dcc1ba8377213a11ac8474833890a20aa010c55900422254411c89108db120c41540218ab22254010846c8f0b41bc235906688db0dc41b9837506ee225c8fc84c310f2222c45283370f0a11b41eb904108d640f2010c55909b206340108895111a059e68c8863068e20ac0b3820107fa206406b83fb0d7a222c44e86d501760a9c082446d86e60ddc72a846b1cad00860c68559095a225444587a70042218c415820108d91e9e1d98785031a0814199887908da31ac431478586e60dd41bb904b08d64142236c3b3068e2de42ca80df0f0a0f0c3d3846d092d156668688a106e60ddc23c81e503da12b4415848711224a042ac474b8766455a377c37306ee3034434430985f20c222acc82b06e60ddc23c81f506ea458c34483f903da1a042558c0d108a21a44458897111a08040c68345164613642ac873901b2037c3a5881910c62d348f488788a03343424388a0837708140c681ba88ff065c194430986ca208a129c36123a506f60ae91848043008434a88828043220c0de8309108a287416a80210a02) (ReplayFast.packedGroup 6 0x1bea2b9cb5922b22e122adc4e109be2d3c85e8b6a8a1334745c2894300664a6489384ec8a070f8c56444ed8066014c03e44d780760dfa245c48b186a11ac28144af986a18445e3449b88d6126c62d92c4893711ac888449980723b9224ac52524250fb62e585cd186a454c60a43b582423342143c17f03022d4a0f9c03d12c107ae3118718812b025425681eb03e618848978286812b0ed404a43b982ba33fa04ac09509be2b8c57684af15ad0ed62568620850f025426f8aed15c612d44ed409587da0254271828707b60f4c24d83b509ae100c5d080f316b2015c64e827b1906126461143b589360fb414383db012a0ed402b84e308060e9c1d680f316be2e94650827b190e126461443b587da0a1c27683ad06da015c1dd867d0d16137c2718b850c3e145c30a849516d634d48a9846f169e086c2e68b610fc61bfc1da83b915f1125627084df092913b624d83ed050e015c04a867d0d16138c276846f10661e9430f840301e6142427084df189630d430a8495892a15ca284c055006601ec3c586cb08d61f3c5c08d6a89db0fb41438031027e015c02a836d095a19f4270868b02fe187c38c89a108c618548a9818319a21b0410d81210d661ac41db8c4089370fb414383d307b2015c04a849b1a2e2e841d38b7f1a7618a46c8883b0a2e18546b28c311a6a1f3423786c903050fb626f84e31b360fb41e44287812a138c14385f919fa354c1f08ba908062e840798b65194a13b413d8c8a89db015c24c8c2e850f015c04a84e308060e9c1d68d2316ca03cc6a28c2e812b025427184df0a120f242d584ed19fa0eb45b280570776138c26f83c9050e30ba276c0950a1213b21e8c05300aa0f42276c0570a32138c26f83c9077616ac61780411919126601987591a8a1c043d583d0812b0254347867d0b8502561e983db06da16ac02b83bb093213fc04a83ad173e308c13d87a51a3a085464185470ab61f143e786ff0e16172c6608d0309da11ba04ac5f700ae0eec04a8b4b18220a1e28d8caa812b015c347868b012a0f441168541074e09ec5ac8c231906146c143870c812b13fc02b83bb0f4a151c3e7870b012a08945a0409580ae0eec3d285470f9a1b243e286b300aa015c98d818308de13b46b58095186917de02b83bb09ae2cd41d38ba500aa2f0428b85470f8a1f3435986c92636060c5d68d3508dd126602b83bb004a0f6c28485ab0932135c29483ad074e11fc59a8ba50b8a2e3c1b682150a36151c3f787c48933015c1dd83d30b5617dc1d68499184517de02b85f707a208b412e84e10d1615644b345f7804a14241c483af0a5211fc13d85c50712015c37e883b0bed1bf669a915305a117de1dd836d107a2dac61a82190ab6146c37e450989fa141428487f90bed20ee27084df107520f627084df190e323c41dc49508d62c4a3d5d0cb16e11e9628b851b18951e0e2e585cd0ef3340c8a98cba8bef19f42fb45f987be0f6467e45f789ea142428281b48937126c5de83db1aa5126e1f283d917510fb627e84df09c632bc89083cb07da00748d5913309360f945d28bc1175a14740078056893712b45de8005027e118a1f6c3ed1a2e0f945cf43ed87be0f845de43e78bf217dc34487f9244906360c683b307ce1de43c187a507da19bc24d43659ac624ac19a892c85e70c0c3d5892505e619dc1b248398086490241ac2a313fd02662938041087a0262419c45b131120c66b782c6905f15e42d0482b896a076a414c41308f10c8e87c8322884318ec2108b04904b01ac5734823a0aa0f6482e48218d4e19923d7c0ed00551ae606680c7093d15360c68339238e076c3d781812325076e0c691c703b61bca000c001001605322a5c6990af249a229dc2150d7113962a684e50a95060e0188baa81ff03fc0c1807e8a6f14dc29d4011802244ea40fc01118d120760088a3c903300449314037802200da084c0110211205e0089254836700440d9463f802218fa1e3c011078d06d600881b4902b004498248138022234a0cac011032920460089198901f00446424809802234c2400c01123f51fe600891a68e970044565471d802229ba38dc0112361090600882408b3f00442cf46f580222bea377c01117ad038600880e08daf00445e94669802239ca330c0112485195e00891f28c9700448c64643802219a231ac011226917d600886348a230044863449f80224322041c011010500ae008802a88ff004428843ff8bae127c21543bf8b9a3b921adc5fb1a7906fe27b81be868f111437a432389621d2a18dc3d7077d0b5e31b866084cb149c132428d84162342145c5f715a5070600882850462467a0dfc4ff243d065e1a889288327136c2fa419183264bfa083c0ed2601009e17d8c74804b009c0cb8191004a46f40838231037e0a8c1538884837f204c1184107843e09fc2b8827d102e041c1058880820f08740838f75043e3e2405981bf11361a8444041bf84620a2c146810722da2ee44424107820e065e411819082f3082c36a86d70e3a1d4c49d866b032d041e0128179020d065e151835a820f064401291bd04620a1448e889b11020094110821f232208c410e88591a86097417c8311060a01c442b8b3d0ea21d5439a86d910ce041c43b881710522e2418c8b22820f08c4083881c832320644408221043e00948c88833043e08c442186ef04fe)) (q (ReplayFast.packedGroup 6 0x459a2ecc5d905fe29da422c84508a2114c8134845a042115481b4605889e3aea223c44b089a111c84246018c0a180423f4843902a12a22b4c56902f921062828608907f158c23f483d804605da41dd2e708c920e61cb8402904b0bfc4b947ef804a17d43c547e5814e03c23e8c7d10c3a186483247d1a032185480b47cf984a300a3e6c78b0d024a7229ec1ef03ce20240e844a58a7a12923e5c6a519ee170a3e3c44b1b4d0bb611680b707760bb43d5c4df08fd1e9658e92468f3731341d7478b8d46198a3c1c1ef03ce074a371c1cd038e049a363c6c70dc6052a3bcd1cb08051cbe1dd82d08e5305dc09345f992c618542fc875c83fb203c0fe472387f2100a37ec0410a4e350237dcc590e751b8612b91de8d8714645f746c1860a3132349c0530a621f2a347c36904a91a2e160802a8d0b04bc015467d8c9a194c7dd46619faa3f2c7bd849b1f2d134e26992ac8cb318fc2514643826605da0eeca8d12be077231ad2bf237518a629085251df1188e24f84788c371e7c24443bf80720efa30bc63f095118460cd802a8bf31ad427245d985f60c0454142f39ade295a13ac2bb05e5067e13a819f241910e60348065024d10de2ec84371dda113c7694437886e10e476d45d997323bca2b9c6390cc9156e05581268aab0c443124241860a09020c0c181030a05fc74341819b6e06046cf45378a420892002c00510491426002924089db001441c44e3800a14da270c005196d137e0028cc8895f00143e8448b800a339a15ac005056911be00289d487eb001432c43ed800a48f21e8c00521710eee00285d8876b00141fa4139800a04e21c8c0050cc10dbe00291c086d300148b74289800a190a0fec0050c6907ae0029116836b001485b417d800a1a4a093c00503f902664a2898d14590256407862280af145c0934005836a05f41bc8099012a0da4347867d00ae00140f5861b0c5211bc5c9875d0d6a0a245d085870b8507ae002817d03d606d42358379012a0da433e84e10d1630d41b781cf0c3e119438c436f82fa02541b484df0e1e1332002c1eb036a11ac04a836906de11bc002861b17590dbe0be839100ae0dbc625861507690dbe396817c851305f41bc8acf007e14641dd8099012a0da426f8ba109a216ac0d38543090a0dba0f5c05705120e440f54289875602620f5cc29174e05f20dac28903d613842aa8ad5036a05f43968c2e836b13842aa8893013219f426f84e31b360f2427a850507a2023c0da840287a313842aa896683d713840f58555170d0e460be83790c5107ae1d984e109be2c4a0bec1eb02f90a2627084e315e907ae1d6809882fb18a468e878300ae0eec28b8615024f18442f44099824e02640f5809506d20a2421681850e5a0e4468e845d180e05f402b439183d64a941e8805685131a2c04c82f90cfa188c2fc41eb83d62f1c5a0809905f202541b4867d09c21a2c3118c4b0e322b541f6861908ba382c61141eb968202640c281eb0722015a0f5cb41006202640c282f903d630d421a86850dc21b0c3cd828909150ed61f690748723308c28c9129186a454c62588ad18290ae638186b50e75026604c8127970a049c5a084e105722cec226803d14ea0e442e685cb0ab50e467728b4085732d042928127012a0da430d8b6b0b9610cc15c85e90fda1c2c1c88b41012a0da430b921b166a46845bf439196822d6402085728573138453a4127968210b45c281270e5a2d62093cb41012a0da422e8b3b007a1bf204cc5550bf210b404c809506d20e44093855509c20ae44cd817f180d0ae61da8c4b0e460ae21dac09506d2115c6b58c4b180e048c235803302fe13b21c8c099012a0da41da8485095e0e4422b8d6b1896301c091846b006613b60a689430dc21b0c276439181320ed42428391095f02541b4861b08ba35ac625846b0a110ed604a836909c2265c0bf8c07024f1174093439198960ae668e8c0708ca149c50491530769049e3608c4a8133026425782c9027e0e442aa809506d2138456a871908ba057439786fb182a308c60e8127006a258c8ac85230eb61d84394878d0fb20ae49628b5b090a24ca397c0330dfb015c1dd8ab2895f1bf41c8855509c22b5425780330a4a089c38387d90bd2185402b44af978e00c40bf84af0dca1fac59480568e1b11ac39746fd812a0da427085550c361c6422b86fd0e1a2f1c611817f11591c362aa86fd012a0da430d84e10e32115c56a870d0e4705fc391470d8aaa138456a870d0e471cb45f2470d8a4a138456a812125951bf604a836909c21c6422b8ad522a6101460a872d0ef10e462aa809506d2138426f84e70b8a0fb42e685cb0dfa0e4456a871902fe1884386842b08ae046c50487828e1b1bf41c8817f0066293c0d580568723138426f83908dfb02541b4861b0592331237dc09506d230d430d8bc68d831cb468e4629812a0da456786291a3a301c218861b1ad518a6567809506d211242198be50c36340a143c03312c1026604c8b5318320a1c019862919ae1b0436386e303d6336c0918435029907ae04a83690cfa1384345845703d51b0601984ed0aee254a314c5272252336c8a98ce5115a32d204cc09917bd18860198722813319f4270868b03d602541b4861b19b6306426f845d19ca335c2e580990c8e057426846118f8e1f922fcc4e10e3117de2e581230a32) (q (ReplayFast.packedGroup 6 0x3c3c1df8f9482932894561805d05a20094042808b060e09f42b18b4b08ca0ff486f8d5118ca03762c4880e80bb0a0c1d58895145e2b0c512850d16aa052402282c90122017c040805d04fa15d42b183172616162c1a984f71a562b3c21580dd0892285c562405d808a024402e805f18be1c8451786a315a6199485f91770986100c1a983f8829314345618a2f112a2d542b883ab060e182c17c8a151eaa0b4413e8575064a0b0c4528ceb148e0fcc0a4872910aa2c240ff85a10b26297a0a4c2d10bf6020423b81e50292229c0d889319386273c49889e5043226da452cf550c16285495b8c5f144a143469588a508060fe40f38509005a20b45a04b5598be0c1c4098045138b0d3c62f82d104fa158c135846f058e1a8c4e24b4192c23c3a57cc5830c022b6e1b0848a95872b6c18a4a318d3a206a192c3250bbf177c1634a2784de2be250bc0411681285605b8cad1586303a415c82b13b92816653930b198527ee0f7829c92970cd4507493d927a0cd44a5494193f62854513894104322812506ca0d142e0cd451849e78592119a488c9e712212d4e5178895102623125a7c3611b092d3695c92b7036a1bba5a5c21f02764b9c138802a93cf11242228fc2938f3c3c5618f76934f271c4f38335139d1e164d38785089a3f92561c53103e6258401c8e1c90e32b0c7d486151f590d664b39283141e26b451d8a35096a0d62128c6a704a221c25a0c03b1c49094635388950692462c95b8251241e11bc1684b3b983e474c1b0858a966b49b43774b3185760cb43408ce281bb38f4787803901b92c4e8a4836895f73f145648f1895f3092423f4af593ba2bc419c8aac95cf158c13e4ae58a0a2712480c8b3120e12144804895802e45d2415caf1155a20ac572450d8a1a0a0a306c8950629150e28d8ca30a85143613e850d0ac600942c285c10c3d143630684010b7e28bc16982cd008a462c097850d12cd207e8c5881e95bb109436f4adb875626ba562cd2b01ba20b63968ac51e2503767878f9501ba3f02306c82d062a16142df827d0ac61004517860d004a0eac2e0922103ca0fd44b34acf9f923f741eb8e48905b09f42008a2f0c1a16142b185bf0b820eac01283030c0220b40228e650e5e28f2452c4eb0a622292565c72d1eb92b1639683d71c492afe396846c956f2adc55f8f4f07b638aa55fc3d307ae38ba55bce2d1e9a0f847ad4a8d88ca0b4409d88310855143601286030a1a1fe253acfa31c720f5c7d0493b85760caa40fca2f008a024440082c918f920660f281d08f83009440f4219841208622a5c4b10a951ea63e087a882f30a8c0bc46d7a566206201bc4f5006d06fe28281be8c7b009436b419f8c7a24ea073c0e7033d15ce3538572879f127422b84f5079e008c27b842894df02340438a4f804a00aa1b4c22d06d1291e2b089ba8433164c5c8400f8a2e003a04dc21901350d5615483548a0f0a8c2834359866e0d62276c1cd038e13b251ec585004a1fe4325854093c702cc16982cd0392070c15684ec905b0c542008a2f004a024444b805d00c2438c416495392a6278a517c01522c1284e078812693f311dc38c49b382ba47b243cc44310f122b62b688ad0021111e22389b293e3031c015456f804a15ba43cc44910f127562328467098a10aa228c4ab0952115c26a443b8876114483f49bd88c60e1a4d7cb1d12cd26ae50d8a3906022512416cce30ae9128626a84d109421192400d1c510012096416882487cf0f9c69e49a992a627cc25b89e293370f54814498d92ce2f84944847b073e33624c2c137024d25ce01280e092bf257c88e83390666284a4afc9af135226aa4a9c4b9097a2c324a1c19b0cad24ee161832a926f4694325493389a2116431f85dc90b7216c6fc492b893e11ea2b7c64b0add24a60558278883f00a420f4455a30e11548ca843687ff0ffc233485ba0ba3d1463b904c8d531aa442d4925a5ce0b4248bc81125a1216e62f85c282fb216c0be480f901e2b4a056c0ad0795242e0f582c691c33c349008fae91af18dc0be48d382a6056401543a18742234215ac1ed0c860ad41684369816e0da2468c34d0a2200ac093813705ed232e41e8126915b205496448a785a246cc16348a59d263ddc83a8f7c9147251450d82fb140d1ca61b78728914328d425989ac913b12f44d643f587ea466c23f485788fe180e3018856913738fc1eb8fca913306d409c8464912f144418a4895963a2e1a449c39f00550ffe1ff846491230d9449b41f38a6207ca1ddc3bb0599223e9538d3c911b03845f5488b807e3a0a442c9850bb20bf44b545d98bb2245a426c1111099220e30082f68adf15bc23f46f98a1a107c37c488192ae485c534487b941e18bc51d484d821606d40414331866218f44264879888e3bca42fc0a507f107ae1a5817d03d6217a43bc68d03ee11f243ac1570055187e407861e90e7203c2ac483d803a20f2437c1e903f20462435c9b914b212f4535486990ce0fb40d2479b84ba0984182879a90cf0454086812690c7497c20141db935a289450d8a35097a076a228c451086d115621b8455230d0636259818c90c3157c42fc63d08fd216e5aa860308fd215642a8ab690af0e742a0485592e6120c55f4853920e22cc479802711c5209653c8825158921461d783fb22f92136320847e90970e5c38c48478272) (ReplayFast.packedGroup 6 0x410a1a3c42f068d0bce17982bb128f251c4af893e928f257c49b45b78b6e2cf249fc443088a412249ec315127743b438c44319476252c50d432b9ade295c1954347868e421421890a8926f4184224904286570cac19485d71a9d24ce4a98ad687330e641d743c98d021a240be42f385920bcc1e443998732100a3f0c0bb020516de3f085b689af099426b48d787ae3d8246acf83207a3fbc24d904091931a04344868d02f90bce17992e690f3295c1684875815e0c9c13c464195562bf44ed46218c8224ea270c1cd038e13822bec6210af918fe31f84aa90bf172c02b44bb89762bb2422c005024e029c015455b814e156a409c2ff14e11fc646a88c9066a231a0b9cfbb1f7219347da4117822e446a076c17301d91a4e04f885e8d17009449b4149815e05221d1c1cf23d903b607683a28c0b211475b86051d81065e0cb89bf125a0bfc4e94621a1f60df2056d15f1ade02b220fc41f127a0f7c4cd45478d02150220fd025206a0f4c81640f58c4a03d4012825f075e17042df896717c216042c285870c0621f43fc85ff082a2ffc20f81eb08ca117c0fb846f02ba24ca07ac25f01e90d6e49a868b0655060649a832b05820cbc01581ed03de01ba07ac181075e0fec42891a30fe2209c3fb853f02d20d6c2ed859d0fae1bbc00a8be122e60094926852b01ea289c2b74181a54e34f40c0896710fa1f54405447188ca11cc2384181875e4a9c69e8967073e2f842d585470faa00945e1852b0302057c0ab85e3005506061d7839d085a00942d5887908fe00dc310872d10ea060479b8efd1b6e235c34946219bd63e0479788130c4105be16392e702dd24f681083d9203924e610983ed019d244e49e893e921b167459a48fb859a2d1c16948d7927e0a8c49c48a582a60a2244dc049162a033c0aa86ee912b116c23b48918b3a1b5a43cc41508c90d9668f822681e303c40da433386ca22444bc833312d1024647d809090ef40ac30a902e908f0f4c7ed447588ea211a40fc72d1b951fc640f88508a8f3dcc6e38fa91f4214c45f08519006a151c21687f088e311942338471124501e6000807890eb00d401f8da490ab11242258ec0905b10dc163481f875e43dc3fb461b8ec2185430d4819a22a2c9a2f6c1b522f5179e051928889cf17b427385e6902744c46f547a582be21d219bc223049a209c1278173233502460488a95066e2b32394d2fd0c220ca2329c7210f15111e43c84468c7718ec4d38abd066e2a4231dc9a706720ccc54e4569921a22d424289128acb251c587454988661134745450d8a1a42b421a8ef68a1b10cc2268eea89db31448fc863b058d10ae58d848313450fd61fa842b090212144c7442b92ee120c55d43f5958225bc2438ab483e718540f940dd8b060372048c8fb13a5018e15f82d080bf07b440c405d80be044c02e405f945e0fd402e8043019e017c95d842a80bf0174021809100be0eb451780cf00c60fd404080b3149213b4233809882db0d3421b816c87eb0eb402e811307e911560da8656887700ac21bc13313090fd602e804301220fd41a484370875114e3298f6a88770fd402e804301222f241a4805d0086024402f91a909da19e465f84670e3110de5e4842b8086070c0e4850887eb0fd402e804301222f244f1805c87eb0c5402e80430122018c4d743f389ea09e21f8cc5f08210f2622a843708a610ea1acc50507910d4e590850517610ad656786151a5509464c18adf090a2bba0ffcf0d0e5a3eba05fc519258e00ec05f419b8d4e235a08bc5650ad1043e0978a5480bb0eb402e4085a3b60fd202ec05d010a14341af929b0cf628bc44a825105a601144098c9a81630eac391408b90ee05f2042c28300ba18940cd83fd0556066c0ff8117021e143401283ab010a022c02e80b106c20b34169812f0dde29b2058c27d0ac6162c16682d309ee2db40da802b016209b43d282c683ff066c02e8a2503fe0ff4155d0df04f907fe1d581fe8337017431282510a1a1ee4455805d0336121c145c78f0e5a408c30a902684a30174312805d044b21c451c41ff94ea34ac30e81ff0a36089438186b50a9214bc44d8fbc83ff389478783d71e25066e286880b05a6011440f868916a5052657f8a04827b428438c405d85060eac02e8303061e0d24512850d0292022c042869504224514155827d2282098c2b186790cee043c2c588ad09ee04f4011893501560b1c39482d108ee2f84216928108b228e41ac8ab70c2a2afa09ec02b0aea4a2409c81b50582066c15a813c82930174181830f0a1a28bc0a4856119d60d4c128827c829305241d5850d08061f6c64d4149850601741878303144a0a2c34a83fd256e09f486f8acf1a5618540a482c903fe0efe2168be085170eac02e830f0a1a0c0c5128a2f04fa158c201828b06a609461f883f304a215d498582c913762f82128c563053e0944665917085170c0c6a88d2b0fb64adc2ba828b05920522145d30b1af234242684149959e18547aa882d138d01761418149008a1434561805d060e317c5a98085022e043c5a6841114d908de145881c82932b0c02e83ab060e0b440a4808b010a09f45a58465261e02620a4c50d112a2714462405d80ba3c1402e8ac302920b245128e03011603cc305827d07fa437c56781ff085a10cc2248fc11c7a3c3c7df8c67012e08da0ffc82d1c7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19e424b83c911060fe440f84c71601220e0fa893909921c62425c25704fa143c31c8271251a29ba40fc02517ea205a047c08f00b920461d5806a8f53285c55542199382273449789dd043226d2363ce8324023a7a35fc4dd25091a76360825c8c77239c46f45e58bca1cb47c6903d0e223e0a061c72d06fe030c78845b595ea16d44cd45e59e063bfc3888f3e8acb15a44c782a90ac9120624088b68b8b02cc0d78a490e2e1c3c8bd44b395da12cc58f45b9a606119a2cbc8b90b41143e92f827d0aea159c287458f82ba1c622b3cb9b1985143e05383f880fb1b1c03e4499867e2224127446d89ba456a1f8c48513d10ed60e0829883b30a5c3774091847a00aa035c091061a0c0c1f89145067e1a5412791410cee2b941088727069201ac16881d904f6032c06480c5004a043421b8657058e06041da839f0e31076634a802504fa013c0ec8563014e0384160827880d7024418683f10d2a450433c82110e4e0d24164846d004a01aa236d1410cee09f40ec8c250ac6029c933406b875e0314064810d036a195c035898c88773bec3968f7687e3100c1d783970122200c4b3830d01210cae44c89d4859f1a742dc4239936e28920ffc2a9154d07f67d78fbb089207fa0adc63b03fd02663d4921481230fc41678099043e09ec19581fd02b610b40488c6f184a03cc2b183fd075e162c86f88270a2615c411c860b0e420c1c4a0843b156e1cb424c846c887713448f889cf00a228ec50d89ad0672207c2cb4239862a2cc416a823887e30b3c04c821f04f60cac0fe809118de158c2c4880f075e0c54413860112ee279c17b42cf81320cac04881fd059e09b4135827b07e108e64af823887e3087c0ad842d08760fc44af86bf062910ee28783ae859f16242b1821f07fa0ebc4df831e83fb07f4048809904f60cac10f82cf138a20445f542cf81ba2f820fec09904d60cac167809103fa099626a8947085d07f6195809904f60ff486f83af01ca02444378563043e1624407831506c20a7c936853f04ca289a0adcc2502b6300a048c455013209ec048825d04da08f411d843a81230c4404c832b03fa1154167826b09aa024421741fd81320cac12e83fd0ace07f422ac25d0d820eba1d2cadb0cbe23220fec27b07fa437c2c4825d10de158c10f80e504da08f411f863d03fa1154437858901ca18f412e823f047a0ff4132c5c50c8e0ebc1d285ff15b649f455b894b12a61c1c3ec826508da163c842907707b6399a2c7c6150bc9099613284490886285473e44a18f4a1cba21dc21f087511560df84a08657115419583af0ae2100c1cb896714360c1c4ff8a37128a0864503432b813209b41d784550656218c287c21f2246468c250c7a505a10cae1d7845510c61fdc183832a88ab0c14188809904ba09ec10f83af23461b04136832b08771e9402782d1169611921d0c1ef014e40fc2ba432b9096100a179c21f0b3e4b6c16188f0846f08b405b821f052a08f4136843a813302641d08c4504fa097406580c9018a08dc01280b3075e043408a832b14920b441da891109aa0bcc28743b588ce119425083b48657032c0128455122213542878333068e0cac4af445581e610b40ab865700a229b470184551b663c3c2c78f18874309f404c83a1004a0ebc8d1810d022a1b0432b92f923a50e8613e8099004a0e8240fd1250e5a37ca22ad125103d0e8611680b72346043408a84548737031c066802a81330e6c1d0825d046e0ebc2018ae5072e0264546830712cd0e6e164827d00920e8412e8237004a0ebc5188403118a0e5c1cd888313e22442441c049085a05740ab82e103fe24e48f6895f25fa05da1d0c3af0806472c360423784fa08dc06480c5148e09742c18589004a0ebc08681151106203c18a80630c020e8440e48838192031412e80250592203c44b888306290e662c18589004a018c3008936846f291c12e8025075e0e642018237197927c65ea89f0948f162452348a5845a02dc4524a47875e1b048e58b3b08051b0636088269463472c6228402945f3c347db8dc917f23ec250bca59054a2ba250ac3d72145284e9718b248beb45ac86684ff0c2d0b9e21c82e71425177640e85f50bb92796712872d1c79278e11d825c93a713240eb41d183de079c0e849cf867e45324e3c22d016d2716536891082b705540ad888c922313544888a2c9387317c0e0829c93773c5c5648fc291af235c5554889965e1de224cc8890e5a38444b08e351f0e13ac24c499b954a0ce44eb44d789ae3d1a35fc2d50471135e30a8f4a847326ec4cd8f471dfe3cf46dc82390d7e135a4cdc88912a6266a29cc827049a14e403283f8937f1fdc44f917c914f1ebc1fc41918322229a3d7c0e90f5d266e113872d0e0241147c192e11be5235e320899a837f0b240df426584ca1cb446b85eb0fd61d8c26b89631b2926de4db89ac937738a43968e52936f233c51b89ff146228e24d3c67b0a81125e33c849693372ba452c8bcb13b5261645485a082a3164c0a841cb919211ea0e2c1cb038a049a2ebc65d0bae33324bcc1af0e5a306a4bbc34d0b122be249fc52525e6089a46bc8d71c6524de40e859f0a8102460488333927e24da048c333090e02424b7c0250b1217d433249698a220bda4a9c2650a4a146c844442f8c7624cc217494b956e222452882270a3611b2217cf450e5a) (ReplayFast.packedGroup 6 0x45440be85a3080512662c1806b0a52007c353802506c607940e5801f061a259a245c1cb0e31066e0358529260e05740cd4435a4a612ca0cdc06b0a5201340cd8bf5256a10d46c282b4886b486c0268d930569066e0358529260e007c90d804d0692055c13e85630b16125c6c9819b194e0ad21ccc017009a291214bc5491eca10d474840dd858e4b9c00b89bc81870d3417284de808f242455882a915e1007e012804701ba0cfc035852906220c1c0758ae10b16158c5728721052e205c061857104fa491402582d1003e118c973927917920d6a00fc2d125761c84256804b016600941bc83a7128206041f482c70f02007c0998b0717ea10dc36d84e101a20fac51787f11226081c0824297808e0c4414b88c481d7162c19f8ae5006e03ac3e04297804a0a5c40b8307062201ac29480dd0b160cfc5728563006e1f040f3849883631fdc3ed8538808f06c418a8399008e030c03583850a52361498b82d1057a0ad21ccc0c303620c5403583a71cca0e6420141b1836210ee21d806a85e7033c5fa80a1058e18cc197407d82fe01f20d8c305008e01ac0d880c305e609ec16883850a5214f498b8d85067e122a29ec3850a7a118c6c992e7027648b495a82b48a7b08b405b84c90cba197c5e4868e85e70e14294840305e609f2245c255003e0ad2179c0250ac60b442c589d304260bcc2458463169612861229150891708b405b865d0cbe122c1b4872f02fa18220d8c06b036210ee1d6825c836306c414bc27b0ef106c6023827d004a030c0358529047a08fc1a7856304da0a5c168858b08fe4544250865f08c5011e023806b0a52491406181b1087506ce5108a3e83630c5486a8529070e005492280250b06018c3008e650aea207433483a70a81011e0d8806b0a520e1c023825d002649140618025060a01ac0eb827d0ac6451c32e865f0365143e1d38b1c836301ac2949245036210ee573858a87430aa44e641b1860a01ac2948387008e097400b8013248a030c012857105a209f431981b30cf2197c16883a713f24b9c04c891d03621e1449841b3845a02dc347836903660a5c39740c38842057406142b5804a0e9c453840285274abc2c5424ba1a23912061c06b0842116c06180250526037402682c902ae182c21685290b160cfc2b190db13862314570895f1f6e3dd47d98fbb0a62217a061c29300d6108422d804d2436009418a82c905aa092c13d8bc9019e030c394809f118a4ad421683a7056a257c6c983d6856b3ecc7dd8f930e1a3ec2125c06b08420a4c18a82c904fa14a4012921b08b6158c2c5829b09fe364c02683a7056a289c12583a110960f5a1fbc3f71fc110864c4806a87ff43340cc85f4849b0a5412641d9847a07621fbcdd31e2e31dc7e743d7874e1c8a14dc4970bb90a4e03583ad04ba0b24182806b009a14a41498387053605741eb8bc9019e4ad404f923b0e450f5e0268529070e20cc12e921b004a09f42b19147092e364c2ee82450f4a212c0538722879308f445642dd8262188a15ac4970a82177214dc23d01850a4e12e869d00da030e035804d243600942948387115a226c6c98d8480d701ac02e830d018507ce057827c81870f2419f806b05361b8406181f305f201742ae833f0d061634047857118be302c14984210b7229bc15a8d5104f60284063832f139207f215acae90b2e2aaa14dc0c300d6023c63141f38186317c035805d011a021c12b83c90186009414d827b03e60ad447c829307ee07f4341835b1392057406381cd0e960b4215ac08f10c507ce061806b00ba095c14d827b0b1a023c2b882f9146207ca14dc06b00ba030c047857105f20a6c1e480c3085a01ac04788110806169c14989e504fa315c043825715ca00942b88305087603a416884590f4a057415a8bd111ad0a6e2c684030b4e07ce1498420818701ac40b80c282b70a6c14f827b03a103a62b1888316860b1a061c06b00ba0c3418280e904ae20441e482f9011a021c572833f011e00942b882d10562056c973813b16960d6c6b78a6f0dde21e413e86810c5621841ff8b01013e031c21684670166144c2348cbf07f212b40b182dd087607cc061872d11150b7646e863b0c5a179416e86970e721ccc39b877f0fd21f7432a86150b6a0fa43968f571e021c44783415b85a2023c2328d6102b609ec14d88d907ae10ec0f9872d1d063c542fb8f1c82b70234047802504fa220c16380230aea188c14f853d0aca056a1ebcfc50e5a3c62074c06b00ba204404780e90dee027c052872281d30b24035805d010e095c40883c915ca023c01280e908050ad65678d2b056a1984298805707ae172c7e040e984fa05241fc850f03de03a4985832d0f4a1a0409e4815902a18fa1dac08d14de09b41da48ad9b521e9244cc6790395222690e8c67125507ce7e28fc91e1e07cc74f46f7811a1bdc537488384e20b0453745658aca0fd2425c8ad0c72330a1e4c3c900d6205e188805c879301ac04783c90806169c33d82f900ba0a4c8a780250b12100c341867b0b1a15c4210871b133e1994264898508351086663859713150f26035808f1022100c02e8bb5004a160c2c4884b01660f2438b867f0d0e06bc396808b15a90f262c4808f004a212c043808d04ae160c1e485410916207444183f9103e205c2108b00910700940f381f50f5e341449c43c9804a)) (q (ReplayFast.packedGroup 6 0x3f920c6c0f905b20a8c4aa8927129e06344a842d9955625c4496818d12d901d60bf80751d1a3bbc5598ef284e3384c6de8e150c2a2f32132c8f71206156c1f4877b0e6a0b6445e88af11da09944724179886a21ac4e881791689079629e817704ba0c340b785850a12009413e8c6b04e21a741d785c10b7e079416484551312116c22e804d2616188c1908881064e0fc417743279ab60acc151841a85673f8430a83f683cb0d2c168872f064e0da43fc417782de14f4284802502ee16142c0855c82ef009418a922103c607943c987f92302259a0b7c53d0b0a009420a825d061a0c1411680b7066609ec0b78049114a033c49c8bf51792084c37380a1013e05dc8e6869d07a20f1c2a4416f8a7a09742c08585004a0b4497384b3018e03341e4924510a207f4159816e8793118c262854c86671054186853d0b021614012827d07fe115410983c9139213544c48333085d1156164825d02b205745ea8387012211521e4c25d045a02dc18283c90d3a029c1d781fd11290ffe20a83050a7a16042c28509004a0b44973857300be15941ff856d0e3115ce20a830509670b4429e84b304b915b60fe847a8acb153412e44158a1214f420a83150b021614012855d92ce2f8444f8b1c882b48840f286ad0b02161401289672302072c3fc841517c10fc621a83f1132909e619b8602814f09e449480a71195156e48d890309622482259c22d016e00942e085bf0e5e11bc3fc802317ea12ca2a6c22d016e16042e085bf0e5e1fe432283688a931704589449b87d2196c3be87fc85133fc482c904d09363e12121c243051114f60578509804a14242c2858110e514263128803003d12ce11f857489331b9c1d14477852a1f921ffc4c511850d7e46a872d1e3e3bfc79f849b1e8503c690e80f102c1099625a8264864b2f2440f40ada1be02b2055c0ab06490d762008b4e849b019412642f38abe175a176c56d10e900de012803685d70c1402e422184421a12163c21f107d0afe08a8868856713dc37c4011843e0042144c22105d90996104854c849300d4361424788f61c620e0c41510ad066e1ff84f722d506466a28df881d728e450382ff128903a611d887c815f009407580af003e066c1868303041e460c074827b019a0b448d491bd0cf219dc5729279058e04cc4c640e9815e066c075801f041e0c0c0c891bd15c902c60e08669053902be07582d302ba2f8416680af05a603ac0a98159004a02c427f82bf10ca08dc13e80e904da02445378258846f229406386f704b103a62ba801d04aa096a058c2cd02a620745bd826104b6090c11f828901d209f2057c0eb22ba2b9407582d302a605640128b7b049209f4057826d04d600ac47d926d048e1a2440040af81d60b4c0ae8be1015e03ac1698ae516f6092413e82cd02a6098411b825b01d2029c17581c502ba09948ee868301610996159893a849305744c4815302b200940e480c703860e440158005075d02be5728b7b059a0b4c075815d1312054c2b0824904fa330c05782bb046e202c2594249a182054c0ac8025114a0724063911f04b6142401580ed0b1d08e61cf9288846f29bc13041fd8cf22322075c0eb046e15c411c40eb846e07f4012824900d61264181852901d50926907835f23aa0b4c166867b15ca04bc47d8b3502be2f8211bc1fd061a07f41af82d323aa0b34179835d21ae0aec33d81e7046e098413e8cc3016108de3c380b104c107f600f81fd05a5088e876896683fb007c23b823703fa088c4b341fd803e0b3423b82bf025e00940fe8529009a09920fec237003e0b3423b82bf025e0094124815f03fa1624132c6691669092600f82cd057608dc012824904c911de11b801f08ee14f4462805d1e163eb46e390710aba1494019898908b6191c113842d0c6a3e9229ec01f046e009429e8529237e03ac02682cd025e009424b8d9303821b5c14e86ef04da01a44c6453d88ee08dc29e842d003e41c414587b88a7b08dc5f044b3918a41c223bc2371015108e495849f113108de11b801f15ca2dec16982cd025e084c259815f05e615cc49c826104fa156c53742f395ca04bc16382f304c2220c13e42f395ca04bc19f8bc923da152412d423788ee162400f82d3237e125c2c182cd0a7a007c1698989042610b42c491bf1b26116c0268647059a04bc31986650cfe0bcc13e8825046e24747858fad1c723e9401c8422846f08dc36b42f39312084c0268bc923da09ec49c889b05e6028441e84ff15460f4493b44778b12160c00f82cd004a11dc300853d8ae61c7223bc47704fa007c169856502be10b4166812f0a7a41c41308a6f04da247229ec27d0426221429e89e5123a100c11b925e88ef007c169856502be0b3409791ed0b8a24e423b857385d6096a23bc0a104f6457c2e28939003e0b3441e82f325ce17fc41c84768acb007c259409184da02422aec01f15ca0cfc01281fd11f614a42c588610ac624d42ae41fd859a159415d895f0fa21ee40fe4565825e202c1639071118a039c135855da3da09f22a4c2c701ce095229ec8eb0176065a29cc90705522bba124c5890b06180491782d325ee356490e881d009215d42d2824924a112ce1698d59008a098224cc19b0932007c181806b0d4e25bc27f85730a5203741684499803e1a9c2c1819b0692009403585290cba126422b82d1084e) (ReplayFast.packedGroup 6 0x225c43340b1880202c211cc2df045a497a08cc591105d04162d087550db21e2463c810481c30a6c159815705760094070821100ba0d8c08c86790cae031411c42bb861e259a159c30f17c10a6e14d804905050a6e200804d00d509a62a98268852706bc900871684e3095c02e42478986199a10ec03325450836200801a82bf057c6ea41d585d2093a0dcc203017606e20cfc439094904ce5078a2b13fe442451a40ab8506043408a813306061a541b180ab022a04cc1b18679018a03240128159074e4a244b34133818a03240128159062a0b4415e82e30cae0e7c4b340ab818a0094168852b04fe10dc10e86570156177c00282710f2604ca0afc17f1d4d05661888012812319e461d4013802600940cf809102a605644464091848e004c2008421048e004c0cf830d02ae00940af8a610ae20be4200827d00d609740488c6f10660e9c23c835f1102267c2c985a8838b08340ea815302b20712123c283033f004c123825d021a04540da82c9004a012420080cb0cae0704035827b02c201a4122845d08b6067c14d8293057d091e009830d059209740868115036a009402480c50196195c13f806d02c20144034823d048a28146e191a3004a1004079845d08b611e43338659010a0aec92382b284332b247e341e592561c620e0c52900d5064622b838680270f44200806b0a520974012830506220c341ae80130b06064432e865f074a07920c8c3d104ba0c14188830d0026160c200806b0a520b44012849703821b041fe80750432309463791d108fa42f42318191070d0866294810d022a03240629245086e00ac25084628383125c2c182d10a520974012840101ca08fc11e8b3b0c7a454413d826d058a31bc0158191870a091a009c2d105621004035852906ba08b41bc80250ae20be4079833f228e1abc57282c7183e157c26f81c10d1e09f40bb86c10bde004c03480b301960f1c23c84d1010a10140c882d904320fa43bd873505b627bc53c833915150866200821910562aac19c82a514b50ffe3198662816b42ac05a8ef4854737146df8e0f1b5e183c70c421d843a10dc151827e87a30a0c08a810d04ba08741e8823d0cae0fc621b82d087a30c141418115021a097410e827f05a210dc151c2a300d2195a1e4c00f1e290ea62d882ae873f127c1cf92de8657119c371849f06550e2e5098ac686bf1004923435b8ca219f47f543479fc6193c7f2433387fa45320e2c97303890c9e7e190810b62420a0d8cca7036101b610e806d00550646826905d03223d1217bd2df241623420cfd0db033d04ce099847e85e70bcc7318e7f07be39e2179c2f3210e0f8485742f387ca0f8c84042ef8a4a4492173c51707150aee70a8f6b219e42ca0cfc19f08fd0a8e093843701550a2e3968f1a84f328dc5128579147509ce25a8a3484e309cc13f4243804a144417382f6816302c4164801b048502c6132846508ce006c01280b10506031c0e684c5038e0b4406690bd021e4ba435c802b108a0dbc1d740b184ca006c14189ed254e1f2c1d7855908e202c44b34265803609fa121c2830bc626cc16842379c12213c700422187be0f5477041f38046105c49541e98476497a0f2c36903831cbc30487aa831b22a449641799556240c1518a5882ef491413e415b92d6260c15488b28203081c08041338cf2269a098c6970ca903c61d6826081bb14fc1d740b190a20972053c2a31101022e44e8a3a810b10d44ed89f3096227aa03ad11f0555006e284801b0b0e02ba00dc5090a7a01d40bb8087011a02143ea82d3059a08840458883057609f46b782370dce0eb421684d1104a006c14582ee811705dc29e808504b60b4c166812f0b0a08b405b85c10b7e090c237408580ea05dc04680870a7a009418680dd059202141a580b117a209ac53787a502a6084c1fd80f0810b0374164817700ea095c04680870a7a16042c28509004a029c5ea819502ba29bc37381f3026205742e085bf0756022c0ea90c3033607a4042408b82ba0bcc04587188263161437a85810b820eac09884cb2186122a098c63f0a8e3142053c0dd059205dc186807504ae0bac04680870a7a16042c28025042604cc41981310212319c1da842d02b6029c34581c0814f484405383ed04f9056e4e4897882670eb4099845f068e10ba099c4d5085a0eac4e4835e81bb05dc03a8257011a021c29e802505a2037444182c306b61a041d58a3c81bb01d4175817705a24b9c18682570a7a161401281330b3a0ed48a1815b058a159c0bc87f901ba10641d48546826701d41d6853d00ea05dc18682eb05a24b9c0c682570b0a142401284650266075c0638a6f058a1fe432586030e3104ce04384cb03ca02cc0638a4914de04cc1fd84e083cb4b9c13e85751986008c276418d875a05e62328d6109aa10ba0bbc05d00e902c61948bd10c2101d603a826100ea0b4c166812f0a7a1614284802502ee0b0c3fc864b031a09ec02480b102f1063613e826b02f309e44b3417785a60b3409787d502ee05640ae898901ea0ebc8d188270b7e1bba0bbc95f02df1f4451c407582de0be429e8571004a05dc12e830d060a08b40f2827b033e1fe4296823f048a14fc1d783fb06f24914025807505922f443d240759ade02cc1a5802505a20ac4160802b018e134449c846302c61014132817904e201d40c682d98566))) (q (q (ReplayFast.packedGroup 6 0x10a65fa8160877f423402a83bb074a126477143bb81e644921d2c17f08e242321b4c07f10990d6e28f90fc833f1a340cf41f3802e07ca1a7c06508ed07062c281c0838b10040e24181804a06021a6d2c311110b1e20082c686970c443e643498802032c163c283038a09f210fc2010406081445841c581e6158c13d821f0b16451c0e086252536023c4378075075e071440587f7077e001a0e2c86f00ea4a6c0e2862502de35244af421f811e09ec10f886f00e9087e2c48563043e203c13d805d18de16244b38be123022ffc16343338382162a174c33306920ba42c3806b003645142c48583074e0094407860c85d3006c009801b011e0ba21a4c587066601ac00d808f248a0ba45124333803626c451242af855e1a8434d8af0855f2ab434c8ab081f73a4407d8ef9055e3b6c602850315921cb471183d5085a35842238ee702734b5c24e8505015210a4583813881f703ec157806b1d823b6c7488527003603cc0478db1030a362a157c1f1075a36c20f8ceab1dee07c477c85b1074e3b7c23c8e9083e311ec1d38edf1a8a3a4207dc3491b62083477c8eab055e388c77b80fb1dbe0ccc1f181f0855f3a441578edb069236c42d58ef708f20e9c76f42af841a3be41a48db10b5618a401982270e0a1f4c87e8ee70e260de4564872d07be3bcc216820d0b861a9415784ca86930eac76f83ad1d223b6c77b85ab0df90d1e0c2821c86670e9c76d42f787de2d9a162c561093a2c8447a8023085212bc27b865f0b824b92034c22d016e2f2403280690dc50ab639d8f30852700ac002849f15ee0b120b9c17306b60d1a124c3df108d07e60e7866683e300d4124407f852631ec0fc81af01661c5c52887090ec6149c0208293039e0ab4343867f03e20bdc199807f19e216b418c8c91165633746c686631aaa12ac2678804866710f439642f783f206bc05987171ace11245d38d5c852702cc0fc82ad035e1c5c020829319623254654844f0fbe1c1c3ec84950ca2325a149c29303f20bdc67680b3055a35ec33f86870cca0d3c1a483330c76193c166806b1ae90cce0658ced0cfe1a1c332834b06922722149c67f0d0e199417b834f06922474149838b019612f44f7429383f206bc0598443052507e6199804903f207dc1a6868d06924aec18a8c09018a21744c641f986660bdc343834b0cfe0d3c1a488c5196207e40e78ca9192e1994222815d141907e617b869103f24ad41eb4333875a481405b42f78d2219fc10685c2838b1f3c6128c6f038904ce51d84b11449001e0038db71e6e3cbc2e88efc800f0a843968deb000e3e0203ac15904c1004e1fe8b6700ea451404a8497011e10041e8806b04f6031406483a715a604cc12e89c7002504ce24b8ad3022a043401282e1112e0c5414d89fd05ee3994096845b19c20afa03ac625228a02546c9808f0802160c1e8827b018a474c13083fd144a01d40998a25092e0b34169812f14da0ccc45081a51f4e48bc405433399c2072e20989668267457c8e888a1026505f61b083ba812b025411680b70cba197c1b48025011e160c2c4817d23460e94199417d812a05f4012865d0cbe0da440e8625011e0e9c551826112cd05f604a822d016e023c0ac843a812b197c0e584a50b1200942c1809502f912960e5843b8b12160c8a280250cbe187c4bb83148397100421d89ca82fb0b4c1b0865f004a197422c85830b12259c0e581f702f912861b0872e83ab1a0433c836903a9122e91c880c875303cc32b805122490df661892cf090a15da03fcf9d06fa405480985b100fe3dfc2988f2d0a423224796837d0a6e40521becf2d00fe3dfc1d48ff920260df42988a510e061ad438090cb0a4e19d45ee8006875301fc7bf8f2d075a404c6f383a70a3614c401980532006001c60082a708f10df622f8de680ff3e74809837d0b6201fa1bec37d00ff405423d807e86fb0df479690130752400c23c84ee87530e9c1bec07f01e63cb4809851b1ff2010452887090e0a1c0c3b187d30d6a43f439d900720062e9c1be850307be393480883ef0f2a4484157c49d1ac101fe7968f9d2026122c7fc8a510e0a1c9403f84a11bce35148dc900300a214fc41387f7050a0abc1d485ab202a006c199806b21ed12867968f9d2026122c7fc8a510e061ad428d83ab011e400c00d873b0b62405203fc48b1ff201fc6f382571fda3cb48098a510e061ad41d58b97200501fe7968f9d2026122c7fc8a510e061ad438486c9174e333c038807f04c2056400d90150b62121c272448b89de3cb48098d45074e400a23dc0f3003511e628d86fa8573146c15c840888eb146c238c055043911be24e8ca6849316c428a824909d215f222fc08f0035115638c847b00bf009435c805e88730d8c16944358bc629ba217c3d10ccd0d8e1e883630ccd1086537805c86c70f441b14419804a245a0e8c1e50036032c0e8921b261a0eb461241d183ca006c06581d113a64af496841e58506199c0e7918f182644640128ad305a2295c06380cd03c9105694481f311250f46012801b073f023c48b4149829209fa1c0c01b05050d9600d866686c7073c141435f9e660f5479c435d8a420d92110ced904423b541ec8ed0861f27dc1c042e990de0562095c12b10cd0b6635691b4858b11f423c86790d0212a425742bb88ea049a159c78f0c3a31ca14dc11302b2) (ReplayFast.packedGroup 6 0x4b3208ec6d1262103e6327831901f102a60e680a5093a4b5c09c80a90a0a0caa07fc64f186d03e63a38bf281bf15fc90440b98c2a03ea04dc20d00d5024e2d885f880b30c1c17a400980060e9c01683e50136002402c9093237e0f3c7ab9091086646842e587070fb24414827400980120e9c1d68e0c8013024c1f2802d089a05fc1d390932122127422b8f5714ae2f6c090800881370e9c84c40938882048c0bf8bdb029901661d38edc8007000c7184015879e115c1c38015002e0d4a001c02d00b238841d38e6b01723a042908003075a024c02a8d9c80071484216845d08b639e473a864d0b960a4c3f187ed0f1a1c2c2078003044d024e1d38e6b01720dac10a8bb307620eb49838d9d09ea00cc1a382271c9e1c0438487150d661b241c7911107260b241f584e90a66392c86f83cd1c6e024c04d86b104ce049414880df01fe0f0a05cc46908d639d422d916b09ee4c1a03cc39509d6440203bc6cb030501661d38e6b075a36740bf80550a420872016c12d07aa0f740008e63017214840168e21075a0e9c7408d9d1cd600cc02a83471c9e398438387d90592392c2e68e590c9e441449f8487043900b61d683a71b3a0eec735400180b200b405c812d07aa00040248ed72112010c8228521044e1c143e98551235e193c38387d90e121b94703844d02fe052c08e811f220a139c0d685c90b8e184c7038d0f1a1614847e285af074a03e48c44059825a0f540009089025a0f5400080770172016476b80791c0e113409581a7227e1c243728254825704b41ea80b900ee000402c8ed700f21134703852119821c24372812b01e605fc1d2412b819e028c4a640799dae11340898ed700f2172c2e6907b1fee04ac4f687e71f1e024c66087010e2a09a418b92e705d60b4a095c13b004a06bc0e381cd06de460c0154079807a2fc48224059825a0f5400081af00ee02e40e7812b080e10b422c907b0b9601641d5853720d61c0423584250016079202cc521035e073c095840708b241ec2e5842d1c0e00cc11387070fb24414822400180ee02e429080011b0e0eb470c8059074e11c484c405982fe07c422e81cf003b04ac8bd4001875a007422680b9007a15c42908077032204b42a88cc10e121c1c38286e50d921f643e9800109ce15ec305861900b203cc0af817f00f1057e5ba80ab1bdd0006290864f1bf6113466087090dca05fc000821c80b304b405c8077003a0e9c0af844d19821c24372811d0e0e1f6438086b3007a012c29085710af216cc2d785eb09ce13ac2e485c700b205ec0bf8dfa82f7012c0bd4059823e01640bdc14b034e290202cc17f02f612147068b7716e60e4c02c918882bf330438287d30e0e1f6422685210322012c2a88fb70c9e44148d785c90b8e057c66087070fb2113427386130e121b94000814b034e033c051821d16ee2dcc1ba82a284ab05fc0a5421b8a42201a00ec3a700ee064400e83ad1b5d007605c852100ee064476e804b025a015412a801d085a115c10d8eea84ab00cc290855100463a9c8928227236e1c1c38281a70e921f4c76691af0c9e0aa419e401d80ee43cc05c8521032200740d38ecd227e193c38387d90e920a4c19d8eeb062e459c58e8924803b01dc70d84f321e602e429081911dba012c096855106ba11a458e80550066089c8db87010126007405187150d663a6c1339111050a095474b435d80aa02e4290812d22ce3bac286821b8b9611ac0f2870122790646025819080ef04b41ec80b907aa420403b90b1075a384c019821b030a40cc411913f0c9e1c1c3ec82c9201e173424a8487127d086e09683d907aa420405c8521074e11c48494077825a0f541ec90811dde0eb4709817f2162113405c852100ee002c9654077825a0f6405c83dd1cf2384c10d83d52102012c290836d007a35b46b88551044e01dc38487070dca1f640a585eb09ce069c2e485c70c26033c0518f9106ba183c2c982a70b750db607983be843704b41ec864f20b902e609683d901723d9a0f2c6b30f1a0e3c1d9840a817304b41ea80b91ea1064e26484c714ad02e605c83ad1b7d02e609683dd1c62012c05c819188ba01fc0e7812b02c102e60968e8f017205361d38f5681730f7471881911ede113403884fb09ee144c0258389029a3d8c22b80b90b9a3cac09d842714ae079428788310bf6179a05cc07118e23dbc226842905f20154018855106da02e4305861303ca3cac10d8121225a444c36f86e50d661bfc35887eb0a6a14cc1db85eb071e19240c941e598e210a461e8f6f009615c409d842714ae143c41880ab01463d1c067864f03ca264a05cc44d0172109c234928b091d02e62268f2b0bd2048405c44298c4a0acc4c8414d9ede11340a6419187ba38c4025838703220e9c2168f631eae0536091803102fe11ac56e814c825b04b49194293886646ea096c29320e60f7c84f812d1dc6292c7ae43a5800201da096cd4b0092073c0958161085a2b2a095c12d02562fd2149c3a51dc63d74149845b2136117484f90a7085200cc82a822b257e4bba1d2cf5d074a10a61d68e0e877f01dc00584d2874b14841d383a4877705fc238429380960e1c1d68f5d074e144c27d8e0f211a01541dd83bf052605fc10e4293a14e427c32684451a9615c4771842903860724333913f0e0e054c06387d913260a4c27384851605)) (q (ReplayFast.packedGroup 6 0x39406a8401008e026401380df01ce03a40c5831d05620c1417840e9855e289408889dd139a27844e089df13b208240f48301162e136c2f889d7250a1d32072c0e701be00dc512811101ca08ec622826b1536121454b40e5804e00dc512811101ca29ca073c027006e289408880e701ca2894088817914e5039e08080d501be039c0138099006e100402382af144a044407489cd04120d5c4e0874d047608bc39e8233188903a608080d501be039c013803701d203da080c027008e28940888179150903de01380d5144a04440bc8a7681d3289408886f30e9a1cf49048263188a08ec53f40e7944a044417c80e90bb1037e01380370802035402382af144a0444497898312d6256c4c3834103d208ec092897b188a268426e859104c609ac4b2862f24121cf439f874d0f861bcc2f882f901d225f2013c0d5006e009c4978141008e261c4b5840101320abc512811101ca259406f85951341037e200898305aa17cc17e80df0e9a4bd206fc73d0222482413191cb23a625ec2c68c46804f03540138aaa81a700dc2ca8a24804f289401b80990b2a009a04cc03701aa289408880e50c81009e17d8209006e100406a8047055e04441ab874d0e7a009c622826304d60642013c22d004e2baa023c03701aa2894088802501ca19040238253063e0b1c13181c5045a08f405986570696026449789cd004e277a04cc2d5110a1004069898312d626844b2814125ea17cc0c587510eaa1d3404c87350de21cf40b1816b05b606dc8f0897d056204fc4bf841d2625034e16a8885080208040b28aab004e034c54d818b0131034e97a810081331d443a687350e7a2a2416f404781aa0444512803701ca1904129831f058e071411d80b30696221453989c114ee2a0c1028b170eaa1bc44cc84ad0ccd00de06a8037022205b404c8641144a034c18282e90506178c8f6814500a500de0bd816d01aa0abc02381af01a62894088831102b600dc471890711e6059c19c80270e9a08b492f825d01ce061201bc0d502da2894069815b025a0c440bd81af0222009407b80df155a2bd45778101090e08b4128818d006e097404683b50036370c01184170845037e06a8a2501a6056c0b2834506220abc02382f902220aa455785f3003627d4547818b0c5e11b455291cb24be098c11680de830b238c4778907120a23f42f986be828b03540b681af02b605140c6813f022227d42f18283019e012c41d82d082f705b40698305144905e618280e882db05b457580d502f219040b68a25022200945558b8724fa006c0c191b503e64314537825d13c608b44c0802714fd05e6512811113ea17042c085850b3a009413591e7228607bc11f847f03d61754198416d944a0c440a1c02507cd0506102896a824b2894088830b047617f43fa92070106034a06ac1110d2a0444512830d01a90396072802502f50406540802715dd020e0728025249e08ec0b6826d0822020c4ba40d381a6289408880d58f4e453c86282610fce0e02069c111144a034c012825b047a099413688d305a5034e0888185144a044482980d30c82189451280d510a5034e512811121ae056c06986250bb103de53b82a91501034e0698a8102b62ab45128111003627d4320862515de009c06ac22d04b5034e0d7815b040e289408882a914ee034c03880fd04b208b400d8a1f13ea2abc3208a8f216a062c39c817f1525034e0ad8165068a0aa443f81af040e03dc6db8b5101aa1ce437680d3030e06a46f440d5944a0964116815b055242d450f8aae81a7081c37681e1030e034c06a8143028214ea07bc15b02ca0d1443f81af040e04440928187027e050c0a080e70c822a3c0c5810104c609b43f380f703121d043a1873502f207820c4c18b063a0ac416540f781ee034c06a853b1c4d05e608884dd0ce608e455241018316081c08891cb154a137406c86bd0daa0404059827c824b056c0b28345035e081c08886e90dd61cc439e818902f2039e13580e7024905e60b2834502221904547818b02f21b7406885bd053e19b48fb41798222137433881791549062634185a7154a137406c86dd0312062c9388a8e83cb09441548900824b1f9c09241af93ba0e8446041ad914a0a0a0c8ca9913b64824576418d95b207fc47f4185803627d20bcd137239504460bc81111b562892088cae914b204441538902822328949438178821701fc0128369021604441f8808282f31ea420081788307100400d92a68273161c35285c281373134876917c80a73b340298ecf0272060c6d38e8901363b0c1d384791d89060e04d83ad1d8504e62d88e9c81373a2403f80531d9e2b24278872d0a060f7c1ea8ec9085a387c76581391d8d014e00d82c70036023c6d381c5080203cc0128e8901363b0c922852901f6004c17785251b0a014c02a83a907fa474c74a8ec522fa313430381f281373a241bc85270136362c0c28eb482f709ac14e8299047a1a0c6358943065d057e5538abd0af22ae20a6c26b065207bc245414b80023db2091c5e30fce0a0a08fc02d210d02de2e5812308d6047a03fc07f016e08b40a583ad04ba0b820a5c07f016e08b40fb867f0d1a096c1d3862708fa259a096c21f117e0632095c2c70701049600d828080ff01fc092838080ff02cc03f4125811e21ba090c7d306b501fe03f8a4880fb00c403e411f98da) (ReplayFast.packedGroup 6 0x35c41ef84be822706dc07d89630eca1c2c5288c4280ff044c5a4807f004d04fe1ef830f097d03e609f800d09ba111c23383fd15e501fe5b783df16f9013601d8b9d02262d5a006c0fb09b2136c0c781b5009a01fc5f1844d001a044c5ab817f131e26742098996801b06d4610800d031e03ec0da807f17c6113426d8cc10e021c243b387a1013a1f9c9018b56813b029405181f080ff013463d818e809b03ec0db81b51a2a147468081eb24ae1e343f18be719d100360da80fb036e345428e818f09b2073c5f18ce9089a193c0068d0106124c62006c1b501f6063c67481cf17c606dc68a81a7089a003464080f91972033406380cb004a071c0e6807f027633ec015809d00d200143ba8c5d19ea1da4026400d8c9e137426c8c21007a08ac0fd87010e121c1c68087670dca1f64237814f220a33ec0068c9e83ef330461041b5836a063c07d844903ee31ec0ff872d167d07fe224803523921cb461941f783ee00d401f8b3883ef03ec22481e1165a1d843cf821f167203ec224803f03c22dda0dac0fb08920eac3968c271a4a30fa0c7c03b031e2e720d4c1b50ee620120c7c03b171a00ec07d8041089207845db404d89ba136c474403b836e01340c78d15007606dc07d81ff1b05063e0db80fb074e0eb469c8d8316fa185463b8c42809b03ec26e84db03520e9c1d6804d00e607dc30a84890f321e7435987670f6647d4615818f042907de26e84db1a662ddc02a838f0ee21db43b5870b0f6a1ddc6158205031f0f9425f407389ba136c039876d031e07dc699418f89b618548fa8489247e349a039c4db0d6e1e7c92b84890c2a357a026c433009a349c5b48d5f0c2a31dc619404d89ba1114039818f009a30ac3bb879c80e713745ae8b7716de47d400a876b0b9e2d8a026c445089a147426e84db005e063c6158bed14021dd42f08769092201cc1c78be9009a081a0c7c4dd09b6081438086b3031e085669080151a59081e21684dd07ba30ac3b386cd18ce069c9374205840a4aac6b84205802a35346308c2c835303ec28e84dd09b2136c10a8d0f0076081410383e303520c6c699875b0ebe353435987d3071a13a48778d71093a2b8a10ac0fb042a00ec0ff421581f6147410a8b57075633d48fa861506cd085607d83c509ba136c38087090d661d9c3d091f5185633d467d861509121134219844517c6340410a8d06843f136c5fe9309240508561f792f106b24992103c20501f6148c18d803b036e137426c821d165a08543b08d831a9a1ed41f184bf07de081c6b8421d889203ea10ac0fb00760782103c49d15a1081607d803b2392357c0ffc44903c107de1c7805516ed07c6640809d19f5078626d81e083d710cc68041b7836e006a0f4cb2d220647d20f0c61b165906de0db81e083cb100418a82d10d5e030a0f0c1c504f906de00d84dd022601d40d7c3fd1455056e41a8a1a81f703ec6c7815b08be2e0a0adc1af1aae312407d8d8f036e34fc17b83a7177e346c564872d09e20f842168d6902b635f20dbcd89036e31220d7cd89035e2efc07d8d8f03c22e0c1d5827b1a7e324c8fa90d90139078662481e503c2324a0f2c1af177e03ec13d8d8e83c300cc3ac90f5013906be62481af1a360eb41d38b831a7e36240dbcbfb23e906be293831a81f703ec62441a98a3e305a07dc0fb177e06a42818d1a81f703ec659419189ba136c0c740fb8352346c0d787010ece06d46ab80fb0a42064469f83ef004e44841ef8d7d093a13c46b441b587aa48a20d7c0fb006639820d4c0fb006614841148d8909ba1acc62083a71a7d03ee5c180fb177e06a468d83e3035d06a607d8bbf1b120e9c69f87bb0e021acc8fa40fb81f60eb468d40fb8086044c01283790352355c0528325035e0f7c6be83a300fe03ec6b48a51087e1c043c6840c835f009c65941a989ba13642a883d5077a1d9c3ad88488323010426e84db00aa089c2ab838e831b0b44169830702c9062e8e98075049d06261fe801a830f054c3d7418587824a9c491417d9e5e0f8c79c4117a23613f488d8841022d05ee10590e882d705ac318417980d60a0a0b6ce1b075d05ae516810b858e0314085807482cf1a6494f40a984ba1b04130407f80fe02a20b2c07f1059058e03f817c82b701fc162407580fe01d20acc07f0941051603f82ba828301fc14d412d80fe0562093c07f0bd902ae03f80aa824b01fc121411780fe045a088c07f0dc5041603f8436820301fc15f400580fe001207bc07f09c503a603f84de81cf01fc1f640e580fe0e4206fc07f06dd035603f81b481a701fc0934099a4d6104c253408380fe070c46981c90009011e10582a90b220364082828c803b01fc00e4027804e03545554037a4fa07cc5c340278222020c2008037004e49f40238b86810700dc08880d5004e0d2429c815b090e07940c68047803600940ae827f00be09bc5ff91811b8611fa01bc5551449009e06980df004e026401b840101aa011c157811101ce03941a180e90402062c0418a77150a2a0c93f8a7d0c5e059c26d85f10eaa1d340f087bd0e7a4982041c0df01aa00dc20080470132009c07380e501d208041578a25022207a411d84110b1a03dc39e873f0e9a0404557835705f21fd40414101868604045588aa5155218bc26e85f10f8504061808b1681ef00dc0888a25047610443448c4504c6)))) (q (q (q (ReplayFast.packedGroup 6 0x6c04a80e307a2135422c921b085a189494d80f3011e0ebc1fe826102d2001c111880a81ef03dc1d740e385a602561e8801b038a023c0e0806b074e486c0928095070a115c2688333046a0cfc9728d85102a47e431f80e303c607b403781590606062a0acc0e3025a2b940c681e4824b486c0e081c509aa13341c3865f1ade00644bb81590731044e092811282eb012c0b2c0cf0036166a0adc41b133e0aa419040a9850a02a20a7c043050504fe78e92011f91027604e91dc827b13448b984508213042475f8e870a4204fc75b83ad02790426743845f1b4a042409fce8710aa1cb2084ceb70212146c75e413d9b4a04261d38eb9172a3af207ac36726350336200802501ea006c0c181090506178c06682408213042417c81bd104904964ac83011025044e4368a948213083417c888e81eb0be40a180f5041a4a9c01282830bc60334288898c81eb0be48ae880a81cf3f1c3c88fbe81bb056c467409f838a474a04cc615007a33044b0870709d61f6459440918d3e05ea036c027137500de1d38401003645cc01b8bf501220fec1d580fb0bc609fc627806d04ba45f41a780a905b20f04135809f03da11cc8f884d108c2026204fc40105b2084c1e092a701a606140d2926b013327241bb927c80db00dc1d380990122100400d80b10f9613542238a2c806f0e9c200809900362f0c06680c70756488c0d3809107f603ec01280dd04ba4a9c00f917d00da24ac0f9811b006e10741e584cb18a608843a281470896027a06ec315112e259c303898c813f05fc11b409987f60e9c1d580f522fa027c1fd83a7075603d48be80dd01f61004073801b254e45cc130876f104e05d416c818502120f2c04c8be0821328944d5841e81cf0fec1d383ab01ea468c8be802507361f5c13087f681230fec1d383ab0802009404880f501ce020c8f640e7a2fa027e04f80a3239a098419b4091874e03ec0848401003614ac05881c9038600140e7802501060b2405180a501ce044c09287190a560e742e18677012215ba092c4730335044e012849308e61bd2084c0b1003903ee10686a881f30094325890a81bf0d7c79740c1a1be09fa057c0331dd1013e066804e813b437c8e64067a48a26240eb4065850a08c4334400d801a1efa02cc05911163c3a02cc041007a3a7a015ce9f1d460f54754401f887200ac1a48363003e016426480af18260b440c9845480b3007c1a480af0ccd00ae1e887ca803f0c4421c801f0f96161c00fc349237a007c14183490056006c3e5402b80b20b4421781cd087200ac1a491bd003e0744063827f0a560194033878b0c7205942b5824d10c5019e8de802b062a10e2032c4ff0fde0c5202cc3d103f100ae012809d00b200ac169809f039e234c24b8065100100ae02c809d013e079c0f78349004a00ac0e781530592202424b87af024900ae1838059013a027c0f381ef004a0b4403181d305ca0af426384c90056019c09e4059813a07d40f381ef237a01241688e6503a60b4c0c98059099224f204ec02507a2031c06686670a22044203fc52f1ef101e60cc83b880e70094041404d839e007201dc17f08e90036006803b009a01cc1d68b3280e700ec026800d176e03ec0db8bbb0a3a0e9c30a8ba3186243740c8404d801a03ec0268073075a0e9c94793090c2a11345e28c7717d101ce026800d01f60eb41d3807900e62ddc6928b5c80f32ff46928be880e701e40bf8d33184e01cc3d18c6080f3136c0bf80c1032101ce26d86150919013600683ad009a03ec03c8405086601ca03cc3a70019013600683ad009a1acc1d38079246a2dda03cc00d009a1acc03c845b00960e1c28983a701f6064469984db23ea309c30a913d0e121e84244844518f634b203cc00d075a136c5b48d5f259e0e9c693404d801a0eb4380804d16d24a4c6af404d8f8a1c0400683ad009603ec22d8387074e144c026913d001a012c22d83870a260e9c07d8c3f1702309a026cb7716ba34942228c7b16dd003607d800d009a4ac410e804d801a013403f80350e5a06dc07d8c39027e310a026c04d001a00ec0db80fb09b22e7468a8d070c9a037c67d80790e021ec426081a70f0e07dc5f1407980762e7407d81b71a2a003468380df19f6193402684d9013a13040d3878717c601e408487ec813b03ec0db8d1500fe1edc38581ea80f303ec35981b71a2a003468380df19f601fc26e8be300f233d41f7846715e501e626e84db00aa01e203fc04d004a003401d81b701f6136403f8b9d1a2a341c5ab864d01f2037c67d8325034e02742608be30f6e042638581f681bf0f648f1409d89b2069c0e181c90982037c3d887670f1a027492b81091a0103e603f800d029d01fe07d844901f20134012800d036e01fc6bb8b6f02262fdc61c80410352351c0528787038607240a980e48227003407d803f075634b40f48d7080ff06dc07d807f188601040f08d8280ff03ec29183df00fd03e607d8523001a00ec0db8bbb175e0f7c227807f897e1ed43b0837a809b003407c804d022606dc03f41138076023c59940f981f200340898be3036a06dc68a80fb001a341c326851d038e1fb438581b71a2a03ec0f5d13f1841071e2f584e70b9a186466a41b5801a044c0a7d2b101f5044e0a78112827f148c09f414f81f611240a7418f87be009a0a7c03501f6258c0f087610f6a) (ReplayFast.packedGroup 6 0x3dc1a4808f021a04540458075024e02aa03ac0c9021601e4002808b015a0d848a28025018a050406a8b35112e03dc3338c13069201d404784c3020243547af8c7b0135022e07b865300f1001616682d3025e01e4012834900ea023c163816f022a195c079827f0cce130c6dd8005075d01e62008079250e28dc03c83fd01ee09fc86f8283016608449438695252e0d244d68945147628e44ff8a25145608040ac84870646283c5168a35039647e203cc0790216286a03cc10b1476042c03c8349080226b419c808b01c209e407240e181c2042c1a489ad01161bcc3a787e90eaa1bc419c807900ea03ac58c814d1f3e3ebc51a827303b60b2407b854b037610fc07140eb81c2022c0858349135a01e443d8a0f1292098c8e58119144903860858349135a022c379874d0e7a01e4530840114da03dc4fa8a0f2412098c14080b302b22892045c2f90c4a042c50d834900f2042c20080e114da0d2403c810b147626ac4d686f30e9e1fa419c83fd145628943ff84bd0e3e022c51a40e19356298420080e104f21682070c591035d01e6085816680eb042c0758075074e03cc4d7808f01c2063403c40e1811e01e407080aa82cf100451b40eb80ea03ac312872705f20de40b38a248233251408c8a2a82cf28ec50d885900260e7c09580b307d21e043ab86f3135903ae06c80ea825b3c6c7f58fe701323aa2075ca3900ea0e9c079860b207226bc056c08f228a063203ac3a707fa023c200812d00ea143c0858be1147228dc51283850706004c0b380eb10b228ac5039145078e17cc0c68a3507660dc443b80ad141d059e200827880eb04b4047807512cd04b62008625025a28dc512857901b228ea0b2c819134505562158b0c82a700b46884119841204620a8c2611471052628b92c109f1051600391ec827303dc21a412d811e04b209bc4811175045e0be8e2681df120c243891881db03dc13f40e781ee0a02072ca1b02a227fa06ac1ef03c6035409b82d081b7036c511831124f9036e312927c81b303dc32940d38a02092407340cb890e28e204ec4f914a24ab476b406380c60a0a044c007050501e681c80738c4a28e2001c0031cfd01ae4d4816680a3080c05d815880371b4409c401380d6007c009806b003612b403c8050803728ec039806b095a014404480fb00d605742568073147601440448a1b0d36233c4d583fb14560364461801b01661e0c0bd80dd22e60272044ca3704f2233c0ae808914360aa410583550b4210c417c80db1145022651b859313fe022458c8430811328dc2c989ff0112022e58c8a0e8113233c50d8a3705521a6c044874d0e7a057446182d101660ac48f581df153d020e1078199106e001c0e9407380a2006403584ad134901ae04589ad095a228425c8a2d06ca05dc4a282010c6e01ac3d68945147226ac0398189010501ae4a2820100d628e44d583fd010601ce03990e0810728ac2008a3714361a844a281a303422c2c1ab87550f1201cc67083b121be492c95491d313fd01ce20984851465011e180804680c7001c0248164800f22940638007004a070c0e4815301ca0972003c0cb018e0094024800700c6488c18a82c900362294953896880c7031c02e802500c6020c1d74063874e018c02480c7004a4a24003858e80c7031c0248403000e07240e1805d004a073c33c86810d12067c069815d02a6234c0398145056a03b4031811681a7070c0e480c70092100c012851101a601ce0128049030d001e07d80730806031c0038c5f0e4203bc1fc88a505920522077c0490386017400380250f5e03bc0aa812f04fe05b419683f280e7031c03940af94f6100a011c02305b901f602a807c808301040574029805207ca0c8c5191a6d05461528150828b174c0a2418d825a0c520c5ce7f00060bca0c2d1cb0362497a0c0c2f905a505de31b84c3104105c62c9850682df0b4c0928d5882d30eb4312802710e209845144167897624ca0b1c6d50cd60a3a0acc57902cd04fe04783248247023c00d81228267231c50582a914210496024812a81ef006c079c401000d026e1fe809b075d03a63fb8b35104d038e09f86c711c2193c78d8cef1f8d030e33d92dc813f009c7db40958da61192042c037075d00060008ef480d71a8c16b4067914a202414f406389462c1495a4051826628d200ec02d215d00665128013947612dc5164007800e006431240078032006c0478261003a004c11a81c501e6001c20c827d018a03241698d590f4a01440b7895f1ade3524042880b1bda443479a401d80324a6c00d40198032200c00d801900d60e9c0098235038a023c8a081770cf20e1413e80c5251204b44b340198036004c0e08d85013e01ac9728333046a001c00c86af01d2157c1d3801b038a023c096831503aa007431080c302e205dc168842d070a20cc421808513920a2200cc06b0036023c00981c11b0a0ccc2af812d0c16027c1d392e5067e08d457281c5000e2b841838019003a021442d895f03020e140bb401d80ce032c4614019a55e185c0ce883110660b42009c5890b0600740358013070e00644078589003a01ac00d8013070e00644c483a7228a023c003812d062a125c6c9895d00c6150440e40138036004c163401d85a6006c1e881c504fa004c00e40078036023c04a80e32436001c32f865d01ee00940b1881c800f)) (q (ReplayFast.packedGroup 6 0x1a4095803d009603dc0ba825d070600dc03d80fb01ea060c3c18d1308fa007413f81d9110e18f203dc12b007a05b4034812b006e060c689847d01f6023c07b817302c901a6095825d00d20fec03d81cd01ee09fc0b5814f020a2f5203dc12b011e00dc049403d810a04aa017c53100fd007620d80a70219006e06b8b4502c605ea001c0b3011e03ec048925902f5000603e831107f60004155801d0102009c07b800100060e9c00d807d01f200b401e90a5212e00bc07e8055012e01ec36286cf017a069c26a80c308ae02d2000c01d075a0e9c000807c803b020401380f701da421c08f80e7214a0f4c00e827f01463db40a08bd90e59047e07b8081004e0fec155815281db0204013802d01cf0fec86f80ec81030fec07b808115f6047c094408180fa0e9c1d6800101ee0fec0948e451fce16ac07390df010104a67f381290059047e07b8fe707f601f401b8001075a2bec060802c81033f642a882171e3101f6130818300c201f407b83fb075a34f4040801b023e04fc094411f82a6047c01690a507a600740a5870f09a902067f38fc5005a0f8c09f8e4480fb05a40138afa800301f401380011ba901f61fd80f7000203040404001875e012c07d83fb01ee060c2f1816d018203840d3800715aa2e1c016800100fa425a08ec12f0841004e08e80131f423cbc81180f7204a16c4150902307561aec80d411d875a004e6f782611b8e004c51c86151be103e60168003003a0f6c85240f581ee0472011c0170045037607b917281832d9c06040c389aa117405840bf9c4a3c6478780bf1e2102de2fd80e081133c747248feb234200e428187010e121c0c7e486b30d921ad41d383ad1fa60df46ec40538292014c06e80f70506178c13f92a70d5a4c4467c859901864b5416082c30a5603e2029c05301ee0a0c0a48075a44605b2029c05300260c54287896680a703743ea8148807b35cc1d68152802703ec009880314d9004e09e80f7007a02240298803002604f407d830705a24b9c03a4053807a1c8448f403d816e04cc07d8803027a03d440b805302fe00f2099c0f713ea200c329895e816f004c09e80f701f604940ba8178802704f41838803027a03dc4fa83a701f603dc3298159050603ec099862f146e1a641bc80f705f202cc0138063002615e424d83e9066a1dec1688a030e6a0ac4973925d261e286415480b6827b0b34169812f024a03dc095813d02fb06b40ba417799e6027a09ed0e50dad048614a863c817302e475340f3874e3c42050cc530442102415c870520d2422c0909094812703dc1fd83af02de0284079813d011501065e180411ed23d9c7b58dbd01263d3a020c041044e1c243b1817702fa3bbc59b908082fb05f40428a3682fb16c41938b371de105de7028a4b1b590016002890e804b009420a4175800a29020adc00502b505be0029314804700940114063800a018a057c005015d04ce002813282db00140ba4067804a019a0b5c0250735037600280dc82cf00942114069800a01a20acc0050365053e002834e829b00141eb4149800a326a0a2c0250f5d050e01281fc828300141d14137800a1e1a03cc00500f1049e0128622823300944954115804a225a086c0050641042e0028794820300148f640f5800a22aa079c005256903be012819481d7001447540e5800a2472071c0250e350386012928881b700942cf40d5800a2a1a067c00517e90326012849e818b001406740b7800a2332056c02508fd02ae00288da814b001448a409f800a233a045c0050805020e262808280f315a40778137116900f604f80730a2a02946f9803d1b3237242d88db90f761c0c35a83a70e7637d201ec0051b7203dc6fe8dc900f237e4013803d1be629441ea87091bee1d8c3ca87c7171500f603c8df901ee37f40398dc90b6236e40028175039e37fc029844d0c2a00f42a184eb029101e607b8dfd00e637242d88db9000a02ac6f9802707b2004c6fb8261074e022c03c8df48157372407b818f1bf902966dc8f591bfd027e07b8dfc81370bb4502408f81ee1f2a040c02d1c2d013602680f71e91013691980730a2a15c400283a71e7e01347a2809b1c36023c7a584d70cce0f64222864d16223d0431292b50116344c0408154813701cc28a83ad1b72026c22d84d701ea3d0a04dcf4b00e60eb46dc8053006205fc0d5404d80e614bc1d68db91e960134216845d08ae014c05b8f42809b135c03983ad1b720134029803102fe4592047c3831e96111406d407381ee418c03980a5075a37ec03980b301ee418c832851d013e002402a8f471f6e03f4892407380e6405c07b9063000a3964047808b00a6026c83280ab002a416c10d8f468157001403990171cb2023c045805320ca026c1d68dfb02fe4ad40e880f720c6417432689a28137026c72c408f81ee418c016809e80e701cc04790f080e70be403940a5814a4112047c3ad208a3d1c0558e59011e140c83140ab875a026e04d9044814b0f8c04f408f8ae2023a039c7d100e5026e0028fb7004e023c1ef905d005a02941d1805320ca3d4c7a3408f81ee418a030c08f01ee04ac0a7827f0bc606b416580cd00ba050c0308401004a03dc95383ab07f60eb41209289170e437c1a786430222107a047c25b00b9016e02d87f2811702940a240798572014a03acd6108ca05aa002c12b000a) (ReplayFast.packedGroup 6 0x486200ec87916324b9a009c00d0f3600460088013002f03dc0314013802203dc0274011875a0eac006808d010e0b4c04e87010d660c3412b80f7003a0fac92f80130256048c0d380ef02d609fc08d801100662f0c0968059005600b43a28147005e121c4b0401384ae009c5648afb1f7a016c7bb400d8086005c4d68a1d002e010c4d6850b128a004c00b8047008626b40658a2d1472083c04f803b0d3203540ae8039001a483c8d9800f01662f3a006c03902ba281c2f98345013e00ec34c887b05a20ac459187370e6a1f74006925b0b22003c515915d01060612023c0131475010e0098a3b144a00ec34c8579002e027c40d800f00a2483c507401781ee004c01d803902ee0062009c0d90256005c5f0400f93fe003c5298043062629a44ab830d04ea290c17f800304c1003e4ab804714d6003c00f89b8801f014c055800f14b229a41b987550db21bc41a8804714d60c0401980f701761f8404881df0cce12b4009404794b2014c055800f14d20dcc3a987dd0e9e1fa41a88301006608246c080470af226e452e84850b6e0b3c531866f072e121c52f815d00be20a45328615096204c2029c55513fd013e16685e30239010e021804f14d5010e02189b9149a003c055805114b1013e5da89fe80871e9c4ff403f85f2151411d825e8043473c00e401382fe06e2001c0710026000c396807100260084084803f000603dc79c851f06fe1d7435a8f0b1e6e0eac2d882ac804301c400980030e5a01c40098021000603dc1d58f311e6e14bc02780430321013e1bc811701be0f7c0858f34808716c47854021800601c400980f70e5a3ce2001c07100260de407b80030892110c81d80211e7640dc038801318f6140c728401181360042004c00913010106059850307c602fa000c00102b500f60008b088077000451b4039800209e201bc001071500d600081dc80670004072401580024922007c00114cd002600480f70031002600d800f0012389400d824b002a0eb46cb401580660e9c7218e3e801f00dc00d80090a2a0f7401d8039001e318438087090e0e1c0c35986c90fb21ad41be8035002a0e9c7e68fd30c2a172c21984e50af20b9a01ac3a71f95003e1ee8037001e00f41d680151b9d003e00783ad074e3732007c01b001214542b8800f006900f61d68dd080770f7401b801b001200ec78e83c901e500ee00a8f128013391478c91a10e021e3401b8009005a00547ef803d1fd2086c2198ea70f2e0b247cd4037803600dc1d38e3f0ae2062c1d68d97049614bc1438e24806f0f947f083a7006e18541d683f68037010c020803d01ee0eb41d3807b007600740b6801f0096178c00d80b702a9006e07b85e302da007c03d83a700960b4400d812702c9006e00080f704fe098c2f1816d003e01ec1d6804b0166006417c8427027602bc064814502d60c540888107047a1e1452f815f00360292021c03d01ee01ec02583ad074e00ec00e816d003e46a435586790cf61a4c0708164808300f407b83ad074e01ec01d801d02da007c025804123521aac33c867b0d2600940b24041807a03dc1d683a700f600ec0b6801f0082155451d4041870600f407b83ad074e01ec01d801d02da007c025804308ae013c0b2403b8032001c020803b1b4202e463b8ea0809f038c3498126808700041c1801d007a05b407b807b074e0eb402587831a26118c168813b0bb6036c0a68693149e09fc083917f048a257201dc019000e010404c8dd900763f4a020cfe90c9e01ca01ec3ad0c4a21c40a840379c920f947f2403581123fa2014c1d102dd005e07b8247005201241698001005201240258017011600d435380f705a2025453d83fe806b000406c8315015e0252014c0f7003e05d200ec0010115006600e8fc700320eb46eb401d9fd6112414540199e363f9c00c801d1fd5006600c82191e35006600c8feb1e363f9c00ec615074e31dc7e840199f8e3c6c29380191d522cdc3b2870b1e36149c01a822680333c6c00e80191fa200a406985e3028100a6627827e803b3f1c78d85271c8e00745c587650e1643fa00ec4491fd500667e3852700aa01ec1a38faa80030004095400390aa004a000c00300020172003cf1b1e1a193c78e4003810a03ec000801902da00740258075062a243402980c7000e04540b582f9006e143c03780d10836000c086400782da006403a8007000203ec4ae401da44603ec0038001062a0af4168401981f6021400c800100960074029859d162a060c4b3802901c203a4448401d8002089200cc001044a0004029859d162a007401e8125011e006402580f7009e1354020403d819a031200ec01d0002014c2ce8b15011e28b4080816f09aa181200ec00100a6167403382d28003000401e806104c1000609585ab003a023c26a806b019e00dc01e800101ee09840788043027e2f0c0368161014100f601e80f7025601ec00e808f000216ac1fd803700d201ac0b6809304fe2f0c03690df014101a6095803701ee01ec00e80fb030601a4689847d0e3101a6034803d8256007404780dd07f6030403e8c55007a04d409c403d803a03ec0c1803c80fb04ac091801d01ee01ec07d81831a2600f665f8718803b04ac07b801d007a098403dc007009205d201ec12b003a00f40038122807b04ac00e804901ee01840ba401d803a0b4c1d680b0803b))) (q (q (ReplayFast.packedGroup 4 0x7c2f1801b024a319c60981190e31001e005806100d2002407b804f000e18542248b10803701a407b801900b6018402780ff00a9002e00d812a8013014400b8069085a016c004805d010e023413882eb009214c402780f70c2a015c2e585cd005e01645a5827e801303dc00c80690a2a014c018842d02fe0024030837f14121d9400580768007000c028805f00ce0984010400f803a003a008c03f001d001e008800680eb0484007404d80220132039c011052d01be00882b280670a140194037850a00da036d053001d01ae4fa800e802b0a1400a406980223c62033c0111e6d0196137800e80c700447b6406180223c3a02fc0111e71016e0088e8280b30044784405580223c32029c0111b6501460088f0a809f004478e404b80223892024c0111df5011e0088f10808700447b4403b80223dc201cc0111e2500be0088f14805b2094001402b86220032013c0110c9e114a012c30d0019004e0a180248023003407b802700260a0c0088259009205f2013c0f700c6004e168800d002600446944013801a004c00882610256006c02580f70622097417185e3074e009c4fa8032804f4b9c0938000804316c401d4013801a004c008825d047e098407b852b004e278c973831104fe04842ea82c908ca008438c4027858602b4032827713f6) (ReplayFast.packedGroup 3 0x2e006800982ae04e2003c00105f2001400180f7003201a403581ad001a1874036801101d6044c0cb8071075a0eac030804700824b1c02581030f8a1f2409b86d50e2a1f4c01c873d0a9e1fec90440038302000607b80010005001612d800c8003005c000800d060a001c1688033000a003c0394005807a262c15480048003000407b8dc304fe178c16881bf021e003453783af04ba02a403a400181ee04ac2f18029070a03dc02685e304fe370c003800b0076018c00486150ca20054021806508ae059c000400b81ee370c00383850012009c22b8001006601940b34009806e05940328012800f002c00480f7000e)) (q (ReplayFast.packedGroup 2 0x1c001806f0029000e00080690006187400382f9000a08b4006826100e203dc09281ad0012319c550802f00b2002c16a90f7056e01e41fa872b0d6a05c4272400b85f200b2004c00105f2000c006800904c1001e00082f901ee000c0928005000e00340368011035a03ac01a82a90756002c0b0802307e9) (q (ReplayFast.packedGroup 1 0xc002915c8007000c0038009008a0004006914f027219e40ab834d0e31002600282610019001e1698005804a0006000800380561892000c00105f2) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28734 : (runProg 6 (evenMask 217) (s28734,get4 s28734 0) p28734).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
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
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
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
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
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
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 51] [30] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h44 h48 h76 h82 h86 h88 h90 h94 h100 h102 h104 h108 h112 h116 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28734 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3879,(R Z7602 u116 116),(R u1 Z3 1)⟩,⟨(R u15 Z759 15),(R Z5219 u20 20),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6162,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u127 Z3057 127),Z6840,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z4538 u48 48) u112 112),(R Z7763 u116 116),(R (R Z167 u20 20) u36 36)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5622 u102 102),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R u44 Z2245 44),Z6311,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3253 127),(R (R Z7035 u116 116) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4870 u102 102),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1413,Z5841,Z1413,Z1413⟩,⟨(R u113 Z2532 113),Z6547,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3488,(R (R Z7185 u82 82) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u44 Z581 44),(R (R (R (R Z5025 u48 48) u76 76) u102 102) u112 112),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1737,(R Z6026 u122 122),Z1737,Z1737⟩,⟨(R u86 Z2783 86),(R Z6702 u116 116),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3679,Z7333,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4050 u76 76),Z7648,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5267 u20 20),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2128,(R Z6195 u82 82),Z2128,Z2128⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6898 u116 116),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4716 u48 48) u112 112),Z7813,(R u65 Z225 65)⟩,⟨Z1181,(R (R Z5704 u48 48) u112 112),Z1181,Z1181⟩,⟨Z2328,(R Z6368 u88 88),Z2328,Z2328⟩,⟨(R u63 Z3273 63),(R Z7086 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4900 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1470,Z5868,Z1470,Z1470⟩,⟨(R u49 Z2548 49),Z6571,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3542,(R Z7217 u82 82),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1801 100),Z6066,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u127 Z2847 127),(R Z6734 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3730,(R Z7502 u88 88),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4170,(R Z7691 u94 94),(R u1 Z45 1)⟩,⟨Z951,Z5432,Z951,Z951⟩,⟨Z2146,(R Z6226 u82 82),Z2146,Z2146⟩,⟨(R u127 Z3165 127),(R Z6951 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4759 u102 102),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u90 Z1267 90),Z5741,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2371 u48 48),Z6418,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3351,(R Z7117 u122 122),Z3351,Z3351⟩⟩,⟨⟨Z460,(R (R (R Z4928 u20 20) u76 76) u102 102),Z460,Z460⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5964 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2645 u116 116),(R Z6600 u122 122),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3593,(R (R Z7240 u82 82) u94 94),Z3593,Z3593⟩⟩,⟨⟨Z697,(R Z5118 u102 102),Z697,Z697⟩,⟨Z1894,(R Z6100 u122 122),Z1894,Z1894⟩,⟨(R u104 Z2899 104),(R (R Z6763 u82 82) u122 122),(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3773,(R Z7525 u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4354 u48 48) u112 112),(R (R Z7729 u94 94) u122 122),(R u65 Z117 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5491,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R Z2184 u108 108),Z6258,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3224 u122 122),Z6997,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z328 79),Z4827,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1367,(R Z5805 u102 102),Z1367,Z1367⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6486,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3413,Z7148,Z3413,Z3413⟩⟩,⟨⟨(R Z507 u76 76),(R Z4989 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1655 u94 94),Z5998,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2732 113),(R Z6664 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3637,(R (R Z7271 u82 82) u122 122),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z741 15),(R Z5164 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1942,Z6130,Z1942,Z1942⟩,⟨Z2977,Z6812,Z2977,Z2977⟩,⟨Z3832,(R (R Z7561 u88 88) u116 116),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3883,Z7619,(R u1 Z8 1)⟩,⟨(R u15 Z764 15),(R Z5245 u20 20),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2096,(R Z6170 u82 82),Z2096,Z2096⟩,⟨Z3068,Z6846,Z3068,Z3068⟩⟩,⟨⟨Z179,Z4550,(R (R Z7767 u116 116) u122 122),Z179⟩,⟨Z1132,(R (R Z5648 u48 48) u112 112),Z1132,Z1132⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),Z6318,(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨(R u127 Z3257 127),(R (R Z7042 u82 82) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4875 u102 102),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1425,(R (R Z5847 u48 48) u112 112),Z1425,Z1425⟩,⟨(R u113 Z2536 113),Z6556,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3495,(R (R Z7202 u82 82) u88 88),Z3495,Z3495⟩⟩,⟨⟨Z618,(R Z5030 u76 76),Z618,Z618⟩,⟨Z1765,Z6032,Z1765,Z1765⟩,⟨(R u86 Z2797 86),(R (R Z6707 u116 116) u122 122),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3686,(R (R Z7400 u88 88) u94 94),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4106 u48 48) u76 76) u112 112),Z7663,(R u65 Z31 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z5283 u20 20) u102 102),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2134,(R Z6200 u82 82),Z2134,Z2134⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R Z6906 u82 82) u94 94),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4733 u76 76),(R Z7839 u122 122),(R u65 Z233 65)⟩,⟨Z1202,(R Z5719 u102 102),Z1202,Z1202⟩,⟨Z2345,(R Z6386 u88 88),Z2345,Z2345⟩,⟨(R u127 Z3295 127),(R Z7093 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z429,(R Z4908 u76 76),Z429,Z429⟩,⟨(R Z1494 u94 94),Z5891,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2573 113),Z6580,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3553,(R Z7223 u82 82),Z3553,Z3553⟩⟩,⟨⟨Z677,(R Z5061 u20 20),Z677,Z677⟩,⟨(R u100 Z1848 100),Z6072,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2855,Z6738,Z2855,Z2855⟩,⟨Z3737,(R (R Z7509 u88 88) u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4186,(R (R Z7696 u94 94) u122 122),(R u65 Z66 65)⟩,⟨Z961,(R Z5445 u102 102),Z961,Z961⟩,⟨(R u44 Z2150 44),(R (R Z6231 u82 82) u122 122),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3182,(R (R Z6958 u88 88) u122 122),Z3182,Z3182⟩⟩,⟨⟨(R u86 Z285 86),(R Z4773 u20 20),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u90 Z1317 90),Z5750,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2393,(R Z6438 u116 116),Z2393,Z2393⟩,⟨Z3357,(R Z7122 u94 94),Z3357,Z3357⟩⟩,⟨⟨Z481,(R (R Z4935 u20 20) u76 76),Z481,Z481⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5975 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6616,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3602,(R (R Z7246 u82 82) u94 94),Z3602,Z3602⟩⟩,⟨⟨Z708,(R (R Z5134 u48 48) u112 112),Z708,Z708⟩,⟨(R Z1918 u102 102),Z6106,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2917 49),(R (R Z6795 u88 88) u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3795,(R (R Z7530 u88 88) u122 122),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4456 u48 48) u112 112),Z7737,(R u65 Z128 65)⟩,⟨(R Z1048 u22 22),(R (R Z5504 u48 48) u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2189,Z6270,Z2189,Z2189⟩,⟨(R (R Z3229 u94 94) u122 122),Z7001,(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z341 79),Z4835,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1376,(R (R (R Z5811 u48 48) u102 102) u112 112),Z1376,Z1376⟩,⟨(R u49 Z2514 49),(R Z6495 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3432,Z7159,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z525 15),(R Z5001 u76 76),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6007,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2743 113),(R Z6671 u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3644,(R Z7288 u82 82),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5179 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1950 u40 40),Z6135,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2989 u26 26),(R Z6818 u94 94),(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3847,(R (R (R Z7565 u88 88) u116 116) u122 122),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3982 u20 20),(R Z7629 u122 122),(R u1 Z18 1)⟩,⟨(R u79 Z792 79),(R Z5255 u20 20),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2108,(R (R Z6180 u82 82) u88 88),Z2108,Z2108⟩,⟨Z3082,(R Z6873 u122 122),Z3082,Z3082⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z4660 u48 48) u112 112),(R Z7784 u116 116),(R Z188 u76 76)⟩,⟨Z1154,Z5656,Z1154,Z1154⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u48 48),(R Z6346 u122 122),(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R u44 (R Z2267 u36 36) 44) u48 48)⟩,⟨(R u127 Z3261 127),(R (R Z7052 u82 82) u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z390,Z4886,Z390,Z390⟩,⟨(R u90 Z1435 90),Z5852,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2540 113),(R Z6560 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3505,(R (R Z7206 u82 82) u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z634 15),(R Z5040 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1788 u36 36),Z6038,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2814 63),(R Z6712 u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3703,(R Z7483 u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4122 u20 20),(R Z7677 u122 122),(R u1 Z37 1)⟩,⟨Z935,(R Z5297 u20 20),Z935,Z935⟩,⟨(R u44 Z2138 44),(R Z6210 u82 82),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3140 63),(R (R Z6914 u82 82) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z244,(R Z4740 u76 76),(R (R Z7850 u116 116) u122 122),Z244⟩,⟨Z1235,(R Z5724 u102 102),Z1235,Z1235⟩,⟨Z2356,(R (R Z6398 u88 88) u122 122),Z2356,Z2356⟩,⟨Z3317,Z7103,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z441 65),(R Z4914 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1499,Z5954,Z1499,Z1499⟩,⟨(R u49 Z2598 49),(R Z6590 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3572,(R Z7229 u82 82),Z3572,Z3572⟩⟩,⟨⟨Z689,Z5090,Z689,Z689⟩,⟨Z1871,Z6088,Z1871,Z1871⟩,⟨Z2872,(R Z6747 u122 122),Z2872,Z2872⟩,⟨Z3742,(R (R Z7513 u88 88) u94 94),Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z88,(R Z4206 u20 20),(R Z7706 u94 94),Z88⟩,⟨Z966,Z5457,Z966,Z966⟩,⟨Z2154,Z6242,Z2154,Z2154⟩,⟨Z3196,(R Z6981 u122 122),Z3196,Z3196⟩⟩,⟨⟨Z300,(R Z4781 u20 20),Z300,Z300⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R Z5791 u102 102),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6448 u122 122),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3378,Z7129,Z3378,Z3378⟩⟩,⟨⟨(R Z485 u26 26),(R Z4958 u76 76),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1606,Z5983,Z1606,Z1606⟩,⟨(R u49 Z2706 49),Z6622,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3616,(R (R Z7254 u82 82) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z5144 u48 48) u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1923,(R Z6114 u88 88),Z1923,Z1923⟩,⟨(R u49 Z2932 49),(R Z6800 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3810,(R Z7537 u88 88),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z141,Z4470,Z7744,Z141⟩,⟨(R u86 Z1057 86),Z5587,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2229,(R Z6282 u116 116),Z2229,Z2229⟩,⟨(R u63 Z3239 63),Z7012,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z349,(R (R Z4845 u48 48) u112 112),Z349,Z349⟩,⟨Z1389,(R Z5815 u102 102),Z1389,Z1389⟩,⟨(R u49 Z2524 49),(R (R Z6530 u94 94) u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,Z7168,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z555 79),(R Z5007 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6016,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2753,(R Z6691 u116 116),Z2753,Z2753⟩,⟨Z3651,(R (R Z7292 u82 82) u122 122),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5188 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z2006 104),Z6146,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3024 63),(R Z6828 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3861,(R Z7584 u94 94),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4036 u48 48) u112 112),(R (R Z7642 u94 94) u122 122),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5262 u20 20),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2116,(R Z6188 u82 82),Z2116,Z2116⟩,⟨(R u44 Z3087 44),(R (R Z6882 u116 116) u122 122),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u1 Z206 1),Z4706,(R (R Z7795 u116 116) u122 122),(R u1 Z206 1)⟩,⟨(R Z1176 u88 88),(R (R (R Z5676 u48 48) u102 102) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2318,(R (R Z6359 u88 88) u94 94),Z2318,Z2318⟩,⟨(R u63 Z3266 63),Z7069,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4892,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1452,(R (R Z5858 u48 48) u112 112),Z1452,Z1452⟩,⟨(R u49 Z2544 49),(R Z6566 u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3522,(R (R (R Z7212 u82 82) u88 88) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z648 79),(R Z5044 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u100 Z1797 100),Z6050,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2837 127),(R Z6720 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3725,(R Z7495 u88 88),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4142,(R Z7685 u116 116),(R u1 Z41 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5308 u20 20) u48 48) u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2142,(R Z6219 u82 82),Z2142,Z2142⟩,⟨(R u127 Z3154 127),(R Z6947 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z256,(R (R (R Z4747 u48 48) u76 76) u112 112),Z256,Z256⟩,⟨(R Z1260 u26 26),Z5735,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2366,Z6411,Z2366,Z2366⟩,⟨Z3325,Z7109,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4922 u20 20) u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1516,Z5959,Z1516,Z1516⟩,⟨(R u113 Z2633 113),Z6595,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3578,(R Z7236 u82 82),Z3578,Z3578⟩⟩,⟨⟨Z693,(R (R Z5098 u48 48) u112 112),Z693,Z693⟩,⟨Z1879,(R Z6092 u116 116),Z1879,Z1879⟩,⟨(R Z2883 u40 40),(R (R Z6753 u82 82) u94 94),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3756,(R (R Z7520 u88 88) u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4238 u20 20) u48 48) u112 112),(R Z7719 u94 94),(R u1 Z101 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z5477 u48 48) u102 102) u112 112),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2169,(R Z6250 u94 94),Z2169,Z2169⟩,⟨Z3200,(R (R Z6989 u94 94) u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z309 15),Z4806,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1362,(R Z5799 u102 102),Z1362,Z1362⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6460,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3397,Z7135,Z3397,Z3397⟩⟩,⟨⟨(R u90 Z502 90),(R Z4979 u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1630,Z5992,Z1630,Z1630⟩,⟨(R u49 Z2718 49),(R Z6628 u122 122),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3620,(R (R Z7264 u82 82) u122 122),Z3620,Z3620⟩⟩,⟨⟨(R Z723 u94 94),(R Z5159 u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1932,Z6119,Z1932,Z1932⟩,⟨(R u113 Z2956 113),(R (R Z6805 u88 88) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3823,(R (R Z7543 u88 88) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4500 u48 48) u112 112),Z7755,(R Z163 u36 36)⟩,⟨Z1075,(R (R Z5604 u48 48) u112 112),Z1075,Z1075⟩,⟨(R Z2237 u108 108),(R Z6292 u122 122),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3249 127),(R Z7031 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z359,Z4857,Z359,Z359⟩,⟨Z1394,Z5830,Z1394,Z1394⟩,⟨(R u113 Z2528 113),Z6538,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3463,(R Z7172 u122 122),Z3463,Z3463⟩⟩,⟨⟨(R u44 Z569 44),(R Z5011 u76 76),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1712,(R Z6020 u116 116),Z1712,Z1712⟩,⟨Z2767,Z6696,Z2767,Z2767⟩,⟨Z3671,(R Z7311 u88 88),Z3671,Z3671⟩⟩,⟨⟨(R u79 Z754 79),(R Z5211 u20 20),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2029,Z6156,Z2029,Z2029⟩,⟨(R u127 Z3049 127),(R Z6835 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3874,(R Z7596 u122 122),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R Z7604 u122 122),(R u1 Z5 1)⟩,⟨(R u15 Z760 15),(R Z5236 u20 20),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z6164,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u127 Z3061 127),Z6842,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z173,(R (R Z4540 u48 48) u112 112),Z7764,Z173⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R Z5623 u102 102),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨(R u44 Z2246 44),Z6312,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3254 127),(R (R Z7039 u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z376 u40 40),(R (R (R Z4872 u48 48) u102 102) u112 112),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u90 Z1421 90),Z5842,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2533 113),Z6548,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3489,(R (R Z7191 u82 82) u94 94),Z3489,Z3489⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z5026 u76 76) u102 102),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u100 Z1752 100),(R Z6027 u122 122),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u86 Z2788 86),(R Z6703 u116 116),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3680,(R Z7343 u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4072 u76 76),(R Z7649 u116 116),(R u65 Z28 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z5278 u20 20) u102 102),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2130,(R Z6196 u82 82),Z2130,Z2130⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6900 u122 122),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4718 u48 48) u112 112),(R Z7814 u122 122),(R u65 Z226 65)⟩,⟨Z1190,Z5707,Z1190,Z1190⟩,⟨Z2342,(R Z6370 u88 88),Z2342,Z2342⟩,⟨(R u127 Z3291 127),(R Z7087 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4901,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1471,(R (R Z5869 u48 48) u112 112),Z1471,Z1471⟩,⟨(R u49 Z2549 49),Z6572,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3543,(R Z7218 u82 82),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1809,Z6067,Z1809,Z1809⟩,⟨(R u127 Z2849 127),Z6735,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3732,(R Z7504 u88 88),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4174 u48 48) u112 112),(R Z7693 u94 94),(R u65 Z62 65)⟩,⟨Z952,(R (R Z5439 u48 48) u112 112),Z952,Z952⟩,⟨(R u44 Z2147 44),(R Z6227 u82 82),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3166 127),(R Z6955 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4764 u48 48) u112 112),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u90 Z1268 90),(R (R Z5747 u48 48) u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2380,Z6426,Z2380,Z2380⟩,⟨Z3352,(R Z7118 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z470,(R (R Z4931 u20 20) u76 76),Z470,Z470⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5966,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2668 u36 36),Z6606,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3595,(R (R Z7242 u82 82) u94 94),Z3595,Z3595⟩⟩,⟨⟨Z702,Z5120,Z702,Z702⟩,⟨Z1896,(R Z6102 u82 82),Z1896,Z1896⟩,⟨(R (R Z2907 u88 88) u116 116),Z6783,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3774,(R Z7527 u88 88),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4356 u48 48) u112 112),(R (R Z7730 u94 94) u116 116),(R u65 Z118 65)⟩,⟨Z1023,(R (R Z5495 u48 48) u112 112),Z1023,Z1023⟩,⟨(R (R Z2185 u108 108) u122 122),Z6260,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R (R Z3225 u94 94) u122 122),(R Z6998 u116 116),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4829 u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1369,(R (R (R Z5807 u48 48) u102 102) u112 112),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6490 u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3417,(R Z7149 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z512,(R Z4991 u76 76),Z512,Z512⟩,⟨(R (R Z1656 u88 88) u94 94),Z5999,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2733 113),Z6666,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3639,(R (R Z7280 u82 82) u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5174 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1943,Z6131,Z1943,Z1943⟩,⟨Z2986,Z6814,Z2986,Z2986⟩,⟨Z3842,(R Z7562 u88 88),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3885,(R Z7620 u116 116),(R u1 Z9 1)⟩,⟨(R u15 Z766 15),(R Z5247 u20 20),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2104,(R Z6172 u82 82),Z2104,Z2104⟩,⟨Z3071,(R Z6847 u122 122),Z3071,Z3071⟩⟩,⟨⟨(R u100 Z180 100),(R (R (R Z4608 u48 48) u102 102) u112 112),Z7772,(R u100 Z180 100)⟩,⟨Z1141,(R (R Z5649 u48 48) u112 112),Z1141,Z1141⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),Z6320,(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨(R u127 Z3258 127),(R Z7047 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z380,(R (R Z4879 u48 48) u112 112),Z380,Z380⟩,⟨Z1429,(R (R Z5848 u48 48) u112 112),Z1429,Z1429⟩,⟨(R u113 Z2537 113),(R Z6557 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3496,(R (R Z7203 u82 82) u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1783,(R Z6034 u82 82),Z1783,Z1783⟩,⟨(R Z2800 u102 102),(R (R Z6708 u116 116) u122 122),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3688,Z7413,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4108 u48 48) u76 76) u112 112),(R Z7664 u116 116),(R u65 Z34 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R (R Z5288 u20 20) u48 48) u112 112),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2135,(R Z6202 u82 82),Z2135,Z2135⟩,⟨Z3124,(R Z6907 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4734 u20 20) u76 76),(R Z7840 u116 116),(R u65 Z237 65)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R (R Z5721 u48 48) u102 102) u112 112),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2347,(R Z6388 u88 88),Z2347,Z2347⟩,⟨(R u127 Z3297 127),(R (R Z7094 u88 88) u122 122),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4909 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1495 u94 94),Z5919,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u122 122),Z6586,(R (R (R Z2593 u82 82) u116 116) u122 122),(R (R (R Z2593 u82 82) u116 116) u122 122)⟩,⟨Z3555,(R (R Z7224 u82 82) u116 116),Z3555,Z3555⟩⟩,⟨⟨Z682,(R Z5062 u20 20),Z682,Z682⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6078,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2859,Z6742,Z2859,Z2859⟩,⟨Z3738,(R Z7510 u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4194 u20 20),(R Z7697 u94 94),(R u65 Z68 65)⟩,⟨Z963,Z5447,Z963,Z963⟩,⟨(R u44 Z2151 44),(R (R Z6232 u82 82) u122 122),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3183,(R Z6968 u116 116),Z3183,Z3183⟩⟩,⟨⟨(R u86 Z287 86),(R Z4777 u20 20),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),Z5751,(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6440 u116 116),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3359,(R Z7124 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4936 u20 20) u76 76),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5976 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6618 u116 116),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3613,(R (R (R Z7247 u82 82) u94 94) u122 122),Z3613,Z3613⟩⟩,⟨⟨Z710,Z5136,Z710,Z710⟩,⟨(R Z1919 u102 102),Z6108,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2920 49),(R Z6796 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3797,(R Z7531 u88 88),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4462,(R Z7738 u116 116),(R u65 Z129 65)⟩,⟨(R u86 Z1051 86),(R (R Z5505 u48 48) u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u44 Z2191 44),Z6272,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3234 63),(R Z7006 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4836,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1381,(R (R (R Z5812 u48 48) u102 102) u112 112),Z1381,Z1381⟩,⟨(R u49 Z2515 49),(R Z6498 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3434,(R Z7160 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5003 u76 76) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6008,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2744 113),(R Z6672 u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3645,(R (R Z7289 u82 82) u122 122),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5183 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1977,Z6136,Z1977,Z1977⟩,⟨(R Z2990 u26 26),Z6819,(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3848,(R (R Z7566 u88 88) u122 122),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4006,(R (R Z7631 u116 116) u122 122),(R u65 Z19 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z5257 u20 20),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2110,(R Z6182 u82 82),Z2110,Z2110⟩,⟨(R u44 Z3083 44),(R Z6878 u116 116),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨Z194,(R (R Z4678 u48 48) u112 112),(R Z7791 u116 116),Z194⟩,⟨Z1155,(R (R Z5659 u48 48) u112 112),Z1155,Z1155⟩,⟨Z2295,(R Z6347 u122 122),Z2295,Z2295⟩,⟨(R u127 Z3263 127),(R Z7054 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u104 Z392 104),Z4887,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1438,(R (R Z5853 u48 48) u112 112),Z1438,Z1438⟩,⟨Z2541,Z6562,Z2541,Z2541⟩,⟨Z3506,(R (R Z7207 u82 82) u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z645 79),(R Z5041 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1789 u36 36),Z6040,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2815 63),Z6713,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3704,(R (R Z7490 u88 88) u94 94),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4124 u20 20),(R Z7682 u116 116),(R u1 Z38 1)⟩,⟨(R Z938 u20 20),(R (R (R Z5299 u20 20) u48 48) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u44 Z2139 44),(R Z6211 u82 82),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3151 127),(R (R Z6916 u82 82) u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z247,(R (R Z4742 u76 76) u102 102),(R Z7851 u122 122),Z247⟩,⟨Z1247,(R (R Z5728 u48 48) u112 112),Z1247,Z1247⟩,⟨Z2357,(R (R Z6399 u88 88) u122 122),Z2357,Z2357⟩,⟨Z3318,(R Z7104 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1503,Z5955,Z1503,Z1503⟩,⟨(R u49 Z2606 49),(R Z6591 u116 116),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3574,(R Z7230 u82 82),Z3574,Z3574⟩⟩,⟨⟨Z690,Z5091,Z690,Z690⟩,⟨Z1873,(R Z6089 u116 116),Z1873,Z1873⟩,⟨Z2874,(R (R Z6750 u82 82) u88 88),Z2874,Z2874⟩,⟨Z3745,(R (R Z7516 u88 88) u94 94),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4210 u20 20),(R Z7708 u94 94),(R u1 Z91 1)⟩,⟨Z967,(R (R Z5460 u48 48) u112 112),Z967,Z967⟩,⟨Z2155,Z6244,Z2155,Z2155⟩,⟨Z3197,(R Z6982 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z302 15),(R Z4782 u20 20),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R Z5796 u102 102),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨(R Z2399 u102 102),Z6454,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3380,Z7131,Z3380,Z3380⟩⟩,⟨⟨(R u90 Z491 90),(R Z4960 u76 76),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1617,Z5984,Z1617,Z1617⟩,⟨(R u49 Z2707 49),Z6624,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3617,(R Z7255 u82 82),Z3617,Z3617⟩⟩,⟨⟨(R Z720 u94 94),Z5146,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1929,(R Z6116 u88 88),Z1929,Z1929⟩,⟨(R u113 Z2952 113),(R Z6802 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3813,(R (R Z7538 u88 88) u122 122),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z146,(R Z4478 u102 102),(R Z7745 u116 116),Z146⟩,⟨(R u86 Z1058 86),(R Z5589 u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2230,Z6286,Z2230,Z2230⟩,⟨(R u63 Z3242 63),Z7014,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z353,(R Z4850 u102 102),Z353,Z353⟩,⟨Z1390,(R (R Z5819 u48 48) u112 112),Z1390,Z1390⟩,⟨(R u113 Z2525 113),Z6534,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3458,(R Z7169 u122 122),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6017 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2755,(R Z6692 u116 116),Z2755,Z2755⟩,⟨Z3661,(R Z7308 u88 88),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5189 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2007 104),Z6148,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3025 63),(R Z6829 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3866,Z7588,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4038,Z7643,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5264 u20 20) u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2119,(R (R Z6190 u82 82) u94 94),Z2119,Z2119⟩,⟨(R u44 Z3088 44),(R Z6884 u82 82),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4710 u48 48) u112 112),(R Z7805 u116 116),(R u1 Z211 1)⟩,⟨(R Z1177 u88 88),(R Z5678 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2319,(R Z6362 u88 88),Z2319,Z2319⟩,⟨(R u63 Z3268 63),(R Z7079 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z406,(R (R Z4894 u48 48) u112 112),Z406,Z406⟩,⟨Z1464,(R (R Z5859 u48 48) u112 112),Z1464,Z1464⟩,⟨(R u49 Z2545 49),(R Z6567 u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3524,(R (R Z7213 u82 82) u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z656 79),(R Z5045 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1798 100),Z6062,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2840 127),Z6721,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3726,(R (R Z7498 u88 88) u116 116),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4146,(R Z7687 u122 122),(R u1 Z42 1)⟩,⟨Z948,(R (R (R Z5309 u20 20) u48 48) u112 112),Z948,Z948⟩,⟨Z2143,(R Z6220 u82 82),Z2143,Z2143⟩,⟨(R u127 Z3162 127),(R (R Z6948 u88 88) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z262,(R Z4749 u76 76),Z262,Z262⟩,⟨(R u90 Z1262 90),Z5736,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2367,Z6412,Z2367,Z2367⟩,⟨Z3326,Z7114,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4924 u20 20) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5960,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2634 113),Z6596,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3579,(R (R Z7237 u82 82) u122 122),Z3579,Z3579⟩⟩,⟨⟨Z694,Z5099,Z694,Z694⟩,⟨Z1885,Z6095,Z1885,Z1885⟩,⟨(R Z2884 u40 40),(R Z6754 u82 82),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3763,(R (R (R Z7521 u88 88) u94 94) u122 122),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4240 u20 20) u48 48) u112 112),(R (R Z7720 u94 94) u116 116),(R u1 Z104 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5480 u102 102),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2171,Z6254,Z2171,Z2171⟩,⟨Z3201,Z6992,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4809 u48 48) u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1363,(R Z5800 u102 102),Z1363,Z1363⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6472,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3399,(R Z7136 u122 122),Z3399,Z3399⟩⟩,⟨⟨Z503,(R (R Z4982 u76 76) u102 102),Z503,Z503⟩,⟨Z1631,Z5994,Z1631,Z1631⟩,⟨(R u49 Z2719 49),Z6660,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3632,(R Z7268 u82 82),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5161 u48 48) u102 102) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1933,Z6120,Z1933,Z1933⟩,⟨(R u113 Z2958 113),Z6808,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3826,(R Z7544 u88 88),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4506,(R Z7756 u116 116),(R (R Z164 u20 20) u36 36)⟩,⟨(R u86 Z1112 86),Z5605,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2238 u108 108),(R Z6294 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3250 127),Z7032,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z364,Z4858,Z364,Z364⟩,⟨Z1400,(R (R Z5833 u48 48) u112 112),Z1400,Z1400⟩,⟨(R u113 Z2529 113),Z6539,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3464,(R (R Z7174 u82 82) u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z5021 u76 76) u102 102),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R Z1733 u36 36),Z6022,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2775 u22 22),(R Z6698 u122 122),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3674,(R Z7312 u88 88),Z3674,Z3674⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5213 u20 20) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6158 u116 116),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u127 Z3050 127),(R (R Z6836 u94 94) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3875,Z7597,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R Z7609 u116 116),(R u1 Z6 1)⟩,⟨(R u15 Z761 15),(R (R Z5238 u20 20) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2083,(R Z6166 u122 122),Z2083,Z2083⟩,⟨(R u127 Z3062 127),Z6844,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u100 Z174 100),Z4542,(R Z7765 u122 122),(R u100 Z174 100)⟩,⟨Z1129,(R Z5624 u102 102),Z1129,Z1129⟩,⟨(R u44 Z2252 44),Z6314,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3255 127),(R Z7040 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4873 u102 102),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u90 Z1422 90),(R (R Z5843 u48 48) u112 112),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2534 113),Z6554,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3491,(R Z7192 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z5027 u76 76) u102 102),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u100 Z1753 100),(R Z6028 u122 122),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u86 Z2792 86),(R Z6704 u116 116),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3682,(R Z7349 u94 94),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4074 u76 76),Z7650,(R u65 Z29 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R (R Z5281 u20 20) u48 48) u102 102) u112 112),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2131,(R Z6198 u82 82),Z2131,Z2131⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R Z6903 u82 82) u88 88),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4720 u48 48) u112 112),(R Z7815 u116 116),(R u65 Z227 65)⟩,⟨Z1191,(R Z5717 u102 102),Z1191,Z1191⟩,⟨Z2343,(R Z6372 u88 88),Z2343,Z2343⟩,⟨(R u127 Z3292 127),(R Z7091 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4902,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1490,(R (R Z5870 u48 48) u112 112),Z1490,Z1490⟩,⟨(R u49 Z2550 49),Z6578,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3547,(R Z7219 u82 82),Z3547,Z3547⟩⟩,⟨⟨Z669,(R Z5054 u76 76),Z669,Z669⟩,⟨Z1817,Z6068,Z1817,Z1817⟩,⟨(R u127 Z2850 127),Z6736,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3733,(R Z7506 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4176 u48 48) u112 112),(R (R Z7694 u94 94) u116 116),(R u65 Z63 65)⟩,⟨Z953,Z5440,Z953,Z953⟩,⟨(R u44 Z2148 44),(R Z6228 u82 82),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3175,(R (R Z6956 u88 88) u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u86 Z276 86),(R Z4769 u20 20),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 Z1271 90),(R (R Z5748 u48 48) u112 112),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2381,Z6428,Z2381,Z2381⟩,⟨Z3353,(R Z7119 u94 94),Z3353,Z3353⟩⟩,⟨⟨Z472,(R (R (R (R Z4933 u20 20) u48 48) u76 76) u112 112),Z472,Z472⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5968,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2669 u20 20),Z6608,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3596,(R (R Z7244 u82 82) u94 94),Z3596,Z3596⟩⟩,⟨⟨Z704,Z5125,Z704,Z704⟩,⟨Z1897,(R Z6103 u82 82),Z1897,Z1897⟩,⟨Z2912,(R Z6790 u116 116),Z2912,Z2912⟩,⟨Z3793,(R (R Z7528 u88 88) u116 116),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4428,(R (R (R Z7731 u94 94) u116 116) u122 122),(R u65 Z126 65)⟩,⟨(R Z1044 u22 22),(R (R Z5499 u48 48) u112 112),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6262,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R (R Z3226 u94 94) u122 122),Z6999,(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z334 79),Z4833,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1371,(R Z5808 u102 102),Z1371,Z1371⟩,⟨(R u49 Z2509 49),(R Z6492 u122 122),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3418,Z7150,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4993 u76 76) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1657 u88 88),Z6000,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2738 113),Z6668,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3641,(R (R Z7282 u82 82) u122 122),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z743 79),Z5175,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1944,Z6132,Z1944,Z1944⟩,⟨(R Z2987 u26 26),(R Z6815 u116 116),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3843,(R (R Z7563 u88 88) u122 122),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3886,(R Z7622 u122 122),(R u1 Z12 1)⟩,⟨(R u79 Z786 79),(R Z5251 u20 20),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2105,(R Z6174 u82 82),Z2105,Z2105⟩,⟨Z3073,(R Z6853 u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z4636 u48 48) u112 112),(R Z7773 u116 116),(R u100 Z183 100)⟩,⟨Z1142,Z5650,Z1142,Z1142⟩,⟨(R (R u44 Z2265 44) u48 48),Z6326,(R (R u44 Z2265 44) u48 48),(R (R u44 Z2265 44) u48 48)⟩,⟨(R u127 Z3259 127),(R Z7049 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u104 Z383 104),Z4883,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u90 Z1431 90),(R (R Z5849 u48 48) u112 112),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u113 Z2538 113),(R Z6558 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3498,(R (R (R Z7204 u82 82) u88 88) u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z622 15),(R Z5036 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1786 u36 36),(R Z6035 u82 82),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2806,(R Z6710 u122 122),Z2806,Z2806⟩,⟨Z3697,(R Z7434 u94 94),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z35,(R Z4116 u76 76),Z7665,Z35⟩,⟨Z917,(R (R (R Z5294 u20 20) u48 48) u112 112),Z917,Z917⟩,⟨Z2136,(R Z6203 u82 82),Z2136,Z2136⟩,⟨(R u63 Z3127 63),(R Z6909 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4736 u76 76),(R (R Z7841 u116 116) u122 122),(R u65 Z238 65)⟩,⟨(R (R Z1204 u20 20) u22 22),(R Z5722 u102 102),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2348,(R (R Z6390 u88 88) u116 116),Z2348,Z2348⟩,⟨(R u127 Z3299 127),Z7098,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4910 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1496 u94 94),(R Z5942 u116 116),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2594,Z6587,Z2594,Z2594⟩,⟨Z3557,(R (R Z7226 u82 82) u122 122),Z3557,Z3557⟩⟩,⟨⟨Z683,(R (R (R Z5069 u20 20) u48 48) u112 112),Z683,Z683⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6080,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2860,Z6744,Z2860,Z2860⟩,⟨Z3739,(R (R Z7511 u88 88) u122 122),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4202 u20 20),(R Z7701 u94 94),(R u65 Z70 65)⟩,⟨Z964,(R (R Z5450 u48 48) u112 112),Z964,Z964⟩,⟨(R u44 Z2152 44),Z6234,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3194,(R Z6970 u122 122),Z3194,Z3194⟩⟩,⟨⟨(R u86 Z290 86),(R Z4778 u20 20),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z5752,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6442,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3372,(R (R Z7125 u94 94) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z483 u26 26),(R Z4955 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5978,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6619 u116 116),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3614,(R Z7249 u82 82),Z3614,Z3614⟩⟩,⟨⟨Z712,(R Z5139 u102 102),Z712,Z712⟩,⟨(R Z1920 u102 102),Z6110,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2921 49),(R Z6797 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3799,(R Z7533 u88 88),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4464,Z7739,(R u65 Z130 65)⟩,⟨(R u86 Z1052 86),Z5506,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u44 Z2193 44),Z6278,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u63 Z3237 63),Z7007,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4837,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1382,(R (R (R Z5813 u48 48) u102 102) u112 112),Z1382,Z1382⟩,⟨(R u49 Z2518 49),(R Z6518 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3437,(R Z7162 u122 122),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z550 79),(R Z5004 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6014,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2745 113),(R Z6689 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3647,(R (R Z7290 u82 82) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z747 79),Z5185,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2001 u40 40),Z6138,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2991 u26 26),Z6825,(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3849,(R Z7577 u122 122),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4022,(R Z7632 u122 122),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5259 u20 20) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2112,(R Z6184 u82 82),Z2112,Z2112⟩,⟨(R u44 Z3085 44),(R Z6880 u122 122),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4680 u48 48) u112 112),Z7792,(R u1 Z200 1)⟩,⟨Z1167,Z5661,Z1167,Z1167⟩,⟨Z2300,(R Z6350 u88 88),Z2300,Z2300⟩,⟨Z3264,(R Z7057 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u104 Z394 104),Z4888,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1445 u76 76),Z5855,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2542 49),Z6563,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3517,(R (R Z7209 u82 82) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z646 79),(R Z5042 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1791,Z6042,Z1791,Z1791⟩,⟨(R u63 Z2826 63),(R Z6714 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3706,(R Z7491 u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4138,Z7683,(R u1 Z39 1)⟩,⟨(R Z939 u20 20),(R (R (R Z5303 u20 20) u48 48) u112 112),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u44 Z2140 44),(R Z6212 u82 82),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3152 127),Z6922,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z249,(R Z4744 u76 76),(R (R Z7852 u116 116) u122 122),Z249⟩,⟨(R Z1257 u26 26),Z5732,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2358,Z6404,Z2358,Z2358⟩,⟨Z3320,(R Z7107 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z447 65),(R Z4919 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1504,Z5956,Z1504,Z1504⟩,⟨(R u49 Z2610 49),(R Z6592 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3575,(R Z7234 u82 82),Z3575,Z3575⟩⟩,⟨⟨Z691,(R Z5093 u102 102),Z691,Z691⟩,⟨Z1874,(R Z6090 u116 116),Z1874,Z1874⟩,⟨(R Z2880 u40 40),(R Z6751 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3746,(R (R Z7518 u88 88) u94 94),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4218 u20 20) u102 102),(R (R Z7709 u94 94) u116 116),(R u1 Z92 1)⟩,⟨Z969,Z5462,Z969,Z969⟩,⟨Z2156,Z6246,Z2156,Z2156⟩,⟨Z3198,(R Z6983 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z305 15),(R Z4783 u20 20),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1341,(R Z5797 u102 102),Z1341,Z1341⟩,⟨(R (R Z2400 u102 102) u112 112),Z6455,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3392,Z7133,Z3392,Z3392⟩⟩,⟨⟨Z492,(R Z4961 u76 76),Z492,Z492⟩,⟨Z1628,Z5990,Z1628,Z1628⟩,⟨(R u49 Z2712 49),(R Z6626 u122 122),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3618,(R (R Z7256 u82 82) u122 122),Z3618,Z3618⟩⟩,⟨⟨(R Z721 u94 94),Z5147,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1930,Z6117,Z1930,Z1930⟩,⟨(R u113 Z2953 113),(R (R Z6803 u88 88) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3814,(R Z7540 u88 88),Z3814,Z3814⟩⟩⟩,⟨⟨⟨Z152,Z4486,Z7746,Z152⟩,⟨Z1063,Z5596,Z1063,Z1063⟩,⟨Z2231,Z6288,Z2231,Z2231⟩,⟨(R u63 Z3247 63),(R Z7024 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z354,Z4852,Z354,Z354⟩,⟨Z1392,(R (R Z5824 u48 48) u112 112),Z1392,Z1392⟩,⟨(R u113 Z2526 113),Z6535,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3460,(R Z7170 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z557 79),(R Z5009 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6018 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2756,Z6694,Z2756,Z2756⟩,⟨Z3663,(R (R Z7309 u88 88) u94 94),Z3663,Z3663⟩⟩,⟨⟨(R u79 Z751 79),Z5192,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2009 104),Z6154,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3037 63),(R Z6830 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3868,Z7589,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4042,Z7644,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5265 u20 20),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2122,(R (R Z6192 u82 82) u94 94),Z2122,Z2122⟩,⟨(R u44 Z3091 44),(R Z6887 u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4712 u48 48) u112 112),Z7806,(R u1 Z213 1)⟩,⟨(R Z1179 u88 88),Z5692,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2326,(R Z6364 u88 88),Z2326,Z2326⟩,⟨(R u63 Z3269 63),(R (R Z7084 u88 88) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4898 u48 48) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1468,(R (R Z5864 u48 48) u112 112),Z1468,Z1468⟩,⟨(R u49 Z2546 49),(R Z6568 u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3536,(R (R (R Z7214 u82 82) u88 88) u122 122),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1799 100),Z6063,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2841 127),(R Z6728 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3727,(R (R Z7500 u88 88) u122 122),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4154 u102 102),(R Z7688 u94 94),(R u1 Z43 1)⟩,⟨Z949,(R Z5310 u20 20),Z949,Z949⟩,⟨Z2144,(R (R Z6222 u82 82) u116 116),Z2144,Z2144⟩,⟨(R u127 Z3163 127),(R Z6949 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4755,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u90 Z1264 90),Z5737,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2368,Z6414,Z2368,Z2368⟩,⟨Z3327,(R Z7115 u116 116),Z3327,Z3327⟩⟩,⟨⟨Z455,(R (R Z4925 u20 20) u76 76),Z455,Z455⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5962 u82 82),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2635 113),(R Z6598 u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3589,(R (R Z7238 u82 82) u94 94),Z3589,Z3589⟩⟩,⟨⟨Z695,Z5101,Z695,Z695⟩,⟨Z1892,Z6096,Z1892,Z1892⟩,⟨(R Z2885 u40 40),(R Z6760 u82 82),(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3765,(R Z7522 u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4246 u20 20),(R (R Z7727 u94 94) u116 116),(R u65 Z115 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R Z5484 u48 48) u112 112),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2180,Z6255,Z2180,Z2180⟩,⟨Z3211,Z6993,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z318 15),Z4811,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1364,(R (R (R Z5803 u48 48) u102 102) u112 112),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6482 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3403,(R Z7142 u116 116),Z3403,Z3403⟩⟩,⟨⟨(R u90 Z504 90),(R (R (R Z4987 u48 48) u76 76) u112 112),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5995,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2727 113),(R Z6662 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3633,(R (R Z7269 u82 82) u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z728 15),(R Z5162 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1934,Z6122,Z1934,Z1934⟩,⟨(R Z2961 u122 122),Z6809,(R Z2961 u122 122),(R Z2961 u122 122)⟩,⟨Z3829,(R (R Z7545 u88 88) u122 122),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4510,Z7757,(R (R Z165 u20 20) u36 36)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R Z5619 u102 102),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨(R Z2240 u108 108),Z6298,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3251 127),(R Z7033 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z365,(R Z4868 u102 102),Z365,Z365⟩,⟨Z1401,(R (R Z5839 u48 48) u112 112),Z1401,Z1401⟩,⟨(R u113 Z2530 113),Z6540,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,(R Z7176 u82 82),Z3465,Z3465⟩⟩,⟨⟨Z579,(R (R Z5023 u76 76) u102 102),Z579,Z579⟩,⟨(R Z1735 u36 36),Z6023,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2776 u22 22),(R Z6699 u122 122),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3675,(R (R Z7319 u88 88) u122 122),Z3675,Z3675⟩⟩,⟨⟨(R u79 Z757 79),(R Z5215 u20 20),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z6159 u116 116),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u127 Z3051 127),(R Z6837 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3877,Z7599,Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R Z7611 u122 122),(R u1 Z7 1)⟩,⟨(R u15 Z763 15),(R (R (R Z5243 u20 20) u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2086,(R Z6168 u122 122),Z2086,Z2086⟩,⟨(R u127 Z3063 127),(R Z6845 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u100 Z177 100),Z4548,(R Z7766 u116 116),(R u100 Z177 100)⟩,⟨Z1130,(R (R Z5647 u48 48) u112 112),Z1130,Z1130⟩,⟨(R u44 Z2258 44),Z6316,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3256 127),(R Z7041 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4874 u102 102),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u90 Z1424 90),Z5845,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2535 113),Z6555,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3493,(R (R Z7199 u82 82) u116 116),Z3493,Z3493⟩⟩,⟨⟨Z586,(R (R Z5028 u76 76) u102 102),Z586,Z586⟩,⟨(R Z1763 u102 102),Z6030,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u86 Z2794 86),(R (R Z6706 u116 116) u122 122),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3684,(R Z7361 u122 122),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4080 u76 76),(R Z7651 u122 122),(R u65 Z30 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5282 u20 20) u102 102),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2133,(R Z6199 u82 82),Z2133,Z2133⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6905 u82 82),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z232 65),Z4730,(R (R Z7816 u116 116) u122 122),(R u65 Z232 65)⟩,⟨Z1192,(R Z5718 u102 102),Z1192,Z1192⟩,⟨Z2344,(R Z6378 u88 88),Z2344,Z2344⟩,⟨(R u127 Z3294 127),(R (R Z7092 u88 88) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4906 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1491,(R (R Z5871 u48 48) u112 112),Z1491,Z1491⟩,⟨(R u49 Z2551 49),Z6579,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3551,(R Z7221 u82 82),Z3551,Z3551⟩⟩,⟨⟨Z671,(R Z5058 u20 20),Z671,Z671⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6070,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u127 Z2852 127),(R Z6737 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3735,(R Z7508 u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4182,(R Z7695 u94 94),(R u65 Z65 65)⟩,⟨Z960,Z5443,Z960,Z960⟩,⟨(R u44 Z2149 44),(R (R Z6230 u82 82) u122 122),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3177,(R Z6957 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u86 Z281 86),(R Z4772 u20 20),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1287,(R (R Z5749 u48 48) u112 112),Z1287,Z1287⟩,⟨Z2384,Z6436,Z2384,Z2384⟩,⟨Z3355,(R Z7120 u94 94),Z3355,Z3355⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4934 u20 20) u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5970,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6615,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3598,(R (R (R Z7245 u82 82) u94 94) u116 116),Z3598,Z3598⟩⟩,⟨⟨Z706,Z5131,Z706,Z706⟩,⟨Z1917,(R Z6104 u82 82),Z1917,Z1917⟩,⟨(R u49 Z2914 49),(R Z6794 u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3794,(R Z7529 u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4454 u48 48) u112 112),Z7733,(R u65 Z127 65)⟩,⟨(R Z1046 u22 22),(R (R Z5503 u48 48) u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6264,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R (R Z3228 u94 94) u122 122),(R Z7000 u122 122),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4834 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1375,(R Z5809 u102 102),Z1375,Z1375⟩,⟨(R u49 Z2511 49),(R Z6494 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3420,(R Z7151 u122 122),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z519 15),(R Z5000 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1659,Z6006,Z1659,Z1659⟩,⟨(R u113 Z2739 113),(R Z6670 u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3642,(R (R Z7287 u82 82) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z744 79),Z5177,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1946 u40 40),Z6134,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2988 u26 26),(R Z6817 u122 122),(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3845,(R (R Z7564 u88 88) u116 116),Z3845,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3974 u76 76),(R Z7627 u116 116),(R u1 Z15 1)⟩,⟨(R u79 Z787 79),(R (R (R Z5254 u20 20) u48 48) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2107,(R (R Z6178 u82 82) u88 88),Z2107,Z2107⟩,⟨(R u44 Z3079 44),(R Z6860 u116 116),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u100 Z186 100),Z4646,Z7774,(R u100 Z186 100)⟩,⟨Z1153,(R Z5654 u102 102),Z1153,Z1153⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6328,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3260 127),(R (R Z7050 u82 82) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4885 u48 48) u112 112),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u90 Z1433 90),Z5850,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2539 113),(R Z6559 u116 116),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3500,(R (R Z7205 u82 82) u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z5038 u48 48) u76 76) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1787 u36 36),(R Z6036 u82 82),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2808 63),(R Z6711 u122 122),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3699,(R Z7450 u116 116),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4118 u76 76),(R Z7666 u122 122),(R u1 Z36 1)⟩,⟨Z934,(R Z5295 u20 20),Z934,Z934⟩,⟨(R u44 Z2137 44),(R Z6204 u82 82),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3128 63),(R Z6913 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4738 u76 76),(R Z7849 u116 116),(R u65 Z239 65)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5723 u102 102),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2354,(R (R Z6392 u88 88) u116 116),Z2354,Z2354⟩,⟨(R Z3316 u112 112),Z7101,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4912 u76 76) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1497 u94 94),(R Z5950 u122 122),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2597 49),Z6588,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3560,(R Z7228 u82 82),Z3560,Z3560⟩⟩,⟨⟨Z688,(R Z5072 u20 20),Z688,Z688⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z6087,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨Z2863,(R Z6745 u116 116),Z2863,Z2863⟩,⟨Z3741,(R (R Z7512 u88 88) u94 94),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4204 u20 20),(R (R Z7702 u94 94) u116 116),(R Z87 u82 82)⟩,⟨Z965,(R Z5455 u102 102),Z965,Z965⟩,⟨Z2153,(R Z6238 u88 88),Z2153,Z2153⟩,⟨Z3195,(R Z6979 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4780 u20 20) u48 48) u112 112),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5789 u102 102),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2397 u112 112),(R Z6446 u122 122),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3375,(R Z7126 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4957 u76 76) u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5980,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2700,(R Z6620 u116 116),Z2700,Z2700⟩,⟨Z3615,(R Z7253 u82 82),Z3615,Z3615⟩⟩,⟨⟨Z715,Z5141,Z715,Z715⟩,⟨(R Z1922 u102 102),Z6112,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2930 49),(R Z6798 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3800,(R Z7535 u88 88),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z139,Z4466,Z7742,Z139⟩,⟨(R u86 Z1053 86),Z5507,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2215,Z6280,Z2215,Z2215⟩,⟨(R u63 Z3238 63),Z7010,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4840 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1388,(R Z5814 u102 102),Z1388,Z1388⟩,⟨(R u49 Z2522 49),(R (R Z6522 u94 94) u116 116),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3451,(R Z7167 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z551 79),(R Z5006 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6015,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2750,(R Z6690 u116 116),Z2750,Z2750⟩,⟨Z3649,(R (R (R Z7291 u82 82) u116 116) u122 122),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5187 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2004 104),Z6140,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3018,(R Z6826 u116 116),Z3018,Z3018⟩,⟨Z3854,(R Z7578 u94 94),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4034 u48 48) u112 112),(R (R Z7640 u94 94) u116 116),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5261 u20 20),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2113,(R Z6186 u82 82),Z2113,Z2113⟩,⟨Z3086,(R Z6881 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4696 u48 48) u112 112),(R Z7794 u116 116),(R u1 Z201 1)⟩,⟨Z1168,(R Z5674 u102 102),Z1168,Z1168⟩,⟨Z2317,(R (R Z6358 u88 88) u94 94),Z2317,Z2317⟩,⟨(R u63 Z3265 63),(R Z7065 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4890 u48 48) u112 112),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1447,(R (R Z5857 u48 48) u112 112),Z1447,Z1447⟩,⟨(R u49 Z2543 49),Z6564,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3521,(R (R Z7211 u82 82) u88 88),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u100 Z1796 100),(R Z6046 u88 88),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u127 Z2834 127),(R Z6717 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3724,(R Z7493 u88 88),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4140,(R Z7684 u122 122),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5307 u20 20) u48 48) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2141,(R Z6218 u82 82),Z2141,Z2141⟩,⟨(R u127 Z3153 127),(R Z6943 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z251,(R Z4745 u76 76),Z251,Z251⟩,⟨(R Z1259 u26 26),(R (R Z5734 u48 48) u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2365,Z6410,Z2365,Z2365⟩,⟨Z3324,Z7108,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z449 65),(R Z4920 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1510,Z5958,Z1510,Z1510⟩,⟨(R u113 Z2632 113),Z6594,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3577,(R (R Z7235 u82 82) u116 116),Z3577,Z3577⟩⟩,⟨⟨Z692,Z5095,Z692,Z692⟩,⟨Z1875,(R Z6091 u116 116),Z1875,Z1875⟩,⟨(R Z2882 u40 40),(R Z6752 u82 82),(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3749,(R (R (R Z7519 u88 88) u94 94) u116 116),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4234 u20 20),(R Z7710 u94 94),(R u1 Z100 1)⟩,⟨Z1004,Z5463,Z1004,Z1004⟩,⟨Z2167,Z6248,Z2167,Z2167⟩,⟨Z3199,(R Z6986 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z308 15),Z4800,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1357,(R (R (R Z5798 u48 48) u102 102) u112 112),Z1357,Z1357⟩,⟨Z2401,Z6456,Z2401,Z2401⟩,⟨Z3395,(R Z7134 u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u90 Z495 90),(R (R (R Z4962 u48 48) u76 76) u112 112),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1629,Z5991,Z1629,Z1629⟩,⟨(R u49 Z2717 49),(R Z6627 u122 122),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3619,(R (R Z7262 u82 82) u116 116),Z3619,Z3619⟩⟩,⟨⟨(R Z722 u94 94),(R Z5157 u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1931,Z6118,Z1931,Z1931⟩,⟨(R u113 Z2955 113),(R Z6804 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3817,(R Z7542 u88 88),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4498 u48 48) u112 112),(R Z7747 u122 122),(R Z162 u20 20)⟩,⟨Z1064,(R Z5599 u102 102),Z1064,Z1064⟩,⟨(R Z2236 u108 108),(R Z6290 u122 122),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3248 127),Z7025,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z356,(R (R Z4855 u48 48) u112 112),Z356,Z356⟩,⟨Z1393,Z5826,Z1393,Z1393⟩,⟨(R u113 Z2527 113),Z6536,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3462,(R (R Z7171 u116 116) u122 122),Z3462,Z3462⟩⟩,⟨⟨(R Z562 u76 76),(R Z5010 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6019 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2761,Z6695,Z2761,Z2761⟩,⟨Z3665,(R Z7310 u88 88),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z752 79),(R Z5210 u20 20),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2013 104),Z6155,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3045 127),(R Z6831 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3873,(R Z7594 u116 116),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4046,Z7646,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5266 u20 20),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2125,(R Z6194 u82 82),Z2125,Z2125⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z6890 u94 94),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4714 u48 48) u112 112),(R Z7812 u116 116),(R u65 Z221 65)⟩,⟨(R Z1180 u88 88),(R (R Z5702 u48 48) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2327,(R Z6366 u88 88),Z2327,Z2327⟩,⟨(R u63 Z3271 63),(R Z7085 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4899 u48 48) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1469,(R (R Z5865 u48 48) u112 112),Z1469,Z1469⟩,⟨(R u49 Z2547 49),Z6570,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3540,(R (R Z7216 u82 82) u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1800 100),Z6064,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2846 127),(R Z6731 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3729,(R (R Z7501 u88 88) u94 94),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4158,(R Z7689 u94 94),(R u1 Z44 1)⟩,⟨Z950,(R Z5311 u20 20),Z950,Z950⟩,⟨Z2145,(R (R Z6223 u82 82) u116 116),Z2145,Z2145⟩,⟨(R u127 Z3164 127),(R Z6950 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z270 u22 22),Z4757,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u90 Z1265 90),(R (R Z5739 u48 48) u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2369 u48 48),Z6416,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3328,Z7116,Z3328,Z3328⟩⟩,⟨⟨Z459,(R (R Z4926 u20 20) u76 76),Z459,Z459⟩,⟨Z1553,(R Z5963 u82 82),Z1553,Z1553⟩,⟨(R u113 Z2636 113),(R Z6599 u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3591,(R (R Z7239 u82 82) u94 94),Z3591,Z3591⟩⟩,⟨⟨Z696,Z5116,Z696,Z696⟩,⟨Z1893,(R Z6099 u122 122),Z1893,Z1893⟩,⟨(R u104 Z2888 104),(R (R Z6761 u82 82) u116 116),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3767,(R Z7523 u88 88),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4250 u20 20),(R Z7728 u94 94),(R u65 Z116 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5490 u48 48) u112 112),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R (R Z2183 u108 108) u122 122),Z6256,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3217,Z6995,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z320 15),Z4812,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1366,(R Z5804 u102 102),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6484 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3412,(R Z7144 u122 122),Z3412,Z3412⟩⟩,⟨⟨(R u90 Z505 90),(R Z4988 u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5996,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2731 113),(R Z6663 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3635,(R Z7270 u82 82),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z732 15),(R Z5163 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1941,Z6124,Z1941,Z1941⟩,⟨Z2968,Z6810,Z2968,Z2968⟩,⟨Z3830,(R (R Z7554 u88 88) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4519 u102 102),(R Z7758 u122 122),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R Z5621 u48 48) u102 102) u112 112),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨Z2241,Z6310,Z2241,Z2241⟩,⟨(R u127 Z3252 127),(R Z7034 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z370,(R Z4869 u102 102),Z370,Z370⟩,⟨Z1404,Z5840,Z1404,Z1404⟩,⟨(R u113 Z2531 113),Z6546,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3467,(R (R Z7177 u82 82) u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z5024 u76 76) u102 102),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1736 u36 36),Z6024,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2778 u22 22),(R Z6700 u122 122),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3677,(R Z7331 u122 122),Z3677,Z3677⟩⟩,⟨⟨Z758,(R (R (R Z5218 u20 20) u48 48) u112 112),Z758,Z758⟩,⟨(R u104 Z2066 104),(R Z6160 u116 116),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3056 127),(R (R Z6838 u94 94) u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3878,Z7601,Z3878,Z3878⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28734 ok28734)
