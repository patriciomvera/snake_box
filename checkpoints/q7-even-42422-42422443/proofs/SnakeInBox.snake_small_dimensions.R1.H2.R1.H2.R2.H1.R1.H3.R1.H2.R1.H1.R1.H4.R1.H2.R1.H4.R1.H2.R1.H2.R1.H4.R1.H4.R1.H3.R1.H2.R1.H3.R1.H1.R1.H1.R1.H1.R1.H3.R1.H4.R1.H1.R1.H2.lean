import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s13304 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 765702103586127908) (lf 155653) (lf 155653)) (lf 1515577) (lf 139104396091597) (lf 1687596)) (node (node (lf 13892706443) (lf 8707809066472044118084) (lf 13892706443) (lf 13892706443)) (lf 565315) (lf 68727329235005) (lf 1135026966556016730)) (node (lf 10805813397) (lf 8929206034056095482002) (lf 3326259) (lf 122607895380024)) (node (lf 59927477723173) (lf 876645) (lf 1966243) (lf 101162049536008))) (node (node (node (lf 2483101701) (lf 1062939679261524004) (lf 2483101701) (lf 2483101701)) (lf 136351858475188) (lf 7852679219) (lf 16107618358)) (node (node (lf 14161207443) (lf 129750157590632) (lf 14161207443) (lf 14161207443)) (lf 963883583311200390) (lf 2056431) (lf 14966128648)) (node (lf 1564815) (lf 119311441748167) (lf 3342661) (lf 972892981051457618)) (node (lf 92487031301390908245950482) (lf 7852597349) (lf 98965710602284) (lf 972886377069330440))) (node (node (node (lf 11208417415) (lf 8707854088174666743850) (lf 11208417415) (lf 11208417415)) (lf 35738222026805) (lf 16712130775) (lf 837768490630152236)) (node (lf 810733704834072708) (lf 860249) (lf 17249050817) (lf 105014366797860)) (node (lf 1351843) (lf 729113) (lf 3342691) (lf 14966227048)) (node (lf 33538661834773) (lf 6912794663) (lf 117653515894808) (lf 7231871355800711905300))) (node (node (node (lf 10537279627) (lf 107759119401020) (lf 10537279627) (lf 10537279627)) (lf 68723570810909) (lf 136905708208312) (lf 1135043453861691436)) (node (lf 6107144219) (lf 15906480325) (lf 3440925) (lf 945860936248999974)) (node (lf 819750800901554310) (lf 6241869909) (lf 3359103) (lf 90166933094408)) (node (lf 99517816152213) (lf 16040943787) (lf 810733698323677212) (lf 882786895388966932)))) (node (node (node (node (lf 1106053) (lf 828752495416639524) (lf 1106053) (lf 1106053)) (lf 66524816023607) (lf 16175194347) (lf 1966124)) (node (node (lf 7600842263877932630150) (lf 990899677141106756) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1614019) (lf 1153060609606910172) (lf 1117012562409111636)) (node (lf 221207) (lf 64327135158341) (lf 3522875) (lf 118760074313788)) (node (lf 11745419407) (lf 1892581) (lf 113262181244986) (lf 118753161871368))) (node (node (node (lf 4630814725) (lf 7231952432688632627242) (lf 4630814725) (lf 4630814725)) (lf 33539064487979) (lf 16846315731) (lf 16107700288)) (node (lf 7748434236364146507923) (lf 581701) (lf 2023647) (lf 860280997248581652)) (node (lf 270365) (lf 9076798002144061571222) (lf 3424599) (lf 1062964973599031378)) (node (lf 133602945179827) (lf 7315693637) (lf 119856431841364) (lf 115456506216456))) (node (node (node (lf 1138699) (lf 882803390479368242) (lf 1138699) (lf 1138699)) (lf 68723570860085) (lf 16577781943) (lf 1135007169977434156)) (node (lf 12282159251) (lf 12175328519691862294538) (lf 3162371) (lf 972882533879054372)) (node (lf 1351717) (lf 16644776150) (lf 3285391) (lf 81367887151112)) (node (lf 64324987412501) (lf 16577781927) (lf 117661569302552) (lf 7453250299084138692628))) (node (node (node (lf 13758505093) (lf 1062968266563715132) (lf 13758505093) (lf 13758505093)) (lf 532543) (lf 8255135803) (lf 7084369478396991160372)) (node (lf 12550643867) (lf 1071978770998051014) (lf 3178789) (lf 105014501474342)) (node (lf 8486322024707295297670) (lf 8389369941) (lf 10940022812) (lf 93462515236872)) (node (lf 99517749035156) (lf 1941613) (lf 9297969746852769595420) (lf 8117450179329202356244)))) (node (node (node (node (lf 1138823) (lf 990882084149493796) (lf 1138823) (lf 1138823)) (lf 66524279119897) (lf 16040943823) (lf 100067638165556)) (node (node (lf 3422724115) (lf 1062957271984472132) (lf 3422724115) (lf 3422724115)) (lf 1613893) (lf 140754468831452) (lf 105014500835336)) (node (lf 1319055) (lf 48933972254741) (lf 3408193) (lf 891820491177246788)) (node (lf 16174817455) (lf 1876131) (lf 138554572562556) (lf 891820483057057800))) (node (node (node (lf 11074183301) (lf 93465468174378) (lf 11074183301) (lf 11074183301)) (lf 94905178124558541550600218) (lf 112434676557187077582389300) (lf 16644669560)) (node (lf 83418980840614172431630340) (lf 581641) (lf 9445859000902036996286) (lf 945860935041040404)) (node (lf 10805813393) (lf 729175) (lf 3318163) (lf 122610042863704)) (node (lf 8929061901273753084066) (lf 6778560549) (lf 12214255640) (lf 120954064437256))) (node (node (node (lf 1171595) (lf 882806686598266936) (lf 1171595) (lf 1171595)) (lf 35738221977645) (lf 66528306077753) (lf 1135009369000722476)) (node (lf 14429905047) (lf 8634004080183119200394) (lf 3293449) (lf 1062954526426628132)) (node (lf 98967120789636) (lf 12765696388745191374874) (lf 3309941) (lf 81370839941128)) (node (lf 64325255864357) (lf 1925227) (lf 138546787287064) (lf 801722101559345172))) (node (node (node (lf 112159850840196) (lf 7453376426261984362564) (lf 112159850840196) (lf 112159850840196)) (lf 1564859) (lf 16980598971) (lf 918839889582620730)) (node (lf 14698111115) (lf 50033618231379) (lf 3326245) (lf 882810542271004722)) (node (lf 837765199679471754) (lf 139103053652125) (lf 131952335355932) (lf 1062942977795899400)) (node (lf 101717107957911) (lf 1639378441399517228) (lf 981870486714220572) (lf 909808495569223700)))) (node (node (node (node (lf 1335435) (lf 891802893152731172) (lf 1335435) (lf 1335435)) (lf 136902151184567) (lf 17248952557) (lf 136351522422836)) (node (node (lf 10403094675) (lf 115456506396754) (lf 10403094675) (lf 10403094675)) (lf 125357547602052) (lf 2105583) (lf 108864469516296)) (node (lf 1564827) (lf 64327672045589) (lf 3178821) (lf 1062957277017636932)) (node (lf 16107700398) (lf 1990891) (lf 12886081600) (lf 990899676335603720))) (node (node (node (lf 4764803079) (lf 882798992432857130) (lf 4764803079) (lf 4764803079)) (lf 1126004372998078634) (lf 8121147447) (lf 1966164)) (node (lf 810733704834072708) (lf 565257) (lf 8658034753) (lf 1062954525352886292)) (node (lf 303139) (lf 66526426882073) (lf 3490145) (lf 120959097798748)) (node (lf 1482805) (lf 129757741613220) (lf 688152) (lf 6567779561946705330196))) (node (node (node (lf 11476787339) (lf 8707746009480191049784) (lf 11476787339) (lf 11476787339)) (lf 68723839311917) (lf 141303956054201) (lf 138552156323884)) (node (lf 84628054252200188107210772) (lf 14832738507) (lf 3424537) (lf 860288695038050342)) (node (lf 30239724199943) (lf 121510733439131) (lf 3449251) (lf 828752495148040200)) (node (lf 64325524299797) (lf 16040960235) (lf 98966515908636) (lf 7969795161945964691476))) (node (node (node (lf 9731956871) (lf 891820486144081988) (lf 9731956871) (lf 9731956871)) (lf 11806492703664705601568) (lf 2072701) (lf 1135019269169315904)) (node (lf 85837127663781805736280084) (lf 1089990970954113218) (lf 3162419) (lf 882810542673657912)) (node (lf 8633913991695749628042) (lf 1827035) (lf 12886237248) (lf 1062947375842476040)) (node (lf 9076653869361651925158) (lf 132507057873101) (lf 12214255660) (lf 1062930883168501780))))) (node (node (node (node (node (lf 548869) (lf 801730897652367396) (lf 548869) (lf 548869)) (lf 35737953558581) (lf 139104127590605) (lf 688172)) (node (node (lf 11745222791) (lf 972885278631592004) (lf 11745222791) (lf 11745222791)) (lf 581699) (lf 68726792364093) (lf 138554572898428)) (node (lf 14832378013) (lf 51132995625029) (lf 3424567) (lf 1062954527768805432)) (node (lf 1433647) (lf 876647) (lf 16912769148) (lf 1062950674377408520))) (node (node (node (lf 4630585349) (lf 882796793409601574) (lf 4630585349) (lf 4630585349)) (lf 136352328261814) (lf 8255332403) (lf 136351656640566)) (node (lf 12013756563) (lf 1035941177349128326) (lf 2056415) (lf 12818743304)) (node (lf 8191210140627507527822) (lf 119311441748119) (lf 3244363) (lf 990907379560972370)) (node (lf 92487031319405306755432466) (lf 7047258181) (lf 13691387948) (lf 108858631045128))) (node (node (node (lf 13355901063) (lf 1062942977796407338) (lf 13355901063) (lf 13355901063)) (lf 35738222026797) (lf 16712130743) (lf 864790088797028396)) (node (lf 98966516703364) (lf 729097) (lf 17249018097) (lf 882810541331480612)) (node (lf 1368227) (lf 8120901657) (lf 3178861) (lf 129755190820972)) (node (lf 64325524299827) (lf 16040911047) (lf 136347495268376) (lf 747678908983590932))) (node (node (node (lf 13758505099) (lf 1062957271447273532) (lf 13758505099) (lf 13758505099)) (lf 68723570745373) (lf 140754200232120) (lf 9297969756748374245422)) (node (lf 6107389979) (lf 15906611405) (lf 3490077) (lf 990896932522786854)) (node (lf 1035927981531652258) (lf 8389369947) (lf 3383707) (lf 1062939679260966920)) (node (lf 101716973625493) (lf 16846250187) (lf 864776894657429532) (lf 81370840268820)))) (node (node (node (node (lf 1138821) (lf 7231952429390097743908) (lf 1138821) (lf 1138821)) (lf 66524279136281) (lf 16175194343) (lf 16643981356)) (node (node (lf 1187983) (lf 8707854102468317904964) (lf 1187983) (lf 1187983)) (lf 1630403) (lf 140754468946156) (lf 1135026961187029076)) (node (lf 10551816850932691550222) (lf 46734814781461) (lf 3178813) (lf 12818645052)) (node (lf 16040452263) (lf 1925349) (lf 131953878917178) (lf 6979813384))) (node (node (node (lf 1220741) (lf 7969822195638356869162) (lf 1220741) (lf 1220741)) (lf 32439015923739) (lf 16846315699) (lf 136352327729216)) (node (lf 1220629) (lf 7047012421) (lf 2023615) (lf 860288693830090772)) (node (lf 4362346521) (lf 9076798002144061472918) (lf 3440987) (lf 115461539659858)) (node (lf 133603213615283) (lf 7315693605) (lf 1135026962529484890) (lf 118754235842568))) (node (node (node (lf 2885804043) (lf 8707746006181656166450) (lf 2885804043) (lf 2885804043)) (lf 33539064438813) (lf 16577650871) (lf 864793387331960876)) (node (lf 14429642899) (lf 120410416455883) (lf 3285391) (lf 990896932388569124)) (node (lf 10773348927599370608674) (lf 2031833) (lf 3178869) (lf 882786895388639240)) (node (lf 33538930286629) (lf 15503777959) (lf 119860592590872) (lf 7748398204264028389396))) (node (node (node (lf 13758603409) (lf 118755041148988) (lf 13758603409) (lf 13758603409)) (lf 516155) (lf 16980599027) (lf 9297978767246163886132)) (node (lf 14698127515) (lf 999912930287337614) (lf 3227941) (lf 882810541734133802)) (node (lf 32438747504683) (lf 6241820701) (lf 864780749122306076) (lf 882798990016725000)) (node (lf 101167217803412) (lf 1639378441399517284) (lf 7084387479601361141788) (lf 882786897804951572)))) (node (node (node (node (lf 1204359) (lf 90166933291044) (lf 1204359) (lf 1204359)) (lf 66524816023577) (lf 16040911055) (lf 105565196386356)) (node (node (lf 5570207763) (lf 972886378143219782) (lf 5570207763) (lf 5570207763)) (lf 11953940565910645915652) (lf 14093889000144529899582) (lf 4228349960)) (node (lf 1564833) (lf 64327403610133) (lf 3440961) (lf 945863686705791044)) (node (lf 16174669969) (lf 1925351) (lf 1179672) (lf 909834881834975240))) (node (node (node (lf 13221666949) (lf 7453367404769078444074) (lf 13221666949) (lf 13221666949)) (lf 138001260109995) (lf 112434528969722038816768052) (lf 16913105020)) (node (lf 83418980840616371454885892) (lf 7047012361) (lf 8658067577) (lf 972882532805312532)) (node (lf 12953329821) (lf 8120901719) (lf 3375457) (lf 1062968272133914712)) (node (lf 8929043885775664726162) (lf 15906676933) (lf 12482723864) (lf 129749620686856))) (node (node (node (lf 1269899) (lf 101162049568824) (lf 1269899) (lf 1269899)) (lf 35738221977629) (lf 113643749955258445950812216) (lf 1116998268757737516)) (node (lf 963870385950048390) (lf 8634058123378647646346) (lf 3178773) (lf 105014367256612)) (node (lf 125355399856260) (lf 12765696388745191309338) (lf 3342709) (lf 1062930883167813640)) (node (lf 64325255864341) (lf 7315742795) (lf 1117010363385823256) (lf 7231925398996240449556))) (node (node (node (lf 112160656195722) (lf 7969885260326791331908) (lf 112160656195722) (lf 112160656195722)) (lf 1564855) (lf 16846315707) (lf 9150449853951027707962)) (node (lf 14698373275) (lf 102158438020456222141603906) (lf 3260711) (lf 972882534818578482)) (node (lf 1053944579064422562) (lf 138553297944780) (lf 1335340) (lf 93466273333256)) (node (lf 135802102669491) (lf 13429788191944845590572) (lf 1134992876326518812) (lf 945837292588253204)))) (node (node (node (node (lf 1335443) (lf 8707836070477622345764) (lf 1335443) (lf 1335443)) (lf 136902151184565) (lf 140753663541484) (lf 138550545711156)) (node (node (lf 12013707411) (lf 1062968266563846232) (lf 12013707411) (lf 12013707411)) (lf 1026932878448541828) (lf 2105567) (lf 118760074313736)) (node (lf 1826971) (lf 64327135043605) (lf 3227973) (lf 107764958265412)) (node (lf 16107552912) (lf 1990851) (lf 1687696) (lf 107759119400968))) (node (node (node (lf 2617368583) (lf 8707746001783609655338) (lf 2617368583) (lf 2617368583)) (lf 1126004372998078618) (lf 7986798647) (lf 16644964472)) (node (lf 85771907383428) (lf 7047159877) (lf 1056833) (lf 860278799299035172)) (node (lf 319523) (lf 729173) (lf 3514795) (lf 129755190755432)) (node (lf 31339638579237) (lf 7047274567) (lf 14362001432) (lf 738671706776043540))) (node (node (node (lf 13624270987) (lf 972878681561825336) (lf 13624270987) (lf 13624270987)) (lf 68723839311901) (lf 140754200477912) (lf 138546787287084)) (node (lf 84628054252200188107210760) (lf 15906480331) (lf 3490073) (lf 105014501015590)) (node (lf 56628540203047) (lf 138003542139083) (lf 3506553) (lf 90163980304392)) (node (lf 64324987297813) (lf 16846266603) (lf 105563585773596) (lf 8117369114535909539860))) (node (node (node (lf 11745239183) (lf 909834883848290372) (lf 11745239183) (lf 11745239183)) (lf 11806492703664705568800) (lf 70926889558125) (lf 16107815116)) (node (lf 10478164998020239958042) (lf 981902380672499858) (lf 3227955) (lf 945860937456959544)) (node (lf 33538124898341) (lf 1827031) (lf 1671331) (lf 101159096745992)) (node (lf 9076653869361651925142) (lf 139104127639757) (lf 12482723884) (lf 81371645935636))))) (node (node (node (node (node (lf 155659) (lf 7969795170742057713700) (lf 155659) (lf 155659)) (lf 31339772813337) (lf 1080994218402152652) (lf 14362001452)) (node (node (lf 13892706439) (lf 8707836088069808390212) (lf 13892706439) (lf 13892706439)) (lf 614467) (lf 139105067180253) (lf 138552290541652)) (node (lf 14832345237) (lf 64327672045651) (lf 3359035) (lf 107764957872188)) (node (lf 11745452199) (lf 942187) (lf 1135006070465912884) (lf 107756703416328))) (node (node (node (lf 2483200005) (lf 8707745999584586399782) (lf 2483200005) (lf 2483200005)) (lf 136352328261812) (lf 7718199347) (lf 16107651130)) (node (lf 14161240211) (lf 1035945575395639430) (lf 2056383) (lf 860277698713649172)) (node (lf 2214830105) (lf 119311441649815) (lf 3162451) (lf 115461539561554)) (node (lf 102816619602099) (lf 7047258149) (lf 13826097296) (lf 1062958370958917640))) (node (node (node (lf 13356032135) (lf 972875381952970802) (lf 13356032135) (lf 13356032135)) (lf 35738222026781) (lf 16577880247) (lf 1135006070465789996)) (node (lf 3691192343) (lf 860169) (lf 17249018049) (lf 909832139095752740)) (node (lf 1400995) (lf 1777878) (lf 3244397) (lf 765693303332175880)) (node (lf 29140480991253) (lf 16040911015) (lf 13690896408) (lf 6567806583544469602324))) (node (node (node (lf 13758603403) (lf 108858631045180) (lf 13758603403) (lf 13758603403)) (lf 95509714816837451367415836) (lf 8389615707) (lf 9297978763947629002798)) (node (lf 10537361555) (lf 1062970472097464516) (lf 3490079) (lf 105014501376038)) (node (lf 1035923583015338118) (lf 6241869853) (lf 1335440) (lf 882796790993436680)) (node (lf 101167217918116) (lf 16846250155) (lf 1134992876326191132) (lf 81371645575188)))) (node (node (node (node (lf 1204357) (lf 7969822192339821985828) (lf 1204357) (lf 1204357)) (lf 35737953542169) (lf 16175194319) (lf 16912449580)) (node (node (lf 1319057) (lf 1062957271447568452) (lf 1319057) (lf 1319057)) (lf 1663171) (lf 140754468946140) (lf 14966128703)) (node (lf 1319067) (lf 64327135158293) (lf 3350935) (lf 14966128700)) (node (lf 8781505959233624260750) (lf 1990885) (lf 113262583898176) (lf 129749620326408))) (node (node (node (lf 1351813) (lf 972870983906459690) (lf 1351813) (lf 1351813)) (lf 67623924949035) (lf 16309182643) (lf 138551351017536)) (node (lf 29139004497941) (lf 4765294601) (lf 1958111) (lf 105013293056020)) (node (lf 270361) (lf 9076798001593970114710) (lf 3490139) (lf 990910678095855704)) (node (lf 102816619585683) (lf 7852564549) (lf 360472) (lf 1062968266563715080))) (node (node (node (lf 5033287691) (lf 945853786067976242) (lf 5033287691) (lf 5033287691)) (lf 68723570860077) (lf 2039929) (lf 112162668757036)) (node (lf 12282159239) (lf 113813212455051) (lf 3293443) (lf 105014367158308)) (node (lf 10773348927598900822020) (lf 1794139) (lf 3228021) (lf 945837291111350280)) (node (lf 64325524332597) (lf 1108016365720617126) (lf 119852807913496) (lf 765693307493105684))) (node (node (node (lf 13758603397) (lf 1062970465587003452) (lf 13758603397) (lf 13758603397)) (lf 516151) (lf 16980599019) (lf 9297996781644673400884)) (node (lf 12550627475) (lf 1071978770998050958) (lf 3260709) (lf 972882534281707562)) (node (lf 58827831894059) (lf 8389369885) (lf 113260637683740) (lf 891806189405683720)) (node (lf 93696104730989123407757334) (lf 13429788191944845590572) (lf 9297996768450533867548) (lf 8707745989688981749780)))) (node (node (node (node (lf 1335431) (lf 90167738597412) (lf 1335431) (lf 1335431)) (lf 106115288719541) (lf 16040714415) (lf 13691682868)) (node (node (lf 5570453523) (lf 1062958370959196230) (lf 5570453523) (lf 5570453523)) (lf 125358017388738) (lf 2105595) (lf 107764957872136)) (node (lf 1269911) (lf 64327672045637) (lf 3506497) (lf 107764958167108)) (node (lf 16174817425) (lf 1990887) (lf 1179692) (lf 945863679390810120))) (node (node (node (lf 13221798021) (lf 7748515309948968140842) (lf 13221798021) (lf 13221798021)) (lf 138001260044443) (lf 112434676543674628493180980) (lf 1966286)) (node (lf 99516339626131) (lf 729157) (lf 1056893) (lf 105013293416468)) (node (lf 12953329809) (lf 5973401625) (lf 3408225) (lf 118760074543192)) (node (lf 8929061900174174208146) (lf 15906676901) (lf 12885426200) (lf 7785480200))) (node (node (node (lf 1400971) (lf 1062950674377441336) (lf 1400971) (lf 1400971)) (lf 68723839311925) (lf 113643749955258445145505848) (lf 1135012667535654956)) (node (lf 31337759285257) (lf 130305886871749) (lf 3293461) (lf 860280998456541222)) (node (lf 1026919682161262724) (lf 121510733439179) (lf 3252619) (lf 81371645247496)) (node (lf 33538661720085) (lf 7315742763) (lf 1135026961187029016) (lf 7305712375291212873748))) (node (node (node (lf 112160656146564) (lf 891820485338775620) (lf 112160656146564) (lf 112160656146564)) (lf 1564847) (lf 16846119099) (lf 9298023806540972556346)) (node (lf 1286173) (lf 102158438002440724053245970) (lf 3162411) (lf 122607492726834)) (node (lf 1053937981793255562) (lf 121510666272924) (lf 11678277678) (lf 882803388063301640)) (node (lf 101717107859607) (lf 1639378441399468076) (lf 9298140883638609985564) (lf 972858890352525332)))) (node (node (node (node (lf 7158066364012550996100) (lf 972867687250853924) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 105565532897460) (lf 1990771) (lf 105565330604086)) (node (node (lf 14161191059) (lf 118755041280088) (lf 14161191059) (lf 14161191059)) (lf 127008023044231) (lf 2105535) (lf 122610311200776)) (node (lf 1237135) (lf 12618104419557713788950) (lf 3260741) (lf 108864469794886)) (node (lf 16107700368) (lf 8929278100447367282850) (lf 1966224) (lf 1062957271447273480))) (node (node (node (lf 11208351879) (lf 891806191687614506) (lf 11208351879) (lf 11208351879)) (lf 1126004372998013082) (lf 16712130803) (lf 16913399932)) (node (lf 98966516703378) (lf 5973254153) (lf 17249050873) (lf 860280998322323492)) (node (lf 352291) (lf 5973385241) (lf 3162467) (lf 129757338239080)) (node (lf 64325255864371) (lf 7047274535) (lf 1966104) (lf 8707601874500905631764))) (node (node (node (lf 11476885643) (lf 8707836081472738623544) (lf 11476885643) (lf 11476885643)) (lf 33538661785629) (lf 140754200477880) (lf 1117010363385823276)) (node (lf 1269787) (lf 130306960629957) (lf 3375389) (lf 882810541465698342)) (node (lf 10847144907794593103878) (lf 8191345281055680184474) (lf 3187075) (lf 882795691481792520)) (node (lf 101716973740197) (lf 15906726091) (lf 16107405340) (lf 801722104512135188))) (node (node (node (lf 13892722831) (lf 8707773037675025088580) (lf 13892722831) (lf 13892722831)) (lf 12953526433) (lf 68727329366109) (lf 119860458373204)) (node (lf 10537361557) (lf 1089988771729391762) (lf 3277107) (lf 972882535221231672)) (node (lf 59926403964965) (lf 1827023) (lf 1687715) (lf 882806686598234120)) (node (lf 9076653869361651826838) (lf 139104396091621) (lf 12885426220) (lf 7969759141945038684196))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 801730901410463780) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 35737953558553) (lf 1135037413930598604) (lf 14630469676)) (node (node (lf 13892968591) (lf 972885279436898372) (lf 13892968591) (lf 13892968591)) (lf 680003) (lf 141304224653533) (lf 981902372551442516)) (node (lf 990879889489084564) (lf 51132995624981) (lf 3391803) (lf 115461539381308)) (node (lf 11745452175) (lf 106994141370981130044981282) (lf 864793393975787578) (lf 108856349261832))) (node (node (node (lf 4630683653) (lf 828755793951522858) (lf 4630683653) (lf 4630683653)) (lf 1531963) (lf 16577880243) (lf 13691781184)) (node (lf 14161436819) (lf 8486466157489704943750) (lf 2023663) (lf 860278798225293332)) (node (lf 4362346525) (lf 9076798002144061571270) (lf 3227987) (lf 122609640210514)) (node (lf 100617462112403) (lf 7852630117) (lf 16107815056) (lf 108859436351496))) (node (node (node (lf 1188963496369373188) (lf 97864319991858) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 68723839311931) (lf 16577781975) (lf 864791188308672556)) (node (lf 5838675991) (lf 7047159817) (lf 17248952513) (lf 945860936114782244)) (node (lf 1466531) (lf 16644776150) (lf 3260781) (lf 801722100888010760)) (node (lf 64324987412517) (lf 16577781959) (lf 13825114136) (lf 7231889370199221420052))) (node (node (node (lf 10537279621) (lf 118754235842620) (lf 10537279621) (lf 10537279621)) (lf 1564735) (lf 8389615675) (lf 9298023799943902789678)) (node (lf 10537361547) (lf 131405532684431) (lf 3522847) (lf 1062954526560845862)) (node (lf 1035927981061849222) (lf 68725718605853) (lf 105564056191040) (lf 828755793682972680)) (node (lf 101167217918100) (lf 15772246187) (lf 7084360458003596869660) (lf 7748515297854340235284)))) (node (node (node (node (lf 1335429) (lf 972867685371576356) (lf 1335429) (lf 1335429)) (lf 66524816023605) (lf 16175194287) (lf 16107552814)) (node (node (lf 1204243) (lf 107759925002308) (lf 1204243) (lf 1204243)) (lf 1728707) (lf 139105000063196) (lf 105013292728328)) (node (lf 1319063) (lf 64327403610181) (lf 3375425) (lf 129755190755388)) (node (lf 12953444497) (lf 1876163) (lf 131954281570368) (lf 7785119752))) (node (node (node (lf 1613957) (lf 990885382684377130) (lf 1613957) (lf 1613957)) (lf 94905178124558541550665754) (lf 112434676557187077582389332) (lf 1966284)) (node (lf 46731190542357) (lf 860231) (lf 1958079) (lf 882810540257738772)) (node (lf 532513) (lf 5973401685) (lf 3539291) (lf 118760074444888)) (node (lf 6863008549520194945170) (lf 7852564517) (lf 12080021528) (lf 118755041148936))) (node (node (node (lf 5033517067) (lf 972875383832248370) (lf 5033517067) (lf 5033517067)) (lf 68723570860061) (lf 66528306077785) (lf 1116994970222805036)) (node (lf 14429642887) (lf 8634058124478226456770) (lf 3326211) (lf 122606553202724)) (node (lf 88255274414894044026257412) (lf 51133398278219) (lf 3277173) (lf 990873288056143880)) (node (lf 31339638464533) (lf 8121032807) (lf 136347495596056) (lf 8707628896098669903892))) (node (node (node (lf 85771571773572) (lf 129749620686908) (lf 85771571773572) (lf 85771571773572)) (lf 1581247) (lf 16980599003) (lf 9298023803242437673012)) (node (lf 14698111123) (lf 1071978770998018190) (lf 3309861) (lf 105014769811498)) (node (lf 90068884532266470469812234) (lf 139103053766813) (lf 981874339434151964) (lf 93465468026888)) (node (lf 101717107957927) (lf 1639370194860933164) (lf 9298023790048298139676) (lf 891794097059708948)))) (node (node (node (node (lf 1204363) (lf 882795693897973796) (lf 1204363) (lf 1204363)) (lf 136901614297269) (lf 16175194349) (lf 16107601972)) (node (node (lf 10134659219) (lf 108859436630086) (lf 10134659219) (lf 10134659219)) (lf 112163408068740) (lf 2105591) (lf 122608700391432)) (node (lf 1269903) (lf 51132995510293) (lf 3547567) (lf 122608700686404)) (node (lf 12886327440) (lf 1892515) (lf 12080775220) (lf 972885277557686280))) (node (node (node (lf 2617319431) (lf 8117450191423830261802) (lf 2617319431) (lf 2617319431)) (lf 855786745484361882) (lf 8121147479) (lf 14362001492)) (node (lf 99516339626117) (lf 860229) (lf 8658067521) (lf 122605479460884)) (node (lf 105563922071696) (lf 8120901719) (lf 3440993) (lf 122610311299164)) (node (lf 8929061901273685835922) (lf 15369543845) (lf 1671192) (lf 6272631656766815633428))) (node (node (node (lf 1663115) (lf 882806689014251576) (lf 1663115) (lf 1663115)) (lf 35738221912093) (lf 136905775325369) (lf 13690896428)) (node (lf 48929945329673) (lf 13758980293) (lf 3326229) (lf 860285396503117862)) (node (lf 1026919682161262724) (lf 138003542139091) (lf 3424633) (lf 765702099425329160)) (node (lf 64325524299813) (lf 7181262891) (lf 10469343260) (lf 7748434233061047418900))) (node (node (node (lf 112160656195716) (lf 8707755023276515573828) (lf 112160656195716) (lf 112160656195716)) (lf 11806208975238779568160) (lf 9298289549712696230074) (lf 1135019268766662714)) (node (lf 51131384569877) (lf 102158438020455122562727954) (lf 3244331) (lf 105015708975160)) (node (lf 1053944578863022218) (lf 138553297944732) (lf 12483584058) (lf 97863514603528)) (node (lf 135801968320663) (lf 139104396091627) (lf 12080021548) (lf 990873288862040084)))) (node (node (node (node (lf 1409359877) (lf 8707854084876131860516) (lf 1409359877) (lf 1409359877)) (lf 1116998273120780468) (lf 7852679251) (lf 13691699254)) (node (node (lf 12013723795) (lf 120954064535644) (lf 12013723795) (lf 12013723795)) (lf 1035945575865442498) (lf 2056439) (lf 12818645000)) (node (lf 1564823) (lf 12618104419557713690646) (lf 3293509) (lf 122609103339594)) (node (lf 1466419) (lf 7315726437) (lf 16644178040) (lf 107759924707336))) (node (node (node (lf 13355835527) (lf 8707836073776157229098) (lf 13355835527) (lf 13355835527)) (lf 9224227823600260169882) (lf 16712130791) (lf 138555109113976)) (node (lf 98966046916740) (lf 7046995977) (lf 17249050865) (lf 860288694903832612)) (node (lf 417827) (lf 991321) (lf 3260771) (lf 12818743400)) (node (lf 33538661834789) (lf 7449927719) (lf 16643981336) (lf 738671710534139924))) (node (node (node (lf 13624500363) (lf 101162855235640) (lf 13624500363) (lf 13624500363)) (lf 68723570810925) (lf 1153058410315055288) (lf 1135026961187029036)) (node (lf 3959660571) (lf 14832738501) (lf 3391773) (lf 909832139229970470)) (node (lf 100617059360903) (lf 1810525) (lf 3416479) (lf 891802890870751240)) (node (lf 101716973740181) (lf 15906726059) (lf 138548935098396) (lf 801722105317441556))) (node (node (node (lf 11745222795) (lf 945863680867319876) (lf 11745222795) (lf 11745222795)) (lf 1153027620231119008) (lf 68727329366077) (lf 138552156323924)) (node (lf 14832345243) (lf 1089990970752647314) (lf 3309875) (lf 1004421476508172344)) (node (lf 59927477723179) (lf 1585337443753328672) (lf 14631067738) (lf 972878680487821320)) (node (lf 9076653868811560468630) (lf 132507057823949) (lf 1671212) (lf 8117333094534983532580))))))
set_option maxRecDepth 524288 in
private def p13304 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x174e21586d704e609bc37481bd837a173e10e86d8885709c413981b1035e23ac1c6800d0d4e22ac37481db0d750c7619c831c884f10ac213454f84c605ac339431d818e10dc18e433f819a00740d381fa8677082c062843902b90cc619f833b0b9d02961a0833f0662174a050c0a50142048a288c0e90479141e1b4833d0ca511a60ba8411118d08c620a808705dd038e097816b048611a4071854f0462141c28848f380aa0f7c0ba48ed825e153a475c09b035d2396068832a91b700ac03748d1805e22ba466c8b7017d231e1f388ac8a2b100420d44e389f6055c00588c684f309e407d84e30a2922e603384de81cf0394073801c8fff03a44754427884e12c22aec25b0ab919ce06f84670461158e1ef81728ac300bc14b455f819a07f22aec4b704f115661e582a48aab103c20d454f897609e2165c07d0595152602b80748a831034177453f881a106a29dc36d06fd02e601580b88a6304fc3ff40c38672030a296c01f11b5145e1d3855488db11b4468427b91e619ca136c28111c909a601388cc83db051445c416f84d209ea09ec13d02dd057613681ec829b04ec0ae4139827205320a5c1390295053e09c814e834704fc0d1427784d209da149c28105250bd614382f485e70a1c17944cf8a2e133a284c5170a11042e29d810a89c714ec271450d8a7614b2003c50d000d13c628684f08a03143428044cd8a621332294c5590a51141e2af85068927158c24945058ac6141229ec5490a9d139e2ae84e68993157426445258aba1492249c56109250e1e29f838689cf14f41c344e58a820e1a085c4e50215133e273810a800f133c00344cd899a001a264c4c9000d09ae01988b4846309ac11842c9850a0b2217bc28705ed22be14488ae91cf04bc47e440b84e2102a260c26f098122f614488bc85370a2414d48d984e223b20a8c14102a1235e1eb88e691ab10b446c428d851a235245fc281117d08be135822e8a4f0a3446b439b805e0e6a018c0310a4d063613a818c82e305140b84175828a05d20b9c14502e50a561448294859f0a3416748a5828e2292175c37d05d50ba61be82e885df0df417741f984e607e20fec27303f907fe13981fe85f30a3c17c423f84e208fa11cc271047108de138823682cf050c0b341638286058a0b4c14302d105de0a28176835f051c0d741b3828e06ca180c28f06010bee14782fa82c3050c0b042a585160a92196c37b06590cae1bd832a86530dec19441fb84e607ea0dbc147036d06c60a381b0836b051c0da4179828a05e2153c28b054d0a8e14582a2853f0a2c14f42a185160a82168c28d05a10b4e14682d285ff0a3c17f432786f60c9a13fc26f04fd0b2e20682ca86bb0de41ae48a3851a228a041c28b01050ed61da88d291df0a3c47748e9828a23a20aac14102a90fd61bd83f4918709cc461490181b214dc26cc55909b1140e2ac850291ff13542a848af876622ba041c04507960a9a03fc08300fe007247ec4bb06fd11be237836f091923ee12b836b0ca523e618d830d10fd194e0978652881711c411c4409881610241ce48f781ca00722abc5590aad04a6094836b06fd23ce47985b5041216c2479c21304161872470c3b711c119ce47985be8ca712ec1bf853904f1193e3398653048a193a47ac02b07e122f601788bc847709c411d48f38c56081c311429b806a0a6a478c37b068d23be1bc837b05f10f261e483c50961068609f81a08ce7092c12b867291db11c411d48d1897e2342260c4c104fd0bf614782fc89a314c4268423d84e208f2475c27108e208f2474c3e700be05da439c8e911060acc43948e9857e0ab444948e7827a013c0b741578282055a472c3a90525147e298851e82ab0edc01a815489ab14c426a4157805a055a471c52109af143426b48e1806a054a46fc393072a11da453c3cb114d23761d3847f07e501de03b84bd0961236e06b831301611ffe2108313012210d43ff81a289f3157427c48d9814e0c0226fc37b11520074072812288d7157c26f407788da11ac1ce407380e6002c03b41658286059246bc05705a1229e0a188a685db0df404382ec91ab015c16945398a2a14ec29c48d3805a054a117c46901c608ba468c4090961233e1bc827108ea12c2464c38711920fca466c1c906360244059477f8efe216a0a8c02d02a1118e23884b088c3118c24b84608eff0b143bf48cb8a8a13aa464c5430aba14f22aac47d063210d22a2c5550a89231e1c8838b02e9231623f84348997132c2a784349187112c06881fa9183041405d48bf875a009c18d829287370e6c1c688bd85be0a6a26dc30d012602ca1fac44b01a20ca2061c0c7086e036c22a84db0a76156a05ec0c3001a02f21f8c05500dd0e061fa838107e122ee1e983f2917301540c28174817302e400b88b7011a01ba45bc099012e048a3ffc4f90aba152a176c41505d912460bf87fe852f0a2414b448f891e125424848ad86fa0bb227ac8ad09e922d6144829a91670a241db829a9163157427a483387aa0f4c41948af85ba0a6a27ec4cb09f9149e0a081e302a1148e29185550a4d0a661448298915b15742a144fb828205420a9c14102a513de27d855509ed22ae0a081569153032c067801c819b0334064801c914f01140b342cb86f20b2c176427984d209e2452c1df013606ca451c0e701d60b4a060c02b0181) (ReplayFast.packedGroup 6 0x4ec138827502b6056427284c907a201240bc4005800a068a0b4c2470c85042e29e854681ab0b64372404b83461404272403b89f2142a003c13b009600ec0034047808e042c3698047120e042c06a816903721b0c0b686530d4a1b1c184841f037614b4219416d920e1b1c184841f03720a041cc81730d7a05b436881d30412073c21a854b0a4a0bdc1a6828d0d8a0f5c0d841cf920e1b1c20f8309073205cc35e81cf04130b8c16d86cb0d8a013c1eb834f05ee148c16441d382da1b4448386c70612107c0dc80010d82074c28e853d086a11e424086cb05c60b820e9c6c706120a4a0e7c47905c106c6010813b09ce0ef4366416d873205cc35e83d5120e1b1c184841f03721b0423f817f086a15342a288dc82d3241c1388273035e23ac0d8800d011e005c36986c70d861a941858027083a044c08c86c103b205b40b486d105c20b8c3658107090203dc2f4416d894a127423c848b091a10d4171855100ea135407a84da8217042c45541698636009c138826f03b211fc215866d0cde154412283ee8217042c0a480d5120e06e40ee816902da1be435586fb04ce1bda0b6c16903ba06e4085814901aa241c010813b02da1c4c357870511fa0a1c20f842b0dd6152c1ea84e7077a1c520b6c1b9004204ec140816d0d621ab420f830911fa11fc354843507aa152c27383bd0d6905b6140849d07d2129424581b904e612ac013831b039e1c9420f809311fa1174377870b02fe11fc21581d30a9619840b682090c91099e0dd842a83a709cc13a826f0cce174c33241cf893a0fa4252848b037212ac228845d039e107c383847f0c7d073e18d84330377154428f88be82d31c6c39f82bf0d45042e08583b50e85042e0a480d5120e09c424e84ab04de1a0c1da86b90e52009c18d8093083e05a438181d30e1e1174085873a82d30774455414984e209cc0f088ea82171144327843311fe02ca06ac0d507420eb438a40d58e360e8c39f404782920e9402340c3801a005c038404d802201c2023c1bb02d21ad402680c302d2008401481cf027213bc26880470d3d013606181bb02d2035401489070e4a1cfc0ed804c81ab0ae434740c3837605a448387130d5e0094227871b01aa013609c841f061a024c14380210276099c27484ef09da149426a853d05ea0bdc26d80b1086610d419c8437018e11941b380e1024a12cc22a80c30ab600dc286810b099201341a940d5804a008409c84ef09a21a54023c03701aa011a227c1db0e3510ae186841f118906ee0b481bb0e2905b6010813b04e209cc13786470c96056c0b684e68607154c278813885c30e341cc840682e709c413a81728377241c139809b05c200a413888eb037206ec09c42e180560b840158309062a230439142e18e560c0c460873882d30adc0b441bb89de147c149414f85b6053a0b4c2c50d2900860dd802105c212bc24e841b0855008622786950d2200840b482b30e21113e010844f0d2300840b4871d05621a7a341c3b50e3114b6226852c885709d4137819887630e4c20343a587620e941d186c287631c541d886cc837700840dd842a8ca709c41398611813606da293c3dd0a4d14b6139826f04f6088c35f44eb8ca61842241c009002602fa227c16905560afc34c442b88561c5434f8169055a1c72215c42b0d2a05a41558698885705a415982bf0e2106ee010827304ea06ec1c4816287df135405941bb837600821d5c3ab11fe14b21d5c3a10392108422741bb84e609d445a800902c105a61398275079601140b4414f87ba0a32010c3ef0d4e10ac36e8021006622d421586dd004213ac25284af093a0ecc20d86e70912120c34140218cd21aec0a780210d21053e21586dd029e0b84373414f88561b7433486bb037606e416b86df0906053c47e817d0da9053e1d5814f119622ea241c4eb0dc6120c36d44eb89d610ac36e44eb89d60fbc3538033052d13ae21582df0db910ae15c869087df1b5c374831b0dba1b841d986e708561b6448484eb0a8a19a435d83af07dd1b961aa828c8dc31b5c37483190dc60c6c45e86dc8daf1b8448484ed0a7a06ec0dc86690d76009427784d501661b943748905037606e436b843504b61b6a372c6690dca1aea484c6690d76009448486e5874a1b92484c6690d7606ec0dc86d9029d113e22783130865241636c826f0bf91b6636c86da8daf108448286d68dc3024c04886e10dae241e1388273014e10b40db490584e209cc20e841f036e029c370442b87aa10ac36a490385c222d236cc6690d7606040bd86d891fb09c413a85ce8db31b9c2b186d48cd312bc24e827504de06641da841a8ac709c413a85628ba7082410380b111fe10ca215c27104ea0f441e9817900be1b7a10fc105018106f604e80be837706ec36b842b043d06ee0de86bb04e609bc0dd821e8b9f01540b841bd91561b5c0aa86dd11fa174c139826f0dd206f435386d9004e0c6c48186690842068427f84f909aa152c05884330426173a455c27104e606c40d7838d001a22aa481c42b03921b5a0dec6e904e209cc13788eb043e06f436b48fd8dca0e941d186bb02aa1b722e9c27304de08742e948c7884210ca36cc27104e6023c04881af0dad174e2e9826f0db2194e2d782070c25087e374827304de1b943298619043e114436c4653893a09cc255826f043a11720ddc1bb0b9d)) (q (ReplayFast.packedGroup 6 0x59214fc29f0e961d341848754853f0a7c18d830b0f510a7e3cf830d0f29092620f843481770914296409f821209242508499091a105c1ec8405011a0e2422a838d0276022c04f8415069e0a7c1b38327085a0d64195409f882e0f64202838d076a03e40cc84c1042a027c05d4455882e0f64202838902760234045834b08aa066420a84a1093212341a784af095a0d041b384e502450416082876b056e1dba082c2c5020914e629c878b056e1e1229cc2c50572218229ac17b10d110b61b3832700260bfa053c42d014d14c63b3817d0eb114be414817d101514b606f815a86eb003c00c8074864f129c1e183270a19041615c8838813f04143ff809e80d31264253845c80c7018c03480cc81770dd405d823d013f07a404f81b6899712cc1a1853a815b08441a180ac814f029c17f446b834a11ac11d40958842025204fc4af095a027c265452b87860a9a291c523058a0abc3d045238f560ac4449450d87860a7a285c05300a2048a284c03f0545017602e812288d704540fd44138012004403a40bb805601d400b80ba8493128424c848b05c612320d5c1ab0491099600a82a281b3083430c403b80760992056c4b5015a0db406c43e181d2069411d437f8286051c0fc40f987c20b3a06cc12506fe14dc29a84d908d603e406c432f88260cba280c2610bc513be01580ba864f0ca419380cf054513960048011025b03fc03a4129867a04b405789010251136e1b4865889ab01640ba44d1802e004c04444cf81a207fa22ac499094e086c22e4391834a23621c7c05307220e3c03388f6887310e410584548997028c09144c9858a20c2076c0f301da0bfa254c0d103f911e61a184508213128424c848a81f3042407c44678082059a232c04502c90aae3d387b505561e7a1a0c043064a0a92198c3410661118e3f583510ff50ce6004833886670ccc2e044518b860cd432e444f802e01ba219c43908a90926074823a8483092412a82410ca1092632582490ca910be02a80708857108404881a2884718b413185da834302440d04337802205d206dc33701b510460ec842a876f0724298428784e20a1a1d9c3a91175049e093855c874b01f42a0439b805e0b5c2a4437b86aa0b4a1bbc44b11c90dce43987a105521e5a1b3c3c305450cae25784a706f6033c1958365807e048a03cc13100f2048a1a8c31506361fda1a7c35106ca0d3c157879a86cb0d941a8c2b906a10d961a7879086a30b141588874869f0adc15487a2867704ac06c432f88220e7218fc05502ed0bee099827e85370edc14d41a188420682179c5bb065e16e213cc4f9027e139c0d183d104f10bc60ef842285c300ac05f42cf80aa05d20f6c3df03d90a3e1e984e6829b005c00580ba812b02540d1412f877a00dc0a64029825e12ec0b7853911cd001e003871701c21cdc01487410946126c1be813b0e7a122423e8684827700bc1d9890281c300bc457845080531d0401486b7061a0c643938737073623ba014c74105f61c9c182873705ba1142003c74108c6001c07080290e0103862278731093612a4100831e800f0bc4003844d11e20d0c39840078e82001c20f813b075a0a4c28e853d085e0384147873d08fe1c32147c4790e6e0b8c1b940e1869e11f438f873d05b60b3a003c13b0e820eb4149851d0a7a146427c852105e21a341bd83790e4e0a3c46a86f506ca108426b83ad050207241348091086a10cc09280e105c2068c0d0836706a2093c062852b0a5e140c28484cf0676001c339413b8e820eb4149851d0a7a148426b837b06f204ec393828f11aa1bd421082f30e6e0bec35b81c904d20db421a42f38e82147429e852109ae0eb4179847906f60de414788d50dea0bec1bb86b701ea09a2179c74106f60de414788d50dea1084217844d0d0e0d1c1d2413b8e820eb414985190a4a107c17b80930d6e023c179813b0dea126c25483790cfa0e94478845d03be02f403680be88c70c6c18484630d6d1146251849b06f20b7c2284425899614721d8c38907610b7616e83b304d50e961bc849b09521cc422d83330d110d9617d86b6816302c4290435386f217cc1b2868a8673004403742f186a61c9c1bc83a505e211e41bb842505be041419c871706161ada1a9c425074a0bec1a9446385f61c9a227c2bd0d410dce1bc837285e30bc4212c425089e0e92228c48b06e5113e1bc844f06e50bc61d282f106a71adc19c835305be1c5a19cc37d0b8d0bc6212833906f20bec393844f0baa0bc42e8444f8946126c2454425874a0b8c1bc837d0b96109419c82fb0b8a0bc439344258d6e10941d2874111a21c5c18d85c4884b0b8c1d24423813602fa20ec4a3093612321f7c8ff08690e96251849b091a1cdc1d2873706f217541b485cc874b0d8c1b085d0805300a401386cf00621ada1a9c31b0e810ce61bd837d0b910bee1bd837905f50c7e22e88f085f7027417d42cf86f20df41ee82ce81b710dc06384b9042605bc28984d90a52155c06d831f0566115217ac3630be108f623a80f304790b86211846703450b260228558850f12fc2314279844e05da133c4c308b60826253841a83a712042f941cf87ce0b4a0d8c34b0362130c25841b1869611041a2417983de059a0b9c1ef036502c626b80b082db068c134824f0869056e093827882b3155c270413b812a109417b40218042) (q (ReplayFast.packedGroup 6 0x69406680dc87c720540e48802878f021400e404588a20bb402243c38f5a0ae4442428987860f1a077c28901dd0f6614488b886770a2419d439d851210da1bac2890abd018e1448062865f0a24197433f85120cfa17cc289081101de144807683bf0a2426f40cd851203320b5c28911510076144801c80370a241ce400f8036003c05f415b81221084025414589b2088a08dc1190235049e21482f881e7026c0ef407f8512060c037807e81c7049426540dd893e07fa05dc3a907d500662bd856500d615cc00c8147028a02ec205857680330064037818301ba06642bc80e30afe15f4165837481bb0f8c00c40bb80de060c1f98197024e03cc2c183f302b6037405d415b86da15aa06ec583024e03cc0ad845f01ba0f640b5857288bf049c1ba40bb824e03741f980ba82d701bc476850f0a0a0b2c2c4854f0ad903ce079812780de0fcc0c1819700d615ea079c56901ba0f642b983f300de0514093858702d620bc2b3858f01e61632093c57300de160c093850f0a0a153c06e857681e7003c272813881bb051c0a2823701d203cc2c180dd02b70db423a40dd828e051411b80e908be160c25b80dd07b2056c2b4447586c615ba22fc3f30af1107e19e802887e715941f1c1950b010f662c18147028a15cc131824d0aee044c2b4406f8aea01bc2be4143897e145205dc58f097616442c5857106da02ea037c087082a050a00cc019001e01ba079c0f307b1098624f849704c208ea073c28900ce039a1efc23b046e0f9416743d9828e051423a823e875f0654111435b901a2174194c17d10550c462988782860f12f422e4303821e09fa16ec44303f90b4e24b849f09190a2e26382fa85130a24145834e8237046c25841f9888607e2135c229034613dc46b411381d208da06fc11301bd0986086827e849f04cc2604249849221b4417817d102109261248491103d09260bd81811081087e20682e883af075c40241c18382075c06f41c183821efc0e187b8838307040ec880683b7121c24284b083ab069411241d3841a081430e41d187b20f6c25841cb8422184a056c261015907160e881cb10d50556065815482e305d40b883e5047505562208328827b04f40aa830f06361fd20aac7fb0622227209ec1e30279052e16d8526827b216c187885e800b08a4002813c82931034295413980fa0c12090c44b099d047e1f1835b05a5044e0e381d703b61f4206fc0df038a075442340df8fca06fc3ef40ab82fe0fcc27a88d6804b037c12780fa80431c2408986b3015609c413982750e6a07642b186c9004a0ebc08f813909d213b4278853d0b721ccc23f84110cda161433586630e42241c3798091084208a4010411f8ab6011c252849d091a234424541138156156c023811302aa1b22089c271015609cc47586f3037e129424e826f0e6a044c396848d090219b433782430c89044e0898721013a02ac10f402180421bb2089c73504e202ac13988eb0de606fc2ad8047094a127413781130e5a0b74399848b08fe06043224113875e0d7c2408249091a19bc2a9866d09e2090c0a540ab8372157437989070e42047c396870901561acc0a486c90e6a09241d7855309e2117c0a540ab8e12047c396855d0de6241c39084a5093a044c08c80ab01ee0c1c0838735091a074a08fc7090e6a157437989070e4206e42ad8047023e048424e8113023209cc255826f0b721ccc23f826b0d660c0c1ef426b8ca60e341354303883e0c3418145b98ab604ec02343df87be1b22181c3af004a0c0c21a455d8aba16e22b1c55b11c2011a135c2df04d515762ae870908be09c411485fa88bf06040bd85630e650f7e0ee83df08be09ea2ddc08f05fd158e2b186ec8b7319a4364455d91fa1bb22adc72f057e1a6a1abc427036d04c60988106835311140fe81ff0352089219bc4c5026a09fa0b1c16302c20e4c19b405d898a0bea02cc17100b2017217cc35705f1031e09580c68ab3156432c82470c99156612c82430ced0e8e1d483a3075a22820a1c145028515261bb845108c9011e2a480470de223f437582290e09152613885fb0e0a19a4361818102f61c642b186ea83bf09c413981df035d14ee1ea83f285ef001c162869c8127024c186841f05ed0c2e18587df06121f5a185c31b06162132078c4c7083503be07880ee873303cc23a823a81df03bc00e4305881a22b2124c3af060a12040eb8248806700cc14c435586420d541bd839905f114a620b84b087070e0c1f545138986106a26cc4c30882116a25cc32105f1114e02880571159073e13984430961017e02f81ce808b0114229446f88821172229c3cb054510de05a80b700fd0f7e37f86fd02450cee21f843d07390c761ef831e82df131410d82fa818f031c21b84b902de144c26c85290aae0cec18e830d08a5053e03e840d115a103425f841b029e12fc237452d875a09a421083ee878f0f1c25841438286063201fc03f054112be257888e84cb0e5c13244a9900205fc40941698c8205a432244798942125420d4411874e10420d5c4730355119622584a888a30f2c232404b827e012a199c45108f20cca272c2d90a9112be44c830b0ff512b60ee81fe88ab0694205442d8b6e189c103861e880b18ec31482130b790f16157876e855b0afc156889681b704ac06d4359826a1302195c5b70c62084c3134327878a) (ReplayFast.packedGroup 6 0x540ca85fd0326036c12a825b048e17dc2eb85fb01d206a2014c0150bf216b406281950bfa081c25d8029029e175c0948602829f00540a0c14f0c0100a600a81950bfa036c306825b0bae17e42d68207048600a209cc25b0bc1046e070817080530054014806b028102de05a80b70039046608c811b01d20742095c25504a6179206dc0150b5a00540ca85fd0272182c06d821308d5036e1008015032a17f42d6812b04ee143c28282090272182c111834308da036c132860508960c9409081d5033e17ec1178607002a180416585fe8273130c29c80150c0217fc09c82d50a7d09963c482c510cd090e19e8602841300540c98208847f0fe41ff8406841311441d28600818f084c2fe860b0b5a1814063860283fb0054199414189b6195a00ac141076a0052077c0ef06b907c612e85e704b217a20d4c1a507bd0526221845c8283005409d80150326045647980e78a72104c0bd810481c30ff41fb8419080d032622383cc802b064c0ca8209002a130c20d84a101f203244708151013e11740ee82390a72090c035848a8193064c00a84c3083603e40648193002a130c20d80f901cd018e29c817f020901660a4845280870ac43b140158412064c14c845100c6010c02c8151002a12b41d7401580b2018c00488e1002a00441048193053211441ba8425094a0b1415c885680b3016407080e788460ac416283c481c30164064c2af0147028c16284a8814705f40c084c880c702340458193053211440ca806302820544469802d07120a8c152853f0272126c24e8057044605ac00e836505ee028c0f34063811a08240c9829908a206540318223044a09cc064836306ca07540ff81a90032069c073801d005e0ee417c841b097e090c29c40c9832a018c1118059053204540f880d10192052415082a50836114c1cb8495097e007411f8349014a019c121882d101e05f4434406380b208240c9829908a2038429f8139093a018c1b281fd084a0c4414a826508910a5616b839b071e0a52132c2b90a5d018e14c833100b2065416782a506920e5c031889b058a1eb2031c26500c609ea167c05903260a642288465064a10941ad426586522032070c1930532114402c808d0116065413283670542106c232849d097e1094198877f06fa039c1e48827101205f442a405983260b3c10485cf11fa0d4c1c9808b00aa11a4046829908a2065415180e1008603a402c8223084a0f242354209892e0822252c77d056e1e0202cc05903ab07f40ea81fe85330a6425543c5908605ec43742b1894a1dc214cc19305310abe157875702fe1d6a031c06306550abe0c0817d0ed10a661a7802f11c20abc14c82ce855f0abc158817d09610ac63b682c510790abe158817d055d0ac615883c489632064162875e855f0abc158876085330e2c14c44ab8956225416287a489570abc15887b2894b05ec3c644758a6a20fa126c0cd0445090e23a82430bd609342f744a387ca0bca1bec00706fa048a24dc44b01a207f40ee8120846b09cc068844b024608d4179420f8b5e16d410785be8487090c12c85ec89171564338824d0cf111d612b8263049619d2239c4bf09150976128825d04be17ba222c44503fd02c618d80b0889311d43c143c387860b0c15a879c87b70cec22d43d980c20f620e8c1d108ed005e0088016859b0b3445643078886085c1834335897a073a17ec33502cd006e1ed8473003501de016842e80df103c0c1806f04ea0ff403b40a181420bf2144c289054511162248445003512461c5831e81a70c6c18c888a802f005c069448d86c22292243c45708b20bca242c2cf09030e2c4694475857221621f7c3ef016511b623a846d0f1511d623682b110c911b615782c50f0d11ae4298427858a1dea203c33b08b9076e0e881db080d05c6213849f060d04b602a817080a7014c096445f889603441b1833e884f12f424544238ec60b144104111822e0444083441d893e125422e441388261d74162881688270adc15c876087c7040c07f81228793108c12b82590bbd01de19d807686fb0c94150437986c601c204dc09b00390d96046808b024502a608b811d01510c060b5832c8027004c18041b386c206ca055c3d5015501e603c841281bf037c1f187ba83f706940fd404180fe063201ec041007a048a0d0c1c90341001e00383648513001c144436d800e117a0e8c00703a1076e00381da86d3001c4664059800e01621abc00706ad0d8e003850a839f001c0e74079800e01e2143c007050d06c600381b086c3001c21340a1800e02821a9c00708d90cd600383c880ef001c03b42f7800e22da05cc00701710bce00384b08247001c091421585e60cf419a863681c3001c1b282a2800f085417b80e1000e0adc16286968607005c0bb42f5839214b2058c8bf004e02c210ac49b09460d7c246821506060bd41a9430386c20de41b583690be90bd610a837906da0bd2005c00b002e02fa130c36906c2197a10ac261042a01ac1be830306c20d8c342430386f216a41b485aa842b09841bc821484c30d7c20e4215842a0da41b08680842b19fc1b1867c809b002402641fb842a098423581fb092a0c0a22fc4190a5110de1fc83ff003510960ca827a881710841d3847f07aa10d42a588b109f20012204c3ad062a11f41f9c42504d90f86152834e86cb010c1b240dd87c2)))) (q (q (ReplayFast.packedGroup 6 0x3f4080802b022e0e740e28122822f015400c81510202066407e839d024607840f18135031a234c1c48467118607dc08b819d02de0d1a08bc117068d04d602a801902a20e7405a81e30056062c0ff82fb0516126409a41ff833a065c207818c83fb03dc18b81f9804e02cc471829283eb2204448830d0fd907ce1d684348183125c0f981ae817306e406f80b90181077e10c819682eb238400b40838642020a0b4c1690f6a1e7c15d87ae82d305a415e82bf113905a644782c7110d04d6020819a817b10742444029803200a204cc16f0339025e210809107dd017622e841b087a10fc0a040338b66092c2d64031837a0fd41108155017d003e04c834b0132115c10d84c5031e00ac09a826f090602fc1a2800b001e02f40de81df012e05a403e805d0062080c2848175071200cc073409980c600ac1378099052d07c631385b7041a18520f5c441060107262a283ea830b0724215414d830a053427140c98642032206dc0db112221f43f6884b10760a141eb822902b50266035809882eb0f940ba40cf8a72039c06741e580aa11a2050c3230141004e00982a683af07f40a440a381460b1443741d58746036e06d888f074e223206dc39f07422242063c0c701b506ce0d98777056e1dd20d9c2c50572212206dc1b301b5074e164818d010e14320e8c8cf03e60e620e6c07302060de20d9c1d503e106be0d781b28397003427741c785020a0c4384169817e06f40e340a9831a02a4020407980f201320a3c17f02d1026e0a3809a82b707240ad40c1801a03020e3c0970659038607082f280bf017c04341c582d60d1a0bcc02b018602fa042c2ed08a202120b9c173072a05e20d7c271035d070e00e8081059906960d281bf856e0ae43da417d849a1114111408585d60ba40428326825300f40fa812880c705f403141a58f3e0b14447408181020f1a0bec2c3056a0b043cd40ed819a07fa053c23d014e08e411b842901d903ae075835c82af055c0be81c303ad05f642781bf1039055e4358845038e203a0a4c231114e021a08dc4af11f21fcc18487ea81d30aac15688790566223a070c3e504660c0c1ab40dd80fe065a006c00d089d01a61b188da80bb0d14144832c802f0374261814900d2005c06e80e10032055c261823f00b9038600b806901ba055c26182fb002a0ce40ab826f0986072a034c0dd003201a407080dd02fa01a600b806903ca07142fb80e90bf901a606e8019023601a20bec41d08e501a606e84c305f607940be80690bfe097c319406981ba130c22e8069087a10fc0a0851301b9005e00b80dd03f2130c22182dd021e0694034811d04fe07340e840178332005a0b2c0690835005e00b81d282bf09642834017802a0374261806908de107422e843d087e050403980c302be14440b28357005a079c0388101002d057e03b815e83cb214c42882bf0ef5074e06e80690a25010e1578042802f005c1b141cd91fa128c18f41cb88f20d3c29f828881bb0d2c06e417d8bee05f430d415f82be10ba0e2c1c50c5a094430d41c584be0964309417d84c617620b2c1e50c2207aa0afc02b03d5055e0e584ea81f3057c0cb402181ba008430440dd802a1654010c461004204ec0e680628043073401088e100c500860e680210efe101406e818f039a0084045811500aa11a431a40dd80421672043c415010d0086230802080c7018c3d582b70f2d018e16282b91105008607c88e1002a00640e6802102ae234c01683890efe018c06e819704f60dcc0af82c90896117c09c813700ca0caa06ec015098e064417d833902c9018e07c8157039a1dfc06e83b511c2018c1e140dd91a60e2c0168015003201541f881770516037413d4115822a11d40c0817d105904560e2881a810f021c0c640f981f2073400a877f0b26167c109859881f300540e68021098e0bec19c80f9027611e429f82890a4503e62638191022a03e40734115822a106a0e8c18d032d05360c2814d032e07ec2e7416382de065a0a6c18502c50266277814d0132025c1b288da8257015403a40838256020a05cc08b0171073623083308397074c0e841c58ffa05fc407415782ae081430b415788c2081c0ab8015039a164a0abc5bd08c20cc410380d9042207340e581c511c213ec0ab818f06e600241c4854905490716103846106620712103c46106621dfa102c0150b2d066613781988407005430441cd8422167a03dc07b09a907160e2880f039a207202ec33700ba01ca0ccc275032f06640cb41fd91d20bb20e0c1970aaa06720ccc0150331037e0e080de80bf017c17641d18b62080c2da41cb840a188a0b8c46303a205c206cc20f0396084c06c41cb839618aa0e7c1cf05f9075613182570cdd07462318351062e227a0d4c4bd080d067e1cc805e821b0f940868176832b127c24a845a83270cbc1774171911e0c6444441698386102a063c25d018d01be1fb806e829f0c6c17a4141803210da09cc37f067d04ae176845082530224091410b82160fb208cc37f06e9045e261845c821b08cc0f440e984aa183206dc6450272190a067c24102d1031e09585010ca9019e03080670039027e07581188053033c1ec4015805200540ca85fd01b616b4074860d097e04a42eb824504a617ec2fb845508e20e4404f810d022e0cd411a860b03fa031a094c01501d2050430640e98052) (q (ReplayFast.packedGroup 6 0xc6400987930f3203d408d404b8256000c14d8001007602440dc807b017611fc08f814f009502ee3cf87b1075207f203dc0bb0d46000c14d88d300ee035c1c4838b00f60f8c0b4834101d102ee0958003053600ec00081e3037210841d3847f0176152c21a831306360a7c3cb8047022e008c469807703560e2c03d8102817700ec05d800082570ed4001829b0f3a0adc3d9411f81ea035a08bc0d70ed6074c0e2811b0f2504161148012809711fc1d3803b00060ed400081dd03721e6418c81470ed6012c08f40db80a608dc32640d7805a04aa05dc4f9025d01c602b835480770774001829b036500d6001829b00c5009601a80031165004e01d818480070094001801311c21e7a009c2c5004a000c470888e800701c4162802500e20e8405d88e10f0a11fc0dc81dd00020ed4009800301ae150c1af8775084204fc16c81170f260ef4142828e81af0fac1e982d90f25000e3ba8421012211fc172879900ae0c6428b8097028e152c2a68003020a15141c182788177238401283b50f3a0b14038c025076a01c4470888c80e3009403888e10f3501c61d38025000207740dc8071063223844448861109211fc21082d910f60f4c05d84310392153205dc07111c200940008313110611341a540718002007c1d38025002607740dc8071012e11fc470886080e323844244025802600040ee81bf117e148426b826900e2077400081bf002622fc29084d704d20ed401282bf0ef100960128001037e22fc28d85450a3a14f418d83b5074606e423f8435070a02ea012c2910a71004e47081a501b608040dc81dd00020ed4470801303aa0094038c2b90eed009645f851d0a7a148426b851909f20c6c04884210342061403888c7016207cc437878b0966049406b847d0866056401240db91c20adc0094071863601c2055c0910755004e0d281dd0366000429c80f7076a07740f180130156222c446882505b2011443b83bb029a036a055c5390026000407b83b503aa11fc098888910460b6443d80ab029a20e2098c539000203dc09f842100260b1408bc3b503aa1e643ce879b0eca0b6423f80450f261e440d883d30776045a009c421027e000407b83b503aa004c3cc879d0f360b6423f83bd0f260a141e9811789ce150c1f54013876a004c162888c8027000407b83b503aa07740f1847f058a222416c887b050a0f4c055883900aa234c242838907160e341768177044e0e6408b815b076e13e41e088830a9621d4208801310fd04be0c282270045047e09f814f012e1084001801f086a1e743c9879b0a7a051c1e9876b070e0ef40a687648217229c0cb81ff02921422084c3a7075a218a06ac147038a21f2038c3ad012210840b640018002078c1da8070812b014c1b281cc80e31d4c16287f880471244469400191c2035404a807103c605d4011847f00020e9c0ee81b90212042c098811f025d04c63e287c902621f1a084c02d03ba234c02986590716236418f40d580020fa406a810902861822098c281084204fc23f83a707a60ecc46485470a7a0f3c218412f83c607743ee82b70fa5047e23f83a7000b0f5429d8543116213e4002410b8fba1fc43e680ab845202aa06ac00103c605d4011847f0c1900162108004812b025403883e911c20b9204ac1e3004600041f4848f02ea11fc32c4071812a035402b802d03c6234c03880750716228c09840d58216120406a411b805a1392085c1dd012a012c02b811f0472042c01681e302ea008c23f8001023608a446980750ca20e2c1b7828c82370a6c0ba87c70f960c2432b410b83c6077404a800105361f4c02b81750cae0c2c18a830f0fb61f641aa82a90fa902560f18175004611fc00083e903ba0b6416b848f012a1f6c3e983150cb5025616c82d703c602540b8809503c605d421083e905b2123c16b802308fe00040ee81b902161fa41c08543116213e408d87c707aa001208dc3e7063e0e64130410b83c60b6404a8175062a0afc3a7409587d20b6424781e302ea008c23f80010cb5023e1d3810b0869012e1f3819f063d008e0f188e10fc20adc3f1400183c600043f181e300021d2447081f0800307640f1817503ba06e4470814d00021f043e9848511a610840c187eb07160e3418f822707321d2c09784f309fa068c04a808f05fe1f9a000c1e302ea07740008421004500060f181dd0002008e3ee82bf0e8d00060f082bf03c605d40dc81e1004610240ec814d11c211fc1d381dd0402234c3e187f707160e3418f839900020f043f783f3023612e409e4001863e089c02a8175074e000408d80d500960f4c3f841e1856e078c3a8400185020e9c21a854b0aa209e428f800104d9012e14085bb009507660f188e103b207840bf87e1057e1d220f8c2bf0fc107860f1874503c623843e382bf03b31f8c0bf87cc83a71e140bf876a839700b403a41c7802a18d2066c06101fa03341b2405b80b6020416841c583b20244210826a8207040c05083e281e703cc24640c1894e03020d8c285038d04a6139812880d3066403440138642004a0c5c1f106560c1c21641758ff60b143aa4135881a06c2063c0c70a71045e424888f030a1faa01fc2c9010e00fc0e94099839605440f1802102a2078c04c81170516066a08bc197013303f40a881e30056045c00c8101033202d400e803d02ea026400c81510332) (ReplayFast.packedGroup 6 0x93403d401b868a006c01480cb05c200741a5845902de06740018554803b00ac00d8029003205ac02b811d03360c142cd401b81fa04040158033003602740de807f02c60d2a00dc02b020200e400c801b03d60d2a00dc34b008e00ac07e80490202001c00e80390066010c01281910035009600c8027020200ac012819b05ce0112023c02b01fa0bc408080390032009c019804302420872022c0030a25010e0c484508083130c0018164802f103400b4029821e00a200fc015003d00a608e8028807f18ec00a859e806b000c1a5401f881e10342684005803e080c002818f038e01f40f24005807e01040078035000a0054073856105be092407b85dc808300d40518042807f01ac2b080e6806b04ec073401d803223d402a80fd0202026c00e812d030e00d201bc42f0229006e04385a68023166c10f862e80130804004824f03150026008840307f600241008019035100461b88009097a080405e40098402093c00d801101b20dc4127806d05a60024032813880230804127832a8013002400880f90231006e100824f04f5005e00c81c28027022c04c40038276005400c83b500060fe41ff833b008e004c00d831d0105004e00b80150032000c1fc83ff0676011c20b84c300ba0f6c16d8013072a0f3401b819705da00fc19c82a1064a048409b80690002087201fc3cd076a01b403280ed043a009c08680a9019200fa01bc015082e130c001805d07f200641ff833b008e100416d82e300260ed413e821b032223cc01b806d013e044c0838477037a03aa01bc07500a1005e00182db008a0d3a001c0150032013400b8037000606240208389072a0f2c0c985a48083005c00a804d006e000c0c881ed00e6004c1da816700de085c08980ce806f005c00a80c30026105c01b821b032e0004015842f008100de01b8017002a004c20b84c300a6065c027804d043a04841f0404f893e0054061807307120ec40278287063a01040c6802b0221014e00a8013076a06440bc88f301be0054028c0e70b4100de00b841700a2018a00bc015009a105c26180168027105c26180150026013401b8017883a014c00b4037802a004c061804d082e130c01b807102e606bc0da80c104320744143819700be0ec4151834e80e3105c2618037002a086c10b8197036e01c4143843f00dd01c610b821b076201c422083e080e301c4085834e8027105c26183b5002a00641fc805d07fe0cec009821700e2020e07385948027005420b84c300ba1004009800d035e0864063401380320fe41ff833b008e130c1ed841700ba00dc0a0840105b60b8c0368065013e004c0f783cd068a0c8414e80ef003a06b446f401381e6004c083407b81ba00ca03cc199019901de0cc813480eb066405c4029833200a2038c19901c1014e0cc81ce80a30664243403d833200f2027c19903b5012e0cc8078809306641b240078332001a023c19906d900ee0cc8368807306641b1403783320d8201ac19905ed00ce0cc8122804f066407e80b70202001a012c199090602241b440238cf600542d2400183d200040f3401f80020542009c13304390016002818102f61f3a002c7bd02fe1eda001c1df02c1000601d807b0842012c0008013003e000c0dc8037074e11fc012804900460afc0028027012e10d407a854b01ae13e42928837030a092c04783d110660a3402b837b069a024c41a400588fe0e9c0bf8004805b00542de4027804e0094000807b061a004c0258023057e20d4053802d015e00ca016c027000201ec1868035004a06e4009803b009600dc01182bf008e007c024802d000600e441a8837009e014c039807500a2234c1c68365011a0282027c027004a000403d830d0026008c15f8835008e00b4001804f023a0252027c035004a004c01182bf008e00b4081838d02a500e623f817f0209009e0018077002a18ba011c0270372000401d8013003e012c03d80370092009423f83a7004600e41db8882809311fc1d3831901ee025a01cc025009601ec01b802d0076000c00080471112008c0c284f90a96104443f88d3012a0e34087811d0141008e012804b0076089c1148023107100de470801305720ed40ea803b00f61084009813f000600040f181b9111a02ac44280bb030a13fc27e80b101a607d4024803700ae01c41bd887707a20eec1418386806f0004009801f0076024409f83b510fa0a1426680370072209404188768093078c1da81f500f60004069803b0372004c0558885000601240e580ff009e0acc43b404f80060ed40ee8071064221f4093804f047602ca058c00100f600ec05d818509f20ed40ea804b0026000c0dc80b08177012c01d83b5044e08a4059c023107502c60168421003e0244269854b016610d407a80f704c6035c445883b09ca035203dc00305360692025c003053614e2013c2b90027000401d809100060ed40dc829b00261e3c08487850636009c06b80f503f1009e001829b00261e14095878f0002009c0dc803b0842102418d8281076a04243498091027e08043b483d5117e02c40fc85190a3a049427c84e70a7a06840c28435018a08b4115847b01f610ec27084dd0a06124c1df815c80270004001803b0256012c0ee801303721dcc1148091053602ec0bf802d01b5004e14d81b9084211fc009831b037607ca009c47f0ed6074c0a38229038a))) (q (ReplayFast.packedGroup 4 0x18f40048629005a182413184b5000a0cdc01f818f015a0d0c071860f0c2e14dc29985570a0a153c31281fb0c4210e41058426801f01ac317400580120014314400b8012002c31440098c7200b419e8009001e1772004c02d0022002431e815f0c110046008836b0c5e01ac2ee4011883e00b2007c8fb0c11002e002835880070404015800b000605bc01d808b003606f405f815500260bc410a81570b2d000e07e802b05e2002c00d819504760064001806b032e01e40eb80228007000c0ce400b801e0894007801901fa00ac05a800b00d60184033824d0095003e007800b8b3a000e00d802b000600c400d80030022002c0a24011803204041bb80d10072009a005c00b002a026401582f1003603f40c8816f025a0cc408a85948017006c003c13b00c5000e00a800702f204040158007007602fc00f811d001603f417880030a26040407e802b05e2001c005803b023a000c05f801f01e20892001c0150032000c1fc83ff05b608941108445010a0644094400781fa040400d8019016a00740128011004e001c02c82a08023005400c802b00220f740a5805b0a81009601282670149009600a8099005600dc2d1401d816a03f4080802b05e2006c00c8065016e009c01e801d02de0294291401d8032007400183f907fe05f200ec01904ce) (q (ReplayFast.packedGroup 2 0x600180e5000204cc00882df020d00060048003044608940d38000801b0034182400f80820d2c010400b8016004c007802f002e0052006c0190101002e005800c802b002c2cd401380160ce2008c00b0185003e039800b802a0012003c00708f1002626180150382001e01a8006800b167400785dd0016) (ReplayFast.packedGroup 0 0x2800100c6001c03b80148003002c0078001005e158416b800d0029)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13304 : (runProg 6 (evenMask 217) (s13304,get4 s13304 0) p13304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h36 h40 h48 h68 h70 h76 h84 h86 h88 h94 h104 h106 h112 h116 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u39 := (R u48 (R u40 (R u36 Z2035 36) 40) 48)
  have u38 := (R u48 (R u40 (R u36 Z2041 36) 40) 48)
  have u56 := (R u48 (R u40 (R u36 Z2047 36) 40) 48)
  have u8 := (R u48 (R u40 (R u36 Z2048 36) 40) 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s13304 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7199 u116 116),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1394,Z2793,(R (R (R (R Z5200 u20 20) u39 39) u84 84) u86 86)⟩,⟨⟨(R u79 Z341 79),Z7757,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u49 (R u1 Z1669 1) 49),Z3196,(R Z5810 u38 38)⟩,⟨(R u70 Z708 70),Z2135,Z3561,(R Z6484 u116 116)⟩,⟨Z1094,(R u49 Z2510 49),(R (R (R Z4242 u20 20) u56 56) u84 84),(R (R Z6826 u68 68) u116 116)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7290 u116 116),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1444 u76 76) u84 84),(R u49 Z2921 49),(R (R (R Z5244 u20 20) u56 56) u84 84)⟩,⟨⟨(R u65 Z447 65),(R (R Z7852 u116 116) u122 122),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1813 u100 100),(R u127 Z3254 127),(R (R Z6020 u68 68) u116 116)⟩,⟨(R u79 Z754 79),Z2217,Z3641,Z6654⟩,⟨Z1259,(R u49 Z2543 49),(R (R Z4785 u8 8) u86 86),(R Z6851 u68 68)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7484,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1501,(R u127 Z3050 127),(R Z5328 u86 86)⟩,⟨(R Z510 u106 106),(R u40 (R u36 Z1835 36) 40),(R u127 Z3294 127),(R Z6190 u94 94)⟩,⟨(R u113 (R u65 Z847 65) 113),(R u48 (R u36 Z2260 36) 48),Z3774,(R (R Z6708 u116 116) u122 122)⟩,⟨Z1294,(R u49 Z2610 49),(R (R Z4946 u76 76) u86 86),Z7058⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z7694 u94 94) u116 116),(R u70 Z275 70),(R u70 Z275 70)⟩,Z1519,(R (R Z3121 u116 116) u122 122),(R Z5417 u86 86)⟩,⟨(R u15 Z622 15),(R u70 Z1969 70),Z3454,Z6270⟩,⟨(R Z964 u84 84),(R u48 Z2349 48),Z3880,(R (R Z6761 u68 68) u116 116)⟩,⟨Z1322,(R u113 Z2739 113),(R Z5074 u86 86),(R Z7118 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z7227 u94 94),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1401,(R u127 Z2834 127),(R (R (R (R Z5205 u20 20) u56 56) u84 84) u86 86)⟩,⟨⟨Z349,(R Z7763 u116 116),Z349,Z349⟩,(R u113 (R u65 Z1695 65) 113),(R Z3224 u122 122),(R Z5845 u106 106)⟩,⟨(R u15 Z731 15),Z2144,Z3596,(R Z6514 u94 94)⟩,⟨(R u88 Z1161 88),(R u113 Z2525 113),(R Z4482 u39 39),(R (R Z6834 u68 68) u94 94)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7424,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1452,(R u113 Z2955 113),(R (R (R Z5265 u20 20) u56 56) u84 84)⟩,⟨Z455,(R u40 (R u36 Z1819 36) 40),(R u127 Z3258 127),Z6110⟩,⟨(R u48 (R u15 Z762 15) 48),Z2238,Z3719,Z6666⟩,⟨Z1265,(R u49 Z2547 49),(R (R Z4884 u8 8) u106 106),(R (R Z6873 u68 68) u122 122)⟩⟩,⟨⟨⟨Z194,(R Z7594 u116 116),Z194,Z194⟩,Z1507,(R u127 Z3062 127),(R Z5351 u86 86)⟩,⟨(R u79 Z550 79),(R Z1896 u38 38),Z3317,Z6214⟩,⟨Z864,(R (R (R Z2293 u76 76) u100 100) u112 112),Z3823,(R (R Z6737 u68 68) u94 94)⟩,⟨Z1298,(R u113 Z2635 113),(R (R Z5030 u39 39) u76 76),Z7074⟩⟩,⟨⟨⟨(R u70 Z286 70),(R Z7725 u94 94),(R u70 Z286 70),(R u70 Z286 70)⟩,(R u63 (R u15 Z1563 15) 63),(R u63 Z3140 63),Z5510⟩,⟨(R u79 Z647 79),(R Z2024 u104 104),Z3488,(R Z6290 u122 122)⟩,⟨Z969,(R u48 Z2360 48),(R (R Z4122 u20 20) u84 84),(R (R Z6782 u68 68) u94 94)⟩,⟨(R (R Z1339 u94 94) u122 122),Z2753,Z5114,Z7133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7244 u94 94),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1410,(R u127 Z2846 127),(R (R Z5222 u20 20) u84 84)⟩,⟨⟨(R u1 Z414 1),(R Z7768 u122 122),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1712,(R (R Z3229 u94 94) u122 122),(R Z5966 u68 68)⟩,⟨(R u79 Z744 79),Z2151,Z3615,Z6534⟩,⟨(R u88 Z1217 88),(R u113 Z2529 113),(R Z4726 u56 56),(R Z6839 u68 68)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7441 u94 94) u116 116),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1471,Z2987,(R (R (R Z5283 u20 20) u38 38) u84 84)⟩,⟨Z483,(R u40 (R u36 Z1825 36) 40),(R u127 Z3263 127),Z6146⟩,⟨(R u79 Z786 79),(R u48 (R u36 Z2247 36) 48),Z3756,(R Z6680 u116 116)⟩,⟨Z1283,(R u49 Z2551 49),(R (R (R Z4924 u20 20) u76 76) u84 84),(R (R Z6880 u68 68) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z7633 u94 94),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,Z1511,Z3086,(R Z5362 u86 86)⟩,⟨(R u79 Z557 79),Z1920,Z3357,Z6226⟩,⟨(R (R Z911 u84 84) u86 86),(R Z2318 u47 47),Z3848,(R (R Z6745 u68 68) u116 116)⟩,⟨Z1303,Z2700,(R (R Z5041 u76 76) u106 106),(R Z7096 u94 94)⟩⟩,⟨⟨⟨(R (R u70 Z296 70) u86 86),Z7733,(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,(R u127 (R u79 Z1595 79) 127),(R u127 Z3154 127),(R Z5654 u38 38)⟩,⟨(R u79 Z659 79),Z2084,Z3496,Z6410⟩,⟨(R Z1070 u86 86),Z2394,(R Z4178 u56 56),(R Z6791 u68 68)⟩,⟨Z1370,(R (R Z2777 u38 38) u56 56),(R Z5173 u106 106),(R Z7149 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7262 u116 116),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1427,(R u88 Z2900 88),(R (R Z5233 u20 20) u84 84)⟩,⟨⟨(R u65 Z437 65),(R (R Z7841 u116 116) u122 122),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1762 u100 100) u106 106),(R u127 Z3250 127),(R Z5994 u68 68)⟩,⟨(R u79 Z749 79),Z2155,Z3632,Z6562⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u113 Z2534 113),(R (R (R Z4773 u8 8) u20 20) u84 84),(R Z6844 u68 68)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7450 u116 116),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1495 u94 94),(R u63 Z3025 63),(R (R (R (R Z5295 u20 20) u56 56) u84 84) u106 106)⟩,⟨(R Z506 u76 76),(R u40 (R u36 Z1831 36) 40),(R u63 Z3271 63),Z6162⟩,⟨(R u49 (R u1 Z821 1) 49),Z2252,Z3762,(R Z6698 u122 122)⟩,⟨Z1288,(R (R Z2593 u116 116) u122 122),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),Z7040⟩⟩,⟨⟨⟨(R u65 Z232 65),Z7650,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1515,Z3116,(R (R Z5389 u38 38) u86 86)⟩,⟨Z588,(R u70 Z1959 70),Z3434,Z6246⟩,⟨Z934,Z2328,Z3861,(R Z6752 u68 68)⟩,⟨Z1307,(R u113 Z2727 113),(R (R Z5059 u20 20) u84 84),Z7102⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z7740 u122 122),(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1630 u24 24),Z3177,(R Z5724 u38 38)⟩,⟨Z694,(R Z2130 u106 106),Z3553,Z6454⟩,⟨Z1075,(R u127 (R u79 Z2443 79) 127),(R (R Z4210 u20 20) u84 84),(R Z6816 u68 68)⟩,⟨Z1389,Z2782,(R (R (R Z5195 u20 20) u84 84) u86 86),(R Z7170 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z7216 u94 94),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1395,Z2796,(R (R (R (R Z5201 u20 20) u84 84) u86 86) u106 106)⟩,⟨⟨(R u79 Z343 79),(R Z7760 u116 116),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u49 (R u1 Z1675 1) 49),Z3197,(R (R Z5815 u38 38) u56 56)⟩,⟨(R u70 Z712 70),Z2141,Z3575,Z6486⟩,⟨Z1129,(R u49 Z2514 49),(R (R Z4250 u20 20) u84 84),(R Z6827 u68 68)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7359 u116 116),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1445 u76 76) u84 84),(R u49 Z2930 49),(R (R Z5245 u20 20) u84 84)⟩,⟨(R u65 Z449 65),(R Z1814 u100 100),(R u127 Z3255 127),(R (R Z6026 u68 68) u122 122)⟩,⟨(R u79 Z757 79),Z2219,Z3665,Z6658⟩,⟨Z1260,(R u49 Z2544 49),(R (R (R Z4790 u8 8) u38 38) u86 86),(R (R Z6853 u68 68) u116 116)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7486 u116 116),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1502,(R u127 Z3051 127),(R Z5329 u86 86)⟩,⟨(R (R Z511 u76 76) u106 106),(R u40 (R u36 Z1836 36) 40),(R u127 Z3295 127),Z6194⟩,⟨(R u113 (R u65 Z853 65) 113),(R u48 Z2261 48),Z3810,(R Z6710 u122 122)⟩,⟨Z1295,(R u113 Z2632 113),(R (R Z4950 u76 76) u86 86),(R Z7065 u116 116)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z7695 u94 94),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1520,(R (R Z3123 u116 116) u122 122),Z5430⟩,⟨(R u15 Z634 15),(R u70 Z1970 70),Z3456,Z6278⟩,⟨(R Z965 u84 84),(R u48 Z2351 48),Z3881,(R Z6762 u68 68)⟩,⟨Z1328,(R u113 Z2743 113),(R Z5077 u86 86),(R (R Z7125 u94 94) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z7228,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1404,(R u127 Z2837 127),(R (R (R Z5206 u20 20) u84 84) u86 86)⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z7764,(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,(R u113 (R u65 Z1701 65) 113),(R (R Z3225 u94 94) u122 122),(R Z5846 u106 106)⟩,⟨(R (R u15 Z741 15) u47 47),Z2145,Z3598,(R (R Z6522 u94 94) u116 116)⟩,⟨(R u88 Z1162 88),(R u113 Z2526 113),(R Z4502 u56 56),(R (R (R Z6836 u68 68) u94 94) u116 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z7429,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1464,(R u113 Z2956 113),(R (R Z5266 u20 20) u84 84)⟩,⟨Z459,(R u36 Z1821 36),(R u127 Z3259 127),Z6122⟩,⟨(R u15 Z764 15),Z2240,Z3737,(R Z6670 u122 122)⟩,⟨Z1268,(R u49 Z2548 49),(R Z4897 u8 8),(R (R Z6875 u68 68) u116 116)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z7595,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1508,(R u127 Z3063 127),(R Z5352 u86 86)⟩,⟨(R u79 Z551 79),Z1899,Z3324,Z6218⟩,⟨(R Z886 u20 20),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),Z3842,(R Z6738 u68 68)⟩,⟨Z1299,(R u113 Z2636 113),(R (R Z5031 u39 39) u76 76),Z7076⟩⟩,⟨⟨⟨(R u70 Z288 70),(R (R Z7726 u94 94) u122 122),(R u70 Z288 70),(R u70 Z288 70)⟩,(R u63 (R u15 Z1569 15) 63),(R u127 Z3151 127),Z5520⟩,⟨(R u79 Z648 79),(R Z2025 u104 104),Z3491,Z6310⟩,⟨Z1025,(R u48 Z2361 48),Z4146,(R Z6783 u68 68)⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z2774 u38 38) u56 56),Z5127,(R Z7134 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7245 u94 94) u116 116),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1413,(R u127 Z2849 127),(R (R Z5224 u20 20) u84 84)⟩,⟨⟨(R u1 Z415 1),(R Z7788 u116 116),(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1737 u38 38),(R u63 (R Z3247 u47 47) 63),(R (R Z5985 u68 68) u94 94)⟩,⟨(R u79 Z745 79),Z2152,Z3616,Z6546⟩,⟨(R u88 Z1218 88),(R u113 Z2530 113),(R (R (R (R Z4734 u8 8) u20 20) u76 76) u84 84),(R Z6840 u68 68)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7445,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1491,Z2989,(R (R (R Z5284 u20 20) u38 38) u84 84)⟩,⟨Z484,(R u36 Z1828 36),(R u63 Z3265 63),Z6150⟩,⟨(R u79 Z787 79),(R u48 Z2248 48),Z3758,Z6682⟩,⟨Z1285,(R u113 Z2573 113),(R (R (R Z4925 u20 20) u76 76) u84 84),(R (R Z6881 u68 68) u116 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z7640 u94 94) u116 116),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,Z1512,Z3094,(R Z5371 u86 86)⟩,⟨(R Z562 u76 76),Z1922,Z3412,(R Z6230 u122 122)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z2319 u47 47),Z3849,(R Z6746 u68 68)⟩,⟨Z1304,(R u49 Z2706 49),(R Z5045 u76 76),Z7097⟩⟩,⟨⟨⟨(R (R u70 Z297 70) u86 86),Z7736,(R (R u70 Z297 70) u86 86),(R (R u70 Z297 70) u86 86)⟩,(R u127 (R u79 Z1598 79) 127),(R u127 Z3163 127),Z5661⟩,⟨(R u79 Z660 79),Z2104,Z3503,Z6430⟩,⟨(R Z1071 u86 86),(R (R Z2395 u106 106) u112 112),(R (R (R Z4190 u20 20) u84 84) u86 86),(R (R Z6792 u68 68) u122 122)⟩,⟨Z1371,(R Z2778 u38 38),(R Z5177 u106 106),(R Z7160 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7285,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1433,(R (R Z2906 u104 104) u116 116),(R (R Z5234 u20 20) u84 84)⟩,⟨⟨(R u65 Z440 65),(R Z7846 u116 116),(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1763 u106 106),(R u127 Z3251 127),(R Z6010 u68 68)⟩,⟨(R u79 Z750 79),Z2156,Z3635,(R Z6566 u122 122)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u113 Z2537 113),(R (R (R (R Z4776 u8 8) u20 20) u39 39) u84 84),(R (R Z6845 u68 68) u116 116)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7451,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1496 u94 94),(R u63 Z3036 63),(R (R (R Z5310 u20 20) u56 56) u84 84)⟩,⟨(R (R Z507 u76 76) u106 106),(R u36 Z1832 36),(R u63 (R u48 Z3274 48) 63),Z6170⟩,⟨(R u49 (R u1 Z827 1) 49),(R u48 (R u36 Z2253 36) 48),Z3763,(R Z6702 u116 116)⟩,⟨Z1290,(R u49 Z2597 49),(R (R (R Z4931 u20 20) u76 76) u84 84),(R Z7042 u94 94)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z7679 u116 116),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1516,(R (R Z3118 u116 116) u122 122),(R (R Z5402 u86 86) u106 106)⟩,⟨Z590,(R u70 Z1960 70),Z3437,(R Z6250 u94 94)⟩,⟨Z935,Z2329,Z3863,(R (R Z6753 u68 68) u94 94)⟩,⟨Z1308,(R u113 Z2731 113),(R (R Z5062 u20 20) u84 84),Z7103⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z7745 u116 116),(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1631 u24 24),Z3188,(R (R (R Z5793 u38 38) u39 39) u56 56)⟩,⟨(R Z695 u6 6),(R Z2131 u106 106),Z3557,Z6470⟩,⟨Z1081,(R u127 (R u79 Z2446 79) 127),(R (R (R Z4218 u20 20) u38 38) u84 84),(R (R Z6818 u68 68) u94 94)⟩,⟨Z1390,Z2787,(R (R (R Z5196 u20 20) u84 84) u86 86),(R (R Z7171 u116 116) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z7222,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1397,(R Z2802 u86 86),(R (R (R Z5202 u20 20) u84 84) u86 86)⟩,⟨⟨(R u79 Z344 79),Z7761,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u49 (R u1 Z1678 1) 49),Z3211,(R (R Z5822 u39 39) u106 106)⟩,⟨(R u70 Z715 70),Z2142,Z3589,(R Z6494 u94 94)⟩,⟨(R u88 Z1156 88),(R u49 Z2518 49),Z4419,(R (R Z6829 u68 68) u94 94)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7360,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1446 u76 76) u84 84),(R u49 Z2932 49),(R (R (R Z5255 u20 20) u56 56) u84 84)⟩,⟨(R u65 Z450 65),(R Z1815 u100 100),(R u127 Z3256 127),Z6102⟩,⟨(R u15 Z759 15),Z2224,Z3697,(R Z6662 u116 116)⟩,⟨Z1262,(R u49 Z2545 49),(R (R (R Z4868 u8 8) u38 38) u39 39),(R Z6854 u68 68)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7583 u94 94),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1503,(R u127 Z3057 127),(R Z5339 u86 86)⟩,⟨(R u15 Z518 15),(R u40 (R u36 Z1837 36) 40),(R u127 Z3297 127),Z6202⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),Z3813,(R Z6733 u68 68)⟩,⟨Z1296,(R u113 Z2633 113),(R (R (R Z5022 u38 38) u76 76) u106 106),Z7069⟩⟩,⟨⟨⟨(R u70 Z282 70),(R (R Z7702 u94 94) u116 116),(R u70 Z282 70),(R u70 Z282 70)⟩,Z1525,(R u63 Z3127 63),Z5442⟩,⟨(R u79 Z645 79),(R Z1971 u104 104),Z3465,(R Z6282 u116 116)⟩,⟨(R Z966 u84 84),(R u48 Z2352 48),(R (R (R Z3982 u8 8) u20 20) u84 84),(R Z6769 u68 68)⟩,⟨(R (R Z1336 u94 94) u122 122),(R u113 Z2744 113),(R Z5087 u86 86),(R (R Z7127 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7233,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1406,(R u127 Z2840 127),(R (R (R Z5207 u20 20) u84 84) u86 86)⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R Z7766 u116 116),(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,(R u113 (R u65 Z1704 65) 113),(R (R Z3226 u94 94) u122 122),(R Z5942 u116 116)⟩,⟨(R u79 Z742 79),Z2146,Z3613,(R (R Z6524 u94 94) u116 116)⟩,⟨Z1181,(R u113 Z2527 113),(R Z4522 u39 39),(R (R Z6837 u68 68) u94 94)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z7439 u94 94),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1465,(R u113 Z2958 113),(R (R Z5267 u20 20) u84 84)⟩,⟨Z471,(R u36 Z1822 36),(R u127 Z3260 127),(R Z6126 u94 94)⟩,⟨(R u48 (R u15 Z765 15) 48),Z2241,Z3739,Z6674⟩,⟨Z1273,(R u49 Z2549 49),(R (R (R (R Z4921 u20 20) u76 76) u84 84) u86 86),(R Z6876 u68 68)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z7622 u122 122),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1509,Z3071,(R (R Z5354 u38 38) u86 86)⟩,⟨(R u79 Z555 79),Z1901,Z3325,(R Z6222 u116 116)⟩,⟨(R Z888 u20 20),Z2295,Z3845,(R Z6742 u68 68)⟩,⟨Z1301,(R Z2645 u116 116),(R (R Z5037 u76 76) u106 106),(R Z7079 u116 116)⟩⟩,⟨⟨⟨(R u70 Z291 70),(R Z7728 u94 94),(R u70 Z291 70),(R u70 Z291 70)⟩,(R u63 (R u15 Z1572 15) 63),(R u127 Z3152 127),Z5531⟩,⟨(R u79 Z656 79),(R Z2027 u104 104),Z3493,Z6330⟩,⟨Z1038,(R u48 Z2364 48),(R Z4158 u39 39),(R Z6784 u68 68)⟩,⟨Z1366,(R Z2775 u56 56),Z5137,Z7135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7247 u94 94) u122 122),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1421,(R u127 Z2852 127),(R (R (R Z5226 u20 20) u38 38) u84 84)⟩,⟨⟨(R u1 Z426 1),(R Z7794 u116 116),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1759 u100 100) u106 106),(R u127 Z3248 127),(R Z5990 u68 68)⟩,⟨(R u79 Z747 79),Z2153,Z3618,(R Z6558 u116 116)⟩,⟨(R u88 Z1228 88),(R u113 Z2531 113),(R (R (R (R Z4768 u8 8) u20 20) u84 84) u86 86),(R Z6842 u68 68)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7447,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1493,Z2990,(R (R (R (R Z5289 u20 20) u39 39) u56 56) u84 84)⟩,⟨Z491,(R u40 (R u36 Z1829 36) 40),(R u63 (R u48 Z3267 48) 63),(R Z6158 u116 116)⟩,⟨(R u79 Z792 79),(R u48 Z2249 48),Z3759,(R Z6686 u122 122)⟩,⟨Z1286,(R u113 Z2574 113),(R (R (R Z4926 u20 20) u76 76) u84 84),(R (R (R Z6882 u68 68) u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z7641 u94 94),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,Z1513,Z3096,(R Z5372 u86 86)⟩,⟨Z579,Z1956,Z3418,Z6234⟩,⟨(R Z914 u84 84),Z2326,Z3854,(R (R Z6747 u68 68) u122 122)⟩,⟨Z1305,(R u49 Z2707 49),(R Z5050 u76 76),Z7098⟩⟩,⟨⟨⟨(R (R u70 Z298 70) u86 86),(R Z7738 u116 116),(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,(R u127 (R u79 Z1599 79) 127),(R u127 Z3166 127),Z5662⟩,⟨Z671,Z2107,Z3517,(R Z6440 u116 116)⟩,⟨(R Z1072 u86 86),(R (R Z2396 u106 106) u112 112),(R (R Z4194 u20 20) u84 84),(R Z6808 u68 68)⟩,⟨Z1375,(R (R Z2779 u38 38) u56 56),Z5186,(R Z7164 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7286 u122 122),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R Z1441 u76 76) u84 84),Z2912,(R (R Z5236 u20 20) u84 84)⟩,⟨⟨(R u65 Z441 65),(R (R Z7847 u116 116) u122 122),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1811,(R u127 Z3252 127),(R Z6016 u68 68)⟩,⟨(R u79 Z751 79),(R Z2212 u47 47),Z3637,(R Z6590 u116 116)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u113 Z2540 113),(R (R (R (R Z4781 u8 8) u20 20) u56 56) u84 84),(R Z6846 u68 68)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7458 u116 116),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1497 u94 94),(R u127 Z3045 127),(R (R (R Z5311 u20 20) u56 56) u84 84)⟩,⟨(R (R Z508 u76 76) u106 106),(R u36 Z1833 36),(R u127 Z3291 127),Z6174⟩,⟨(R u49 (R u1 Z830 1) 49),(R u48 Z2255 48),Z3765,(R Z6704 u116 116)⟩,⟨Z1292,(R u49 Z2598 49),(R (R (R (R Z4934 u20 20) u56 56) u76 76) u84 84),Z7051⟩⟩,⟨⟨⟨(R u65 Z237 65),Z7680,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1517,(R (R Z3119 u116 116) u122 122),(R Z5406 u86 86)⟩,⟨Z618,Z1967,Z3451,Z6254⟩,⟨(R Z940 u20 20),Z2343,Z3866,(R Z6754 u68 68)⟩,⟨Z1316,(R u113 Z2732 113),(R (R (R Z5070 u20 20) u56 56) u84 84),(R Z7104 u116 116)⟩⟩,⟨⟨⟨(R u79 Z335 79),Z7746,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u88 Z1649 88),Z3194,(R (R Z5797 u38 38) u106 106)⟩,⟨(R u70 Z702 70),(R Z2133 u106 106),Z3559,Z6474⟩,⟨Z1083,(R u127 (R u79 Z2447 79) 127),(R (R (R Z4222 u20 20) u39 39) u84 84),(R Z6819 u68 68)⟩,⟨Z1392,Z2790,(R (R (R Z5197 u20 20) u84 84) u86 86),Z7197⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z7226 u122 122),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1400,(R Z2804 u86 86),(R (R (R Z5203 u20 20) u84 84) u86 86)⟩,⟨⟨(R u79 Z346 79),(R Z7762 u122 122),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u49 (R u1 Z1679 1) 49),Z3217,(R Z5838 u106 106)⟩,⟨(R Z720 u94 94),Z2143,Z3591,(R Z6510 u94 94)⟩,⟨(R u88 Z1158 88),(R u49 Z2524 49),Z4470,(R (R Z6830 u68 68) u94 94)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7423 u94 94),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1447,(R u113 Z2953 113),(R (R (R Z5259 u20 20) u38 38) u84 84)⟩,⟨(R u65 Z452 65),Z1817,(R u127 Z3257 127),Z6106⟩,⟨(R u15 Z761 15),Z2236,Z3701,(R Z6664 u116 116)⟩,⟨Z1264,(R u49 Z2546 49),(R (R (R Z4880 u8 8) u39 39) u56 56),(R (R Z6855 u68 68) u122 122)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z7587 u94 94) u122 122),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,Z1504,(R u127 Z3061 127),(R Z5341 u86 86)⟩,⟨(R u15 Z519 15),(R u36 Z1838 36),(R u127 Z3299 127),Z6210⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z2291 u76 76) u106 106) u112 112),Z3814,(R Z6735 u68 68)⟩,⟨Z1297,(R u113 Z2634 113),(R (R (R Z5029 u39 39) u76 76) u106 106),Z7072⟩⟩,⟨⟨⟨(R u70 Z284 70),(R (R Z7724 u94 94) u116 116),(R u70 Z284 70),(R u70 Z284 70)⟩,Z1553,(R u63 Z3128 63),Z5463⟩,⟨(R u79 Z646 79),Z2022,Z3467,Z6286⟩,⟨(R Z967 u84 84),Z2358,(R Z4006 u8 8),(R Z6781 u68 68)⟩,⟨(R (R Z1337 u94 94) u122 122),(R u113 Z2745 113),Z5104,Z7131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7243 u94 94),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1407,(R u127 Z2841 127),(R (R (R Z5219 u20 20) u56 56) u84 84)⟩,⟨⟨Z406,(R (R Z7767 u116 116) u122 122),Z406,Z406⟩,(R u113 (R u65 Z1705 65) 113),(R (R Z3228 u94 94) u122 122),(R Z5958 u68 68)⟩,⟨(R u79 Z743 79),Z2150,Z3614,(R Z6526 u94 94)⟩,⟨(R u88 Z1216 88),(R u113 Z2528 113),(R Z4542 u56 56),(R (R (R Z6838 u68 68) u94 94) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z7440 u94 94),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1470,Z2986,(R (R (R (R Z5282 u20 20) u38 38) u56 56) u84 84)⟩,⟨Z472,(R u40 (R u36 Z1824 36) 40),(R u127 Z3261 127),Z6130⟩,⟨(R u48 (R u15 Z768 15) 48),(R u48 Z2243 48),Z3741,(R Z6678 u116 116)⟩,⟨Z1282,(R u49 Z2550 49),(R (R (R Z4923 u20 20) u76 76) u84 84),(R (R Z6877 u68 68) u122 122)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z7626 u122 122),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1510,Z3085,(R Z5361 u86 86)⟩,⟨(R u79 Z556 79),Z1918,Z3327,(R Z6224 u116 116)⟩,⟨Z889,Z2300,Z3847,(R Z6744 u68 68)⟩,⟨Z1302,(R u36 Z2655 36),(R (R Z5040 u76 76) u106 106),Z7080⟩⟩,⟨⟨⟨(R (R u70 Z294 70) u86 86),(R (R Z7730 u94 94) u116 116),(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,(R u127 (R u79 Z1589 79) 127),(R u127 Z3153 127),Z5541⟩,⟨(R u79 Z657 79),(R Z2028 u104 104),Z3495,(R Z6338 u116 116)⟩,⟨Z1048,Z2384,Z4170,(R (R Z6790 u68 68) u116 116)⟩,⟨Z1369,(R (R Z2776 u38 38) u56 56),Z5147,(R Z7142 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7254 u116 116),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1424,(R u88 Z2889 88),(R (R (R Z5232 u20 20) u56 56) u84 84)⟩,⟨⟨(R u65 Z434 65),(R (R Z7795 u116 116) u122 122),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1760 u100 100) u106 106),(R u127 Z3249 127),(R Z5992 u68 68)⟩,⟨(R u79 Z748 79),Z2154,Z3620,(R Z6560 u116 116)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u113 Z2533 113),(R (R (R Z4770 u8 8) u20 20) u84 84),(R Z6843 u68 68)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7449,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1494 u94 94),(R u63 Z3024 63),(R (R (R Z5292 u20 20) u84 84) u106 106)⟩,⟨Z502,(R u40 (R u36 Z1830 36) 40),(R u63 Z3268 63),(R Z6160 u116 116)⟩,⟨(R (R Z810 u76 76) u112 112),(R u36 Z2250 36),Z3760,(R Z6692 u116 116)⟩,⟨Z1287,(R u113 Z2577 113),(R (R (R (R Z4928 u20 20) u38 38) u76 76) u84 84),Z7038⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z7649 u116 116),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,Z1514,Z3107,(R (R (R Z5383 u38 38) u86 86) u106 106)⟩,⟨Z580,(R u70 Z1957 70),Z3420,Z6242⟩,⟨(R Z915 u86 86),Z2327,Z3860,(R Z6749 u68 68)⟩,⟨Z1306,(R u49 Z2719 49),(R (R (R Z5057 u20 20) u84 84) u86 86),Z7101⟩⟩,⟨⟨⟨(R (R u70 Z299 70) u86 86),Z7739,(R (R u70 Z299 70) u86 86),(R (R u70 Z299 70) u86 86)⟩,(R Z1627 u24 24),Z3175,(R Z5679 u38 38)⟩,⟨Z690,Z2108,Z3521,(R Z6450 u94 94)⟩,⟨(R Z1074 u86 86),(R (R Z2397 u106 106) u112 112),(R (R Z4206 u20 20) u84 84),(R (R Z6815 u68 68) u116 116)⟩,⟨Z1387,Z2781,(R (R (R Z5194 u20 20) u84 84) u86 86),(R Z7167 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z7288,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1442 u84 84),(R u49 Z2920 49),(R (R (R Z5238 u20 20) u38 38) u84 84)⟩,⟨⟨(R u65 Z446 65),(R (R Z7850 u116 116) u122 122),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1812 u100 100),(R u127 Z3253 127),(R (R Z6018 u68 68) u116 116)⟩,⟨(R u79 Z752 79),(R Z2214 u47 47),Z3639,(R Z6620 u116 116)⟩,⟨Z1235,(R u49 Z2542 49),(R (R (R Z4782 u8 8) u20 20) u84 84),(R (R Z6847 u68 68) u122 122)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7481,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1499,(R u127 Z3049 127),(R (R Z5312 u20 20) u84 84)⟩,⟨(R (R Z509 u76 76) u106 106),(R u36 Z1834 36),(R u127 Z3292 127),Z6186⟩,⟨(R u49 (R u1 Z831 1) 49),(R u48 (R u36 Z2259 36) 48),Z3771,(R (R Z6706 u116 116) u122 122)⟩,⟨Z1293,(R u49 Z2607 49),(R (R (R Z4935 u20 20) u76 76) u84 84),(R Z7052 u122 122)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z7686 u116 116) u122 122),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1518,(R Z3120 u122 122),(R Z5411 u86 86)⟩,⟨(R u15 Z621 15),(R u70 Z1968 70),Z3452,Z6262⟩,⟨Z960,Z2348,Z3875,(R Z6755 u68 68)⟩,⟨Z1317,(R u113 Z2733 113),(R (R Z5072 u20 20) u84 84),(R Z7106 u122 122)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z7756 u116 116),(R u79 Z340 79),(R u79 Z340 79)⟩,(R Z1655 u94 94),Z3195,(R (R Z5801 u38 38) u106 106)⟩,⟨(R u70 Z706 70),(R Z2134 u106 106),Z3560,Z6476⟩,⟨Z1085,(R u48 (R Z2477 u47 47) 48),(R (R Z4234 u20 20) u84 84),(R Z6824 u68 68)⟩,⟨Z1393,Z2791,(R (R (R (R Z5199 u20 20) u38 38) u84 84) u86 86),Z7198⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13304 ok13304)
