import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s30324 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260753) (lf 891820485607211076) (lf 57349)) (node (lf 1826967) (lf 95667175669776) (lf 1826967) (lf 1826967)) (node (lf 14832738507) (lf 136355548954736) (lf 14832738507) (lf 14832738507)) (node (lf 62129856946281) (lf 134155384815724) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9740061023700435124228) (lf 3449251) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 58827026571307) (lf 810733698323677212) (lf 58827026571307) (lf 58827026571307)) (node (lf 16577650839) (lf 74774039224328) (lf 16577650839) (lf 16577650839)) (node (lf 2039929) (lf 1044909887589253128) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 1335336) (lf 1543675923) (lf 1543675923)) (node (lf 16443154611) (lf 117661435084840) (lf 16443154611) (lf 16443154611)) (node (lf 778331) (lf 860285396503117862) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 8117333094534983532580) (lf 2105567) (lf 2105567))) (node (node (lf 10268893333) (lf 119857706909760) (lf 10268893333) (lf 10268893333)) (node (lf 16912908444) (lf 8265069185507607035956) (lf 16912908444) (lf 16912908444)) (node (lf 16040927463) (lf 134152767570015) (lf 16040927463) (lf 16040927463)) (node (lf 3522847) (lf 8560181054193896308774) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1204359) (lf 3539291) (lf 1044956067077619804) (lf 1204359)) (node (lf 10805780625) (lf 136349106503696) (lf 10805780625) (lf 10805780625)) (node (lf 8781650092016033906830) (lf 1080987069562355808) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332403) (lf 7231862342004387381256) (lf 8255332403) (lf 8255332403))) (node (node (lf 5033385995) (lf 3506559) (lf 5033385995) (lf 5033385995)) (node (lf 1433647) (lf 13691486236) (lf 1433647) (lf 1433647)) (node (lf 67626206978123) (lf 882810540257738772) (lf 67626206978123) (lf 67626206978123)) (node (lf 141303956185273) (lf 7231889370199221420052) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1220629) (lf 13691543596) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 112162400288812) (lf 101717107957927) (lf 101717107957927)) (node (lf 942181) (lf 1098983323579875366) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 101166076493860) (lf 8658067553) (lf 8658067553))) (node (node (lf 3959644171) (lf 15033720928) (lf 3959644171) (lf 3959644171)) (node (lf 614467) (lf 113262180548666) (lf 614467) (lf 614467)) (node (lf 13282196226605860044840) (lf 122608700719172) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3457325) (lf 990893084500525098) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122437) (lf 3228003) (lf 1122437) (lf 1122437)) (node (lf 88255274378863047984037892) (lf 83567179038744) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698602707) (lf 105012488036360) (lf 14698602707) (lf 14698602707)) (node (lf 13724936103172250566708) (lf 7231889363602151653384) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 13758505093) (lf 837759151089598488) (lf 13758505093) (lf 13758505093)) (node (lf 16107552912) (lf 9298167905236374257692) (lf 16107552912) (lf 16107552912)) (node (lf 9224371956933029609626) (lf 860278799299035172) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 8560172037099036901396) (lf 16846250203) (lf 16846250203))) (node (node (lf 12147925139) (lf 1135002774548742190) (lf 12147925139) (lf 12147925139)) (node (lf 136901614297241) (lf 117661435084844) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990891) (lf 1044957720505810986) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 8560199067492894195748) (lf 3195139) (lf 3195139))) (node (node (lf 10478164982626875818004) (lf 138552156905596) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 56630687948871) (lf 131955086458944) (lf 56630687948871) (lf 56630687948871)) (node (lf 7181262891) (lf 945866978798223434) (lf 7181262891) (lf 7181262891)) (node (lf 3473723) (lf 8560280135584721895466) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 9597689991) (lf 9597689991)) (node (lf 100617059360903) (lf 119856968712216) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613973) (lf 1004400582565707784) (lf 1613973) (lf 1613973)) (node (lf 8121147495) (lf 101164197445640) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892722831) (lf 878304192388087836) (lf 13892722831) (lf 13892722831)) (node (lf 8929043885775664726162) (lf 819754091852234792) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14832853149) (lf 945846088077295652) (lf 14832853149) (lf 14832853149)) (node (lf 17249050869) (lf 9003056024455457079316) (lf 17249050869) (lf 17249050869))) (node (node (lf 10268893319) (lf 1008913531129298998) (lf 10268893319) (lf 10268893319)) (node (lf 16845856939) (lf 123156980039726) (lf 16845856939) (lf 16845856939)) (node (lf 6778560549) (lf 105015306715186) (lf 6778560549) (lf 6778560549)) (node (lf 3178773) (lf 7453250308979743342630) (lf 3178773) (lf 3178773))) (node (node (lf 221207) (lf 1135030262339436640) (lf 221207) (lf 221207)) (node (lf 12175328519692063694914) (lf 123159127523406) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584210991) (lf 115455969452114) (lf 7584210991) (lf 7584210991)) (node (lf 3342661) (lf 1098976173398786098) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 90119) (lf 3195219) (lf 909835983628353606) (lf 90119)) (node (lf 2214830097) (lf 8264952072126085890064) (lf 2214830097) (lf 2214830097)) (node (lf 5302214727) (lf 981897982155374670) (lf 5302214727) (lf 5302214727)) (node (lf 7584194665) (lf 828743704423596040) (lf 7584194665) (lf 7584194665))) (node (node (lf 84122371432583) (lf 3219847) (lf 84122371432583) (lf 84122371432583)) (node (lf 90068884532266470469812234) (lf 927827290380140572) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 2040023) (lf 1099000913752653832) (lf 2040023) (lf 2040023)) (node (lf 1693423836756623476) (lf 7231862348601457147924) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 3422740499) (lf 123156241842216) (lf 3422740499) (lf 3422740499)) (node (lf 12416622741) (lf 136353133035560) (lf 12416622741) (lf 12416622741)) (node (lf 1827035) (lf 122607895887910) (lf 1827035) (lf 1827035)) (node (lf 2056415) (lf 828760198977306660) (lf 2056415) (lf 2056415))) (node (node (lf 10805780629) (lf 131952334995520) (lf 10805780629) (lf 10805780629)) (node (lf 516151) (lf 12214337590) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 909834883244310596) (lf 16040911047) (lf 16040911047)) (node (lf 3260709) (lf 909818391442309158) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335435) (lf 3277149) (lf 1335435) (lf 1335435)) (node (lf 303139) (lf 8265069165716397735952) (lf 303139) (lf 303139)) (node (lf 7584096273) (lf 1135039061183922288) (lf 7584096273) (lf 7584096273)) (node (lf 16577880243) (lf 8560027915313891016712) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269899) (lf 89619861700624) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 123155772080156) (lf 11745452199) (lf 11745452199)) (node (lf 104576584825608357357961242) (lf 1004413777510744084) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 828760197903564820) (lf 2056315) (lf 2056315))) (node (node (lf 29138736029701) (lf 119857706909740) (lf 29138736029701) (lf 29138736029701)) (node (lf 135802102669463) (lf 117653516058668) (lf 135802102669463) (lf 135802102669463)) (node (lf 843811) (lf 1004400584847409194) (lf 843811) (lf 843811)) (node (lf 8658034753) (lf 8117450188125295378468) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550643867) (lf 16107462768) (lf 12550643867) (lf 12550643867)) (node (lf 1663171) (lf 1008918479200059450) (lf 1663171) (lf 1663171)) (node (lf 1117024664621465828) (lf 909835982755938374) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522863) (lf 7305793452179133595690) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1220741) (lf 3178857) (lf 1220741) (lf 1220741)) (node (lf 125356406513826) (lf 1008889885857513496) (lf 125356406513826) (lf 125356406513826)) (node (lf 8929206034056095482002) (lf 107764958093380) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549875) (lf 8560054936911655288840) (lf 16980549875) (lf 16980549875))) (node (node (lf 112159850840196) (lf 112163273506840) (lf 112159850840196) (lf 112159850840196)) (node (lf 92487031319406406334308386) (lf 100059182366760) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53332555816989) (lf 1004400584444756004) (lf 53332555816989) (lf 53332555816989)) (node (lf 2072701) (lf 8560181044298291658772) (lf 2072701) (lf 2072701))) (node (node (lf 12147957909) (lf 13087703092) (lf 12147957909) (lf 12147957909)) (node (lf 1116994424628740248) (lf 136353133035564) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1990819) (lf 1099000916034355242) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 8560235096289913225252) (lf 3285391) (lf 3285391))) (node (node (lf 1286299) (lf 1135020368882270286) (lf 1286299) (lf 1286299)) (node (lf 12027736546106338197510) (lf 1080987063388209216) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250155) (lf 1044946171204460618) (lf 16846250155) (lf 16846250155)) (node (lf 3375425) (lf 1044936280565940274) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 3482023) (lf 11208351879) (lf 11208351879)) (node (lf 1035923583015338118) (lf 138548666662936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16443285653) (lf 882780300131205128) (lf 16443285653) (lf 16443285653)) (node (lf 7986798679) (lf 8117459179931387346952) (lf 7986798679) (lf 7986798679))) (node (node (lf 13892706439) (lf 13087506460) (lf 13892706439) (lf 13892706439)) (node (lf 29140480991253) (lf 12482723880) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101305037) (lf 1004423674189283364) (lf 15101305037) (lf 15101305037)) (node (lf 1056887) (lf 828753601907441700) (lf 1056887) (lf 1056887))) (node (node (lf 14429642899) (lf 102265520652346) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109979) (lf 112162266153012) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443547845) (lf 107764958822468) (lf 16443547845) (lf 16443547845)) (node (lf 3326229) (lf 828760199111524390) (lf 3326229) (lf 3326229))) (node (node (lf 86441664369572614215221262) (lf 5756068777307456864272) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233317385788735498) (lf 119861129461846) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110620845065368920025317422) (lf 1044956066809110620) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3260743) (lf 107764488437828) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548883) (lf 3359063) (lf 1098987168515063878) (lf 548883)) (node (lf 4362346521) (lf 9664200720) (lf 4362346521) (lf 4362346521)) (node (lf 5302181903) (lf 1135020369486250062) (lf 5302181903) (lf 5302181903)) (node (lf 16175194345) (lf 8117233999950018412552) (lf 16175194345) (lf 16175194345))) (node (node (lf 79174032212100) (lf 3441021) (lf 79174032212100) (lf 79174032212100)) (node (lf 1053944579064422562) (lf 918833290499489820) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1843353) (lf 860278798225293332) (lf 1843353) (lf 1843353)) (node (lf 136905775554793) (lf 738671709997269012) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013707411) (lf 107214463729708) (lf 12013707411) (lf 12013707411)) (node (lf 12148056213) (lf 1135020364117164072) (lf 12148056213) (lf 12148056213)) (node (lf 8657838173) (lf 1004411579695415334) (lf 8657838173) (lf 8657838173)) (node (lf 2023615) (lf 801730900873592868) (lf 2023615) (lf 2023615))) (node (node (lf 10805780617) (lf 1671331) (lf 10805780617) (lf 10805780617)) (node (lf 1564847) (lf 123157516910646) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 1004418178778546244) (lf 15503777959) (lf 15503777959)) (node (lf 3309863) (lf 1044926380263669798) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351843) (lf 85772107743256) (lf 1351843) (lf 1351843)) (node (lf 1513271053890732048) (lf 8855419053356566134862) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 68727597867123) (lf 828753600028393480) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13624270987) (lf 1008895936393117712) (lf 13624270987) (lf 13624270987)) (node (lf 16040452263) (lf 927853683893977116) (lf 16040452263) (lf 16040452263)) (node (lf 138003542139083) (lf 1044940126843371540) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615675) (lf 882806691967041556) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182836929063844724740) (lf 138549404860460) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135801968320663) (lf 13825065004) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925349) (lf 1004410480452206634) (lf 1925349) (lf 1925349)) (node (lf 17249050873) (lf 7453376408669798318116) (lf 17249050873) (lf 17249050873))) (node (node (lf 12550627467) (lf 16912769148) (lf 12550627467) (lf 12550627467)) (node (lf 178125514752004) (lf 14630469696) (lf 178125514752004) (lf 178125514752004)) (node (lf 136355549880550) (lf 990900776048754758) (lf 136355549880550) (lf 136355549880550)) (node (lf 3326259) (lf 7453376411968333201450) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13221798021) (lf 3342697) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 8264952076524132401176) (lf 1368103) (lf 1368103)) (node (lf 1728661) (lf 127556167467103) (lf 1728661) (lf 1728661)) (node (lf 16712114405) (lf 801715507710803976) (lf 16712114405) (lf 16712114405))) (node (node (lf 3154255887) (lf 1116999920173121560) (lf 3154255887) (lf 3154255887)) (node (lf 102816619602099) (lf 113254932512808) (lf 102816619602099) (lf 102816619602099)) (node (lf 1567305453124927516) (lf 882795693293994020) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 70926889558109) (lf 909808495837659156) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12147925125) (lf 1008913530995081268) (lf 12147925125) (lf 12147925125)) (node (lf 1531963) (lf 1135020364117164076) (lf 1531963) (lf 1531963)) (node (lf 7852597349) (lf 882803389875388466) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 9003001990056021557284) (lf 3178761) (lf 3178761))) (node (node (lf 1286293) (lf 1135024766928781398) (lf 1286293) (lf 1286293)) (node (lf 127007486173319) (lf 14362968150) (lf 127007486173319) (lf 127007486173319)) (node (lf 68727060930605) (lf 122609103372362) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506497) (lf 9002893911361545863218) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13356032135) (lf 3228021) (lf 13356032135) (lf 13356032135)) (node (lf 57727112241189) (lf 9298086838244058185752) (lf 57727112241189) (lf 57727112241189)) (node (lf 47834326425623) (lf 1004413776705437704) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130775) (lf 8560199052099731406856) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214731785) (lf 981891931620196380) (lf 2214731785) (lf 2214731785)) (node (lf 1387172460461703188) (lf 13825065000) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123709890863261) (lf 105014367191076) (lf 123709890863261) (lf 123709890863261)) (node (lf 1007711) (lf 8117315080136474017828) (lf 1007711) (lf 1007711))) (node (node (lf 1253401) (lf 1116994973108994106) (lf 1253401) (lf 1253401)) (node (lf 16980074677) (lf 123157382692916) (lf 16980074677) (lf 16980074677)) (node (lf 1892455) (lf 115461540216914) (lf 1892455) (lf 1892455)) (node (lf 3490073) (lf 891813892429758502) (lf 3490073) (lf 3490073))) (node (node (lf 1564833) (lf 85771570872336) (lf 1564833) (lf 1564833)) (node (lf 120410282221707) (lf 138552827412566) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194287) (lf 1099000919389798492) (lf 16175194287) (lf 16175194287)) (node (lf 3195211) (lf 1098989372101787722) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1098989367538319434) (lf 1204357)) (node (lf 6510092321) (lf 117657408552976) (lf 6510092321) (lf 6510092321)) (node (lf 1071978770998051014) (lf 1135024767532761174) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679251) (lf 6125057697579801018376) (lf 7852679251) (lf 7852679251))) (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (node (lf 59926403964965) (lf 918836589034422300) (lf 59926403964965) (lf 59926403964965)) (node (lf 1794139) (lf 860285395295158292) (lf 1794139) (lf 1794139)) (node (lf 16712114409) (lf 7231871355800711905300) (lf 16712114409) (lf 16712114409))) (node (node (lf 12013756563) (lf 10939269164) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 98960341893164) (lf 1499191) (lf 1499191)) (node (lf 15101304993) (lf 1004423674323501094) (lf 15101304993) (lf 15101304993)) (node (lf 9445859000902036996286) (lf 909828290805055524) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269787) (lf 14362894422) (lf 1269787) (lf 1269787)) (node (lf 1441222253865320480) (lf 8265105215404137693238) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 66528037642281) (lf 1044942872669577284) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162411) (lf 9002812842170206535722) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 9297861658262689251352) (lf 1351717) (lf 1351717)) (node (lf 12470512453668972421186) (lf 8855446081551400173658) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724936103172250681444) (lf 8117315064743311228936) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537279627) (lf 89620398571544) (lf 10537279627) (lf 10537279627)) (node (lf 1425552) (lf 1080976071224852508) (lf 1425552) (lf 1425552)) (node (lf 138003407790235) (lf 122605479493652) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599003) (lf 990893083024130068) (lf 16980599003) (lf 16980599003))) (node (node (lf 99516071190675) (lf 927837191689322542) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651826838) (lf 16107044908) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925351) (lf 1004413778987139114) (lf 1925351) (lf 1925351)) (node (lf 17249018081) (lf 891802893421166628) (lf 17249018081) (lf 17249018081))) (node (node (lf 1286173) (lf 123158993854560) (lf 1286173) (lf 1286173)) (node (lf 15369609413) (lf 16912449600) (lf 15369609413) (lf 15369609413)) (node (lf 7315742795) (lf 108858899685446) (lf 7315742795) (lf 7315742795)) (node (lf 3506487) (lf 9002902914162754109482) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617319431) (lf 3260781) (lf 2617319431) (lf 2617319431)) (node (lf 30239724199943) (lf 1008889885857677336) (lf 30239724199943) (lf 30239724199943)) (node (lf 1810629) (lf 1004392885984198664) (lf 1810629) (lf 1810629)) (node (lf 16980549813) (lf 909828288926007304) (lf 16980549813) (lf 16980549813))) (node (node (lf 5301985295) (lf 878297595318222876) (lf 5301985295) (lf 5301985295)) (node (lf 102816619585683) (lf 136347495268392) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709890977997) (lf 909832139095752740) (lf 123709890977997) (lf 123709890977997)) (node (lf 14020102025499227619420) (lf 9002956945263654748180) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 3691192343) (lf 13087719478) (lf 3691192343) (lf 3691192343)) (node (lf 12550824107) (lf 918833291707449390) (lf 12550824107) (lf 12550824107)) (node (lf 7315693637) (lf 1004418177570586674) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 6567806593440074252326) (lf 3293449) (lf 3293449))) (node (node (lf 270359) (lf 1117012567442522202) (lf 270359) (lf 270359)) (node (lf 1035945575395639430) (lf 16644669560) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788191944845590572) (lf 1004423677276291154) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3195205) (lf 9002920932959310135346) (lf 3195205) (lf 3195205)))) (node (node (node (lf 22541666164743) (lf 3252619) (lf 22541666164743) (lf 22541666164743)) (node (lf 1333122667058085896) (lf 9298167903037351002136) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 14430134471) (lf 1044940126038065160) (lf 14430134471) (lf 14430134471)) (node (lf 16577781975) (lf 945830695786921992) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715081) (lf 1116999920441557020) (lf 10805715081) (lf 10805715081)) (node (lf 101716973740181) (lf 16107044904) (lf 101716973740181) (lf 101716973740181)) (node (lf 16980353181) (lf 1098968476817285156) (lf 16980353181) (lf 16980353181)) (node (lf 115457138689183988937637950) (lf 828755800930730020) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1261021641035644936) (lf 13691805760) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 16912957620) (lf 963882482523619380) (lf 16912957620) (lf 16912957620)) (node (lf 7047274535) (lf 127558315606120) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 101166210711590) (lf 3359007) (lf 3359007))) (node (node (lf 1564827) (lf 112159850037264) (lf 1564827) (lf 1564827)) (node (lf 8634004080183119200394) (lf 138553095848026) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911023) (lf 1099005860212703327) (lf 16040911023) (lf 16040911023)) (node (lf 3342667) (lf 120958627971164) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 90117) (lf 3293521) (lf 909834884116725828) (lf 90117)) (node (lf 1826959) (lf 98965710602256) (lf 1826959) (lf 1826959)) (node (lf 14832738501) (lf 138554572243056) (lf 14832738501) (lf 14832738501)) (node (lf 7584211053) (lf 6051198663690790535176) (lf 7584211053) (lf 7584211053))) (node (node (lf 9740061028098481635332) (lf 3506553) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 32438613270539) (lf 85766202294300) (lf 32438613270539) (lf 32438613270539)) (node (lf 118211661586583) (lf 122604674187272) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440393833) (lf 1098953083654602760) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1812111379) (lf 1597480) (lf 1812111379) (lf 1812111379)) (node (lf 134702322573477) (lf 119860458373160) (lf 134702322573477) (lf 134702322573477)) (node (lf 778327) (lf 1004400584578973734) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 8560054952304818077732) (lf 2105535) (lf 2105535))) (node (node (lf 10268893321) (lf 119859854393408) (lf 10268893321) (lf 10268893321)) (node (lf 1564735) (lf 8855364995867386429492) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 134155385372788) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 891803992932794406) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335431) (lf 3178845) (lf 1098999263142969436) (lf 1335431)) (node (lf 15100813465) (lf 138548129792016) (lf 15100813465) (lf 15100813465)) (node (lf 7584096335) (lf 1117015866581385312) (lf 7584096335) (lf 7584096335)) (node (lf 7718199347) (lf 7305649318299359805448) (lf 7718199347) (lf 7718199347))) (node (node (lf 5033517067) (lf 3539327) (lf 5033517067) (lf 5033517067)) (node (lf 61026049777679) (lf 113260167282716) (lf 61026049777679) (lf 61026049777679)) (node (lf 51133398212635) (lf 882786897200971796) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249018041) (lf 8117333085738890510356) (lf 17249018041) (lf 17249018041))) (node (node (lf 15944596496403) (lf 113260637044780) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717107957911) (lf 1008906378532012076) (lf 101717107957911) (lf 101717107957911)) (node (lf 876647) (lf 1098969576328912934) (lf 876647) (lf 876647)) (node (lf 8658067521) (lf 1098979475154960420) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107389979) (lf 15033172035) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 119859250413626) (lf 680003) (lf 680003)) (node (lf 13282196226605860028456) (lf 1098986074036666436) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3359023) (lf 1044936280029069354) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000343173) (lf 3260771) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414891845003001860) (lf 10200907800) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14430134419) (lf 122606552866852) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028083) (lf 7305676339897124077576) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13758603409) (lf 107212584779800) (lf 13758603409) (lf 13758603409)) (node (lf 1966224) (lf 9298239962830412316700) (lf 1966224) (lf 1966224)) (node (lf 9224371956382669815962) (lf 1004393987374891044) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 882786898073387028) (lf 16846250171) (lf 16846250171))) (node (node (lf 86321931657349) (lf 1135014320159031342) (lf 86321931657349) (lf 86321931657349)) (node (lf 136901614280857) (lf 119860458373164) (lf 136901614280857) (lf 136901614280857)) (node (lf 1925315) (lf 93465736896554) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 909817291930681380) (lf 3219847) (lf 3219847))) (node (node (lf 10478164982626875818004) (lf 981897979403911246) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 56630687883271) (lf 138552156323904) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943819) (lf 1004418179181199434) (lf 16040943819) (lf 16040943819)) (node (lf 3506491) (lf 990885383758381098) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134560903) (lf 3408241) (lf 10134560903) (lf 10134560903)) (node (lf 127005875364007) (lf 123155503644696) (lf 127005875364007) (lf 127005875364007)) (node (lf 2007189) (lf 105015709597704) (lf 2007189) (lf 2007189)) (node (lf 8121147479) (lf 1098979473275912200) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222795) (lf 89620667170844) (lf 11745222795) (lf 11745222795)) (node (lf 8929061900174174208146) (lf 12080021544) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 139103053766861) (lf 1004418176631062564) (lf 139103053766861) (lf 139103053766861)) (node (lf 17249050845) (lf 1098959680724369428) (lf 17249050845) (lf 17249050845))) (node (node (lf 12282175639) (lf 1116992774085738550) (lf 12282175639) (lf 12282175639)) (node (lf 16845856923) (lf 981896880630480942) (lf 16845856923) (lf 16845856923)) (node (lf 16443580645) (lf 122607492759602) (lf 16443580645) (lf 16443580645)) (node (lf 3195157) (lf 8560054953404329705510) (lf 3195157) (lf 3195157))) (node (node (lf 221199) (lf 1135030264486920288) (lf 221199) (lf 221199)) (node (lf 12175256455500754599946) (lf 131955220676686) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449960527) (lf 122609640243282) (lf 7449960527) (lf 7449960527)) (node (lf 3162439) (lf 891820490707484740) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155655) (lf 3227987) (lf 9002920943954426413126) (lf 155655)) (node (lf 4362346525) (lf 8855247882485865283600) (lf 4362346525) (lf 4362346525)) (node (lf 7449731147) (lf 1008919579919646798) (lf 7449731147) (lf 7449731147)) (node (lf 8657969261) (lf 7231790284410349322248) (lf 8657969261) (lf 8657969261))) (node (node (lf 84122371432581) (lf 3375485) (lf 84122371432581) (lf 84122371432581)) (node (lf 90068884532267569981440010) (lf 1116978477548273692) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1761433) (lf 860277698713649172) (lf 1761433) (lf 1761433)) (node (lf 1693419988264583272) (lf 7305649324896429572116) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5570453523) (lf 131952334995496) (lf 5570453523) (lf 5570453523)) (node (lf 16443187381) (lf 138552156323880) (lf 16443187381) (lf 16443187381)) (node (lf 1827031) (lf 882810541465698342) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 7231925407792333471780) (lf 2056383) (lf 2056383))) (node (node (lf 101715094446217) (lf 131954482479168) (lf 101715094446217) (lf 101715094446217)) (node (lf 516143) (lf 13691699254) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 1004413780731969604) (lf 16040911015) (lf 16040911015)) (node (lf 3309861) (lf 9002920926362240368678) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597579) (lf 3293533) (lf 1597579) (lf 1597579)) (node (lf 319523) (lf 9150512881256066826256) (lf 319523) (lf 319523)) (node (lf 184725470445646) (lf 8265105228598277226574) (lf 184725470445646) (lf 184725470445646)) (node (lf 16846315699) (lf 738665112927502344) (lf 16846315699) (lf 16846315699))) (node (node (lf 1400971) (lf 10939924496) (lf 1400971) (lf 1400971)) (node (lf 11745452175) (lf 131951865233436) (lf 11745452175) (lf 11745452175)) (node (lf 104576584825608357357895706) (lf 1004418175557320724) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615731) (lf 7231925398996240449556) (lf 8389615731) (lf 8389615731))) (node (node (lf 83417800140907063963435012) (lf 123156241842220) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 100617327796375) (lf 123151745286188) (lf 100617327796375) (lf 100617327796375)) (node (lf 942187) (lf 122607895920682) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 8560172045895129923620) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698127515) (lf 16107044931) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 1671232) (lf 1728707) (lf 1728707)) (node (lf 1117024664621465828) (lf 1004413780866187334) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162419) (lf 8560172049193664806954) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1351813) (lf 3211625) (lf 1351813) (lf 1351813)) (node (lf 125355399856260) (lf 98966247473176) (lf 125355399856260) (lf 125355399856260)) (node (lf 1810643) (lf 122608834625599) (lf 1810643) (lf 1810643)) (node (lf 139104933028069) (lf 765686710691774472) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 112160656195722) (lf 963859940656201752) (lf 112160656195722) (lf 112160656195722)) (node (lf 92487031301390908245950482) (lf 4295327784) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725718605853) (lf 105015709827108) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084845) (lf 891794097328144404) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 99516339626117) (lf 927840490224205876) (lf 99516339626117) (lf 99516339626117)) (node (lf 1116994424628740248) (lf 138552156323884) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 8929278100447367282850) (lf 105015709941810) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 945846088949710884) (lf 3293443) (lf 3293443))) (node (node (lf 14832345243) (lf 1008923977362178134) (lf 14832345243) (lf 14832345243)) (node (lf 12027736550504384708614) (lf 1117015860944044096) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772246187) (lf 1044957722653294666) (lf 15772246187) (lf 15772246187)) (node (lf 3408193) (lf 101167016017970) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355835527) (lf 3506545) (lf 13355835527) (lf 13355835527)) (node (lf 1035927981061849222) (lf 981896879154085912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1098999269451923604) (lf 1004410478170505224) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7986667575) (lf 8560181037701221892104) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892968591) (lf 927831143905607708) (lf 13892968591) (lf 13892968591)) (node (lf 64324987412517) (lf 524328) (lf 64324987412517) (lf 64324987412517)) (node (lf 16980386013) (lf 1044925280483532836) (lf 16980386013) (lf 16980386013)) (node (lf 1056863) (lf 7231871364596804927524) (lf 1056863) (lf 1056863))) (node (node (lf 12282159239) (lf 13087752250) (lf 12282159239) (lf 12282159239)) (node (lf 138001260044443) (lf 13691682868) (lf 138001260044443) (lf 138001260044443)) (node (lf 16443547813) (lf 122608701341764) (lf 16443547813) (lf 16443547813)) (node (lf 3375385) (lf 801732000385220646) (lf 3375385) (lf 3375385))) (node (node (lf 1319067) (lf 684626312492679184) (lf 1319067) (lf 1319067)) (node (lf 120410416455883) (lf 123159664394326) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194347) (lf 1044957723861254236) (lf 16175194347) (lf 16175194347)) (node (lf 3293511) (lf 1044943977549987910) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 8117513259410799607882) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 1008885487811166224) (lf 6509830169) (lf 6509830169)) (node (lf 61028197556239) (lf 981902380201885782) (lf 61028197556239) (lf 61028197556239)) (node (lf 17248952553) (lf 8559955857719852957704) (lf 17248952553) (lf 17248952553))) (node (node (lf 83572078723204) (lf 3473789) (lf 83572078723204) (lf 83572078723204)) (node (lf 1053937981793255562) (lf 8043591149838238384156) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 2039961) (lf 1004393986301149204) (lf 2039961) (lf 2039961)) (node (lf 16712130793) (lf 9002749779680795328532) (lf 16712130793) (lf 16712130793))) (node (node (lf 14161191059) (lf 100066497314860) (lf 14161191059) (lf 14161191059)) (node (lf 16443154597) (lf 11677319212) (lf 16443154597) (lf 16443154597)) (node (lf 6510321697) (lf 1004413778718703654) (lf 6510321697) (lf 6510321697)) (node (lf 1958111) (lf 9002812838871671652388) (lf 1958111) (lf 1958111))) (node (node (lf 12416458905) (lf 1671363) (lf 12416458905) (lf 12416458905)) (node (lf 175926223028256) (lf 131953610063926) (lf 175926223028256) (lf 175926223028256)) (node (lf 1908841) (lf 990899676537126980) (lf 1908841) (lf 1908841)) (node (lf 3424553) (lf 1098969576329019430) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (node (lf 1368227) (lf 918820096091324440) (lf 1368227) (lf 1368227)) (node (lf 184725470445584) (lf 8265123247394833252438) (lf 184725470445584) (lf 184725470445584)) (node (lf 68727597867109) (lf 7231871349203642138632) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11476885643) (lf 1080953530431176720) (lf 11476885643) (lf 11476885643)) (node (lf 131403384971407) (lf 963882480913006620) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510733373595) (lf 1044957719029415956) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255135803) (lf 891813891221798932) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182836931262867980292) (lf 95668450885678) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7010591510958326464662) (lf 14362001452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990885) (lf 891817740988891178) (lf 1990885) (lf 1990885)) (node (lf 17249050865) (lf 7748524313849688014884) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698111115) (lf 16913031292) (lf 14698111115) (lf 14698111115)) (node (lf 1459221259480481796) (lf 15033172032) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136355549880548) (lf 1004423676470984774) (lf 136355549880548) (lf 136355549880548)) (node (lf 3424565) (lf 8117459198623085019178) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1105927) (lf 3178861) (lf 1105927) (lf 1105927)) (node (lf 30239724216359) (lf 9297969744653746339864) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832787605) (lf 860268901815189512) (lf 14832787605) (lf 14832787605)) (node (lf 136905641205941) (lf 9002812823478508863496) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5301739535) (lf 1135014318682636312) (lf 5301739535) (lf 5301739535)) (node (lf 100617462112403) (lf 117653515894824) (lf 100617462112403) (lf 100617462112403)) (node (lf 12839492374438441861148) (lf 1004410480049553444) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889492573) (lf 9002920916466635718676) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6641530511650192507012) (lf 837769597188259894) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 32439015923739) (lf 1117012562409111596) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047258181) (lf 1004410480989077554) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 1044925280752042020) (lf 3211529) (lf 3211529))) (node (node (lf 14832345237) (lf 1008926174237950042) (lf 14832345237) (lf 14832345237)) (node (lf 1035945575865442498) (lf 14631403610) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788193594314408036) (lf 1098989367538212938) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522881) (lf 8560181060790966075442) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7305658333200028598407) (lf 3277173) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 8265123213309972791320) (lf 57727112241161) (lf 57727112241161)) (node (lf 12617996332616565440534) (lf 945860934235734024) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712130743) (lf 909801898767892488) (lf 16712130743) (lf 16712130743))) (node (node (lf 1224996691971784712) (lf 1008895937198424092) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1387172460461588500) (lf 14362001448) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 139103322218653) (lf 90167202013220) (lf 139103322218653) (lf 139103322218653)) (node (lf 974959) (lf 8560036937906308562980) (lf 974959) (lf 974959))) (node (node (lf 13745439023113) (lf 1135014320964337722) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980074653) (lf 131953475846196) (lf 16980074653) (lf 16980074653)) (node (lf 7449944167) (lf 122609640865874) (lf 7449944167) (lf 7449944167)) (node (lf 3391773) (lf 909828290939273254) (lf 3391773) (lf 3391773))) (node (node (lf 1826977) (lf 918820095554453520) (lf 1826977) (lf 1826977)) (node (lf 129207314800843) (lf 123159932829786) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 127550597431391) (lf 16040943823) (lf 16040943823)) (node (lf 3244363) (lf 1044950574619754578) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 990907373990936658) (lf 1335429)) (node (lf 10805813401) (lf 119856431841296) (lf 10805813401) (lf 10805813401)) (node (lf 999912930287337614) (lf 1008926176989413466) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679219) (lf 6272631650169745866760) (lf 7852679219) (lf 7852679219))) (node (node (lf 2885804043) (lf 3383707) (lf 2885804043) (lf 2885804043)) (node (lf 164929764409380) (lf 10469507100) (lf 164929764409380) (lf 164929764409380)) (node (lf 51133398278219) (lf 1004400583371014164) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641238713) (lf 747678909252026388) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161240211) (lf 13086752812) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 981883680853491756) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1153045214564941984) (lf 1044957720237375526) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105473) (lf 945857087824085028) (lf 2105473) (lf 2105473))) (node (node (lf 1946378259) (lf 14631067738) (lf 1946378259) (lf 1946378259)) (node (lf 1597507) (lf 8855446061760190873654) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860044900) (lf 1044957722250641476) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309867) (lf 882806693443436586) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (node (lf 29140078370853) (lf 83565836828696) (lf 29140078370853) (lf 29140078370853)) (node (lf 12470404365078690807826) (lf 9298239996915272777818) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724936103172250681396) (lf 747672312182259720) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 13758505099) (lf 107212584615960) (lf 13758505099) (lf 13758505099)) (node (lf 1966254) (lf 1135019266753396764) (lf 1966254) (lf 1966254)) (node (lf 9224371956933029675210) (lf 1098983322371915796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598971) (lf 1044936278552674324) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268876947) (lf 981880387217866798) (lf 10268876947) (lf 10268876947)) (node (lf 9076653868811560468630) (lf 16643981356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990887) (lf 1004418177033715754) (lf 1990887) (lf 1990887)) (node (lf 17248952545) (lf 9002902910864219226148) (lf 17248952545) (lf 17248952545))) (node (node (lf 51129237069845) (lf 123158994116704) (lf 51129237069845) (lf 51129237069845)) (node (lf 13758931077) (lf 113263388508224) (lf 13758931077) (lf 13758931077)) (node (lf 7315742763) (lf 122608834936902) (lf 7315742763) (lf 7315742763)) (node (lf 3359035) (lf 8560199070791429079082) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764803079) (lf 3309933) (lf 4764803079) (lf 4764803079)) (node (lf 56628540137479) (lf 13691453464) (lf 56628540137479) (lf 56628540137479)) (node (lf 2007261) (lf 1004393985495842824) (lf 2007261) (lf 2007261)) (node (lf 9298276040563618513076) (lf 945857085945036808) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9731956875) (lf 810737553593761820) (lf 9731956875) (lf 9731956875)) (node (lf 133603213631667) (lf 138546786959400) (lf 133603213631667) (lf 133603213631667)) (node (lf 139103322218715) (lf 909817291058266148) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020102025499227553884) (lf 990873289130475540) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 5838675991) (lf 112163273752630) (lf 5838675991) (lf 5838675991)) (node (lf 12550824091) (lf 11677466670) (lf 12550824091) (lf 12550824091)) (node (lf 7315693605) (lf 1004423675128807474) (lf 7315693605) (lf 7315693605)) (node (lf 3326217) (lf 828755801064947750) (lf 3326217) (lf 3326217))) (node (node (lf 270351) (lf 1135026965952036954) (lf 270351) (lf 270351)) (node (lf 8486466157489704943750) (lf 16913105020) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314358828) (lf 1044950575089516626) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3227973) (lf 945853785531105330) (lf 3227973) (lf 3227973)))) (node (node (node (lf 22541666164741) (lf 3375481) (lf 22541666164741) (lf 22541666164741)) (node (lf 1400875) (lf 85764860084252) (lf 1400875) (lf 1400875)) (node (lf 16577650899) (lf 1044909887320743944) (lf 16577650899) (lf 16577650899)) (node (lf 16577781943) (lf 8560280116893024223240) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187977) (lf 1134992876326117404) (lf 1187977) (lf 1187977)) (node (lf 134702591025331) (lf 16643981352) (lf 134702591025331) (lf 134702591025331)) (node (lf 139103053652125) (lf 1099000915631702052) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105595) (lf 7231889378995314442276) (lf 2105595) (lf 2105595))) (node (node (lf 1261025489527685128) (lf 113260637044800) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 138550948823196) (lf 981896881033134132) (lf 138550948823196) (lf 138550948823196)) (node (lf 7449927751) (lf 12348915807) (lf 7449927751) (lf 7449927751)) (node (lf 3440927) (lf 1098979475289178150) (lf 3440927) (lf 3440927))) (node (node (lf 1826971) (lf 1008885487810969616) (lf 1826971) (lf 1826971)) (node (lf 8634058123378647646346) (lf 131956428636256) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040714415) (lf 1099005867393450088) (lf 16040714415) (lf 16040714415)) (node (lf 3178833) (lf 127555697737832) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 1044942872938086468) (lf 155653)) (node (lf 8191210140627507527822) (lf 918833289694183440) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120960038027460) (lf 138555109113976) (lf 120960038027460) (lf 120960038027460)) (node (lf 7584211049) (lf 6272559592575707807752) (lf 7584211049) (lf 7584211049))) (node (node (lf 9740061028098951421958) (lf 3539321) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 90068884532267570048622626) (lf 10469343260) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 9076798001593970114710) (lf 1098983321566609416) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621122665) (lf 6125057704176870785044) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3422724115) (lf 13691543592) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573461) (lf 123158993305640) (lf 134702322573461) (lf 134702322573461)) (node (lf 778319) (lf 101166210342950) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 765702103854563364) (lf 2056439) (lf 2056439))) (node (node (lf 12416393367) (lf 123156241842240) (lf 12416393367) (lf 12416393367)) (node (lf 532543) (lf 8265123228703135580212) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 891820484734795844) (lf 15638257863) (lf 15638257863)) (node (lf 3195173) (lf 9002902911963730853926) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597575) (lf 3195229) (lf 1099005860212736104) (lf 1597575)) (node (lf 15100813457) (lf 981896878617214992) (lf 15100813457) (lf 15100813457)) (node (lf 6510206993) (lf 1135030265090900064) (lf 6510206993) (lf 6510206993)) (node (lf 16846332147) (lf 7453223270889304653832) (lf 16846332147) (lf 16846332147))) (node (node (lf 9814001136677396004875) (lf 107212852977692) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 11142328850567594852366) (lf 117658213859356) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 50033349713947) (lf 1004410478975811604) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712016057) (lf 8560054943508725055508) (lf 16712016057) (lf 16712016057))) (node (node (lf 15944596496389) (lf 117658683621420) (lf 15944596496389) (lf 15944596496389)) (node (lf 101717107859607) (lf 524332) (lf 101717107859607) (lf 101717107859607)) (node (lf 942183) (lf 1099000915765919782) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 7305793448880598712356) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361555) (lf 15033983072) (lf 10537361555) (lf 10537361555)) (node (lf 1614019) (lf 123157785346106) (lf 1614019) (lf 1614019)) (node (lf 136905372803303) (lf 1098986069003329604) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408175) (lf 101166479147050) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11074084997) (lf 3309923) (lf 11074084997) (lf 11074084997)) (node (lf 88255274414894044026257412) (lf 112160386940952) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16309248211) (lf 122606687084582) (lf 16309248211) (lf 16309248211)) (node (lf 16712114419) (lf 7453250292487068925960) (lf 16712114419) (lf 16712114419))) (node (node (lf 13758603397) (lf 13087473688) (lf 13758603397) (lf 13758603397)) (node (lf 1466419) (lf 95660598984744) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 1004396186398179364) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 9002893894868871446548) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537345173) (lf 819754099167117364) (lf 10537345173) (lf 10537345173)) (node (lf 101717040857240) (lf 123158993305644) (lf 101717040857240) (lf 101717040857240)) (node (lf 1925283) (lf 122606955888682) (lf 1925283) (lf 1925283)) (node (lf 3252619) (lf 9002920925262728740900) (lf 3252619) (lf 3252619))) (node (node (lf 1279072873855819802) (lf 1008919577168183374) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 12027736550504854511682) (lf 963883575726948416) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943787) (lf 990902975072010314) (lf 16040943787) (lf 16040943787)) (node (lf 3522875) (lf 1044928579286925354) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208302727) (lf 3441009) (lf 11208302727) (lf 11208302727)) (node (lf 819750800901554310) (lf 131951596797976) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16443482309) (lf 122607895642120) (lf 16443482309) (lf 16443482309)) (node (lf 8121147447) (lf 8560172030501967134728) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706443) (lf 107212853215260) (lf 13892706443) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 981883680853491752) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733389981) (lf 990896932388569124) (lf 121510733389981) (lf 121510733389981)) (node (lf 1153060609606975708) (lf 6272640672762163413028) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14429659287) (lf 1135007172595253302) (lf 14429659287) (lf 14429659287)) (node (lf 102816351084699) (lf 1008918478394753070) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638241477) (lf 1098983324385181746) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 765703203366191142) (lf 3277077) (lf 3277077))) (node (node (lf 778267) (lf 1135039060579942512) (lf 778267) (lf 778267)) (node (lf 12175328513094792527882) (lf 136353267253326) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449960495) (lf 1098993765584724050) (lf 7449960495) (lf 7449960495)) (node (lf 3211591) (lf 990899682509815876) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286727) (lf 3277139) (lf 990900776921169990) (lf 286727)) (node (lf 6509830173) (lf 100065222246416) (lf 6509830173) (lf 6509830173)) (node (lf 5302214671) (lf 1080977173957705806) (lf 5302214671) (lf 5302214671)) (node (lf 8657969257) (lf 7305577260705321746440) (lf 8657969257) (lf 8657969257))) (node (node (lf 684626317392527492) (lf 3391869) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102816082649227) (lf 95667980976156) (lf 102816082649227) (lf 102816082649227)) (node (lf 16711950551) (lf 738671709124853780) (lf 16711950551) (lf 16711950551)) (node (lf 1693423836756623464) (lf 7453223277486374420500) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 10134659219) (lf 95668450738220) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 981897974504865832) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827023) (lf 882796792805621798) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 7305712384087305895972) (lf 2023663) (lf 2023663))) (node (node (lf 10268876937) (lf 136352529055808) (lf 10268876937) (lf 10268876937)) (node (lf 1564859) (lf 113261912113206) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 945863686705791044) (lf 16577781959) (lf 16577781959)) (node (lf 3326245) (lf 8560280133385698639910) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335443) (lf 3342685) (lf 1335443) (lf 1335443)) (node (lf 352291) (lf 6641530511643681980440) (lf 352291) (lf 352291)) (node (lf 184724396556304) (lf 9150548944137946316878) (lf 184724396556304) (lf 184724396556304)) (node (lf 16309182643) (lf 9002749773083725561864) (lf 16309182643) (lf 16309182643))) (node (node (lf 1663115) (lf 13087408144) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 136349911810076) (lf 16040452267) (lf 16040452267)) (node (lf 104576584825607806998102042) (lf 990873288258060308) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389615723) (lf 801722104780570644) (lf 8389615723) (lf 8389615723))) (node (node (lf 10182728842672787832836) (lf 136350381572140) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135801968418983) (lf 136347495432236) (lf 135801968418983) (lf 135801968418983)) (node (lf 106994141370981130044981282) (lf 882810541734133802) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969217) (lf 882795694166409252) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550627475) (lf 16107724912) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 13825065024) (lf 1613893) (lf 1613893)) (node (lf 131957033582820) (lf 945864779774967878) (lf 131957033582820) (lf 131957033582820)) (node (lf 3277107) (lf 882798992701292586) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1613957) (lf 3260777) (lf 1613957) (lf 1613957)) (node (lf 1026919682161262724) (lf 918833290231054360) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1728709) (lf 122609103093823) (lf 1728709) (lf 1728709)) (node (lf 16980582645) (lf 9002776794681489833992) (lf 16980582645) (lf 16980582645))) (node (node (lf 112160656146564) (lf 963877532842246168) (lf 112160656146564) (lf 112160656146564)) (node (lf 92487031319405306755432466) (lf 360488) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 68725987057693) (lf 122607895871524) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732084829) (lf 9002902902068126203924) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10537312389) (lf 981883685752750132) (lf 10537312389) (lf 10537312389)) (node (lf 136351858475160) (lf 981897974504865836) (lf 136351858475160) (lf 136351858475160)) (node (lf 1876069) (lf 122607895986226) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 8560280132286187012132) (lf 3318163) (lf 3318163))) (node (node (lf 1319069) (lf 1117010368419266646) (lf 1319069) (lf 1319069)) (node (lf 127008023109831) (lf 1117024657037197376) (lf 127008023109831) (lf 127008023109831)) (node (lf 1126030764498567338) (lf 111063493083210) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3440961) (lf 1098979476094484530) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208417415) (lf 3539313) (lf 11208417415) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 1008918476918358040) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1761367) (lf 1004411577682149384) (lf 1761367) (lf 1761367)) (node (lf 16712130803) (lf 891787500258377736) (lf 16712130803) (lf 16712130803))) (node (node (lf 1187857) (lf 927848736091652124) (lf 1187857) (lf 1187857)) (node (lf 64324987412501) (lf 13690732584) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101304989) (lf 1044957720103157796) (lf 15101304989) (lf 15101304989)) (node (lf 1007735) (lf 7305658340891777351716) (lf 1007735) (lf 1007735))) (node (node (lf 14429642887) (lf 112162669617210) (lf 14429642887) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 113261777895476) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15369543845) (lf 122608835559494) (lf 15369543845) (lf 15369543845)) (node (lf 3408153) (lf 9002812839971183280166) (lf 3408153) (lf 3408153))) (node (node (lf 1319063) (lf 9297843639466133225488) (lf 1319063) (lf 1319063)) (node (lf 129206509478091) (lf 131955757547606) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194343) (lf 120953527591004) (lf 16175194343) (lf 16175194343)) (node (lf 3342663) (lf 108864000065606) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 990902975944425546) (lf 1106053)) (node (lf 4362346513) (lf 13691387920) (lf 4362346513) (lf 4362346513)) (node (lf 131405532717255) (lf 1008923977966157910) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663541480) (lf 666607518889443336) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 83572548509830) (lf 3506557) (lf 83572548509830) (lf 83572548509830)) (node (lf 1053944578863022218) (lf 8264952078723155656732) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16711950489) (lf 860280997248581652) (lf 16711950489) (lf 16711950489)) (node (lf 136905775456441) (lf 6272640663966070390804) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013723795) (lf 107214597963820) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 112161863352364) (lf 134702322458773) (lf 134702322458773)) (node (lf 12987084341976450695200) (lf 945860936248999974) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958079) (lf 882806693040783396) (lf 1958079) (lf 1958079))) (node (node (lf 12416393353) (lf 13825761358) (lf 12416393353) (lf 12416393353)) (node (lf 175930450911294) (lf 138550679928886) (lf 175930450911294) (lf 175930450911294)) (node (lf 66527500754985) (lf 1004423676336767044) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457321) (lf 7231925411090868355114) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1409359877) (lf 3440993) (lf 1409359877) (lf 1409359877)) (node (lf 1400995) (lf 8043483061248158040088) (lf 1400995) (lf 1400995)) (node (lf 1728595) (lf 8855446079352376918102) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 7305658325498614562824) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13624369291) (lf 1135014318145765392) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 981896879422521372) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003407855819) (lf 105013293449236) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599027) (lf 909828289731313684) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182836931263069331460) (lf 13087653934) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9076653869361651925158) (lf 14630469676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876163) (lf 1004411579963850794) (lf 1876163) (lf 1876163)) (node (lf 17249050849) (lf 8117459195324550135844) (lf 17249050849) (lf 17249050849))) (node (node (lf 14698373275) (lf 113263389204558) (lf 14698373275) (lf 14698373275)) (node (lf 1459221259480481796) (lf 16107044928) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925227) (lf 1044957722384859206) (lf 1925227) (lf 1925227)) (node (lf 3359031) (lf 8560181056392919564330) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1006706695) (lf 3195245) (lf 1006706695) (lf 1006706695)) (node (lf 30239321546759) (lf 100065759117336) (lf 30239321546759) (lf 30239321546759)) (node (lf 16443400389) (lf 1004384089891045384) (lf 16443400389) (lf 16443400389)) (node (lf 16712114357) (lf 882806691161735176) (lf 16712114357) (lf 16712114357))) (node (node (lf 5301723147) (lf 89620667007004) (lf 5301723147) (lf 5301723147)) (node (lf 133602945179827) (lf 123151745122344) (lf 133602945179827) (lf 133602945179827)) (node (lf 1567320846489067548) (lf 891817740586237988) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 68727329366109) (lf 8117513229723985657876) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237015) (lf 100066497396790) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909018) (lf 1117015860944044076) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7047258149) (lf 1004411580500721714) (lf 7047258149) (lf 7047258149)) (node (lf 3227913) (lf 9003056033251550101540) (lf 3227913) (lf 3227913))) (node (node (lf 1810589) (lf 1008926176385433690) (lf 1810589) (lf 1810589)) (node (lf 963883583311200390) (lf 15034056800) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429734148749317144620) (lf 1099000918181838922) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3547567) (lf 891810590002561074) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3309941) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 9298140881439586730008) (lf 57727112224777) (lf 57727112224777)) (node (lf 12618104422856248672278) (lf 1004418174752014344) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880279) (lf 9002920909869565952008) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187983) (lf 1008913529384468508) (lf 1187983) (lf 1187983)) (node (lf 12416622771) (lf 14630469672) (lf 12416622771) (lf 12416622771)) (node (lf 16980353229) (lf 122606553235492) (lf 16980353229) (lf 16980353229)) (node (lf 974943) (lf 747687705345048612) (lf 974943) (lf 974943))) (node (node (lf 18143619751945) (lf 1335360) (lf 18143619751945) (lf 18143619751945)) (node (lf 16980025501) (lf 136351522422836) (lf 16980025501) (lf 16980025501)) (node (lf 7986815079) (lf 122610311954524) (lf 7986815079) (lf 7986815079)) (node (lf 3490077) (lf 990893084232089638) (lf 3490077) (lf 3490077))) (node (node (lf 1269911) (lf 8264843985735028801552) (lf 1269911) (lf 1269911)) (node (lf 120410416439435) (lf 131956025983066) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943791) (lf 127558314983528) (lf 16040943791) (lf 16040943791)) (node (lf 3260747) (lf 115461069832274) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1044950569519480914) (lf 1597573)) (node (lf 10805813393) (lf 123154966773776) (lf 10805813393) (lf 10805813393)) (node (lf 1071978770998050958) (lf 1080983771027472474) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986896979) (lf 6567779555349635563528) (lf 7986896979) (lf 7986896979))) (node (node (lf 5033287691) (lf 3408255) (lf 5033287691) (lf 5033287691)) (node (lf 164933992292394) (lf 112160655540252) (lf 164933992292394) (lf 164933992292394)) (node (lf 67626206978131) (lf 105015709696020) (lf 67626206978131) (lf 67626206978131)) (node (lf 16712114361) (lf 9002758786880050085908) (lf 16712114361) (lf 16712114361))) (node (node (lf 14161436819) (lf 1335340) (lf 14161436819) (lf 14161436819)) (node (lf 11437512784544503578646) (lf 1008905279020367916) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 843877) (lf 105014501408806) (lf 843877) (lf 843877)) (node (lf 8658067577) (lf 990893084097871908) (lf 8658067577) (lf 8658067577))) (node (node (lf 3959660571) (lf 14631329882) (lf 3959660571) (lf 3959660571)) (node (lf 565315) (lf 12482773050) (lf 565315) (lf 565315)) (node (lf 13282160193960349040680) (lf 107764958199876) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326251) (lf 891813892698193962) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 24741763391493) (lf 10200875032) (lf 24741763391493) (lf 24741763391493)) (node (lf 12470512451469747699730) (lf 9298240000213807661152) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724918087124272316468) (lf 6567806576947399835656) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13758603403) (lf 783715955561054232) (lf 13758603403) (lf 13758603403)) (node (lf 16107552912) (lf 9298086840443081441308) (lf 16107552912) (lf 16107552912)) (node (lf 8191345281055680184474) (lf 1098959680724262932) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 101165002752020) (lf 16846315739) (lf 16846315739))) (node (node (lf 99516339626131) (lf 1008901984982138926) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107974297) (lf 16912449580) (lf 101717107974297) (lf 101717107974297)) (node (lf 1892547) (lf 1004423674591936554) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 7748542328248197529636) (lf 3162371) (lf 3162371))) (node (node (lf 51129505521685) (lf 131955086876784) (lf 51129505521685) (lf 51129505521685)) (node (lf 1026932878448541828) (lf 119860458373184) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449960523) (lf 1098987168514957382) (lf 7449960523) (lf 7449960523)) (node (lf 3391803) (lf 909820590465564714) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617368583) (lf 3342701) (lf 2617368583) (lf 2617368583)) (node (lf 88859811084653856798556166) (lf 113259898847256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1810581) (lf 860280996443275272) (lf 1810581) (lf 1810581)) (node (lf 2023543) (lf 990893082218823688) (lf 2023543) (lf 2023543))) (node (node (lf 9731956871) (lf 819744752848519196) (lf 9731956871) (lf 9731956871)) (node (lf 6863008549520194945170) (lf 11677319208) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14832853197) (lf 1004413778584485924) (lf 14832853197) (lf 14832853197)) (node (lf 16980599029) (lf 9003001981259928535060) (lf 16980599029) (lf 16980599029))) (node (node (lf 5838921751) (lf 981884785264377910) (lf 5838921751) (lf 5838921751)) (node (lf 16845856947) (lf 13691633710) (lf 16845856947) (lf 16845856947)) (node (lf 7852564549) (lf 1044940128856637490) (lf 7852564549) (lf 7852564549)) (node (lf 3457291) (lf 7231889380094826070054) (lf 3457291) (lf 3457291))) (node (node (lf 516129) (lf 1080987066810892384) (lf 516129) (lf 516129)) (node (lf 1663051) (lf 117661569302606) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1044950569250971730) (lf 1957999) (lf 1957999)) (node (lf 3260741) (lf 1044932977333436466) (lf 3260741) (lf 3260741)))) (node (node (node (lf 22541666230281) (lf 3408249) (lf 22541666230281) (lf 22541666230281)) (node (lf 32438747504683) (lf 85766202261532) (lf 32438747504683) (lf 32438747504683)) (node (lf 16577650887) (lf 1044957718224109576) (lf 16577650887) (lf 16577650887)) (node (lf 16577650871) (lf 990866692060708872) (lf 16577650871) (lf 16577650871))) (node (node (lf 1319057) (lf 1135014318951071772) (lf 1319057) (lf 1319057)) (node (lf 12148170917) (lf 16912449576) (lf 12148170917) (lf 12148170917)) (node (lf 1826911) (lf 860280998456541222) (lf 1826911) (lf 1826911)) (node (lf 2105591) (lf 7305676355290286866468) (lf 2105591) (lf 2105591))) (node (node (lf 1261025489527668744) (lf 113262784528448) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 16912957596) (lf 1008918478797406260) (lf 16912957596) (lf 16912957596)) (node (lf 7986798663) (lf 14966784108) (lf 7986798663) (lf 7986798663)) (node (lf 3473695) (lf 8560172046994641551398) (lf 3473695) (lf 3473695))) (node (node (lf 1237135) (lf 9664036880) (lf 1237135) (lf 1237135)) (node (lf 8634058124478159274122) (lf 136354475212896) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855513644349823500462) (lf 134153237332076) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3211601) (lf 1099005864776204392) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 548869) (lf 3162451) (lf 1098986069003436100) (lf 548869)) (node (lf 2214830105) (lf 7600869285471334072336) (lf 2214830105) (lf 2214830105)) (node (lf 1695823) (lf 963883583645859918) (lf 1695823) (lf 1695823)) (node (lf 70926084186217) (lf 6567707497755597504520) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9740061028098951421956) (lf 3187075) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 90068884478223274941366282) (lf 112160655376412) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1843415) (lf 1098953083654496264) (lf 1843415) (lf 1843415)) (node (lf 13872528070710259515496) (lf 828752501322055700) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5570207763) (lf 113260637044776) (lf 5570207763) (lf 5570207763)) (node (lf 12416622757) (lf 131955086458920) (lf 12416622757) (lf 12416622757)) (node (lf 1843423) (lf 105015709843494) (lf 1843423) (lf 1843423)) (node (lf 2056431) (lf 9002776810074652622884) (lf 2056431) (lf 2056431))) (node (node (lf 101715631349909) (lf 123158389325888) (lf 101715631349909) (lf 101715631349909)) (node (lf 516155) (lf 8855446060660679245876) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 1004411581708681284) (lf 15638257831) (lf 15638257831)) (node (lf 3227941) (lf 8560199068592405823526) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204363) (lf 3244381) (lf 1204363) (lf 1204363)) (node (lf 1008894837687255184) (lf 7896134284241535614992) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 7583948817) (lf 1117024662674407536) (lf 7583948817) (lf 7583948817)) (node (lf 16443662515) (lf 8117306057544056471560) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171595) (lf 89619861667856) (lf 1171595) (lf 1171595)) (node (lf 11142328850567594819598) (lf 119857237147676) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 67626072694811) (lf 1004411578487455764) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445854497302812360888) (lf 9002776801278559600660) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 29139004497941) (lf 117660831105068) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669479) (lf 13690732588) (lf 135802102669479) (lf 135802102669479)) (node (lf 843843) (lf 860285396771553322) (lf 843843) (lf 843843)) (node (lf 8658034785) (lf 7453367401470543560740) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537361547) (lf 16107044899) (lf 10537361547) (lf 10537361547)) (node (lf 1630403) (lf 131953878499386) (lf 1630403) (lf 1630403)) (node (lf 136905372803301) (lf 1099000917779185732) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440943) (lf 1098979475557613610) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13221568645) (lf 3342691) (lf 13221568645) (lf 13221568645)) (node (lf 98967120789636) (lf 981868287690637336) (lf 98967120789636) (lf 98967120789636)) (node (lf 14698569875) (lf 12819300447) (lf 14698569875) (lf 14698569875)) (node (lf 136905641320629) (lf 8117333079141820743688) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 85771571773572) (lf 112161126023192) (lf 85771571773572) (lf 85771571773572)) (node (lf 32439284441139) (lf 98959536521256) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725987057755) (lf 860285396368900132) (lf 68725987057755) (lf 68725987057755)) (node (lf 9298289549712696230074) (lf 8117459186528457113620) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10268876933) (lf 98966985769012) (lf 10268876933) (lf 10268876933)) (node (lf 136351858475188) (lf 131955086458924) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990851) (lf 1098983323848310826) (lf 1990851) (lf 1990851)) (node (lf 3260675) (lf 8117513238520078680100) (lf 3260675) (lf 3260675))) (node (node (lf 10537361557) (lf 1080977171206242382) (lf 10537361557) (lf 10537361557)) (node (lf 12027664488512300269574) (lf 1117005965339246656) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846250187) (lf 1004423676739420234) (lf 16846250187) (lf 16846250187)) (node (lf 3350935) (lf 9003056036550084984874) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3457393) (lf 13355786375) (lf 13355786375)) (node (lf 1035927981531652258) (lf 136349643374616) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14832672917) (lf 882810539452432392) (lf 14832672917) (lf 14832672917)) (node (lf 7986896983) (lf 882780301003620360) (lf 7986896983) (lf 7986896983))) (node (node (lf 11745222791) (lf 10940022812) (lf 11745222791) (lf 11745222791)) (node (lf 1482805) (lf 12214255656) (lf 1482805) (lf 1482805)) (node (lf 139103053766813) (lf 990882084351082532) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056891) (lf 6567788577942053109796) (lf 1056891) (lf 1056891))) (node (node (lf 12282159251) (lf 1135014320695902262) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 12080119860) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638241445) (lf 1099000916571226162) (lf 15638241445) (lf 15638241445)) (node (lf 3293461) (lf 9002776811174164250662) (lf 3293461) (lf 3293461))) (node (node (lf 778255) (lf 1135043458626453624) (lf 778255) (lf 778255)) (node (lf 12175328519691862294538) (lf 138552290541646) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449731119) (lf 1099000918718709842) (lf 7449731119) (lf 7449731119)) (node (lf 3227975) (lf 1044942878038360132) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3293523) (lf 1044943972449714246) (lf 155659)) (node (lf 2214797329) (lf 102264245534736) (lf 2214797329) (lf 2214797329)) (node (lf 7449731143) (lf 1117005970976735310) (lf 7449731143) (lf 7449731143)) (node (lf 13577380161132323242088) (lf 7453151213295266594824) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 684626317392527492) (lf 3416479) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 837765199679471754) (lf 918829991964557340) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 2040033) (lf 1004392886789505044) (lf 2040033) (lf 2040033)) (node (lf 1693423836756607080) (lf 8117306064141126238228) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 10403094675) (lf 98966985670700) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025317) (lf 1008919572671741992) (lf 134702591025317) (lf 134702591025317)) (node (lf 1843297) (lf 1004410480183771174) (lf 1843297) (lf 1843297)) (node (lf 2023647) (lf 7453286336677250744356) (lf 2023647) (lf 2023647))) (node (node (lf 12416393365) (lf 138551552344128) (lf 12416393365) (lf 12416393365)) (node (lf 1564855) (lf 117659958689846) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 945863680263340100) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 9003001991155533185062) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 417827) (lf 702645109048705048) (lf 417827) (lf 417827)) (node (lf 184725470298128) (lf 8265123242996786741326) (lf 184725470298128) (lf 184725470298128)) (node (lf 2007157) (lf 6272640657369000624136) (lf 2007157) (lf 2007157))) (node (node (lf 11476787339) (lf 927831143100301328) (lf 11476787339) (lf 11476787339)) (node (lf 11745419407) (lf 138548935098396) (lf 11745419407) (lf 11745419407)) (node (lf 121510733439179) (lf 1004423673115541524) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 9002812830075578630164) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182836931263069331474) (lf 136352529055788) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 135801968418967) (lf 1671212) (lf 135801968418967) (lf 135801968418967)) (node (lf 1892581) (lf 882798991828877354) (lf 1892581) (lf 1892581)) (node (lf 8657838145) (lf 9002893903664964468772) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698111123) (lf 16644595832) (lf 14698111123) (lf 14698111123)) (node (lf 178127595151426) (lf 14362001472) (lf 178127595151426) (lf 178127595151426)) (node (lf 136355080093924) (lf 1004418178912763974) (lf 136355080093924) (lf 136355080093924)) (node (lf 3309875) (lf 9002893906963499352106) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11074183301) (lf 3309929) (lf 11074183301) (lf 11074183301)) (node (lf 1026919682161262724) (lf 8043591147639215128600) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 2007251) (lf 127558314950719) (lf 2007251) (lf 2007251)) (node (lf 139104933028021) (lf 828760197098258440) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 112160656195716) (lf 981891931351760920) (lf 112160656195716) (lf 112160656195716)) (node (lf 92487031319406406267060242) (lf 13690568744) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1567320846489067610) (lf 882810541331480612) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 70926889558125) (lf 8117477200926966628372) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12147990677) (lf 1008905283517022260) (lf 12147990677) (lf 12147990677)) (node (lf 136351858458776) (lf 1008919572671741996) (lf 136351858458776) (lf 136351858458776)) (node (lf 7315726437) (lf 882810542271004722) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 990882085223497764) (lf 3326211) (lf 3326211))) (node (node (lf 14832378013) (lf 1135024762163740739) (lf 14832378013) (lf 14832378013)) (node (lf 118211393151111) (lf 13826097230) (lf 118211393151111) (lf 118211393151111)) (node (lf 68726792478765) (lf 111057922941002) (lf 68726792478765) (lf 68726792478765)) (node (lf 3473729) (lf 882803390747803698) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355901063) (lf 3178869) (lf 13355901063) (lf 13355901063)) (node (lf 22542605918217) (lf 1135019266484961304) (lf 22542605918217) (lf 22542605918217)) (node (lf 65426781003847) (lf 909801897895477256) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130791) (lf 8117477194329896861704) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140973577) (lf 963877533110681628) (lf 1140973577) (lf 1140973577)) (node (lf 64324987297813) (lf 1671208) (lf 64324987297813) (lf 64324987297813)) (node (lf 139103322218701) (lf 90167201751076) (lf 139103322218701) (lf 139103322218701)) (node (lf 1007727) (lf 7453232293481722200100) (lf 1007727) (lf 1007727))) (node (node (lf 14429905047) (lf 1008908582051905594) (lf 14429905047) (lf 14429905047)) (node (lf 12550840477) (lf 119858847760436) (lf 12550840477) (lf 12550840477)) (node (lf 1099005867796758692) (lf 122609103994954) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3424537) (lf 882806693175001126) (lf 3424537) (lf 3424537))) (node (node (lf 1319055) (lf 702640711002193936) (lf 1319055) (lf 1319055)) (node (lf 113813212455051) (lf 136353804124246) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194319) (lf 122610311331932) (lf 16175194319) (lf 16175194319)) (node (lf 3162443) (lf 111063023321162) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138821) (lf 3539287) (lf 1044946171472969802) (lf 1138821)) (node (lf 6509830161) (lf 113259361976336) (lf 6509830161) (lf 6509830161)) (node (lf 113813078204559) (lf 1080981572004216918) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 9002677715489687502856) (lf 1990771) (lf 1990771))) (node (node (lf 83572548509828) (lf 3539325) (lf 83572548509828) (lf 83572548509828)) (node (lf 8633913991695749628042) (lf 100066027552796) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 136354475983000) (lf 1004396185324437524) (lf 136354475983000) (lf 136354475983000)) (node (lf 16712130745) (lf 828753600833699860) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161207443) (lf 102265520603180) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 1008901980485435436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 17248821469) (lf 1004418176765280294) (lf 17248821469) (lf 17248821469)) (node (lf 1827007) (lf 891813892295540772) (lf 1827007) (lf 1827007))) (node (node (lf 6789122479188201341064) (lf 13826023502) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1441222253865320480) (lf 8043744286519220420662) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 66527500738601) (lf 1044942878508122180) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522857) (lf 8560090984400371990570) (lf 3522857) (lf 3522857)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (node (lf 1466531) (lf 8264843990133075312664) (lf 1466531) (lf 1466531)) (node (lf 63228026216531) (lf 9298167937122211463254) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528306044981) (lf 7453232278088559411208) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 13624500363) (lf 878287699444989976) (lf 13624500363) (lf 13624500363)) (node (lf 16174669969) (lf 1008918477186793500) (lf 16174669969) (lf 16174669969)) (node (lf 120410684874907) (lf 81371108990996) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599019) (lf 945857086750343188) (lf 16980599019) (lf 16980599019))) (node (node (lf 86321931657363) (lf 112161864310830) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925142) (lf 15033172012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876131) (lf 909832139498405930) (lf 1876131) (lf 1876131)) (node (lf 17249018097) (lf 8560181053094384680996) (lf 17249018097) (lf 17249018097))) (node (node (lf 8043618171440365453450) (lf 119860459233370) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1459221259480481796) (lf 16643981376) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449976939) (lf 108858899480639) (lf 7449976939) (lf 7449976939)) (node (lf 3424567) (lf 891806191956049962) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1543577607) (lf 3244397) (lf 1543577607) (lf 1543577607)) (node (lf 56628540153895) (lf 10201071640) (lf 56628540153895) (lf 56628540153895)) (node (lf 14161584277) (lf 738665112055087112) (lf 14161584277) (lf 14161584277)) (node (lf 16980549861) (lf 891813890416492552) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301723143) (lf 783715955829489692) (lf 5301723143) (lf 5301723143)) (node (lf 102816485367955) (lf 131948911886376) (lf 102816485367955) (lf 102816485367955)) (node (lf 15101305051) (lf 1004411579561197604) (lf 15101305051) (lf 15101305051)) (node (lf 14020102025499227619436) (lf 945837292856688660) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1677910035) (lf 107214598045750) (lf 1677910035) (lf 1677910035)) (node (lf 11585104751532957843482) (lf 1135030259721961516) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7852630117) (lf 1004413779524010034) (lf 7852630117) (lf 7852630117)) (node (lf 3260681) (lf 1098968476817391652) (lf 3260681) (lf 3260681))) (node (node (lf 270363) (lf 1080983768276009050) (lf 270363) (lf 270363)) (node (lf 1035941177349128326) (lf 16107798640) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429788193594314407980) (lf 990907373118521426) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3178821) (lf 9002902918560800620594) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13745036271623) (lf 3342709) (lf 13745036271623) (lf 13745036271623)) (node (lf 1333122667058085924) (lf 9150593950447406153752) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 12618104422856248573974) (lf 1004423672310235144) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577880247) (lf 8117513223126915891208) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956873) (lf 1080953531236483100) (lf 9731956873) (lf 9731956873)) (node (lf 101716973740197) (lf 15033172008) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832738461) (lf 1098983323445657636) (lf 14832738461) (lf 14832738461)) (node (lf 909407) (lf 9002758795676143108132) (lf 909407) (lf 909407))) (node (node (lf 1261025489527685140) (lf 1597504) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12483723420) (lf 927853685504589876) (lf 12483723420) (lf 12483723420)) (node (lf 7047274567) (lf 127556168122472) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 1044936279760633894) (lf 3522845) (lf 3522845))) (node (node (lf 1269903) (lf 9664004112) (lf 1269903) (lf 1269903)) (node (lf 8043708269824413548682) (lf 136354072559706) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911055) (lf 1099005865245966440) (lf 16040911055) (lf 16040911055)) (node (lf 3293515) (lf 1044956072177893468) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 1098993765584830546) (lf 1138823)) (node (lf 15100813469) (lf 131951059927056) (lf 15100813469) (lf 15100813469)) (node (lf 1071978770998018190) (lf 1135026966556016730) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8255332435) (lf 828752500516749320) (lf 8255332435) (lf 8255332435))) (node (node (lf 2885902347) (lf 3441023) (lf 2885902347) (lf 2885902347)) (node (lf 164933992292388) (lf 1008892084880932892) (lf 164933992292388) (lf 164933992292388)) (node (lf 51133398278171) (lf 122607895740436) (lf 51133398278171) (lf 51133398278171)) (node (lf 17249018089) (lf 828755799856988180) (lf 17249018089) (lf 17249018089))) (node (node (lf 7748434236364146507923) (lf 1597484) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503480342) (lf 12214255660) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 876645) (lf 122606687453222) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 1044936279626416164) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107144219) (lf 15033172003) (lf 6107144219) (lf 6107144219)) (node (lf 581699) (lf 13691732026) (lf 581699) (lf 581699)) (node (lf 13282196222757368004648) (lf 107759388057668) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3391789) (lf 909828291207708714) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630814725) (lf 3195235) (lf 4630814725) (lf 4630814725)) (node (lf 55528357437477) (lf 112160386908184) (lf 55528357437477) (lf 55528357437477)) (node (lf 12470512453668770955282) (lf 9298276037806919712880) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936101522781798452) (lf 828755799051681800) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10537279621) (lf 878301993096364056) (lf 10537279621) (lf 10537279621)) (node (lf 16107552912) (lf 8265105201110486532124) (lf 16107552912) (lf 16107552912)) (node (lf 9224371956933029675162) (lf 1099000914557960212) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 1098979474081218580) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537312403) (lf 1080959579020197934) (lf 10537312403) (lf 10537312403)) (node (lf 136901614297269) (lf 113263388508204) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892515) (lf 1044928579018416170) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 8117477209723059650596) (lf 3187075) (lf 3187075))) (node (node (lf 1279039888305635348) (lf 136353133650040) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1630279) (lf 123158993305664) (lf 1630279) (lf 1630279)) (node (lf 7449960491) (lf 1099000917913403462) (lf 7449960491) (lf 7449960491)) (node (lf 3440955) (lf 8117513241818613563434) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4765048839) (lf 3211631) (lf 4765048839) (lf 4765048839)) (node (lf 88859811120682653817520134) (lf 117657945423896) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 2007237) (lf 1004396184519131144) (lf 2007237) (lf 2007237)) (node (lf 8121147507) (lf 1044936277747367944) (lf 8121147507) (lf 8121147507))) (node (node (lf 11745239183) (lf 878301993364799516) (lf 11745239183) (lf 11745239183)) (node (lf 8929061901273753084066) (lf 112161863352360) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16980353243) (lf 945860936114782244) (lf 16980353243) (lf 16980353243)) (node (lf 16980599005) (lf 1044916484659019796) (lf 16980599005) (lf 16980599005))) (node (node (lf 10268893331) (lf 1008906383028650038) (lf 10268893331) (lf 10268893331)) (node (lf 12550758555) (lf 113261375242286) (lf 12550758555) (lf 12550758555)) (node (lf 7852564517) (lf 1044957721042681906) (lf 7852564517) (lf 7852564517)) (node (lf 3490065) (lf 7305676356389798494246) (lf 3490065) (lf 3490065))) (node (node (lf 778273) (lf 1117015865977405536) (lf 778273) (lf 778273)) (node (lf 58829979639883) (lf 119860592590926) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 1044957723190165586) (lf 7584211023) (lf 7584211023)) (node (lf 3293509) (lf 9003056040948131495986) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9739988966106397196292) (lf 3424633) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 25841543503883) (lf 10469310492) (lf 25841543503883) (lf 25841543503883)) (node (lf 14430036119) (lf 105012488142856) (lf 14430036119) (lf 14430036119)) (node (lf 9150697582724241866934) (lf 9003001974662858768392) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1204243) (lf 10939105320) (lf 1204243) (lf 1204243)) (node (lf 12148170901) (lf 113263388508200) (lf 12148170901) (lf 12148170901)) (node (lf 794719) (lf 1004396186532397094) (lf 794719) (lf 794719)) (node (lf 2105583) (lf 7453250307880231714852) (lf 2105583) (lf 2105583))) (node (node (lf 101715094462613) (lf 117660831105088) (lf 101715094462613) (lf 101715094462613)) (node (lf 138550948823196) (lf 1080976072835465268) (lf 138550948823196) (lf 138550948823196)) (node (lf 6912794663) (lf 134153237889140) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 882796793678037030) (lf 3490079) (lf 3490079))) (node (node (lf 1564823) (lf 112159850070032) (lf 1564823) (lf 1564823)) (node (lf 13758980293) (lf 138553498501216) (lf 13758980293) (lf 13758980293)) (node (lf 1974385) (lf 134148204101727) (lf 1974385) (lf 1974385)) (node (lf 3244369) (lf 134152767570028) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p30324 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x449a830c50920c144161199104848f08c412350d18e5e409a863c3a9218d43261d490c8a17f18b486850b9875242e283bc39d20ed42b61c390ac849308c412450b7875242fa850c39f214141ae1d2906aa067142485b44e789ce40ca81fc567207d0c36027830c856b0e4415a44218a1a1082147c235051d0a4e11a8292852308d414843bd874a0ef225dc50909750ff61d483fc87ef0ea41fb42f9846e0be220dc50d083510662868418883f143420f4335871e0cd219cc38f06710cee1c7833a86db0e341b6426b846609aa133c23304cd09b6119826c852b08d414a42dd846e0b72170c23705c111261d5844884cb08cc13243d9874e0f62242c50b09090cce1c78332866f0e3c19b42e5846e0b9216fc23705bd0b8e11b82e2852f08d414b43db874e0f6a1ebc3a707ad0f4e1d383d287ab0e9c1ea43f987520fe21fdc3a907f5130e28484c2897f142425f44bd8a1212f2260c509098140b61d4902c8a37141c28d512f874e44ba87ac23521e90c562b58314a1e708c4879507b871e41ea2ebc2330bad1dbe440876e84d31644134513f807a0eda89ec13321da0eda89dc53b0cb51e4e4408792a2731ee440ac83910291ede44087b6849b099413380150a5e093289bc63d226b0edc3ef8874a26704141da51318ece21d2897c0710b220f6a896c0e701c600c2895c01d0a6a092a894c53d004a4302893c4ff0e5e14523bbc7d50eed42d610c90b4a24b08840cb51238b0e16ba890c5ed0bd6152a88fc38f02c60cca88ec83510ff220443f511b8b0e16aa88cc06500860232875c56d21d5445e3d587d6a22b1bf438286e4876b0e7401e813121da0ed2889ca6700fa2882888c7332152440c2a550b589fe1cbc28a90b50731443e0248096a21b07ac0fa8196a2170114032808c8f3b1f1c3ce510983e608040cb5107803a0094046510580ca09aa881c58f0b161c62165c22f0595440610d8196a1531ccc85450ff909e1d664178758a1fb0ce40b1816b012543ee1d3858507ad43e6119858704cd43de06882a6a1eb172c05b82948bf3154c2cf45f58bf217d42a54c298aa60ed23a6cc1d1852131c6104625871a1894313836c85130e842e0874d045a028c144424f8462093a3efc82f0fbd43ce2b6805104991d9e4178766a1e3184c3088718848f012c12350ef846e058408a826b0a760b82127c04b049d43b63f087698f8e1da2875c051049543a629c853b0d8d439e29885330d8d40c62c8903090c722344478862a1af1c8481343978e460e5a18ac231062a435a1d9c39d0ab20eca872c7990f05438e3d58760a1c3033c3988718a1bf0e9c286850b07b5437634a86a10e3102c615a80b101d60fe286dc0a3050d1eae44387aaa1b32d142e88c24a1af013c12650d59ede09bc78a50d3a1a6157c2ad9006a1a73cb42ab8f2ea1a30474224431d87120c72867c039076601fc866c7530fb1409e1c29026a19700e41d94269846601c41588268a19302b41fb50c78356069c1fb50c58a1605a401881a50409430e3e487a391361e8a3b9c8330d6b223c3b940cf8d6e1ad42a540cb8196005c06750c1846609a285fc0ad07f140c61199030a17b158c34d85aaa177067c255441d8a1a03ac20e50b9815a0fea85bc6bd088a12fa85ac7d1106f20e441b50b38ace42c6025824aa15f0e2481350ad8d66068c1aa50ab871a1b0c854c5eb0e31429e284838d0d8a1c62852c2ed020a04ca851c555048542862bf805f0795427e1378241213b020484dc7850ea722243a950998d761c6284bc7330dc9425607680c8a12741f43c350918d721b92847c81111361daa42bc27504811d163ed86090e8a215c2ea508d8e7e1f5a1d7c39d075d422e36a863ea11316e42ea5087808203ec0645085837204ca1dbc39d076d420e1af8204a1030ecc2ec907f8fb641f643c885681f3073407c80c68e931d24439863ea0f719f40b78336a0f314dc29982fd06b20b8a3f7c7ef110e1f5a83bc55d007a0eda83ac107026541ce2af82ef048941c61d18619020e10fa837c13320db1e243b2c8610ec941ae02683bca0d3056c331817b0d1a419e3b88839110541961c481590cca0c7c34690638f6a226c43d50618d7212fa124c5670491025e05580c6812b025c00a80948bb71a4c34f87188baf161c192806d04d5147e2ed851f0bad417e087820502fe054a82ec40d0822402282dc5b90bb1416618983071d7d415e05582a90525412e0a98027021e03f4063410f821e0434102478fa0961e3a20ec5fb083941060038003208141560b1833d032d414e286841c8fd720bc3f5505185520af2827c8870fdd1f8e2b5816c8e7f1cfc3f1504d8fc6412e4438848a09316ec2dc8efe8f33221c3cc50478fca1fc2822c165040920363a4880ca087001c000884b8aee0f223a1c74310951eb63a487ac8fcb1d0c3f250418b720f92186c231061a091a3cdc56704951d361f2874d0f3540fe2b185651e5d1fde11882468e9b1d343fb503d9d120c2478a424b8462092a81dc8870f1d05b6118824e82d305a40b68030a07305ac0b38030a06f142407080dd0062111c25f84bd0b8e0fe281ac16102be00c2819c6b9035612fa818c07104d540be28483eb08390e661c2839885f30be408882e0a05b069c0d583fa848308a4120502b97aa10a450a502980d201b410243b1873a0ec2813c219072d) (ReplayFast.packedGroup 6 0x44e423b5237a46e0e3c683923989260d1291bc38f068e341a91ac18f06891f8e02287e2a4670e1c3588840a4631ed43e4522fa45e285e50b8be1084e287250bc4290846285a917ca1f17c610945fd522d807e48ae1d791a3048118a63158628a45308240e252278e76454a2fac6490cae17d284dc0832136090a912c0590072020c86683b0a39b06d436284bea1ef1c8487b40db81b6037401841a5834e069404580890061088e11187352399488e0ce86b106a94886335815d063d487e13e91b2a43b13340e2521b82b6198c23a52198f1a1dfa90bc561076d485681c803105a60cda909cc0108462f92908c4231555483e106819f0992456e8ad8514a41b0564332831ea1b34364610520b8b323fea904c16f090928e62638a38a40f084c0bd52058cc61a2208bc11b022e0812901c211072d48061c681a90409475614985f323a947fe2fd80eb083d47a60ae91e8a32f09f48cb51fd86ae47ec1cc5161843209f435981a322c20d5c8fdc7bd0f9547e686182a48b672ff4510842517c916c62d8852f0b6547de0ae866b03d21ee418e51f58276051c01851f38082031a8f8c05904bd47be2e482948db71abc36d51ed82220b7287bc51521ee1b628f5c44908d5427e1d583a90979057e0b0815f018a427a8f4c66b06390fc61f881b3098147961f591e48edb1db40df51e7835e08128f2c6fb0dfe478e26091e183ee414a3bbc7770389477e02480c6a3bb07dc26051db8e861f628ecc4c7224d46c610f91b0a3af1dbc3e68398a3ab172c82951d384160e5c3e88837099a449a8e8c225229f1cd48a751cf8ad6093a8e6c4ef0a35472e10f91c98e764522278c21f09e246c28e3c399038a47163ba87d0a387468c1db50c5817e43128e0c1a5034e00c28dfc15902f546f6102832b056919d633a87188c5318a438c51bb8bce0a928dcc59f236f1d0c3c251b58e1a0ad28d9c19d0d620d5a8d8c73b0a3541162859044a35f1c8c8d6c3990db646ae43087ca8287050c09b8030a353210c4098476a29b1cd48a6517b835645ea8d3c73509de454a8d2c24323471e343f051a183fa065a8cfc399229605ea8ced0390671466e36284c2a33319ac0ae84768eef1ddc44b519783461acc1ab51958c921b928c9c0c3070146460b18338a31f161c8c6c0652181462e0eb8356a2a31cec8a851898be218528c3c587218146160ca8094a307056c0bd5181835613028bfc59107b145f60cf84cb0d5e12aa8bdc3eb098145e684985d8a2ef0fac20e5175844a45ce274851aa2e30fac8b7c1b50d8a13028b6c20b22d71cb41cc516984321cbc1cc91678f9645963cf829aa29b13cc8a6516387320a7c3d087cea2c31cbc1cc515f808a05b28aec6570dc9456e3b981c4a2b3158c2d75157833a07128aac0ad019921b63e9886ca2a7089428d5151844a453e275851aa19f0114867476d8d6a1db28a6c21f0a35452e3b887d0a293075428d514780c602428a2c48707b1450e2f382a6a28320343ee51118d5e12a287ec861108d43de4308832a1df1f7c3be50db809e433e2b3816ca197210441850bb8e9e20c2031c06100c60812857c74b0ef942a60f48844a14b17bc20f50a38aba44da84fc0bd0061422e2f78614a10301143fb50738e42133428a50578466444281bc0db206d412e024904a98530e7484048a3871e43f2450c39d219d02c61d480b0913f00dc84f489d8aae422a44dc20901e5226601c8c28911f1adc854428981460a22446c38b21ed22260b190ee872f0e141cb4887873a432a440c5c121b521e628090ba90970e7c4254873807641ca434c229214520e639790ae81f3010407c482f807a429240fc23520ad0a961c582a4850b08b4142428b845a0a2a143c22d050d0fa61d083e8878b0e7c1e243cb873e0f2a18fc389063d097e115825e84bb08ac12e42a787160a9a1f2c3a107c90c6e1c4831a848708a4121424584520912167c22f059d0b3611782cc859308bc1644395870a0e521c9c38507251f5601e83b0887b0e8c21e43c7873e0f1a1e4c39f079110e61d1843888770e8c21d44ab8a0212aa3bcc7d50ef11f4e3ea87d28f8b1f543e247a98faa1ea23cbc7d50f2d07a641c81e88eeb20e43ba47c79072207a3afc8390ebd1dc641c877080271f1c009478d8f8e1e323adc7c70eb51ec63e387b08e9720bc3a5482b905e20aa401c82f1005203e417880e814b21a4052486790d2219a3d0c8690f411e5643487948f6722043d948139102204a430c88f1119206e447881a8f7b223c3de479f911e1e7a420c89b10811d3e44d874e9033226c40c4811913620423ddc89b0f751ed644d87b490bf2184439482990c220a2413c879104d1ffe43c87fe8fe721e43f945e9911217a23fec8890ff91e0644387808e7b221c39e4807910e201a37cc8a30df1211e44e86f8908b228437c4843913e1be2420c8990df117a642f85e88a5b210c296483f908214b241ec83f0a591e0641e852c8eff211c296477d908a14b20f4c77f03d11dee3be81e88ef31e040f4475d8ef607a23a7c77903d102963ae80a480271d3c009474b8e96004a3a3c74700251d063a080128e7b1cf40094355870e0d521abc38706ad12b628084ac8953140425444758a0611d2239c50308e511de281847687c70e841f143e787420f9a1f0c3a107c110fe1d1843e8a2b13fc28a51278432)) (q (ReplayFast.packedGroup 6 0x167a64cc7690261325633e9208988f00fc12244ab988e319c14b8c95193212aa64ad25709560b9c64a44ab8ac200fc8e18561007e12aa64eccdf0d1132666788c9905de359264acc95196a0ba46b04c958ac200fc1db87e10f1a328464a8299193932861748d27053233da623cc67052e0e341c78d4f194200ec17481051ad2495c6968c471b3a0a64122878b0ece04cc09881b902e2352c6d1830b06f619341a44d4b80760a5c6a7810505d2495c6968299048a186c91d4d4784161ca48e34d078416471a678c2eb05d232ea658c10b19e132762b0803f19220e3c122824105ce09c464e83470d3632c267bc561007e32441c783b70fc21e3412082711a960d1c34d8d5c99e3188c21f4ce59a162112255c3910486091425582b899bf1f4c4424ccf8802497a3bfc2cd0f621dfa663c88519171f4c1cc4c798e520e62633c297198e333c665838d18ce31e49208c8a98f3319c01e8105071a0e3c1bb8c7903721f843b4812d02e20d1263cc3b319e1319e1c682e706120c2c6458cf7020a00f430d8c7910ea1d9c09981b918ce0df263cc55d007a0e3431f86c906fa06e489e4c6799ee186c2ae803d05ce1b2489a863e80bb08ac04d805d0025314e24d843e98a30b9c92040a5814a1dea14bc29718a631e4628830119ed314614b8c5318a231e46678c6719e1321639e876098cf319c17f8c8a98cf498c66f861905ce319c43a863f0d920e3436a8d0719c931e6931838d071e47b416f8627071a0ddc0ea846a98cf1f7c83b4c5385fa48f2628c29718a215442ae8d972166333a628c29718a2154c6298cf7216637da629c559071a0e3c31382df060633c2628c2c5199e494c1818da2852f0a5c2b08c478ab6367214bc29724f9310600c802701910e0e2dd85d485bb007c06442c1876e41fc2ea429785ba0b0414b8c4101da00fc6298383188e3144177927298a3319c0768c9118e63212623cc9118e6318a1c1cc53007e498c1c6838f18a2311c6b883831afe189c18082de98a300fc9318c6718f231446ed8df707070bbc1c1824298f30e3c0ca86a50699314e0768c9101f6314c639c05924fd3106648826f188203ec6294c67871a0e3c6394c41992209bc63382ef1881319e07d8c6698e7189c17d82de98cf0e3c6318c8518f21a6c17d834698833244137803f24c612ac12280fb18820e0c63944aba4ae324413780fb25190b76160829724c60b146488c491b1a328401d82dd24fa351c1c1824304de319a1c1c619020e0e8c648822b07061e0c3c58789100e1d9c42f843d087e41d4098863d0c7e198c0ad86af0996067c103871d0d1a41a444180590f8e07a439e809d0955351e16292531b460bec6b44c6781f6319a16ec2e705de494a160c38d071e0bfc8f6429799220e341c78271058200fc14b91ed05ce0b7214bc2c1052e00fc1ce8c910af209c41c78d4718a6016444c87e10fb21d6c3c68743010621a42fc817105ce1a041a48c9c9a8f00fc648857904e20edc3ec8743253a167214bc2c1052e00fc648827105bb470c4344297858200fc648857904e20e341c7839105ce0bbc16e82df004e185c2a08627052e351c92c8241053237f292cc39d192208ac3c187810b7637f2160c2c5071a0e3c16082e723da494c1778ca08583498c6c683a3192215e4138822b071a0e3c1c882c105ba47b416f80271942185c2a0803b052e21a469687830f0216ec6ce42c1992209c4160886900760bfc65042c185824964633529d8bfe0e4407d82be85831e143a1878b0eb232442bc82710722016401b82c0a53715dc02d859d0102109c1e45299a126175268ec05b2515324638a87031922347294bc577252b18242ce529381024a4687f859ca51f1cfc1e4528d98ba0a6463f528b88120f22823c4092082411c82152898aee1672943d04707c94a16340834ca5071b54614528183a2033293fc039076e433404047eb8fd61df23f4c7490fd149f61c882b8a0cf419c0bb527b80b6020a93cc5410cb549de0b8924ea4eb00fc939d1c30485494e1c6838f1b46494c6a752718a7215c485b840707910b0604082c10b3949be01b82eb10d149b62dd878099233304648526b8b820f9291bc43d237320343f4506d8aaa46e44344d0b8a0a03640f44d01820a0ba4836474b8e961e2a660c38f072243e2648cd01192233042308d0a99fb156c122909320b5330667e9255198248dc17392698ac200fc8e18244a4cf15dc1e2525f895e42e2690c06707b1345605185c107cd33f692a8cfd1981341e0ea837c9a03495466082291a0e34846808cfd10e534066838d211a024954660855f1a2a00ec91b82e724771e2c3c4876710be48ea683d2370616341a92cc39124b148ee099863f0d92497a68ec391247533f692b8cfd0532347292fc1b9071a0df2680c61b24be340268ac107020a34549318d00a4cb1c748325263871a0e3c08ec11d0c5a0b92930c56520d5497e1c6838f0c2e1864172811d1a29497683e85d8a4b715ac125525981f60ae292bc38d072248fa92ac7150e060e44859923aa4a7189c16f5251871a0dda836c13120da21a2927c681069149362bb924b80b60f2a924c03b248f04c48368242a42f00fc90b524594a2293c2638a52a487217c3c4524183a20dda91fc0ab051d48f61c6838f05be0b74299801902d948ee30a82ba858303b42ff82c0a273) (ReplayFast.packedGroup 6 0xc346cd84591bd611346ef841307fe372c9228df48827142428690c91b96126c18ac50917a50c3618a830d1af10c566fd855d076e1f7442f86210c321f1418a8a4f0c790c560958dfb0c4218642ae83b70fae201c3e28107087a056c0908435062a0eb41ce8c4f0a0e198c23584c5082618d409385bd1b96129440e88fb14a7084c528c7270a2a447434648fb984a13e455b481d898a141c27e850d09ea13dc5608abd11f6084c3938515145a42ea2dec40124c5104e262812b0c3215741db87d7100e041c21e866302b61f7442f87e10ed2413c62784fd20ea18fc10386af0e3a1a340cf888310f61f1c0f4884110f2027420985bd07c91f163e28681025605c495347c5996637ec31086190aba0edc3ee885f0c7229445294621862a37ec2ae83b70fba217c3eb87ab0fc204ac627850b09fa14246ef83ab217e357c02e84511965017630d87690aba0e74176882f020a18fc31e8207033e188416682cb099612a40ac881d10421edc3e28779241a01748d943159bf615741db87dd10be1f843b487d70f560e740958c4f0a16142418a8ddf075642fc6af822f0c36112c6f5845119660bb441781050c7a081c0dd82cb250a133431f52858a0e142c27e85090a1a30cc617815d243628b4676c8130eb90c566fd855d076e1f5c4038619087e041c659831514a711746f54315825637ec2ae83b70fba217c30c8df50aba05c4283850b0daa18e4182c681092d04ae0958dcb1bea16e49428d9b14a637ac94e8ddf0936000c1828dfb0c3210fc007800507ce1fbc1d94305a53a377c5298deb0256372c24d92851b3637d40018cb11abe4aac6598305062a4abc67640038b72202c40687f30fba0f9c00183b2862b4aac18a8cb2a55f4aac65992851b36294c6f5929d1bbe04ac6e5849b1bea16e401f83b30fae413c40383e71962028c6af8d410c4e044469652aba50a366c5298deb253a377c0958dcb093637d42dc803d020e0ecc3eb87e1209e201c3b483e7196204b409880a31abe06e417392a11a814a766fa92851b36142c28483ab217e357c2288cb3007a04141d987e10ed204c417382ed05d24a746fd52a580ce437a951c0590e794a162268ddf08be37ec0958dcb1bea1c24380850908b237ac922c6e509361b545fc51c38b72126c1f04c998a1614348e14a918e921f72539cb7d152213245bd412b8a161424286812b1bbe29cc65981130892150463ec0ad07f929e664c87e094e7142c28483a90256377c85f8d5f020a143486480ad1bea0ffc1fe8d9b0a62156401e83b70fc21da409882e705d229e2095ca711a82142428690c9015a37d41ff83fd0b76366c29885410ab204ac6598107007a0edc3f087db0ed241f409882e7049e33b414c82ef1af217646fd869d0d92196a095c50d0a1243241ff80ad07fa366c6fa85590a8a1c4c3808615075204ac0c68a7318f929e61278cec94e7141c28691f500a648bc07688a094e3142428680b70b960ff2095c12b14a71174659845b1bf6112c6ef810708b2366c01e90770fc21da40988a4f85de33b4523c2e7048d28d600f80c6945b035406b873c93db217c31c412b8a0e14242868deb145a28d40958a7113da29e2095cdeb148e04ac6f585070a1228b451a8d790616293c5298df503a232cc8e78ced05320ba46a083591abd294e185837894a31b546fa4a4986b20de2523c507148e131c5244a478a12291a095c12b196637ac2838509145a074451a412b9bf637ac2838509145a28d40dc8d7914a20b9c17a83071abe33b4082861b0076157c09587610ece1eac43a82cb0c7a0c649424a519bd628b40908dfb149e0bbc1768ced1abe093c956856d08d5293e2838509248928b638487010dca28b46768a73239d28b69528cb314e600ec51681b906e64a8c5298df505d2156c6af862705c603fc09687650fba117c1db8d9a945b4a946598a731bd6141c28492ab1bf60bbc5288a4f099228b2956c50b0a124822955c64d254d4aa628585090a1a0f4c1ea8539003e0ff2953c50b0a0e125a952c46325471c2438086e4a5430d641bb529f899229aa898c26f244929ce5398d7894eb44c431f4a738e121c0418586e493db29bc061842513d928d651a929f14e6133453a529f8992132c53c4a539bd61c2438085070a12294452784c714a64574231845f089e32cc6cd8ddf049e041c1da8df50ab633b294ed1cf19d946ee06c91ba9833142c2848c13098e3062186c03f007a33b41868cb2a51b43b4096527394322fac2128bdca04f1cbc81391f981b2179c8fc52638a121434864525f818648ba92cc72d0729494e10c872f0d5e131c1cb91aba3561b6291ec1130891213642f884ca4770c841a252118ed204ca904c3ab217d47b61778242a387019c1ea51ad8e461abc8d642c18ab20b02310c6210d620b328bfc07122fd28e69088aa2946b28d451c8a36a1331ccc84c50e3820a186c176813121c60b328dcd1db0b391ce639c9152a36f0d4414a513580be0972703c2a9218137f66fe82eb05da380a6fece0705de38726fbc5ff0b59376e38384ba9b47203c3d74d9d8e1a18526cbc3590529363635c84ba9aff14e48604d718b960fea6aec54f252e46dc1204d4f832606141024d4b8b7218242ea4d2d86b20b8a693c57700b60f2268ec5771a3933de21f91b9109533c6190826a996b15e48f84ca18aee))) (q (q (ReplayFast.packedGroup 6 0x5c409681b900ae16546234057810e020c104805700aa33b423b46858aee15e46848593220a15dc2bc868508be2072342c31b05de30ec6af431b8aee15e42b88593258e0c6c61792bd1a222b949608685220b11842324ae5832a011c53a46858aee15e4572881d063630bc62585750ae6147429284fd006a44146af8ae10f061e2c3c488070ece217c342844d1b5d1a16083843d026210fc31e863f02b61a1435791a8a20b4b1c18d8c2f18770c1c8794ae58636117c6174ae184ea090a18dd2d5007a15dc2bc92c7189615d428e85250a4e14a42b8850b09fa143418d881d076e1f5c3f088070ed22b9489790df1932014c9608ae11a064ab417d8daf020e10fc21e83b502661cf40cf815b08ee05d496180d519d92b9696a803d0a3a4b1c2bb8579063620741db87d70f5615d429285711a22210c88292c115c2355431382fb05c200841354ae1807a0edc3eb88070f5604141da82cb02e60c7c3dc844f102a36bc23b843c90870c641908d55020a0b2a18dd2d5007a46946af85770af24b1c2ba85730a3a14942b891370d0a165418d8d1121be005461d431b807a0edc3ee885f0c7e44dc625850b09fa14348978ae510861edc96b8d5506360bdc1908ae0a5af00f41db87d70f560414165920d07692b9628486af060e2b92625c50b0a1a312c8978c44a34b147429291a4a5ab15dc2bc851d0a4a164c91e84651abe118c01f881d234b44dc1db85952349490e9218242a5a73444968c06519e14b3e32683808ec71d4c3b152cd807604c2965c7db20fa174a964cd55225e340a963c5790aee34226d7c50b0a1a345c8978daea58b164c94152c38a0e14345c0845b09921342960c50b0a1a31b48978c5aa57f00fc89b523588ca0b9c68492bd1a220c8491a52bd8a1614341e94d098a1614346b6912f1a1149be13a926ea57740ec3a852b984e209d462d4d5f8a1614346af52b381560a4a958c1d11af14a0e2318464a2331d6c3f6509b80b2426a0c5c18b01f64462232ccb9002648f464785550a12143495c8465197e4ac46548a7121921d1464b8401194a0a64657803f25054ac691e8c8f0452119400985552572313c65f92b1074220fc83e86090ba64acc36a8ca508b232ba232d2b908c931f6284850d18f94ae62dc85bb195229c464b446588ca4ade2278caa89470aa415c4465a47a323c00987130e0214242518ca508ca32bc3a28ca9093618543048bf48e8b142428683ff2191128e2aa803f094632a45388c9705321d141db44a38452155462783a3007e0edc3eb87810c46326c3ed907d0fb21d0c3048d4b0b3a0a6464b827104ea327c64984a318a94ad60258c3aa5671df43ef83aea563142c28486190c3632ac9048c9aa55f10245f152ab8b721e0294ec73f214149b6116854f24d948f66cd923ca4c70b841b65245a3ae05da91ec04b193e30ee18387f6958730ec56151b38096496a88ed1db0bf142ee69a912f19fd37ee36a8638987b118c40e489f80b2227a61dcc3b099230f26fac10b059937ae20486209bbf15e402c827304b9215e2aa88569b97154c1db4db58a16143402d8059149d366e02783110fed35e618483809abf15e42bb8d41998644bc66b4d2d832a125a659c6090ba5313e285850d0af215dc649912f194d311e55684c917f930e6285850d0af215dc689912f1b5530c62a982750b3d30be285850d0af215dc560cd0f225e361a251c06506420aa413244a1894612848544a7580ca024a527cd1f11f744bc6dd481d8a161434692912f1b7d1b4e285850924791346285850d0af215dc205cd19225e36ca1e1c49b19610f062b08c46861b189c6964013903a366c1868463196600f422d8deb07621f5c403904f089e377c083840b0026372c095c49b081210fc29583e0802720746cd830d08c632cc01e845b1bd60ec420587d90ffa1f5c40387e1025623ec0ad844f1bbe041c1ce8c4f09fa29c46a0822d0da6134429283c3078210fc009849f01361de4109820f08591346369881d1b3614245388d41045a1c4c3808615061a113c6ef88fb08c632cc01e845b1bd60ec43ee88290fae04ac0ad8107073a313c28384fd0a1a293c53a84d1185e081c0dd8a2d0ef129d6284850d0f8b2fd42118bde8da720746cd85091bea15645388d410b7608b438987010c2a0c342278ddf11f6118c659803d08b637ac1d8840b08de1f643fe87dd10521f5c4038107073a313c27e850d14ea293c3c0861f0da614443e286f90c0630c2369c50709fa14242678c390da6180c37c4a7588de14942bd83c1087e127437c85110c1610aa205c30d08b637ac2278ddf1b6a102c24d92a91b95102e286850b1b6a44bc68d822b0fba20a43eb8807209e04ac47d815b103a366c1868463196600f422d8deb089e377c083839d189e13f421f852b0c3e187423b8817102a4aa46e583e107ce28b420580a1108a1de4288820709a1293e47d830d08b637ac2278ddf103a366c1ce849b086e372c5388d411bea16ec2ac878091f720746cd830d08c632cc01e844f1bbe041c389870111f6372c6fa861507661f5c39f8807087a149452792a91b69293e1e285070a162fac2118bec91f720746cd830d08c632cc01e845b1bd6113c6ef8107093610ec40687dd0761207622f830c8f8b103c28886f88c43017c2bf83c88827186453a9074861b37ec38487010a12) (ReplayFast.packedGroup 6 0x4ac00691b3199a09d4632834b80820be60328594825709342a9859308c6119401e83b70fb21d0c94b405d85520a3a006c593001a119491e8cc308a2345c2aa8229049a0e7c02b805d1a4a18642308d0f05f20edc3eb878119da347a02ec5932506003668f805d1a2e09341e18d0f05f2154c1db87d70256346422d8d250c320d2c689873f073e015c2dc8781001a1024425434b849a0e7c02b8a7119fe49b468f412b8786017409084c508d609341e18d0f05f2154c1db87d7100e413c02e8d170696127c0958d12893f017468b83c31a1e0be41268553076e1f5c3ed907d0fb21d0c1cf805714e231f467f8d1f0b6a14c42a0926d0c12174c311859b0d92340c34083010cb50f0e02e8d1708b2346412683c30e8a344a1e1c5090a1a102424d8bde80bb01742268d0e80bb09341cf855305f20edc3ee885f0fc21da43eb87ab0a1614241d590bf1a0608bc21a834b188a13f4225844f1a323494176861b00b90d2e2858509020e041468b92091a050c0e0138019018d0be601e803f247a330a126c24d0aa220742a9845f1581093617c8a4f049a30ec684424d860636bc22783031b5e1434285824d225e2b041ce8527258222643ee885f0fc21f5c17c8a4f247a00d461c844b1a310c0e560852725820be4527923d0c5a0c0c24f834b185e20721a5c45b15820e7429392c111321f5c02b8303093e08bc31187810b6a1434285824d225e201c68c83c3189d0c0e17c8a4f06960c0c17c91cf149d0d2e21a82f9149e48f4090881d08d60be452785272582342417b824d074e210c286850b225e2b041ce88990fae015c3f1926d069633fc27c8a4886971434285824d225e2b041ce8527258222643eb805724da4a8467f424d95820e7429392c111321f7442f87e10fae0be4527923d0c5a00d411880571a220d2c40e8c391b66112c6d78619185e127c62383b505ce3424190824d0fc649b41548d34988f344417c8a4f02e2342417b923a985f0e7444c87d7100e1eac17683b502e630ba61cc81d0ed21eac560839d0c5a0484625850b09fa1424262846b075610d485f8843093e08bc176805d905e44dc1da863f059606ec0de805d099a4a121a5cd1115820e7429392c111321f5c17c8a4f247a015c2b5844f1b5e116c61c8db3188e3424187816d002e33c40b8834b0642127a678c8070a121434117862307861e046d585b507f9311e31683b5187b0b9c1274c398d3a3422527c50b0a1a35023f1c50b0a1a293a17cc5930fc6119417c84511b5d0be62c987e308ca149c96080370aaa08a402b83a3188e207430c8c3d1a2230e43c0878315c249bc17c849f0a7648d261cc5b518fa30e46d54c3d8a1614348978c47103a18641d185550452015c68f8ced0f02212461e4ced8b6a16e4627cc7d1a25311e1d187e30b26119462384691581311e29392c104ea155402b850b0a1a22643ec8743187a44bc94a8dba987b149c96082750aaa015c94a8d1e9583142c2868ac08fc718b43f18c3c985f188c165843d244219ac89c462d820e04146178daf0c5a127a61ec527258209d401b855504861e143a1924702e2015c283850b060a167a3f1c52725820b9c17782e9103a342424f86270d3a4ab46d783a30da6347c3f1878b0fbe226422f8d0e8fc7344429392c1006e215c14c8cff01560d6414a82e30a72008486f46d386420d1a293cc991a22149c29c881f1a6a1b4c3f18cd7187a1c4c38085931b76185414c8b388fc70c4c3f14c3d993218246dd4c2f8a16142407f8107089236ba53bc1d123bd1b4e293853d103a210c64c86d29087142c28486190c3636bc85f849e8da730bc66b82291a2220742a885270a7614e402b859314ee210c23286d318fa36bc6d583a30f0230e62e0881f1a69210e6848d1100ca20746178cd714ee1eac177884304ca1544293853900ae0aa469a8c3915ca361a61cc229073a1e042e08c7d1b5529de68885510fae30e401d8d0915ca29da17cc2eb093e342419082f89873164c2328d1103163422617c5270a5e14a6022824a8a4f14a4293849e94ef0edc6c34529a54a344403282010e1e0b14294833704d51fde3d5822f0f020b342da91b68a534a9429446858082165607d80908a53010468884d180ca0c6e07d81950119015e2c985710af215dc18d805725824a94268923d08ca357c294849f05d630f2294c5710af215dc02b92c10a4f342495292d289a315e42bb805725820c6c17385711a22149c6af915f0fc614cc40e82ed1a12134424f452785d2127c9688d0889a3344419082e1004233c202bc31b05ce15dc2bc8593258e015c40e84d1247a11946af818f00920bac24f811103a2054a268c5770af2015c40e92c706360b9c2b882ef05da357c24f84d1002a1fda268d0df19e2344224fc50b0a1a4b2202bc5770af21a146178039189615d428e85250a4e14a428584fd0a1a118c627845b089e0edc2688daf0fae041c403843d087e126c24f8c3914e2015c0ba817308ee205c3bc80550e7a026c85d4057988e15e42bb844f1b5e116c2688525258e118c62781070d0a30bc01c851d076e1f5c403843f093e10f43f0875b0ed21a7462585750a0e13f409684c900ae165453b4c478af215dc2278daf08b6134429292c708c6313c0838685185e00e428e83b70fae201c21f849f087a1f843ad87690d3a312c2ba850709fa)) (q (ReplayFast.packedGroup 6 0x1c1c37f93668ebb476c3ae536789ea1b9216dc7070e1a0b6c9b1d36306754d96901863519394d8e0fa836c888b11141f584baa6c301240a952db8cb24b6a9afc233046e0cd29aec5c525654d6e41a88330ede1ad40e1c1c302ed33b62fb8ceca6b3007401580cca6af111489b492f836a0df2493c211125d24561d583a7124e325448a492f824e4912374c8b91176152a347c92d125e152a345c68f0dd21a2a9aac20d13dd4d4e0578292a6a3056c8cf50fda1fa1b6a9a3c87f10c218d49a3534f820e0f0a9a6c44d0909419e8338688a6970b4483d534982de0cea8d4c50f23514c160ae847493f7084c10789fa8ee71dcc28a511980b6493488c80809bfb37f4982533f82b64cfa9a3c6d70dda1a229a2c06708354d0e10e8cf08ee320543b8847502f210d49a0c12108d51d4e0ac831c8e8302043a98740a67f049c3b6533d8cc611da43ec86110f91db6103876d02ed43fe02d90ff25114cee1b28204a673046410253378882125a622c5370a6a311299ac46d092d4cce0b78338811f00840475331806e00fc72051358afe44d2997c11925fd206e40d87caa5e31a94978532d833e1ddc36d532b8d4a16c26fec2391bfa385c1748e5283b30d6418b417d807609020bcc17d03b205e20e1c1e103854ca61779268a3b71edc18e4b878d0216c25c1d1db075d282e5c18a0b084a2e1a993c6a7092d4c961ac837ca647125c2258484a64307541c0531f8e52467a98ec72b241d4c6e036826aa33f08448cf531981524baa98bc1d508094c5620280c8a6270c1c84053118ba22f6a987c4e30dc94c360da836ca61701c4860530986161a741a752e780da4b9a585c5d116154c1e2bc8ddf0f1f1e3c2ce53059bfa38b2918c729042248c2981c21126030e6466f868ca5b71c1c37f92da88ff01bc23f83d8a5ff0d6c17152fd8ede1edc43f831d02ee0bb434452fb955e04ac5fc52f98e0e1bfc27786e4a5ef1c7431a8688a5eb005c00f8092a5e719940ac90a8a5e31a742b74a35802a28d2977c359189d4bb600a92e4a5d7072406352d980924b62974c6d516954b9e192826aa5cb02a40e480cca4634834918839890f700d471047b590f622143da87d3063e07641cc52e386be0a52970c17703c206fa96fc1d501954b7627a84f9019543fe87f8080a5b713ac37250cb8d66432a96cc1d102a6009c06352d58cca1a32969d0ef20ed4b4603390faa19b433444352c9880242da963c87f10c94b1605580c8a54b1ed49524c85990a04ca95dc03900b2377c95d8080a587186c08282cca37346e41db52bd820a29ba952c87b0d114a5600f8292a06f07dc81b51f78a0647da614c5591851223610a888c9bf7155c6fd521d8a9e4a52680c03b1a014526106921c843f087c8a440b1872202c294bc559075d350608c8d40919b08344664c3b899230ea570c55515c14a1607d91f2a4df154c89f5099871a42626a5c54f1a95342e1c58d0aa2bb13d48ae50658e4e419242bc03710ad32d61398cb4a2f7082c1cb44e589ca45ea440c22d110121ce1148872808b01143cd5247824248f2852c0e12149139e28484e69a37003468d5235807e0eda8f3c237046a0de41c081a906d9471e2a98886a36f01341ff9154a3532bfc2128b04a34b16042c187189c0f161c703515f89c2457a18ec6650639457e2209136a2732fcc50d842517bd44de0d584bea20b0ff420250df80de0f5285fc5c307f942ee0358204a0df10a45eb488d8726430c4464daf843a03741024dab867e099a6bbc57904b9357e64882711aed35060fd81f919ff18a41714cf18a1a038410249e9842205da466c4c90a29232e46588cd0a95209e1058215042227a2405c827101533b62f9854a98eb13641f591e50a3607ac0f784c10e0e414a629c20d0e5e471a627c0ab0529312e37f87070dc9311e28491e6988b40d40cb4c3b833e30e610681c4985f082c8ab4c0d8e4e4812559c409181929d66ea8a711a9129be30d82ca9133141c2848bf3154e13345fc486985de0bb466448438a1614242648c12903b142c55947e3898e29ba316c10718a5149e2118b3089a3041417483b4849f16e42e940a588be02941278da0893f189c32d43c3807641bc12142fb83a2443a127c593250602941e1845f19a61554126824f252e21443c6800d007621a46b582e90d3a0bec6a943c388be02941878d6a849f02941e1856b08be093c6b543c3814a117c6698d6b04ea1a74635819507950c3e2b5824f861e093a052c0a5258a00f42a983b70fc21e34006844f1ae61a741e191b319c62b8417382e90da635621e1cd73078631d2052c593250613448d980a50aa600342c9803d076e1f843b4852719ea09d424f8d7c8a4f015c2a9803d076e1f643a1859f0d021f843c6800d19ea090c1748d7d0da6358a268c59325060b9c2a98107076a05c4283850b0caa125a238c04114e90f7e3c085b518f904ae393920e814b164c095846308ca00f42a983b70fc21da434e800d2366127c052817107950bee17d86d287970c2c1a740a5849a015c01e8553076e1f5c39f805b079611c469387e10eb61da44038107001a0e7c27e927b076a04b403f827505ce08240698c430da63324117862319621cf43c0926d07be067c052449f878646cc2318465020e1a7462c849f02e24b3417382e90da6318224fc69d254d0f0e02084d08257) (ReplayFast.packedGroup 6 0x44b28f7c36123dd512e74482ed1e15512629c85310b5d511e31482dea88b0bbc1e15443a42e452c2155441860e0922a1fc58704d54e8e52d8a1500fa2bba8a5c7ff0fb5450e10a904d8e524e8c1cc44458d7a11120a5c6bb06d904f609e814b225933de06c91428c3f1cbc10c83990f9a21fc331868d02b6452c331872f043213fc1c284230c0a42d41cc87cd0f921dbc409884113d24cf490d861f093a041c02d8cf68cdf1f34409933d084a4a24826884a8cdb19bc336854aa87b1cbc10b9244a877198c3465439868616c2a1bc341232150d603e914ba40e452c868533d82b64cf2a19d14b22d5331e3938cc718191e6e1fa84208d231cc437244a78bce0e2c28087cd0fa21f244098d0b1082129c23a458d80520fea043c0e10bde414c852850d0e66087406180bf010e16343cd86148b1b14342f794350e6618549309432810f1c442c68691205a42e4102808709cd1a4638287330a6218542d7869103aa1b92a1ac733111e1c6435c90b8a8670744255448384760a7a043c48300de0f62042c08700020212a18c58d0e3150be8d285a8a85b08cc15a51b5a36a0cea035c06b07a950ae10a8398a853058c0cb542787520e942025425a842106266fccdf0729247648e891f0061508e048806100ce107aa10c3d900d6414aa0fc067012146ae39191ab240547f638382a58df618520f1c5a70b4a033a0edc163069d075e13e872d0bc2075c15281db03c647f20ebc7a50f461ef43e4835703ae45aa09ac0a5002504be09a8005025d4fc62b093f093df083c4f74bc98e4a2f22570c03715c14d5e35e9356a66719f4999530b8b224c2a250c50109411dfe117877ea37b0e448de541d8bf617bc15d541b8b3250665fd8bf509922aaaa0bc485092d50563938514a0ff174c83f83aea827174c3fe8854a8233cdc14c8fb4a81f16042b285aca2ab10048aa540d967e2d142118b468f271e4c3e6540b884626a2a01c17b22960e4a25bc0b5096e06da94ed29d0fad3b062b092749d333a2474c82711d813e36a018b069de305248924e399c723bc413a826f1f19162e2c58266a8133c7c14c8fa28a4f2ce42938b36a80f155402d909ca57739847bc8fe925763feaa02cf211cc209bc7bc5403960a108c57f53f982b611ca7c8d3f91f223d4c1378e80a7f34fe471582711c754fe613a93f894fb08641068a7ca803297453253ff89120f4a9dfd3bf17ad49ae051926a9c7338e471382711cf54ff61378f7a9de33d341398ef0a7f740d489243b58aba0ed29fccef504e63d4a9fbc05900b63bb29fad3f51c3e4fae9f58e5ea7eb4fcc77482731e3d4fce13a826f1eed4fc62ac85531ea54fbe2aa855b0ac240129f6c58b21814fae1388e30a14700e485152bb84e64aea9f4cf7905323d6a9eac26f27a94f9e30d863ea7cb3cac77582731c414f8e72482711c5d4f8630c863e8fdf1fbc1f253d384de4f4a9efc5990d154b6e13a909c94b3296496d87070dfe196437284c527bb2f5485a8baaa7b70d3417a9348a7b317cc85c9394a7af2be4578842315ed3d8e7b1827304ea3b927b1cf0304de3d8a9eac05921394f4e02c855b213b00dc84e8242a7a3067c62953cf80b601647c153cd807a428a705c03b1c154f2e2ad8242a1a715648694ef39de60a647b1538f9c7e0a6470f53679f360a6478a4a598e0e1bfc32c9366946f28dc52c474b81461d2a9a6d34d092d2e8e0cf819d174529669c78a588d171ca43458398a793198c9c851e9843208445314c2f955230bc5d24c358422082c5184b9b986a47a45cd53bd97664ef45da53c7899242d29e2d0b5278723dc26489d6a783158491653bf88462f3a9dec42317594b1e963860ea777219c30753b98e5a183a9dbc64f0d4d4ed61f5841aa7671cb4307886d22d54ec605d80c12071465e5d28bf3232e2d8251bd38f0422082c51b53af8886125a254c6af033e132c25453398e0e06b499c836ca727484c5fe4c27a726309a9d6c4df0dc94eae2128baca75318d4345ccdf0d154e9e66f92f6a74b017c12f53a399be48124f7c211040e27ba9d0c1cd044d4aae9558782a73f19949c852e1840e049c9704df58c3637d28cac7070dfe46529cec20b2721297652e8a62a5ff1c54389870d0676081497f93398e2a1c4c08a9338a73713245de50cb870e432a9ccc58907b54e5e74882ed1e214e56070841a97931c9c3948bc89d5b0bac75653938846303a9c8c7292601037606e8072a6071ca4981538f843208341098a2ea71b16241e9538b81ba05ac039538982b605645c74a5994b2081c54f538782b6249a9c2c7290e5a30025ccc66317312f065e08bbf08462eea9c1c65718954dae2ac927ea38b082c9b591c5037d46a605480a7040927e68d489f8a107013406342918e2a1c4c148935321054e0603583d6a6ff1714149537d8166081209cd035027200c29bdc2fd06d9071e0e380cca6f3005400f80cc89e713cc91353778c5e1a2a865c4ff219623328a4c3ab239a276a3b9c4cd0ee64522148c5c505214dd640a87d094bb108c52e53738096025a9abc4e126ad4dc6109872725fa1f3486852fd82b2199497e536f898a11aa9b6c5810b594dae1058398827304e40cb5363824e070e10383990f9a1f443b787750385419e0ac866520cd415e38a87070e261c348909057046a08dc9b15369866e0cd40b590c0a3b7)))) (q (q (q (ReplayFast.packedGroup 6 0x3712089c063009e044c021480b8e6e1852089c7f90c121594297850509fe044c20183ff08561fec39f904f0b5236f46378da91b8a348440584791b81044e304811291031f9c3ff842a904b019c04947f98ada33cc2308cb70ff20bbc5708d7b1902208e0ca80fb01291fe63c188070f6310e42268de08227141427f81128f3b011ca0f4063808615b42b28ceb1be6153402785050a0213fc026806308060ffc6f48dc90daa36f43fa87f1209e20a43fe885309a610b482d81b901da0a6404b8d3e80c7010c02685651be6013c28084ff00c606e40ea8de90daa1e742698099015a208c6e4904f07cd1e76282850109fe1b5426988250ffa42542164063808601342b28df30a0a140427f80cd013202b46e485b907d21fc43fe843b0859010e0318043009e14c428284ff1b3e2d3c3c187fb085a10ac07685ff0c1236642b38cd1189210046c48dbd0ff21ec40ea879d053234bc627910f06a20d646518d511d564b0a3cecdbd0ff21e744398ca3221e34bc1f18880989303b496f4b4f8a62413c4038dbd1b12333c416c4391b1d018e021804f1b3e364c36a85050a0213fc0318d89080a36f43fa87f110521ff4269842d037210ee07680ca80c702b4021804f1ba636642b38cd1087631a407d80411b26367c36a8c490a6e14d428084fd09fe47cc97580f90372074403184d3194600c4416803b05de03fc908443b8086013c6c98dd31b32367c4058d8f0daa159c6688531006e10ec5a782991a5e43d440f83591a1a354413782eb27961e2c41583c4969f02b4298850509fe37941fe8b51169e12d439a86e49bcb14041f58b348877013c0218d931ba6366429890b71b3e202c6c786d50ace33446f2856719a210ec6cf4de58a62153428285031b0a47fc02d92b3078e34bc3f385bb053249726e9c04319f3013c6c98cf91b3d36c628285012566313c20e916f17bd369605680c899f3141427f860901e710ac40088290789010e027854d008603cc1d787d719f23232670cda518ad32363eb87d90e7e1ff42d48c571bc236e423c8be918f7079c20283eb0ded315e28284ff0c1210aa5f4c5010a062fa237bc5050a062f720f3c50317a103ce027854d01e610e440687dd075d03ce02780430a0a13fc07990770fb21ff4215860908963782079c54d0a0a13fc1d787d90ffa10ac3048de108a232da021c04f008603cc2b381e70ded074e0e991de90d7186c17582c88def15344438c8118ae00fc1d941e78fb21ff42a6850509fe374c215813781da079a079c54d18f603cc6f488870fba20a41e28df281e7153401c8df908963772021c04f0a9a03cc02183af0fae1f74403882908720f146ee844b1bd1010e079854d0a0a140c021805300ce0ebc3eb87dd0e7e201c41483c708720f146d68db108a604da021c54d00861f5c1d74043900e10e407d813700860634046413781e6413c6de85670a6204dc66d8ce1191a41dc3ee8829078a333c67343e385420af209bc0fb026e079e2ff82c281e701d437b81df03ce1bac6f283e3026e183c435875f01e537966f28df29bf30edc8a084389bcb159c6794dd38a0a13fc2168da5a2960eba21cc6190a02140c21c480b8a02140c30c83c5101610e21e2c50109fe0f1267cc6190a02140c67c4d81815a00c267cc8070871321e055803088771534297850109fe114423c8ca31a4245fc177803b18d23434137844b0486364c3c586d51056133a1e2c6d5099d013e0278d808637029c0569052809f013c6d2831b190e10ec6fc83c50ff6413c6ff8dbd1ba60ffc577827521d633e26dec5050a0216e41f043c588760f146fc4d2381021d6c402443b8a0a13fc21d87e70ffe1a942158cbd8bfe16c221dc04f1b4a159428186a5224616bc6918585214236f218dc43b0ff61cfca21804f1b4a011c18d45a98a0a140c933443b8a0a13fc21680ed23090f1627f850528a9013e0278cbd007a141427f83c50a9a0edc3ec87fd085617fc21d8df92656360221dc4ff0a0a013c65e803d078a1534a2b83b6878b013c65e843b1bca00f428284ff07621f5c3ec873f0ffa10ac2ff83c528a637e21e2c50309fe0f146de858508f216a42478bea878b141428183c50ae216b221dc03d076245042808503020e10ea027c04f289d044e5eb8bcf17aa1cec845404f8a0a140c0278cf90ac2516464381131b7a016c1e3873f0fae221a1f1c50509fe410a089c04f19f2516464394511a4601c41d382330a0a140490b87d7209e201c02481130062026405683e31ba5044e280850301fe044c21d8de4a8b3010c0278cf90a0a13fc90b87d70fb21cfc3fe842d01da063404694438a0a140c0298067078e36f2821d217229610b209bc50509fe510a027d459190e42cc6fc804f0462141427f80fb216237fc29a860908561fec3fe873f209e1f641d990412086374c6de80ad00ce477c01881370119516628284ff216637e48e394578fb21ff4a2ac42b28a718246ff545180b209bc63980ed1d820b9c2b08039076e1f843ad808302e24b62639c56104de31caa27c4611b492e0631182ca87cf16e41f3475d8852109c5c0410182060404082875ca89b28545ea8425179d512e1c786730e3141a6107807d20d135c605b8d708b2301c42c850298b4e16942a5426da05209b2755d44b05de0bac7554a4b949601f450145918b220f5a221c3ab0886) (ReplayFast.packedGroup 6 0x33a4205923d006a0c3400982732162093429887ef18fa371a09bc40b002601746ca91c70fb21d0c2a9830d00ae49fc09b859c881700348598ce880bb00348758ce8801b1754009805d081636540068db3193231dc42b878720fa1d146e38d4b1bdd00362ea800d0026102c6ca87451b8e01746f790471ab917562ea85070a1a1fd46d986eb18ee1fe607d922e8feb142c28681de8dd7102c6ca87451b8e10242ea850d17c6102c6ca87451b8e1024283850d17c2102c6ca86eb0aca175402e8429113e3464378c5870b591bbe286940c8bab1754375c55b1bdd17562ff840b1b2a1d146e3805d0baa1bac63b803704821e1c83e90891bdd1bae2058d950baa1d146e3850d193236cc2048af0801b017400645d5881636542ff87451b8e013402e8def0b721754429885b0e7e413c40186eb18ee326407d8db30122102403286211a311bae2058d950e8a371c285850d04de34648978db3081210bc93580ed094634f2205c05d0ac2102c63b86eb0bfe221c91687db04de41f468c8def0706175469e85b5103d1bae2058c77061a158402e8887245a1f84006826f0f1a34646ba83c10b0e0b9c85e8df105de0bac6578d5b00920744161811101da054c328c1711141102e2b0803f00ba102c006922a881703ec2868561007e0174283840b1b8e29c469e8def076e1f6c83e8a170705102e28692d10de236ca186c50b0a1a016402d840a80bb01743778c770ca21fe43fa8dc70dd6142c2868405061a08ec1378d191aea44bc1858db308122dda3fcc05300b204d47038d18861b1bac6ca8def1d820b9c2b086ef18ee221c3f0875b0ca200fc02e808326d605c407692d9188232bc174830d1ab51fd653886508fdf10246e5908d10951bbe3778dee8de3102490b87d70e7e413c3108d190b0e0194860926b055234f2377c0410dd60a6469e8a71015603ec98a46eb88be017602e86518ca234f20c5c7ef242d01766f886f105de062c5388dc707421bac2af80ab0dde356c3fc87ab0fee0b342b887f506a2017468c47f981560bbc01d855f0ec21e0c121882d0ff2207c68c482d8abe0bbc01d878304861d8437780ab04021c3c29c85310ff23464154918d04ce31dc19b82750026202635291228ff300ec0c5826f18ee421494246ef81560bbc01d8a711b8e0e84375855f04524ab41ac8dd9052a0a3c2da8539055234643fa87810ec21e0c83a8243037209bc37747f58a1614342bf83d31b651dde1a881b906f91bde2af924327c11bc66578a71015601240e880cd08c21012377d28518ed194614c8dee8317041c0828650801b004c13a82711aea31dc09a800d1be2062c177926915ca36520c5c18b195d1bae30d86190ca3356c9568dd88c8b1c8c1cb87cd268e1f2a2c6c619087d140e36b86ef0c1d140632886450a95137e106915a895f0c0483d41df8b0a0f4a001c1df090e000c37b41b3836616321f4c0411b01079e3fa86d683cb110425e41df8006141427f8be081e72aa4531812716e1013e079841e80071fe40f384af0006077c220804e83bf0fac0f383e88007077c0f384ff0a061404619800303ca079c28184ff182907961f5844f009d077e00181e709fe140c2808c3309be138455f8c37098a18bc37881e503be1bac3bb86d88ff3116c00141e7890e2fa463a81e68feb322c44b47b18ac6185237ac5f7079a107a2c6c1af0061134e2f7936c887316342a540f383fa1212031c41908361c1c8ee404f897612f438391e0808706d48cd400389a6140427f8bf309a6141427f8be1008603cc26987b109fe000c20c83a713421bd2001c04301e61ec4031804f0a0213f437f87070e2a17bc2448441285e12ec6e48ddd08b210e46cc80031be51ec628184ff17d6134e24384d28deb10648298479079a07dc26186bd8d7a1b042a545a98bde414a079c5a9090e03cc1f445a989fe140c26980f31829134e03186f503be1bac2818baf091e4c045f740f38a0613fc28280f307d6134c6158063091e140c2828bc50dea077c9c88c2c89a703cc24384ff07d614145f040f381e62fa2257c4ff0a022fca218c0e1083d0fa627f8bd481e7140427f848717e5018e26980f307d2013c03184af0b52362462b87fb100e20b423c84308b5318245a744d388b203ce26980630c12013c28284ff01e611346eb843910121ff421540f380c61824027850509fe03ca269c04f00c612bc67c43e9809e018c25786090a0a13fc1f48d85110216a21f4c0630c12013c28284ff089a0fa43fd842a895f154467044318a02140c20084af1825018e02780630aa2367c1d787d70e7e201c2d484391b72378423c8be9089631ea089c04b018d018e02780630fea20343d840638226100c1ff8dcf00c6350c282850107c216d46d843e98e7e201c2d484391b590f163ff87e68227044c021906a8227367c02785510086044c6fc803f216233ca089c5510226131464683ae822737842258dec80c7141428080a30b820fa2021c043009e018c089854d0ada1fe422c8609169e134c1e2804d0a0a13fc6738dc5015a31243c58803212a10c2624cae105de32b40e891b6969f141427f8dbd0856148e3fe87f089a71824282850109fe1b5421587fb10021ff4401904f105221544278dbd09a6174c0dc8523243a46dc13a8cda878b182428284ff08060ffc21587fb1002413c4148dbd078a)) (q (ReplayFast.packedGroup 6 0x25fc0a2846a820742d44ef895113aa077431a897d10fa4bda068c0d1092226cc4d28103135e068410c8976834303442458999139603443908149074a0eac4ce84c70a2a20d443f8c0d0c5e11ac27b8992820723a40688149134a040c0e081a1133907061d283ab08d613749ac4103899a083431790f70d621abc4b540d181a207044dd80d10382040c47a84f7284d07761d383ab0cc619944b041c1820623a427694271325040e06889a5037200ac00e80cd09d2509a068c0d10206474c4bb41a1833e053e390820d0ee5040e36c802f004a00ac1d2801d0756040c45b814f08d613dc46341038db20e941d5810311f2053c23584f7137d040e10980d10e421b6428784ff074a0e9c1d483ab02061dac3b78811106a1454262846b029e23644788043213e12ec03188e103ea1c144769233090a103c99e88ee8207034436c83a70756040c64a850f092d040e1098721074a0eac0d0846b098a145441a887f0206328c0e088de834304840a7817702b2237a081c2130e4213fc173839b074a0eac3db8103034214140ac86650ea64b5490681770d1208bc082855104e615e402c8121006a41d42358761098a40ec3d587810a2a35dc0ee88310bca48ca282c3a50756237c0a7846b038313dc4ad41a18c3a18c434441038f6e084c173810302ee05644ac410384261c8427f83a50756048401a846b098a1454418883b0382040c09987610f5606844ce81a312b20776332875318ee1a220d0c39b07520eac02184e111c2229446f81a1254648320e0c819098a00d41d483ab2222267402184e111c2236446f92330d1a1d4c3bc920d054615cc082805504e6097409987670f21034646989e704261c9c0e084c50a2a20c441d87d303ba23f427089db01a223f40d1836f12e507761d483ab03ba067c0ce89db008625ca0eec8d30426279c39381c1098a145441d87d310620346469888b042613fc068894321a20772068c38b0e9e034406c85048383234c4f386d9074a0eac2358121029e23f443088330d6a0702445c3a70756056c0ac888a838323f44678213116a0702467c199033e427c4ed48b591fa143c4bf909f033206fa430c727042613fc1d383a9075623344ed9149213e12ec4b98063033207d438286a9070e272424284250846274445a89e502b6198c15b88cf12851b6636c845b284e270236cc6d908b6218248ac6630cca245246cc3a70756198c3328d0090c318bc43087210a1e13fc1d383a90756133447888b711f2010c84f84bb042623840cc81f503ee1c143548707070e108424288ed11de056c33188cf11b2077464e8396919f179c672486192ee0864893883b0fa60e5a36cc62f08b60e941d48ce70db210144c746d98db2449c4bb46d98e4220cc41d88610fa61b64109839712ed1b6667388cf0d5e1b624c7c4c7136d141645a8505139126361d383a908464e544cb498b89da23e24c3c6b50f9643424c1c723072925f635787230db125e60fd8718866b19cc19a49678452156c2dc92190489255e01b855b2532090248dc559110d23962b082409187433404148958afe4e92445c967192a2742282c3a707524e5224ac3a7075233a20eecd0d12f20df46868979131e33e44c5871f19e625f42ef850511ca0ea41d580431306067c35784cb1236174436d889511161dd461c932d130e077410388411186255c24a898c99f30adc67c497f91e225fc47e4d0d92f200ac00e80cd13c70e941d484f5080925e667c80c312f1272e2708ce692d70ea41d5896b008626724b0c961192a272a4bfc97f13c5340646f8c9511dd25fe26489da91e323c426584cd13a923c647a84c711e1255e1d383ab0cca198c4ab8c9512fd33e64bc83a9074a101427b802b003a031a679c5fb074e0ea4075842099d70e9c1d485ef084133a62f7841899cf06ac84f4ce18436480266dd0d1216a1f34262887f26ee11aa668d14b085d333e8e98a7e996f0b441a74caf88462bc2656c4b508d5328e0ac9206991b0cac99d4c8b8a6249e2325d3ef27e23cb42a78f2a8c87190c325854a990f0e4407180b5040911ce0ad817b211e11ca640c23500ce0e9c0208c8698f707449b04c778c360b32637c5530af246e2634d07b225d315e2f7939890c703842d4460f90c6183a624c163263530de56689fd00fa290a619c67d269130b688e91c68cdb171c25883fa8b97169c33640b7816e172c1494c2b8ce650da609c4cb26592fa62f783cf083d2f8e32686e484b71eac115861b020a1e0439e825b14dd2f1629d85330b5d19d6285867485cb18a417241af835e111c25e4b81855e43025a7c35b05c92b961548d7f103d1de61c481590ef12afe391819f0996341a16ac67706720cec16a834e942f01642a9927e9193099c1328539252902be14780af26f9231e46488c7006105e60bc88978422475a440c10b1701216e2b085551fcd16ae29c85310b5520b611a942c900714e41fd47ef87221cec2f8871885a70b4c19946eb8aca16142d7405180a215b41de466f84e234022ecd255095617641848d688bb30e3492045d58af21672205c69922b10da63e6887f10261dbc2148727267a056ca1d8c0d286a481c2a8805b0cdd04de0b1838f0e3204dc8c8430d82c60e3c33e93330e3204de19d833d06d2350202ec5bb0bb100360068ce900ba31dc9898d7480bb04dc02e8d95001a) (ReplayFast.packedGroup 6 0xae41b883a51116239c4cd8975157e26c2049c023046208cc00d809327e922ce199936903ea1c141b648af838a08c41198235115d22c60e28231046608d44aa88af84a60092456c25320c922ae3fe842e914f30cc1a641f983f225e2358c23704660d1c35891e6914b14dc29f85ae9117030c4c8487d8d724eb243cd3f327d521b6394938685230ab414842d9835a0b62430c03f11c920f60748be8907704645a747ef8a0e1fba169c16705a5111626e8444907302ac8f7482d803a0a840e2912c8ee3056c3b8482187124bca408d3d908610a462e282908fd30e248fb47c184ea501a3d2c72925a91ac6382833a89e700d48714087838a021c36c84f304fa1ac2279c6d906e6030c4b64087838a0a8415c8373038a13cc04387a50f82246481389228f830dcc279808706ea1f043d2823b0fd11e960e2896f130a27148dd87a50f461ef43e4839507261b9c8c547e9810e07148b4897b237645943d247c1838a253c4a3902712951ece0709052854f434486182a68f53132443c47918e7645d236dc7f324d51b660e282a105711ac606189208d5b1ea4410460f8c1e1b6a0e2c6ad038a1b643588791084a229a358c6b1056e241c211890a8f231ac448346d9838a1b6448441c58d5a071415b88ab0d5a1b64358879113411e9e0a583768f2310944ca43ab8e6618520e2c1c50db21ab435889b9136a108c4de41c5838a1e4436c86ad0d621e9c1d588b08f4f1b6435686b10852109c4e247918d5a071436c86b11166271c21289dc8757108c45741c5838a0eac1d2877381860df2241d3b910da49621d5c1c50d5a037c4168a59074a030c1bb41c5838a030c3d986ad01be20b436c86b10ee61e9c3c8892b13a623cc55f916d13c21f2c52c879f09060eaa3d9c6d90d5a1ac44bd8989084626123d3d3c313b91dce36c877313ba23dc9e889d68ee71b6435686b10e5a1dcc3c8d0d10fa2108c3ba88eb1876270a3b9c9d30f2223ca0e2c6ad01be20b436c80c30f4e07149e289dc838b1b6435686b10ee60714475842311e5071639680290a8a1ab435883fd0db2082c8b687d10eea07144e1842313a50716907819f13c20714262840508be312a3d3c98911c6260498e89848db31ab44c886d901be20b437f91748f23067c68347738ba2235455f89288e4308dc119823503ea07dc8da46d98d5a264435886d9132a22ac21389a88db308cc11a85f10e760ad40f791728d6303ac2fd882c8d5b24dc35887210d5a1b643b5c3a506f91ab600d80290e42031c49991a7127a261c00d80290e42031c8d3893d11ae30ec49d86b9074a138c1bb86590d5a1b92390c0c305711ac6499821104321ac445e46d9928224ec499890d0db2174449f8721157e235a390c93b126613c449e84c721691b6649987231826235c06191ad098e24f427882be8d8708dc1188149062d1ac6248893c874b06d41d246ada34e24f4399893f0d721bfc21189390d1f0fac8f142d985b20db2344c01d017e4702330c1a30d660d5c14e87a10f81197e2b093d48bcb11e48bf45478b924aca2a1c2a9057514d65ff8aa909962fca282c03d251a0eda252c0470121123600e86bf0d8640a21d5c8db129e13244a643a9807230a21d3c20d0416082450943a5846e08d4362836c83bb03ac07082b882f705bc33e932280870844017d43313d100ae2ae83b6803b010c24789a5003a26340ee401d935a00ac481801d12ee010c1d38959115a429415b8997126a03642f38253054e1e9c3d187b70f92488441c8999091a2692015c0ed008607742824025a7d23ba200ec043074a0cfc1d383ab192a1a942a389ad129214d400e816d12ee0e9c0bd90a5056e17940158543052644a4108802f004a00741d483ab1206266448e8935132e3d8c0ad823b04fa0e4c4b587d10f92342c3d18cf704e63d242528f408bcb08444cc815b280505ee4bb82110bca1f343b7865f02f6056c4cc465f915a01f448145e592ee43442828042874b26b42f283a50086198427f912919e6441c32f4661a20e07f4675865f9206231432f807d1159197e1d383a91cae39642048996874b247c2f28977003a0094049912b01da00ac2a183a507520adc14991290c3a240c462940500f643541d989930fb210143fe84c5216a10ca30ed38f1cc1179624980428a8f010c24988c48a7b1cc49db4505891e269227fc673067113b601c88c2892b1ab4355883c873718cc31892d286f71994344431d8b324e42179c21122d50bc627a846a83c3154c937857721dd077645684250852265c24a89ac8087010c4f18992838313e423541578e6a454a0a9c7271199040e2a887e91095034690290630639010e4d980d112920344021897702061c8c29a801d02da151c32d815711a2480c3e687d10ede20dc0a988f90382272c4ef91d913b1054e01783a5003a0eac0dc936302a64dba0e0c3a50756262c2358487024227340d0c15b13d1055e39181570342337c97b41a18a8e14d42a1853d074e0eac33186651196325445f41578c6a1c8c1cd83a50756480c10893650f9a1f2432286ed0cbe1984332876f0f661eec2e790d323561314235812113d20bcc17881e102ae08a414c852d06ae1eb416741038e46151c29a85430a7a244445d868f122a4d92021c97701a212441d483ab0206010c4e5837a8207151c29a80d10cb60e941d58103098a))) (q (q (ReplayFast.packedGroup 6 0x359c1748cfa91f32dfc2118b7691ef166458248f588462ae42648c1c91e7141c284850d1812302c2648ab0849b016402d824c85bb005416e48f18aa2155467d48438c32186c6c892ad1aa52076421881c91df13d43269114896312c465644db89b6454a476c599090523ae6af8cca895f0c2c25748e98cd64c12473d39705de3ab2329c64f0e624242323c6530c8e0232472c1cd012d04460888c7a91c7157436a8a910765238618082e091bf0bd417048dd952a132c5c248db88820f620edc1db067523661778ea891af1ae498748d390ae00dc3c1878b0f0a40ec3ac8743196a0c6446948d582b649121f1c5ff07c5234e2cf92770105234600d88fe919f01bc85d48cb8c9a1cc443e48c78df61c1c2468614918b094488185870269230602d90ae917f03a401848b9817202fc11148b5898e2bd2459d30b083a1642458c5650fd701341ff83bc8f6b1fac1e446ff820e10fa186c5a7091a1af40db41fb83f60c322d1c7290f4a19943da41c78152071a2d0c70d0dfe1a9a28ec5a30a3a1682457c5892861190e9d38396803b007432145cb803a172a280c01d0a010fa600e83e88d7b007435e41b3803a06ca454c01d2189222e00e91c083c700740f1413d803a04f23d4c01d23391ba600e90288d6300749fd465b803a4ec209cc01d027117d600e8cec8a9700742fa41a5803a069206dc01d01b5152600e9214828700740a1451f803a47d20afc01d02bd13ce00e91208873007487040cf803a033a1d2c01d2071088e00e903482d3007481b414b803a05a2018c01d0061023600e854a810f1b5428f4079807e0f048d183b28037006c36c402987d61eca00dc093005201e43588917003632440e282a105762464445865b11aa1ccc52c820b07261f343e887c90f6e1f1c3d1922119ee2494491850b214a218c04386b908fa1c62043c01d07ba152429b85450a7e24a421c86b3234e1ea449540798126071415082bb057224644458377070223541d2820b12520e4c3e8883722a224ac39788cc803700a40498237004608cc00d891300f2021c459911f1172088c454808d0dd101e60498233046e244c6198925038a0a840a584f3125a01e415c46e980fa38c203cc0930d62245c331815b05ce00a40e28237046208cc445865b11aa24643648207033a1ca4981931f072a09d403c87cd0fa219647738ef71026342c30d810326791ac61b78371074a23544988929157e24620a5c5490a6e151429f891302961ba232dc88b06f913ce11b8233067e0cd21a9c9952816268215ecebb04e23a1a11ec35303d1088e4458376810f024c0e282a1116a0d0415d82b91232058c496888b0e521ac41bb88d5072a0e9410587d1125220dc8a8892b09925052014c1c504a6024c1508549046e08cc4898c33124a088c01488b506820aec15c891902c624b4445822101ea1ac497f866311aa0eac1058593272100a6049890f046608dc0e282a10a92008c1188537005214fc00d911f066a4da445c865d047a023445482bd018e4b6403e80870cb637f2111c093046608dc0e2825312260a8429f814b1172088c19a93690cba0ae411ec093125a08c411980fb27ea164c98189188447024c1198237038a094c4898c33124a052c45c815b067e24644968211263e198c1399390829708dc119833d223d024e0e280290036024c0a582e70db2088c1a1830906160cf444580fb019a08f412988b112c6255439483950f961e7c14d829d04de231211ec171038a14dc29f823d04fa16bc45f423d846e08cc11a84f3047a230414c88ae918308dc1198e9b1ed6438c7c944f3846e08c41198ee71d0a3bdc2798e18915f3d6474a90e31ecd088e4578093046e08cc88f814b0446232c458c8b10389088e04982370466447c0a581c5044622c613e8953118e0dbc1d288c0844708cc11a8f5b0db208d413780fb1c7d052e0e282a10572024c11b82330296447c0e28029003622c411d88cb04fa233c4a983a512ba25544458381019a237411193c712bd233e0e282310466094c77448b1812608dc119814b223e22bc4a2414b846a08dc0e282a105720aec44583770702052c0fd86bb071a14dc29f88b10c2243742d748c38ab22282458c01d038a0a8415c82bb11160ddc1c087330126152429b861520ae124c1a340938db2024c45a8237005208d400d888b06ee0e0406683a51166052c8d388b1033222bc4ae88dd12be22ee2648c52812722ec4618092918f254c1b889649183255446388dc8eff041430d877e917722ec11882331dd2071415082b91116094c4608371074a22cc45888dd12ca231e55f895c916707141508237046614fc11a88b2918307141298093054222ec2c98237046614fc463833526d21974465827d118225a49818970919708c411a8ef8918f0714118823512a609f477c48bb838a0a8415c809301f6230c45d48c5838a08dc1198235053238bc71e8e051c9a094c082861b14de1ebc3d587df10de41dc44e8e410806391a461c5370a7e1a942d748bb846208cc11a9405053222ec13793e8917708d471f48b5838a0a8415c888b1175024e0e282a101260ae444588b5117522fe1198235046222f67b193e31c3522ee00e81c505420aec2a482370a6e08cc1a2834f06ee0e0433990570676080484c48b5838a0a8415c82bb111622d41be88b794b20eaa45ac1c50542) (ReplayFast.packedGroup 6 0x1b9433782f70022349470083b5255a23f4252878b279609bc4118c88894b1f7c1db844d1b4d0ed601d85070a16379c35284970fea041c0b881951b7e3224137924905ce21a41da82410f161d6493d43b5853229246a44011824219bc26285070a160bbc0088435020e186423586a5092e05c496687610ece201c43a862d113a1d146e8401185de00ec3808709098a1b940088d171a3e4ab468181050c36227443788750f561d9c166877702650046177803b024219bc17b84c50a0e142c284801108d61d24352849704de2f140b88195089231ac07f83b480230bbc01d87010e121314372866f0f0e09bc47986d500222274320852b0c2e186c34094490b6217fc2e9885d0f1a091414c84a51ab24bbc69d44a58a161424956844918c20084239c0fb0949004636a826f05de21bc43a88710ece41f43c480110a56174c2ff932a80231fd401783b9045211cc00883ff103a16e43c085d30ae237da40ec50b0a1223e2239c03b0452142c284850d02664b340dc81bd02e211cc40e88f50afe1e042da85b907fa23e66ab92091b8523d69428c6c903b026497a873d00be31b23c4c2ef007621dc3c68245053221d43b3886f0f561b541378229020a186c95e8133259a095c12a81bd08e61cf404c878888e7142c1cf8473139d1e26284850d0f021fdc2da85b907fa34e23c3c2ef0076090c3c4878710be41f440e86d511e711346f1481d8c7e1904295861b0d0223dc65e85d28cdf0bdc01784c50e261c2438080131a3623c440e827111e6048401d86e50e920ffc30a866f005e0ffc283850d1baa11349178de70186126c44c466f807609c417782430f061e243c3880710be41f433788f50a56186447b86d5196523de28585091ac648246f148f5913a3744226862d1bc519be01d827105de090c3c4885f0a0e142c337861b02e20c1431e4749898a11ac95688fd24ea090c6d38da11aa61e2436a861b0e9123ce23288d5898a1c2438086e52561207617b8cfb002600bc26287130e121c0428385090a1a1b9430a8cf5245e1b5430480c315850c3e9568cc885ef0c3c92382010e1e0bdc19d83070fc748e41a342f7898a142c284920905ee43cc23546ef8892009c882464384a24ae41398c588b2f31f4202449d8aba4afa18ac21111a9080e10c86630c85036606c85e7054d00be017850717a901ee24e8c8e805f142403d881d11ee0c54017890b0b2e056c3978927154100be03d881d0a1223dc18a815b11e600bc2838a370b2e43443e687d1084a1dbc0bb8203156a28940dd8d0b056e2d8a101c07b11e6080c2848597005e10941b884c9150e2a644f99161056e2a3a2cbd39b15390c5694f8a3280f701ec1ba8314894f2f6c2638bd280f72dac03d831486d3327c352846480f71314384870117c601ec47b8b49048e0d3c584823b199901ee03d850b11ee1c9c01785090a1a2c0c57f8b01147e198c0ad821315da43444fc84a7056e2b7a03dc02f11ee1a043f1836905ce086439381b90a120dd460c89030dde4d44868866300f61f343e593910ede204c43f879f0b2e09d40d0921b181a0a7c36a841286d3086428587270d0214242868247069e33341b48b41167e2d0c522866302b650d44ff82b7162a129c86843698432142c39385090a1a08ec8688b7916f62ddc526866302b60da425388f48fc723dc2848b270fc60dd45b4834f0476091c66648f7862a2eac289802f098a1c4c38487010926185437285930c5e1a2c5ec48f596b20adc50247e3977a131c5e1431597b6131c18a474d8a0e1434a264661803e024224ec18f199900be284849d037223cc01788f50a0e30842498c2303ae23dc00941d7892616c2017c1d70242141c3308c21005e2efa330c49d0372198224ec1d703a21272017c50714da08442858c1502b600ba377c7e314d51276283850911e623d455b42038a0e14241018c251836132c55b4203921a2aec2638ab483af131438487010a0e142428690c903ae32a410186e5093a1bbc60d449d83ae1c2438084c504061b94284850d219232a4330849d183a1bbe24d92b68cc31424488449d8e121c0426286e52366323c65c850d06e612742118b3e893b142428690c919520a6464b80ab051e421c1548c55192609bc2278cab09362c0a101c1d7121232e20ebc5090a1a432426287130406141c285849d255a1bbc3a688f921b230945a28c0b1836374426586af156e241c5be836f177e2ea40eb866116ca09ec15a840911f5241e6b182e7120e0ba48e78cf491f3141c28484c5093a1bbc47c874c920f358c1768e0091f314242868907098e23e2483c50d120d243626484cd183d1bbe3848701089e1b9224ec5090a1a432426287090e02141c28584fd0dde24346268dd112121b948d986590c9a33744878c15168a302c60d8c2118462df414c849d0e4a177c33182e91a72211c6ab87bd06b242b45d4491191ea23ca487c90d0a12143486487090e0213146e889090dca193431785070a162f042898c2708be336c6638609182d243637785070a12143424d8c1d183623e62118c088ddf131438487010a0e14346f189090dca46cc67186590dde23e45be46ef8a0e1bbc283850d04763e32485c5070a1229ca484c5070a12143486c874d12061744483c4231821240e5a184c7169523fe6f382ef19c523f64348cbf191e0bac64d486990d2)) (q (ReplayFast.packedGroup 6 0x4c2b780570c4e15b48e391310fae1f640b8903b0e8632d46188319249d189e008845900190ed603d84a5074600440068cfb061e335c52787f51932004c62c88f1076a1f5c8e3845919a50ed602b822b0769165e03d8ca705de36fa2b7c07b19120bbc62a456d80f6369c1778ca488cf063417386d2876300dc02c826f0105063603d8d83031a33341778135826a327a0c6c18d00f6360c008800d07623334177845d193d0ec661e807b1b060ec46a68011001a119c6be85310026015c284850b241235cc30c83a3247a15b46b590770fae49b4695835920f21276013829488cf33341778c9f08ce15ba1d8c3b102420b14008800d148e12721dac781076a33d21d8c2c50022003409a8c9f0762127622d88fc87635104232418d85ce092209ac01108ba003203dc01108b60032017c2991c010046008846300f5004603d802f08ca004c008849d1ad649bc3ec874300ae154c0c6859d0fb641f4100870f026a094419c91b3199a4f0493a82e705d2353431382df06b235f469585d100b906360178013002201ec09a8271076101ee03d81710319127603d8171005e004438085070a161c3c24e407b80f600bc38987010a0e143430a87f880f7004403d8c64893b117c99341bb85da44ca03dc02f0376119424e923d00260044283850b092e11846b5807b238e00e413a91310fc234243ad927a893b00bc00887010e1e114623186a6876346cc66641bb83e6080403a80110242065c017801300ae063409a827303761a04616845f1ad506ee0f9820100ea00440cb92a6831b00bc00887010a0e142c3879326805f06ec01783b1031a00443a28d6e876300bc22f80111afa1b546c141bb802200bc2268d72831b00bc22f87010e121314372850909362fe2017c011005e35aa088c8dd099a131c549408785fe0442017c02f08a2118c00885070a1635cc6c186190aba06ec173808718ca06348678497199a1a0491a87dd10be0ec2043c1bb05ce00bc008808721b63332043c02f08c600446c1855d110e1f6c83e87dd10be1f843ad80390376004401784511ae6118c6c18619010e0ec66fd8d7c810f004401784631b060bac6a682e70762131438487010a0e143431a849d04761b946be8b5716a2108c043449da4f605c408841bb805e118c0088d8308a235cc30c81bb18ca00e43a441bb88c600446c184511ae61864283850b031a125c340849d008a3332017c011098a00bc23592ad0dde165c6c18d4d0aba06ea3a4c8e31af91c5e38b803d0072315238bcca5006a31aa017c02f0ddf00446b5449fa7963682017c011005e13148d9849f0dde49a46be8405053229c469546ef8022333224fd1b30022333417386990ac6004401784c50ac248d43ed907d0b2e0ba46a6849f0d9235f402e87891a55165e0088c9e80bb0a6402e43b18fea00446b6412d807a29e43ea40a594c2298c2638a688023004409680a5005e131438987090e02141c28686150dca497c3a442f7a16214c440f41bd8a6242c20ddc3af0fba217c3f0876905da186c417863f03721b243a4412d8022029401784c50a16142428686a50eee448c5e294490aca1bbc23540a584a21c5c3848701118a102c09a40118a0e142c00880a50d3a34b2052c0a505ee316466180110a0e142c231845f089e1a7424b8c8f19a6338c0b8803d020e04b40098643244904b6669839d1986316402c822b005e1314284850d07621f5c39e944901324412052c0110452029400987f50b2e203c231845f089e0f7c6528d0f1b0e31ac6c881710076041c02f826f073e49ec3a887570e7e40ec39e87652142188444a80d5025a4b340dd81bd05d21fa2407c0a50cde004a2cbc011014a004c34d802f075a004c26294490b2d0296008845f0aaa0044052827100ae141c285869d092e05c40ca880f075e48943ec87430b3a1824641480f8a0e142c008869d092e06540b8880f00761554052827100ae31ac02c80830eb621442ce86091b41203e2c9928300211e2653884048f0f1a6c1e54133807a04cc87683b08e93141c2848535113213242638aae8cdf06541ef44a58a12142c47e920911fe32aa1efc5070a161a9424b40118cde0f7c00887f51b7d00461ef80110cde12943a487f508c2329a1f3c3e7001e16323a4c7f51b0d12961ef866f094a1b543fa8dba894b12942af92350fba217c1d683df0cde13142bf87490eee11aa3a4d2ad0fea35522bfc55f05d64f9a1efc4a5002219bc262839f0e920f7c3c3855f0eee3294649846b246a15fc21a92ad0f12186c64d47898abe08a43eb87dd0f02217c31f82eb11ee16e42dd881d14e234a23c3c66f002232fc3bbc5070a161a940c7849687bf00443808709098a1b941ef92b1197d0f7e25280110e921ddc2b0802f007e0edc3eb839f0452131436a8d1f197215fc2288de30c320f7c20247779b4e1b546d047498e92118465c47498e021c2426286e50a1211842268cbf0daa2fe4655849b0e8a32a2252c01105ee235464740118cde0bdc017801119f6330c67a855704560ed418784a519ba4aa466b839f0afe1df43ef907707fe334a252ccfb061e08ac67a874909490c3e30c861b061e338a3a4c57f0fea335a252c3a1076a33ec2ab877d0f02203c437862d113a338c9568868876b16e42dd8cdd14e23312008c0110ab6157c7004011807604843808709098a) (ReplayFast.packedGroup 6 0x3482f410f801a043a0c5c00d209504d600687188263003410240a1883a475204ec40900b6348c2174091801a233c1eb407b8aa218f4426859e801314ac292800880af17fc5c3400987ca00241e440118a5618fa007c4370cce11d2006c00f0022003402080fb0122007c0ea9284805f14ec29985ac80272c6485a8b1c801f003c02b8c7100f63374008800d08b2015c6c58561007200bc1db8ec11ba21f5c3f0827504de1eac3c680131a260f0414c8d3908b602ac154828f1baa43e41a88359063221ac6ab4057802216f4006400f8022003422c800f0026015c03d809d18b2334c01c83b50aa60edc3eb87d90e7e1d0c0508427081216743218a4e814301ec62c80571a4e293c321921d19e9027602b807b005e155404e803f076e3b043eb82750c864ae439f904f258210241e4926b00a62b9462f409d80ae00bc635827515c21e143a1921d1b41003e04e8011001a116403d802f0fea003c6358cd31b0e00dc20481351a1e04c46d0855b048a1e0c827926b014104d601b802f04de37ac3f6878d093d04c66d082990143128c698400f8fea027403d800f18b231b42b0803f08120edc3eb873f209e37ac9358c5b0946317a007c135013a01ec01780390142093490b8ec10fc209bc03e878d078209dc2dc8299005e485c3f087690fea004400682890812062c007809903a60dfc251813119250dfe0178131192d0a2668884a31a6909de3fa8dbb00f60274126802f242e1f5c8278ec104de10249358d1f09463512126c7f519ae33d4204891b0fae1cfc8278deb24d6330c2518cc481431a943fa85930022141c285850d0142335c02d8409144e28a451586630e4e1a3467a8883118620dc109851481431a942c9802f0022003432f92170fae1f6482787fd0142093421e84f708cd093601792170fc21e341e082990fea004400684651a6a075405584a481431fd405084091b750286935842f1a8a17fc8288d1e813b0044006845900f600bc076809d1906368467a8db500720ed42b083b700261f5c3ee87d90fea117439f880710be1ff46dd845b089632e42048e011bc60f242178619020e4f8421f857b0e3e183a04ec37f0022003406180ed08b204d403d802f049a1fd4352809d18d6334c6c3855b00b610249ea8d0f01421fec3d5904f24d634c4154845d21f2116c65283190642369c95e8d528143161c204855b045216e41d085090a1a10bc21685ff0c16180c2d590bd103e369c698884305320a243da8a89169a15f4865409d826a0044006845901da0dfc12686a50fea164c2dc80bb018601ec27e855907be246c3eb87d90e7e413c3fe84a51886335c02d84091bd649fc46183e5078e10b413b815b0426028404e87950ef5129648d87e10f1a1f5c3d587f5005e0044006865f07820a642338d111a6a0aa422d90f9051e36fc18c832106a221ac6aa446792361f843c6802f07821f643fe85b9002200342868409031610bc21680a10c16174426f84f515790f7e03d8c5918da00fc20483b703161f5c3ec80a30e7e1ff462f8deb085e316c2ff85ab103d093603d802f0026192c304824d076a316490b8ec10fb2190c3fe92c1081210ba126c07b005e31ac669824d25b50dfe0768011001a116403d802f0e261c04286837f08ce004c1ef86150c9618246358cd315664f5456044678022003422c85070a1a1fd42338d870812302c85a8bba88cf04d435287f50b260dfc076807b005e141c285850d0ab2119c62c8c6d007e10241db8ec1180e302c60787d70cc61c9c346873f110a37ac3cb827888cf246c3f0878d087a335c232c02f0022003432f83c10532344469a81d526f22b9221ec0110a0e142c286805b081210f4461437f81da004409a807b0a0e142c286837f07be164c3fa86a5190633d46da8dbb0ac21024450843d980e302c60782130cc629421efc07b005e143400983b518b23b0432192c108122f3a1dac55300ae01ec8e3824d0fae49fc39f82750c864a2c527437f8022003422c8da086d31e143a19288840300dc83641f38806498209ac1f3040204d409081970022003422d8368861f00dc137909a837715740dd407b80f64ad418783699b0600bc008800d0a0e142c225845d092e35cc64f84590d0218649e68d6a861f4ad4008800d08ba44220c6c61924d900be5238011001a117403d818d094a0ed40178cfb191e0da434086a5002623c402b810718860c3c3138cd324de1f5c3ee87d9100e217c3a186ff087a18e42cd846f0e3e1abc00884fd0c0a182487e436980f612940178c8f020e33ec1da818d05ce004400685070a16125c22c8171032a1c5c6698c590aba016c28283b703721f843ad807f01da1d3427a8380805f01ec47e818d05ce00bc177846506d219bc313856f0ada0f7c0b891310da6324a017c011001a116403d83b511fa06341738011001a15b42b084670d4a19bc2b7805b0b2e4f0493f802f01da35241ac81d5019613d41bf459780f60634173826f0da63492233c07b0ada32fc47e818d05ce004c93787d70fc21f643ad87430b2e32240ca846704e248ec68d446780f615b400983b5197e49bc3eb87d90e8640ec39f8057007612940838229074623f49e085f90d02119c68d8deb00be44d453a827f0e79165e39f83b50ac201ec65f803b04ea4a6a1dac18d05ce142c28683b50b2e44bc3fa8c991a36))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b241fe8643212e24ba039c0fd18ba2294a248bc5216601cc2c2809107a616bc0e485631c9a4e3c4b2817103f60d1c41d83091c7a06ec70240739c5e143c07a8c5d1c8637ac8508e4508da42dc05683fd0182125c111877700e606ca4b5c363080a1b7c1be49698ea21d543d5907d0ba61b241c0837d05ce0bd41a892c31e15253e2c2847f0eee072407e844b0c2618444a7937910c60f641fd847d097204d24b2c47f069a23dc33e849707b245d49bc49639c820a6471049619c460a64721495fa8920adc959495d812624024adc0650dd615fa4acc8c31e4e3c94402c409085e1fec402904f0eb6410403f495588121fd24a9caed160a2bfc8138ade92a3172409a494fa1f64bb4048494d8d261cdc11a92570c72119c2e48c4e92972bac57b8af1204e2b72435c34f10d5252617e8914928f0d8c372838085134fd4475828904cd251695a82fd26d10b6e16d92fe915b2e2c5778bd517b22d744568a5a928705bc33e82d1067525062c1867e927f0984018493d88122f9a49dcbd316ba2f545d59161173d0216948808492732f445ed8b6b17562f641018bd4926f29a452b8a31157e298249ac37d26f60e02059c0b325c524ce108939e92630d6416f8541189d07fe0f881ff032d24661c0891906f910e610e81c9017e10e43fc492da30e00c4495c6e305b124a62c3850d0ff124962d28639049a0df2491c7250d19248606080bb0d61071e02481c6923f0b441be491d91fa4d7499c491b85ea0c2408f4679840a19e20a0c1410061245e38289168d471a8c057491985ea0db2446c88d026122a605c88a8922f173433b411d823a11aa48ac6c5261911ee23d849691ff23fc21e491388960332488c1ad026204541b642d78176030c018837d035a0b5a487c32305c124361b6837c87df0fbc829490ba16214bc9b44909801a0f62483c50d04c91b8e382835d06751b7e36f86e2920719dc09a48ff8e0a0d7419b48fd86fa29641bb48fb9e463c241768e8691f302fc3fc48f786720cec17a834e91eb2bac57e8ccf15ed23ce12393732162223e1b7888e91e319cc19f853c91bb0a2413548d5864e04d2467c227069a0c9409848c59e2e102478c46bf823e00c216bc2d706d919e635f808c8ceb19d433c808c88f711ec23546e38dc604d233dc35f03920df233bc67b0cee0232146c2a1038a0e44146835f115f088c09848ab9c920a6471448a38366130244cc5c70269223e2988c4e911b120424b4883826a0db41ef867e90e30d7c1bb46a386be04c234bc6970d4604d20dec1bd25651b1e31586c690d74ccc24b48698072154c87f484d85ae047a421d3af282d20fe0c08189026120be05480c683c3186c0f0481da57a203e88b802a901b02b41fc80cd0a72431c136c251192204c41d2826c8ff309ac44583a502611fd62ac87ed99a2221a0e7c48922fd072e0e781cb0261002621787fb0e7e413c00487808fd310243eacd27078b0f1421747b5820e51123cbc7d9081222aa3cac22309451e4e2a991b8832301642bc92928307060c0c881308f13112c064477b911604c23bbc0fd01ea04c2030c06126891d96061874c8eaf07dc0fe811e819f033c372474d8caa4b3a3a4c6bd06d51c5e38b89fc8e8b0e0499283168e331af425d47179662109459b47138abe00ec8f6470f88c2113475b470b8ab6157c77147098daa1bda380c48f245d1bfe21b85ae861b0084011801f0b4a0c3234dc643084d179e25c836a88e718449b6406581f601921b5c5c707f9019604a819500c904de615859f0b5e160c09b42798d360c2c1a341d7941e2e842128ba480cb011c04a819100ca49f421f40658bce2f1423985650b5e160c0108065012a51240eb86110c26124400f81f904f218f435c81c9036d09e636486c7035647ca032c095032211cc03280470aca179c2d785831146075c3088613092201842c98075071a10dc21f836b056a09e2321c4b907f9179e249809484f3179c31f86430cde09e44fb86ef884a2bc2337ca0d084a2e3213cc25304f1190e500842516bd18fe9d58a108bcf2bdc50e8b9117c22d845d982530bce223231eca2317ce10945ff41d783ae025202bc39f0c36015a31cc38d091a04d2296c8d7036d015e2ab86d5107e1e0483e886f0ba6015c6fd43e78aae16e41d0849b0c3220fc29687f3101a0f9a314c0bb0061189e1b181308c1f2dcc5b6842316e1182e26684c7154d180e0d881ad006117e61c6870b0dca0df22bfc56509a6011c2bf45db88724de22dec1ef2341167e1c781630261165e11080df026109e613c879321a115fe21894228afb2be44fb8af7086232ba2bdc44109ba47322b7c82d056915b615480b68a1b01b4034813089a307dc863902d0be6107a165c03b00561f7442f87d70f56041430d84d10afe499416544d18ac21342285c2ed2579142641790ed0055141e597931117ad141658684c71621003600688ce89fb003445744df801a511a252c00d190d128e0068ce0893f00346464467801a176a232c00d1a9d02be00680ae85cb00341724137801a04da22dc00d19fd112e00691a884db0034136443f801a451a21ec00d289510e60068dae886f00348d24427801a43c21f2c00d21310f7e0068628878f00349004117801a045a1dac00d23790dfe006888e851300348814277801a4372126c00d0871081600690aa83a7) (ReplayFast.packedGroup 6 0xb2e7118e1b1c3204dc712407f8532156c03f80911ebe3d842dc8409175a2a8c40e91d317c1024614c826f129501fe7218e471c8a16e42048aa3103a13345f04073856e512485985ff01da01cc633807f231e448c87c930b230e1534852801f00da02447968e2b1e721ddc3f684091e423d0c193869a81230adc03f8587230e01a4036801f002a4c2c85291230ac642cc0398c67114a51240488f250eee0664972843912da3c9c2028409098a2eb45f28d471545024615b807f21f201cc452944901220c9c15b918700d201b400f8015261642942c390b318ce18443218776812301fc4af82b7230e01a4036801f00a64c2c85291230a9a43e48c78587216601cc63388a5289217fc076938f0fea230c44387d90fb61ff483e84330eee0664985850f0a9a094421c80910b76174c0a78a8d01b22a6a048c17112e501fe859807318ce03b403f8f2d1dea03ec30980fd1c56016416585850b5e153437f809101f638ac2ff80ed080e1fb2048c5850b5e15340768091039219444b246ff9dea38ac02c940524fd0b2e03990b300fe184c77a895f1e0a319c8528f391e4207ec37f8f4283f7170409b407fa16601cc4af94490bfe03b407d86110c260b2c77d89630b761e1c2c285af0a9a40fc78a807f080e0c6c43181fb103b504c21741fb8d921b5479481d508021a241fd407f8b0a16bc81f854d21663bac02c80fd18ce03b41e98091039225940b881fb068e40f401a896900fd1e1e039895f059642cc77d85bb1dd6184c63390a51e4a3c5437f81371e4d1bfea2490b7015a0ff4061868911ae1b742b186fe8d130e041be845385ea2452165c0fd2166319c15b8bc50b2617fc0768559059616142d785630d121fd401c8887080e1f5c3f087d90fb643ec1e980910f561d6c3fe907d00a601fc21981710a1e114c1a6834f05ea30ca229c559266622b477c8f23018616ec12c85d31e3a1b2441d838106fa0c5c78482e706a2114c6fa8f1a8d1316142d785630c26184407d90b318ce51242ff8e1b1c5a16ec12c8e2703aa1a249c7878710c610044a7478781f616142d78563216638b407e8bc5012225940b881fb068e20ec1848e1d0376380a344c3d90d120f4a165c5590c26184407d90b30bfe03b485282cb110e4fdc45087d902e21ff4219850f0f0e0d341a782f51866125a3c3c559110e1f5c39f90b302e2125c2368ee921423c5a165d4492166388c70d8e190b7604dc71290b7015a4b241fe80c31c4e096471685630b5e160c21b90a70dba0df212cc5590daa41fa09bc0a308124a1c6f54073856e2294a248073026e09442c3912321f24c2c8c38c910ac6429400a801f00da01a4308877712ee096213fc40904f3334490b42599fd20adc98590a504a232442ff80ed0872485c3ec87fd1fda10bc204896d1fdd04de09b8073178a03b407a80fd04fe16142d7854d0ac6096413c85d91efe401c9ea82eb05de0b9c7e789751d8509e607680f50c22184c07e878710c616142d7856304f20b2c2cf833d03f607241bb894707b210049bc4787a1f6014c3c3425984fe01cc09b8fe9056e01d4859940515ba16142d7854d01da0964999881d07b109665738f7904b249fa40ec05324fd09fe07690b312be01cc09b803704520adca248bc5214a4f3c40e878720023eb47bf839f04de2b740408af104fe09f43a884090e7a2ba481d900301fe225405683fd0632237c48a47878ac21944165c5930f0e0d3c17382f50612197c7b58e9b1f26186c16593cc84f315841a6834704f205c417382f506120c3c7b58e9b03763e4a40ed3cf006e01d4a0280810eb61f847f48561110d04de03982b7114a51242ff80ed026e09442c3918f22464c2c8c38c911cce158c8528e6d003e01b403480fd026210e490b87d90ffa10bc204896d1ce504de4af8073056e03ec73380f50c22184c07e803f026e16142d785631cc225e440e859f067a07240fd837707b20f4c4a38689a6f210044314137807e03f407a88a5178a39844bc938b103a05c42cf8163067a04dc0548689265e0ddc2b18e51125a3a0c0dd80491c2920764bc83190f0e0d3c74182e705ea0c24728881d1c2925e61a6834704f205c417a83091d0639440dd8e1492e303ec725407392be0adc4529449053225c4128858721f24c2c8c38c9102d6429400a801f00d218443bb807312ee3e6a039c97104a232444af82b7230e43e40b585ff2892229414c80fb266201cc2c3930b214a005400f80690eee1844029855b01da1fd41d988a10fb205c43fe84330a1e25cc4bbc3270c87109c321896b84a2324421c896b25c925ce7ce8409092e3e7c64a844107f925c614c85ff12be03ec9988073178a03b44b885850b5e158c07a861301fa25cc2ec8f5d1f5e4f4c17382eb05de3e6c7ca8ea112eb4cbc02481d103a525ce2c280ed0fea0ecc4b784070fc2324487d80910eb6014c0e4807f02e225947ad4971853217fca2488a512be0adc07d933100e6429407a80fd12e23d741378afb15d62b74578872923f20e524b8c55b053203b43fa896f19223d7c9f4805b081222847b08171216e02b41fe834d0182196c623938b006125be02c826f26d501ce4af82b7114a51242ff80ed1c82317407a86110c2603f41d987d70fb21cfc3fe8433085e101c0398587224643e498591870ac605ac721801f0a1a10e42048e4512db)) (q (ReplayFast.packedGroup 6 0x43ac0268f1f0a9e172c9fa8643118a1f522e5d0ff006a118474343bd806603b403981e112ba172c1de8777090342c4297804b048e2514972826709010ef6025824703ea0ef405c85d88bf309cc43445d985fa24322e5c95d01da03f4039864b0b961ddc9b38ef90fea221c2dd81c9118a1f643ed837d07ee1ff483e81b51e3a1736219860b0ba5172e076805b03ea4d9c78f87f510d2221c46293f50fae01b448390c10e7e196c93841e183c210f68758e1e86cb148c71241e19cbe0e7c70f8247216246cc17e83110a5e242c1338e311c7e39547318e4f1c1208ac0f0429b83920d6c1be40738532156c039823f1f4501ce11c861c806703f407a80ed046a02ac95981bd0a720d94039829b1e6e388c2a786a325ce01fc776803303210a6e13d80fd01ea03b414d843d04ea09e221ed2b30a7248fc351835925624b9c7e98ec91f020ba49e9429ba56614e4055827b046a39ac35192e700fe38d4060809184e2254a039c1bd016e02ac11a80fd01ea01cc048805b0b9606f491f80b704f608d4076895902e20d3c1a6836f146e0a6c3d086a30f9e196c1c98baa812303b47148e2503f215dc2048ae5085e014c94787fa80e74acc29c80ab046a03f407a80ed00e6172c048423f806e08fa048c0b704f6024413c8275087a3e1c4aa8f7c80e74acc29c80ab046a03f407a80ed00e6172e026849f8d4601fe1d28223069901ce05b827b00e609e4138807f087b4b9c351440f806e064213ccaf115ba2bac57b827915f90d969598539037a48fc13d840f26d20d94168849f0b3e21aa207c26727ea252a039ce6500e639c21dec2230296125a0c8c27303210c361a68221120d022604481a50c060df2163c73f266a49320f0c5bb03c10a9e5c1859a852f0bf448a837c84f346ec86190d6847f09d487f4117979e2d745d58bd515de10442078271054d015e9ed834e805b1844016811700ae42cc4588c6712ba169c2d287370779045e02b88830c2200b48598057022e22c4633823e822f184402b85a70e6e257408b926103e6030c4a687650bf2172a0fcc0ed1c46389409b832e822f015c39b895d005a0adc2d385a5216617fc0768c67022e1c1435e88c7124a030c10f893a822f10f413b90f91e323c5c09b8ee8805b184418681171162015c01685ff01da03ec0fc840704f217341c7838d1922176414b826f0cbe358457382c715d1173602b85a50b4e0c3439b895d077b119c38285c70d7a203485c41f992ba02b445885a70b4a1cdc85983d30e9219c40fc84270c7232442ec84ab18a2197a186c0571106045e01680570b4e169407690a501f6184408b80ad116225743a481f9061a324463985d8861b015c3088117047f169405690a50b4e0ef20fccc7f04ee398208bc0fd0c2203d401685cd01f6015c15b87370bfe03b44ae823f009a498406180bb061a194408b869b04de2b7413e8ae90c7212340fc430d8b4a1cdc186423f80ae257407e861101ea0adc2d28737047e43e48c38673087a005400f806d12d609b211fc5ff005a03ec076823e861b43e48c3826d061a10f22e6c057056e02ac9bf894c8b97249438281f98b9a172a016c057056e03b414c81f9112a22c405b80fb107603f4308802d0fd9229666883b2805b02b42d385a50e6e1a4c233847f19e20d8c0e484b9124a00b40db489583f2015c441c5a510c64ffa3f6c0fd0b4a0f4c33890fb001a109c0e4830c83f307e4458829901f603b415b80b70fda20ee6488c5d12de17623f6c057214a07e405685a70b4a18441dec95d0e92119a0fcc29900ae169c2d287370bfe03b407a82b70c2203f441d87ed046643e48c38673087a005400f806d0a1a18e4186923f01860ef40fc483b9922495c69981371a6d1fb630880570b4e1cdc85987ed0d261a944a6895d26ce4984406c0c312491fb630882b7053203ec85280570bfe03b401f894d07661f643fe842f08661e5c3f6850f01211fb67af84091ec11e5e72284091c8509e613c8e668f0f024c48246ff802a4b94286469b9f063e24291c409085e148c935427f9cda399c13f8e72847f194401b93cf047e02043ad87e1242e400480181371efd08fe11f826f1efe3e0c7c484090fd9194671d8e6d026e39ca321c23307fe2032259d2e50bb507e6119891712d607e2240c0dd05ad001600282ce87ef02b420084b307ed0f163bf8f0a864f1ddc2408326865f03ec70c43278eee0db41978882859703ec71741379bd610241e2407f9c6638d471b8073807e1e5c1d94057a16617fc452895f056e01cc02692610dd615944ad83ff2246015c03f8f051dea3ce40fd8f4280ff01fc05d80ed022e04dc19380dd006203fc1658dcd1f121ddc13781ad15ba09f457442cb806e08a49e783a101461cf43a887fb010210bc13784091f0504de7bc8fed03f63fba08bc0371eca3edc7de826f013901fe4b88e3b1cda07ec7394057914a01cc2b285af224607cc91386eb214a49841ff80bb0186256c026895f056e42cc2ff80ed00fe41241658643064e037401881af0ca208b402b8c9119b204dc66a405781fa03d40d793f70b0615c42ff80ed084e1ddc08b81ad023243a419d834d068e05c432c869b1e623c3c7a280571e7d1a6e4028f351e760f9c79946519dfa3bfc2048bad17ca2a8c5f08bdf0e52483a321cef91dd23c5c09b8f18864f02ec111865b0699) (ReplayFast.packedGroup 6 0x6449b580351e4a118474540858a9e0a6401b81911ebd002601680fb0066185415b935d01fa03d42f685eb0e2a42942ff80ed010a08cc2c593ed02d6005400f80210a1a02742a7857700120ef4088829f08724b9447e904908060d6c0da87e91dfe3cfc7878117026f1fec42985cc822f15dc1cf873f24da493430b862308da112479e411181da17fc01680fb0066185415b935d013a42942f680f50bd602149f6858b02d6007c38a80fd0a1a153c2bb800900a6005408890b7217e030c0fc41118fd20ef42bb854f073e3c9c82489591dfe471c97287d70fb21f6c202926d0e861ff483e84c50b3610cc2e982130d5618c487b400984661c54076843911fa06d485f83650452002204ec5ff005a0adc85280330c2a17ac07d80850e2a03f49f6850d003e00542c5816b04664d7407a85ed0e1a03b4455827d0532156c01b813708724b9414f88fd08063eec1ad81b5244e045c7e085b9081202749b4881d04760c2c088427d84661c5407682c7087242fc0fcc1b511f904de119871501da0a6401b8fab114a10e420488fd1f7606d485f4085873e4d7407681370a9e15dc13e829f03f20ef482482cb045609cc0c89289010a00d442481710f021fa474680871e1e11a430d8f4485970ef43f48eee83f303b414081f90456002614c800884fb04dc2bb854f26ba03f407a80ed12ba0b2c1de832f04e606444349307010a2bc401a8efb04fa05c42048e8915d23c9c05690bf010e2452197c0ed077a153c7758ee50fd221a444385bb1dde4fd43ed80ad216e42fc83e80c30ba61b2434442cba6ba1c1c4b18281012207e470d80ad259242dc85f85bb1c4e030c0608259123a23f40188e2d036a0db49c5862511c1024601f809085030cbc14c82ca826f4d7407688ab1de60a0414f82c7053204dc7dd42c78ca23d0214fc3ff216d0a069ae8ef31156016c07e80f501da257414082990a463cac7a0936b118602b485b90bf27ea05c406180c10d1224740188a5927160d12140cf0312de3eaa06cc03f0af2024613887928067429401682b70bfe1c6c37e86fb0e061ccc39b873b01f600cc048828101b24ad479c40d99cda403c07680370aaa09d40c88af115ba2bac06c8af685033fb4048c0ed01220fdc140829f078a03b487583bd1e0a0b1c2e5c5231e850f160768fc5058e0c362919016853f43ac1e2428181da151495a895d073e03b432585cb0aee0ef47968f0510d23e4418687772562072414d829f1d220e041be8f110f420b9c18583510f9e3d5c3bf839505022d6a2e5d00500724ac41e58edf0eee072414d838106fa3f74173830b06a20414812880f18ed15162a28247216214bc7fd894504ce3fa42fc8f788a8b192c790823f1ff50fde04880ed1c960fdc875861d058e127e2918e7287ef3a042bb8091073e399c4ae85531cc20fdc95a8e2a87ef03b413f80ad25620f2c70a877703920a6c344838106fa39441fe82e706160d442da877f1d05024607e80f501220fdc0de827b04f23e4418686a287ef06f407683c59e423fec1dec555047d02460de80b7015608d407e80f501da38ac13f804d093e3982019c02d01f61cec39b87330e061bec37e90a5056e17fc048803301264ad41de417b82f6125a1ded0b10a9a14bc875824701da0b5e4a282671fd63f8c7b881e180720642049d2b51cad00ce01980ed12c2024c02681e11dfa3cdc116854f1e2e4ac41638e8b1e6200d41d080a303223bb4119830d0eee072414d92e507020df478682d705ce0c2c1a8810500a63cec3a387ad18ed078602680ed0532156c01b8fb5032209d47af823301ba1ddc1868f9c81bb03b40e492e507020b5c17380532139024e4b0864b12ba024c79288870fae1eac78b92b107963a2c3bb81c905360e041be8f0d05ce0c2c1a8810518ee3cea049c29904f209d47da40918bfe00b415b90a50dfa1bec38187330e6e1cec07d803301fa03d4076839f00e6037487592b1058e02440f090490ca23d04746854f0aee00d487f809307961ddc0e4829b07020df478782e706160d443bf8f4483c3016c14c855b047e00dc7dd8ea508120274402842f047605c40f087fa812343ac455809106cb0d9470d42c7809a0ffc97290b70eee15141e540918aee153c0268229053200241ff8643012238ba004c39f1c8a1e5c2dc8008822f0a642ad8fbb1f8e3f042dc84090daa207206ec5ff005a0adc85286fd0df61c0c39987370e7603ec03992b501da17fc01682b70dfa1c0c39987370e7603ec85286fb006601cc08b864b077a19444ae839f01fa4ac41e5844b0eee072414d868907020df4173830b06a20fdc2bb85cb12da43242da853901820b5c06e8267067a0b1c8e38f2f078a40f2163c2c70fad172e8248f451e1e1dfc74643f79e063cac7a08f550b760fdc12c8f4c879707d448c80b9017e01fa186c1f5064a0c321dec05b05324cc411f82791f5608ec1d988c325621f5c0b88ea503c31eac1a7834d07960bd418c8fc7257a3e5a08bd2b5073e03b44b1864b022e386c71485bb0a4615dc71292b11c0600f41d987d70fb21f6c936874320fa166c2e986311c5a0c2c6458381018642da08bc0ed05324cc490b8e49114a1f643ed81170f2e1ff483e80c30176100421986891c8e0ff430585b50ba501ce01980ed00e607842e583bc8ca3148c20487d51e05172e07680f501fa))) (q (q (ReplayFast.packedGroup 6 0x241a0dec5350c162abc2648bf883672bf457b84cd14fd04de0d984bc822f0c6c1ed4111838e20fa048c5790121042e22e84aa821339747fb82751e3902be0e488b90eed02761b1837d0356439a049c6ff218102462a982a6810f011c412402da2ea125a012c15b263d00161c68130800300b400087370c2a17b484593ff000900263268690800303f407d80050002009412390b10a5e012c11892b50622065c3588009015a218a012c02d01ea03740008087004a014e0e48464804b00b400280fb01ea000401282b726163e4407e80dd0122014c043848b01260664057409381ba003448c8c570549021e01682b7000a03d407e80dd0002024498580fb004a17fc076808680a700b415b800501ea03f406e800101224c2c07d80250bfe03b4399908b0c2a17b40048777039202740434025805a037407d82b7000a4c2c049810902221ddc0cc81c9004a01349728403244e014c14d837d122a02bc71c85350c164bec6024053805a03743bb81c9236e218c002938d0755009601680dd02221ddc0e480250702045c18592b106fa06b41a882e701260a6c48a864b033203f42258109000205c407d82b7000a4c2c2ff80ed12ba02bc0858053002a03041ea83d91006218a029c03100a6230c7b18e99053200d477581911e55042e14088ab12c6042c2bc8271073a16ec70e8e030efe38b2057c0af11ea13149134117805a03740888777039200941c0800101f63bc2012c02d01ba04443bb81c9012603ec15b8005261617fc076809d004904460848093000200b407d82b7000a4c2c2ff806f18ae0444026895d21be0c6c1114111830a03b4012c64b0c3a00949b381e12811042e7028e1b1c9a38f401d90e28213122c00040dd8e061c5430a409d805a03f407a82b7000a4c2c1d588b711fa0b6c1a34093800203f407a82b7000a495c048c0ab2566475429c86a3001301bc0b283da800f15e43c78cb4800300b4000834f069a002404282b7000a4c2c9ed88f703ea01bc62b86150df61ccc1e5891901861e1a000c009005a03ec15b8005261617fc076800721d6091c858804b24b6153406e800300020244173831105fa024c04e805904e606449b580351d6102761168d051ede3a5c7bd8f69073a1fd401c8887020a06ec0ba81730c361f5c85192d70f5628b43dc823d059902461738fa31eee3f9c7fe85bb06220bf41ce8039110e3aec7e487d7020a186c12d87ab05060b32000c2e71cbe38c404e8e551cc615e4000800b07661e4c3eb82fd04aa1eac5378e4e800f002401680fb056e001498585ff01da001c043c61d1e4202440124007805a03ec15b800526164fd400485ff01da1874a04854f004a01640c8857926d6001c01b8035243a4d9c77c8e87109249b404384691e12186c79140dd9ef23fec73081e11fd102be57d8aeb1a8e29fa049cf5b01263a7a04ec2e71c7e397c7188e631caa08b42dd8579073a0bf41888e4f1c121dfc30d803d020a0a0c857409181223fea049c035032102462aa840e801300b415b92b3010a48fc102873b24ae0dfc29c80f5015647540de827b01fa03ec002930b07ae01bc004834d27ea09e2042c6fd1b3901ce129923080670df41c082d106d900260578339196e0cea002c02d056e17fc07690a5006618542f680fb01ea03f40028009201e39b40398f3921d6091c858854d010901ce9ae8fb71b6e1c542ee80ed006e155413a81911f0608cc2c593ed06320054029801f00da1434040843912261d443aa875b11fa1eac82787ff10a20d440da835b24fe10bc219859d0a3a42fc7ea900120ba29f439385250aea402420182cf1a2a403408484a0801300b407d80050066185415b935d0bd642942ff80ed00e643ac123809100124ad43868544801303b4004849e81234d7495a8fa480e700b407d80050066185415b935d0bd642942ff80ed00e60a7c048849f061a0ef42e5409181da3c144b883bd1f8901ce01680fb000a00cc30a82b726ba03f407a85ed0bd642942ff80ed0c962574039809100b6024c1de85771e5a471c29188a10fae1f647a181710e7e1d0c964924d0b36489c236830481274d7432580730e2a03b480280930b164fb40b5801f0a1a10e447e81b50a4642fc80b409380b63e4493f409181da3a047158e670aee09fc05690b7217e030c060809111fa38ec0da826c80e703b47828971047e3f12002c02d0066185415b80fb0bda17fc076800521d6091c858854d00e6024c042c70d010901ce2ff802d056e4294019861501f60014858856b048e2964118935d0e2a1c1c38692b50b4201cc10f85d903ea1202004ca590011021695a82d6801302b485b90bf01860a5a002c02d0066185415b935d01fa03d407d85ed0e2a1c1c85285ff01da00244b094110a9e021411982510b164fb418c816b002a014c00f850d0332027477e822d0b7610e497288fd06a20d6c0da8f0d217e3cc41d080a301ba100c79a8111026e1eac002835b1e1a0d443d5873d0592042c1738f3308aa251a088c6170c3613cc2b48f3a81bb3cc405183a10b7608b42a78f25080a00e43fa91c7098a1f5c3ed8799209e1cf483e828b1a2a042c2e98cf70d5a444204ec2330a9e03b414c803704ea02049b580dd08721d547d486c9236e41f41278fb0810b00b40198615056e4d7400494110a9e03ec4b085ff01da021477693f704e6) (ReplayFast.packedGroup 6 0x415d43f79ae210721edc00107950f5604291fd0fde0ae21e5d18905710f160e681c902610e86297913a83c300f489e4115822a078208ccacd1676166459c40058232045400282de86f70ce41fd43658e621a9a19cc5c311310cde22c83fb089a12fa197c5f508610c9e505875d140e108c504431b8a02168218ac38f12050c3629c85310b590c1648f831685b74efc5ea42d794722aa216ac707083d0b3e5778bd90b322f5a166c21127bd0b260f688f6858f059c47b42b78e6e18e2100c27504010a9601e850880bb156c02e429f8e520dea045c62b01150836106907280cb15fc03242938722165a145c73509b50a2600086d882030e24080428384e64c1a133d35f0a91096e497803284a7005c330423f9962368c440421f866e4d7c1d2420594ae049c54d41eba6be1ea20f0c1190261071e01381b124c506a62668bda825315042e489410269044699b846a821719d409a40b783c609da057c2110c89024e024928081170d7416f40738a1a4302016c0b9017e00c200ec7290729004e30a85eb0bda1402000c0b70002004c565801d01162b6439483950f9a1f2443f87a300e600b42c992d50d1a2b2432e9190805b02dc009801d0002022c56c8acb005a2b1c39483950f921e8c0398093159202148c8409380022b2c39483950f9a21fc332837b25ee18bc56d8acf23b60eaa045c493003b00040168013158e2b2c05b85ff01da28ec10883930f9a1f243d1807301162b6439492fd003a042a045c01300022b2c0168a3b04220e4c3e487a300e602dc567808b02aa056427f8ac881172b1c10883930f9a1dbc0bb812704b501ce00082b7047e2b1200ec72904220e4c3e6887f10260c54902933d28764d44094863721fd004e016801d01161844309801301860e041bb83e50d76160c8ae85ae8027004c11080b7005a022c12480fb05ae01cc0b19429038e1dda039c013016e00b4045824901f60b5c3098611003a000446882b701ea02bc1c0837707ca1aec2c18111224a44340b28327040a4aca009c0fb011618442c9801d005a02dc00088d1056e01cc04981a903c2030c0cc838106ee469c1f281b5146e197433e801303d64e441528b5483d72ca4520933f150506a600088d10cb6092416b82d506664cbc3bb409380e600b40458611003a0adc00080c307020ddc8d383e50b0619742c9825305061314205911480e7007405b802d0116092407d82d7056e01cc0499187002a05ac25940938002087a039c001003a0adc039408b805a022c00088d123261ccc1d58707053d022e016824701f602dc15b88eb27ea022c39986150bda0b6a045c2b7016e00b407d808b27ea23ac1c08379043a06a48fe80930a724acc13f832b06d9022e9fa826504ce0a2c00f80210a7214ec0f5821d05260b84044c7a70701007601680b7003a092407d82d7005a0074308800111a20224308800111a20de424684668113078c233401d8e6e02dc16388eb0592088400e82890ce61144a14401d811603dc39b800111a2021430a86a70bd617b40c1801d01110b2605b82c7056e000407d93f504a24c2c8528b251626290c598821119ee430c1c94289858e1cdc15b91fd05110b1e39b91b304f3168430a423f84a24c2c67b90a515a1042e5699333159100b61638593021602dc00088d1056e00b42b285af2246160c11f8279059e0a9e32d833884f3184c8ba402d81f608fc08582c7016e000446882cd054e0e3c3098611056e00b4999867d095e0b249859187084e21f436f90a504f10b3607d823f016e000446882a7058e08fc309917502160b1c11f85930002030c51b82cc843f164c999821f1692198c5a042db81fa024a141c283216a294c52042d79922318c1378cca8597435472a42c9a6961dca163c23f116e00043c88b25167a2cdc8e980c315090a9e0a4892085174fd4475826525da241a141c2831659096e0618a7a80e72c545938b49164201cc522410b84b6193c145800111a2078c348861108ce1164859810a84b70a2c308873700022344349863904b60df2145c0b700022344140c7370c2a17ac2f686470b4102de153848b05920a9c14080b700020a2c1bb838d0d760b1c2c984270cba2c9459d939d15090b1e00088d109221ccc30a82c7052f4e0c14b428b85920a9c0c780b714b20c1c19e828b178a250416b82cb244d0b5e16482a7067a0a2c2c98001056e0b3e13682cf04a72cac58b8ad516462d5412985a2859f144c166cb2516764e7c58f42cb8dbe116425542c989260a9e05b873326120004153828106ee1aec37284eb058f131413642a7a61202dc39982b714b20bd4153834d071e185411f91a711ae125c0b7867d1866109c36f930b230e42949a68278854f02dc52c87330d4a1852009cb1d16362a042648012854b2cb454588bb16a50a7e27a915d052f4654279428b916e02da141d0b516a90a0605b837505020d3c1a3838f02c609fa140c0b70d3a1a948fe84f90d21081629c85410cfe081213fc1c90eed09f627e8908816f08fc3c880b684f3101400f836a816f000411f825b056e02dc0de826d964a42d459b40b786fa1a240da86c509ba02dc260425b818608fa12acb3d164a2a1455f8b34849f0e844b3423f80022cba11ec615211642fa111c7370c221a5431c421f948a2c9c9818b4883f315440c841e184a2324407e87770cb6)) (q (ReplayFast.packedGroup 6 0x1c841c0837718960a340d6893f0569053e0a987c4825743ac2268195030a124c248848b08b246dc07a800128720cf411082bb057204c420e8199029e15149c982d7277a2f241058d070cea04ac347941b27224e7c1e9468f9b1a1a2233ac68f0ce9151615c841d1072151425d8e3927260b5c9de941b041619d49c8939f02560f4e3318b96829f066400080ed05ae0f4c57b814f15fa2964291917f0af90f4e00080ed052202cc2be853907a51a3e2cc8bfa8d1b00047c641c78156071a33bc38106ee13d435d86908ceb4e7c5cc939087ab0f541c944f989f2032a08dc46b02361012338c827145d198644586be8bcf0ad43ab856e8bb7176c16e45c589c2190a159c5c5056502d605a85e68cbf1b6400089a88caf09cc4694653843a23e2324c2331251191e11987f887370e741cd464589c6194a0a6c2ad026904fe0a6813f00610fde1fb85ca85670acc9a9410b8dfa042a10bc21726a918fe829841b0bee0f622f5c41d261617aa31bc4b70bea414a00dc01b120117b62f68346811f006404743ef806212dc1f7412f8ed204ba260c48723d5020e26080828bfb00e401e8e028bdb19dc0ed45eb8836106407493ec8bc31c7483445c986ce43a22bfcc0317fe108c5f3442993ee2be42148af68987178442244b781ca22fa24ed02b17ad076e0ed834687cb1c94963892286770e9419d43d5a6ea4cf21b3c1ab097905e603e81788237046c25b410b8e0a1c34388810a800b001417042ffa3fe40c42e5424d828a44020a1c143220107fe2e48367093a0b9206ec6bd0985004e06e84930025037612680dc825320b415c40dd81ba004c0a282ff00021b6400980dd2202086c886815f03fe16f482281290bfe46c45e88a1517b62eac5ec93dd22861b5431b864485ff075406e42cb95521094551424d85721ccc094918882270c441c040dd8002032c06e8129080a0f2c15c80ad0e76044c9fa81f122ee0b2c57d40dd8026093409480dd0092000441791df014e20fa126c001049a4b7a165ca7f15ee04ac57a424d800204a41ea8129002610042de85a923fa00041e587330c8e4fd42cd41f18002166a094c013092204a20c4c37d05fe2452094c1290002032c00981450002004c30881890252065c88685bd03fe05942f641298026062400086d90bd6004c3088001025207c42de857e83e3477c05682ca8253062430986110026000492b910f032e50a40b28129189e2f144a08361084d0626009821b03de184415c8bc5056a06241bb838125420f9488f848b1281062630881ef05720ad40098189289207c430990b3189e20e412681d88bdb17f420f944c8bd705140af81968bb3112c8ef45a386b60cca13cc6150bd617b418d4013802609e428ec617057109e613c848f00250f7e10a939e84f309e400983158002472c065427984f2004c39d8bc50c2213a428d81ef080a02b42789449090e000436c82b9056a313c1c091ef07ca425c32b8315128109e600991cb04f20004065427980261cec308944900021b64274851b03de07c48598a3505720ad441c85d9049b10dc20540ef8e6e0f6a009c0ef049a1cdc13c80ef049a1cdc00086d90025079e39181e68503000436c8280866b1cdc00086d9056e116a126c0ef0d26184439b80010db20aec09a82b9049a0cd427f83df03ea07b40fe86e90b920ed2126c0ef0b4e000436c85a50c221a4c15d824d056e0de407786930b4e000436c86110b4a0aec12682b70d320df485981d103aa047418b446d8b7618aa165c45d0809098e92b8951189d04ce2dd82c081df04cc8fe849701de000436c82472366012c15c83cb0be21ccc6cd88f30a3a0ad40ea844308d504ce85980ee820318fc5d940ef84c6192c24b933327ea00040018a3d15f62b9c077908b0b3503be0ac8af70e4e00044fd89f70bfe1ccc57e82b915d60a849b8919f23a650f40778649020204ca131c2b9092e11b415d94490c2200049d0865f056a168c07180e714ee43ec2cd940505961564131871705323ba47438f17253a44fa32fc83901660aac44684268ca30fd4018464f92920e02324cfe71caa0a0c7b7464780964c649b989348c8b3fec7f48f790a4a31ba321c447226d19069b38fe88c77156496583b28c733f9c72a82751e2902363248657011918de7308f7904e63fea315c55b25320912314ce6305de38220efd42103bd098e77c8f5b04de38fa08bd03104c605bc08b83a48a77008429d462595f2174457e4623819a02ac29146178e764622305c261057117f62c289088aeb04d421b85fc88ef15d423b45fb883e03a48c345f9818218a22ecc0ab189e05040ec45cd8aca446a2e5c5fb0b4703ac15a459b93ee1bbc57b459785520ae22bfc2b50571152620280ad06d513e627c91de8a8b0aa4464453b803e06dc2864535a6d243e2292c039007a3822291c2b9058603d415a452194ca1744534451d8bb20ae40fb82b48a1302ac06645018ba22ffa27cc0ad0809136e32085210c7513063b1812e82a31374347414182a205020c5c0f5031512fe05582ad855a4dfa259c7df252d12be9fe8f228943059c27f449f8a1a461a246c0011405120672e86d51cc111a62c285ac88ab0454171439196162c1a15dc39105730aec15c4451a1ea107221cd3b30de64e42219cbb70b322ed2217d401024e0b5a207c0fb05850f2e1e582c28577) (ReplayFast.packedGroup 6 0xc3e16182b90be20ad215fc0530002148452142b385560ae212ec505161d090e20c82b30835060e0c18e1f1e3e3c5450b8ee88307216c9e08e55113e3dba0bec053069d03463048f1e810f0bf48404081a3f60d5203cc5b12246004a02fc43f1e2605f47ef80791eda09c42bc80871ca6017c2aa808107621d443ad903b10a2377c1f1859c810301e47b680871ca6016421f8f1302fa3f7c2aa8fcd01a20b9c2bc82710cae017c0b880810b3a0a0c42482a120760afc8f8831906921cdc7f0861505324d747cc40d18aaa15e41388ae1061e08043c1878520761d0c8f8859d0ea6199430692a4810f208c7e6408182fa3f7c3048fe080bf03ec0be8fdf010e3f5c03c8f6d00be03b42bc843f1e2609c42aa8e53006e02040c891190ea21d6c306903b10a247c4650815d01a1021e0c180871fa1060e07680791eda10fc78980fb0305021e0298461010e10fc7898eaf007603b403c8f6d02fa3f7c2bc82711ca601640408751207604ac12e418398e6394a0bec0791eda14fc7298059087e3c4c137817d1aca060c7e885611d8213b417381710a3d060e230817d82fa11c40c18e5304863f442b285850dd611cc24481de88e3060c729824311623f42121c0791eda10fc789826f22623b040b88fcd05ce1a9427e418382fa03ec020941e82fb01e47b68fd7087e3c4c75785391fc23f3429f8e5304de060c7e8817d0f061e2c39f87df1bd63f64238926082fb10fc7898fe10ab6000436c86111d5e00ec6b2824302fa0b9c14c82b9016e3e64026931905560d3c05588e5115d14fe29c8fcd0002461229cd32b1f99060e01d8561076e1f5c81d812b226901e67e680791046394a03cc2b905523e6421f8f1303063f7c7f082990a7214fc2e68fd10586014c27e82e700f114fe29c82b903063f7c2c38fe1087e3c4c01b82a91f3216ec14c85ff05823f442b285ae8a73060c7ef86a51f9911c621f8f13006e0ffc238418385720aa47cc843f1e26060c14c8fe0830710fc78981831ca609d4566447187663f420c1c2b900820abc6b2847101f64c640c143698aaa09d41b4885686cb19cc1b2451f83a2062e0c592d889fb0d3c7e6443fa56a3f32129c6a50dd501963ce806481f3010498c825301f210fa0edc6fd03b512ae286943e89470abc324445188fa09f2217c5650de102de00086d90d2a02dc15b8378831b0e8c0c64391a3de1a421b5c21120990d7e5fd90b517690ce61918004860b0ce42ba414da3de0532149c65910f90a4617692c2851b0e44567424b864a189c07b418b80a6062a11ac053000210ba110c4f5222907e65568bb717ee2afc60241d3976a2aac5fa8abf1805047e08f9020838f2cec58f8b252462290a0e2c2290aee0f9a0d2c03503f1063e1cf805b0e8106069c48a5f02ba29520b6c8d706d61b920b2c6ed0d0d058627e83d88217042c5e5415397ee16645fa414994fe2ab42cc8aaa828f14fc29b85ac8277114417f4071846601c401841399f423c7414c8ff8823f3d3414c8fc08237385413a8e9082172f1c2118bcc81ef0ac446a409382161212029c053057603dc049818300360692029c093017202fc0a2805304624ad43584053812602e405f814500a6006c358405381ea047c04981450956014a06dc93b165d024e07d8493000216c400d8092815303b42be40938126058c110838f0896046c28f81490276051c06d82470b3e12440cc812105720984054818f27e9046e0498163071e1ddc15c87210126088482a81630922122c15c838f0eee03d4000816506ee21c406081b5035a204416d40a995d62bdc53f872f2389024e049814702920484248849303020ddc1c68221000203d415c8777051a0bfc0cc8290812703ec054809304420004892910d02c2046c118804b027202ac0a9824b0a5e4c6c29141538e0e296449a411b8126124c24880010b620ae415081c512420b6c57791ff20624fd2054c0fb07020ddc35d838d0922024c1108001091616f488682b9054202a40e286e11242152c13e841f05b502a6049800109264434892837707021aec05485b10572124411a892102364a8444482ff27ea1a3208dc5b10112150c9fa8aee815308c4025816d0d6214cc0e3409381ea088404980170152046c0a4925103a5046e04992b50152047c25584648127088408d8093028e052495884f5068e1d340a9429185262f249c9411b800208842458493023e4ad42558465030a12443f1830b023619ec059829106be43d429c8541014219fc36f840505b5046e15c800105fe046c06082da8237047c066830506fa13d408d4305833200041b881b5037a4ef416b8d4727250b7e1828380846f0aec0c141b1800216c20d6d17f056a172c9c641978aba2a420b2c37706be06b40d8835b127e46d208fc1650172030c05f8145023e088483580fb1889059607d8221023e065c0b2816103fa00048db849108c218fc00d892105b508d611a82370d8602220cbc461032d04c615d813082570a8415c411f82560884061811f046e22e4835853301ea128c17a81c90b3e0b7a08fc12b018605140c2844d20d614dc05f81c9023e036c2a2c2bb078904de9bc813687a70aec4894293a77a471416b4195a39a43d414a86c10975054e15d82b91af20ddc0e986bb0362054c3488346825704ac0c2845908be1f8c11082b901be0a4c054804d02a7)))) (q (q (q (ReplayFast.packedGroup 6 0x1c7c281887f02ca1a1c44986f32775140e38f88651122140a2e4cf91053222f2276c1d506de0dd42e4426380021b6438284ed04c517ee2bb8e688bd30bd445343ef80021b641f745db806e382a2ecc4f509d65132279c03b09e5163e7a18ed109e71c4c3c587670f06201c17786f720e2132c83a42cb800203e2004c009092d060e9fa818285570b2c4f8428f85560a3a196c45f00250b96196858f04d60084172438980021b64279400380060e2204dc00301351736001923283d3000c0f445bd80061d3a2dbc0030df1168e00188408b3b1b8436e81348b2b143413544c382c6130a2c6cff90c123fda293c7170002149a2bac54506f915ce18990f284ef1b4c15882768adb47f484b45678de6248a277c00d21f507fe22f849103fd0b2678c8f1b09363c720ffc1ff0ae615b20ffc2c909de159c1dc91a70db21cd42b686e5019e146c0f1858708c207bc1a690eb061e07fc18b42c9877215b48d386d909de1cd42b986e5222a033c28d858703c60b222b9d2f9075515b68d382c285d723ec175805905d2017a175c2eb11b1159e8a684ef0e6a15861bb86bb0dc9105e20b823685770aec9a1451f8576147a251c2bb094502de15d80b689570aec255414d857605320b0c2bb02c103de15d80f680e70aec03941cb8576072a2aac2bb0f1107fe15d81fe88ab0aec22a453b857614ea1bdc2bb06f5045615d811484bb0aec12e427d857609f213fc2bb04fd152e15d86de8a8f0aec467425f8576097a2a1c2bb11b9143615d850c8a7f0aec2ed45398576191a29ac2bb0eed003615d800c89bf0aec26f446585761192172c2bb05c9116e15d845a88970aec2254521857633c221bc2bb086d109e15d842684ef0aec13b410f8576043a09ac2bb0269141615d87330d7210da27ec19920c22e8a27cc211237d0c1615d869f060910ce2198aea88cf0aec23344ed8e0a19e216dc2db0002513219ac2bb0c220cd2261c2bb04361dea07cc2bb01f1127e2f791ff0bf512361ff8da488e3117c02c40d98c120362228c299070510fe2b28468884b17bc0ef8ce882cb059436b43c580520fac6ed438b83ea168a1c4c38b09850dfe36a84da86af225c4f44209841227bc33842bd9982127a151d237249508be2c3853483770af474b41738e6e462204dc17502e642a2015c0030aae186c01a802b20ee4f3436786cb0fae1f6415281bb040e1eac148819d0a16186c082822f007a0e7415183570b761e0402a837f0ae6208202ac05501361cf2151c66507120564082822f007a0e743df87c30f7a1edc43f81e9108e4b5c96a8a2d0ae618042db82a30bd10ec61398c6e8023004431d438fa0620ae418782ff27010e3609d82b886ff1de444292d4832f082c63c402b832e00aa1a4c04b01990d1600093d682a7054c57a42f9871e19f41bf41658dce0592160c0ff0b19011e02382f885070e3448841ff8df607fa10cc06917010396072879a83170aec0c542178432143c51b8053042d045e119811684bf08cc329418983120e0212ec21d1151092e15d85d883bf16140ef41ff8e0e07fa121d15f143509065b88b6d0c1e10942464209840e082410589ea846b08d430741ad8c12255a063c0c70e4e1ca45d940c797fa1cbc5db406785323e9a02ccee304863b8430481ad1da6019c76280c70506385c02c8e9d116617ac1204243818e090a0d6c0c7035a3b84121d32b1d7d06b61418e17035a0b0202cc059007215648e382730af21f5c637927f09da30b481d8607041e419c65a42238ace1bc20d6cee300ce3b1413a825f27820a642b68ea680cf019c2b280c7035a019c06382231da610240f98ee31dba113476c91c30fe21f946f5824284470ffc1114243885e3a72111d26100cd06b62348ecc80cf06b470b80471dc23b8c30482230b2a3b4c063806700c209069578ecc84473b847718609018e0ffc5eb41ad9dc206b41118ee121d63a4c12f83491dc5088e7708345018e09d456b40c785820a0c70b80c71d8a00e477183b30fc21e342ac822304820d241d840c7868a00041258ea7009a4b1420180ab1dc6088c1ff8ed30b720a0c70b85ff12ae47bc84b80c723024c644728edd09e232ec1a4825f1dc2184c21384511d9a090c204825c868b43ac749424b84463b8c2dd82831c2e17fc875824b1d25088e75f83451dc20a0c70b82231d3a09bc8598e92868b0a0c70b827505833a4c82c824684970a644ab42238506385c11982b90552092c75385ff1dc616ec8598e93006e0d2421f82c1078a3b1411182858aca448a125c24b0506385c1548ea71dc651047498037087d092e77182b90506385c65d82a105520abc1e28ea70b7642cc74980370e160a6414287990f06091417382c300a603f40be83450d42092a1e2c2a91d4e0abc2eb82a10506385c8598e93006e32ec1e283771dc61c2c17385bb053209148728284887f0a642dd85d706a20ae4157855b19760f141bb837d05ce1b248bc82448763156470b88870fc21d6c1d68cbb1d3a097c009826f07623b8476081710c220b9c05b834e86930a642cb8ea6850703ec8c28ebe80cb03ec032425f9d3a09cc2bc855500b232ec7718609243a0a0c424884f10a20a8481d87590f1a097c1d88ae110ae0c640b882e705323afc753834926ba151c34b41ad8c123b8a035d17f0b9601ac0d643e388c211741aac1d109f1) (ReplayFast.packedGroup 6 0x1e60dc81fd03da41ac299854d00a21ed45b588e7022a0b84191807881ff407c7a58ed7203a39e417782751fea0f0c07f81051fb60bd448740f9809a03e40c6c27f039a155207cc04d01f2032a095cbd31542132c5ed40f981fa0f4a06ed06b0a5e013407c800120d614dc297804d01b903e623f92e50a6a14fc8a2849c81e30a6423640dd85ba310403a83d7096e16a2054d02509e63b7a04acea31d1e0a6476d4075809a1232030c06100cb22c42b284d3012a077c24486ea80c301840d880650aca448c0268075019e0ae2030c48f00ca01840f8843f0b62123c0548700819f0c0c04b856e80eb0b0c30988b10aca16bc21b844d09d9018623090eb00c21a942b285b10b5e160c0c6844d0aca16bc2c080612246013415c82f50bcd01862b288b1009a11842268061224616c42d780010b02160c21380dd09da0c0c2b782b880c31184030842f281e037429140618aca07cc4588489091e113403a8061000216942128719059244e2043ce7305323912032c56508e501860328087116207cc17380cf1cc2397472c80f10c3a02ac156883908c2119c0ec806081e31b542af8cfd20b600ec42c800710be115c9f08e5a819f1184137803700ca021c45881f30aca0b9c06794051eea3dcc23986d519fa4fa406ec1d91072313c2339448819f07cc2b28075010e22c42c391230bd610bc24787370002033c31e85970e2e037409c86d51fdd037602687172632113406e913901e2165c09c40f18daa126c7fa40878aca22c4173846100b2021c01a90b301f204ac0788f2327fa3fc437885b90bfe18ac2cb806681e3021c2c980f11162123c0c884290b36122421241918002503c3d993d68257021c09586a50b2603c60d88afb13ee03c43458aea825742cc2b288b102563d1435291230b621bac2d78ef71e76160c0fd8f07031b20e4213412b81f2118402c80870aca22c40f9812b0b0a10fc37580010d420cfc34a8473084e098c1c7412b84de00d42b282e70256402c7c285b90b0e10bc8918dab0bfe0aa431582991f7104ae137855b0aca016c35291231f16102489185b10b5e3e3c2ff8571031a1f9c1e440f9a166021c2b28f571ffe03e413788091f2503e67ff88b120321594129901108122bc404ac4d30831021e859846100ca3a0c4588e750b72021c02c82e71c5a00ec31585ff2656398a043c0651d0642cc71682991c9a02ac41c82ad08ce06c4841836f00c3512462740478a7609aa01ccff909e63c82003c0391d62001c02388b11d69011e01c8eb10e1e00e47588471008e3ae401c8eb1000e159430c92611d7a16e42ab86d500c216b42ff85d30b5e216434089ec80eb0a240a34061800e00e475885710b0e04ac1158e96808f00e422c8eb0800f01d47438ebb1d7a153c30480391d62001c298856900b201841ff84031d6a3ae42dc86d50ba621543a18087103e3a7c0d680471c11021e03a8ebb1d7a153c3048e9703761752030c0391d62001c29880751d0e3af4026806105323a7c28492c5103e313c1b9800103760a32030cebb00723ac4003856900b23af43048459168e3ae42b692e8800f00e4758906b00723ac42018eb907fe3ad475d80751d0e3af40308e0904ea00dc22f844d00b2001c3848eb680c300e475883ff01f60d2c342809503760184248859a80eb00e48758eb080733af404380390c123aec03a90b31d0d01d670483ad00e9021e01c85ff081d00e601c8e9f075a064475d90b31d0e01d4704804581f603e201cc0391d0e0b8c01c8e87007e04cc75e40398072382475e804b075a011475d80fb2162021c98c852f2216086411b4039809600e48598ebb07623a5c8d9824700b23af42dd82591d720bf40ea91551d6a17ac2508eb318d240c2043ceb11d2e036474385790aa60644294856b00b23a7c2dd8e9704563ac41ce80871d52186c259877c83233af40c88eb10c1202ac17b8e9704e203ec85891f3111e4202138ce090a4a0ec20c8ceb10c12153c74380d9242e3a5c3ed907d08a2165c74f418d8b721ffc3f9907d08560f8426385d280f33acc2bb8ebd0c123adc3178593031a3a5c1a58e0900f204ac20183ff134e3ae475a8ce90ada1b5449e4079809a014403c8e86831b3adc75e822b025606340288e86831b18641d1804d04e215e475e855b045218242ea88490e7e201c0c687811d3e16d42dc80ab1d6a0fec1fc8499080e188475982c11c1200dc0c880ed25890b061608c808257100c1ff8eb907ce3ad203cc369077a0a6407692c51d3d01d603c8e9f00ea08e475880391d7a0ecc14c87e10f1a04ac1e0407980ea3ac401c85971d2e09bc03c8ebc850f0d64175407984723ac41d987e10f1a0a1a03ac0750ac61a6403c42e385323af2143ce871d622184760829905c63a7a095c0591d0e3ac414c92170fb641f402e86d51d720a1c0958eb4850f1004597412b9d0e3ac41718e9f0b760a6405192170fae1e64095828685c70bac173828f86b2313c05589310a820a3c171932f08aa00640b3853511c9001e11c810f00b2157c17582e704ea3af430481ad1d3e0d64498923f06320aa40038e968943347420486db0fcd06b62e08275053206b2087c6291c3d00ce01982f70e8901c6024810f00e10cd630880010db20adc30984df09420cd2303c015003e182c0f5460183c6119a2d1c6050b45140e2e891ae82cb)) (q (ReplayFast.packedGroup 6 0x30c16b90d10fa21dd40298497266e15ec6c684fd07fe4d040df404180a60d3200cc6b90db248bc8f2844502a245742fa400d94b200a4322939280070064000850f098a036c006800315422eac5eb809b05b645b43e688130082296432c8431077e013c090811f086a11049fc8bd0809f036c28782db003200342628003013600045508bab008229643d983f5086219645eb916d0f9a1dbc4c881a117a211041e78037028211aa020c00117ae45b43e887750f9a1dbc9708b6a805b0344790400d800606a455040038a1e0b6c00c80030862131406d81ab0e0e17144c882bb005a05ac89b843522be2e2c5e888e9102e1f4c8688baa8007131428782db01b60064070800d0a222644001400da0a61c1c8c0400380022f5c10e81ab001a0efc16d82bb07ea0fcc20a8041005a45fc5e885c502ce1aa45c58075233219ac5ae881500050106070825c8033036c28782db098a127400c86b90bde478c84b83f30db20234282810c8033143c16d849d0db2036c2888513098a2f6c2668aa1009e2f4400c8041077e143c5d583990f9a1dbc4099199171601cc19e8341127101ce52d93a32305010616d91ff0571006616d86d9093a013c0d585ef006e0104a1280dd23fe107c0f780e900320fa4039801280830b6c36c849d009e00dc2f78041083e02b407281fd01d200641f480130286161c4058496808314bc36c804f006e06ac8bf83d1002601040d78417011d01060d590330082194431b401983fa00640c640dd9a4245fc009404f835617bc41e844122be12f438286fb07ea013c09f83cd0d7a1ec406e84b081b7129c5e984c50a1e144c28884c91542036c24e8aef05b617bc50a8991006e2eac09a81ef0436107c52d8179286a04840ac815b17162f4423c82f90dea02340e041358e66422c5d587330bde26442c9860117b20ae49c8841d07ee19741bd80990949036e5e9899105b6038404d821d006e036c1b98b9f0d66068c5d583dd00a608741cc87d10f8e12b421a81370a42069c81684d10d6e170c004847d079e04d409f86e1038104de10e815503ea0d5c09080bf0382204405c814b0dc21b7413e40dba0a6107420d858908fe0f1c06d412b94962b8a08fc03708d5043614b83aa820f0b6c218849c81ff02ac84140f9804e02ac2b74079873245ac03c40cd8ac20e02058cbff216a2ee2056c49d19d25132015c2ed005502a6985858b083d02960528af7116a2bf2052c07d0149028e2c2847e813f085c1d38a9e8137014c52d4099a166161c23f806d013e09ac19581ed0bae026c04c81f51c0e127c205831704824724044409f844601b4703858708fe026c04c806d0bae07d411985b10d32028c8ff826b02ce0cac18b809f091e0c9a051c06d230d027e01680888137026c2d8806d230e161c230869f08fe04340f6823323fe012422e80310a3602b420282da813700041f1409985ce01b42eb858704d631240b3832b0492102c1738c7b05d5021e01f85fc807b00f401d887a8107119c21b85ae80f31ca43918c3e80eb0fec33684b5032a02c202fca23143a28448e989f0807300e47fa405181720e942a2403780a200dc1614051809a01440c681fd03aa037400091b100ea106c16d4055826a0d7422d4051819600de07d80dd08b241ac226853100a200dc1b39137015a0fe4383843100e900de83585312172037422f8459089a014402a8037009a06340fe841b0a0e46c416d4055a0d614c40268c4b09ce45340c690b903fa0152028c0dd00a2032c8db939500bd01468db906b0a6e113422c804d026e0134284803720d61534226845908c2117c028926101ba04ac0438e7700f239fc0418e26810f1424095809b010e016476a8ec7012a3a3c7678619074615dc42b82292555021e0958509010e02647df81ad2025026e08f8b2e8133041c01a812b0a1202647d9829904a9026613a8229019a026421d818e810f00d47a38f511e9a3cfc78090491e6a0e8c08386190aee028c11688c0810700ec30c82ef010639ec7378e47053217ec127408385de186444e886f10ee201c3c6862d010e21ca03cc0591c0638447078e13038a383201bd06b0a62113422c846108be0144930804d01ba03e40fa81fd006e142403c808320d614c406e80ad07f20b5419b4083897a04ac8068f4f2046406c76d90211cfa40547e1839f00b608a4177803b020e1d2c57040799896418485c80cb0842017e8e882da806f03e40fe906b0a62113422c845f01ba00dc62584e7229a42e402ac42105b500e675e80391ffd00de23080f9037241ac299854d0a5e113422f805124c203fc01b8e151d0638ac3da8f9125ce398201bd26100a2117c230844d20d6153429980f90372116407f852f006e3d4c81080a91f224b9c7fd4037a4c2014422f8461089a41ac2a6853301f206e407f852f006e3e4413a92e71e4100de1d1845908c206e483585310a9a117c02880dd00be0b9c1b78c4f006e3a447a78cef1eae3ce47828107006a104c30c90750aee016c11686d10d9a0a8c3b08083190a11bc02a8781013e16fc04d4037806e2b843c1878b0f0a1cfc3ac8743269e4a6c765405f88c207f40f6906b0a66117c02880791eae01645b58fff05d20ce402f407988b211848358531089a014406e80791d223d3c01a8039030a0de48e690b9165e163c24d8bf914c22ec4368817522c5) (ReplayFast.packedGroup 6 0x13c0258bfa809f287c5da805b18064744027405b943e014c532865f0422011c06184e1017e05a41cb805103b61f342478b930ede1edc43f8159180101460d78bfa809f2ed45fd90b5035e013c0618b731556014c53282130e5e0e643e887750f9a1dbc970404b81da41bc26e8062808f084439183990fa220dc555804715562afc36481d304221c8c1cc87c90f761f3443f87b710261dbc3e989a71356121c26b8bed091e3004012805b10da486c03e843502b2473411f9223174d011e1068bfa8017014c0d390b301fa4ad402591b300a2002c0008247216243ac52c837106ea14bc2988c4f0a46165402392e5051607b4271811080a34ad400582312366012c07a80fd216601441b28075048e0ae417e8a5904c241ec03c826704420d2203cc05308960cc40f2849680eb03d4118804b00a203f48d9800b000201e452c80750c4501e6999800b236642cc1b280f50462012c0288053034e0ddc1c585350cb6014c000800714b62a8409391d116d22dd45bc8b7d0c3e2dfa005d2b5216643ac00540199fd23fec7bc8a171cc1002e07682b9054203ec00592bb216214c4297824705fa46cc02980010462141c06181e906fa006423f8535016606d429181d304aa1684015c6090ba203a200cc0ed05720a8407d800b2576000428380c3048e0bf46cd8007236608e48ff802b0032182413d817f03a5006607d8053000200ac00c8433023230d48b3807880170ae407e90b10a5e012c00580b90392045a005c2f702fe0df415c90b10a66366c07a804b2366014c000823904aa074c0f08a37037a163405891550e3e1744005841d0032458c08541e181fa078437d8517050613020f0c00103a6454c24784e915de07e4283920a8057397c7e48ffd00563f9a0cac0010227123c2d840df80e2001a005c0530d0217440898195236606e47ff86330c6a002c0e88006801703ec73080ed01be3f2c17e90f304923fa4905927f0016078206fc2a501bd044e07d86c907020df4089830706260bf41a880071cc23ffc7e5863305221ebc3ef888701bf43ac7f44071800208d2037c4cf22ad012698580df04d203f4024807100de112a0f6c8ef0a7907ae23c82f083d3196c19941e58a96055a0efc05314b600045778bd717b20b345d541db817e014203ac2d3018602ec060865b03d604c419980750dfa14b414d40918c1202420ecc4d907e107162cb828f03b50706000835482f31b6445191811469043600086d9021905de201803680f7121c5f84021804212241ec4019891e006403d817700020a2431e85d9021905de16d922f0afe1cc432684f5080a02ec0b64019891e0b6c0bb8019245d05de24782db00020aac27b82890e6e02f40648179080a202c978823d26ae0e2203dc48f092601ec34e865508c609040bb81bb851205e20bbd401024e001a03dc489091e124c0dd8a5d040e17fc38f82db0d024ef48bd91d30f9a2fac3b7815b230605dc493812100f62f842ef85ff277a1b24103871f0a4e06ac241827522c501ee8e98be10bbe45ec3e887c70f9a204c36481ab090605545f984dd08d610d423a86ed0cd2199c03d81e68377124c247848903760704266835f091e000408041c1891e2eca0ddd1e922f6474c3e68a6317f62fac3b780012306287403e859a80d347fc03441b1833a07a20d7c003216906b61028b668357140459b4093a8921bac049411b82363b7a0d4c3ff006d02260008099055e01842a28088827f0c2409f41a78622147a0cac307069d00f601e8e8882a31a640a8830b0b62102c2c38194834b19cc87c41a1891611220cac2cb0659064628c8226831f424c12241878ede204c43f805b82ea460c02d8723070a50ec99e836b0cc6154494485770c6221243a1873f0f02125442585e30b6d02be5ed8a5b17562dac0578bd882ab0554254849b235904fe0e8813f031502a63378b9080d3099403480a882ff193c1be406780ce3ffa0bcc73704f105d610883d482d74c2c24f416780021b6434a82b682c340c4291415982b21e9414f84f9241a06944f4408b84e60c7a044c2b10116165c044837705860d8c30980b701ee0d1a045c321011609dc87c4155a2f6206c8be41518d32102c1d085830b0216720a1c0ab029904fe029818702fe092a08ec301023904de326909703c615b208fc59b048208ec38b40f98be215ba064c0010096047c06480a7258a0b748598247060e0a0407c86d9026e1cec858830f0a5e09ac261849702de063209bc00121660f2a09ac60704cd047e875824701f20bf41b781cd03aa012c0009319017a0c1c85990b1057214bc29885f1052a045c2b782b9010a47f4202821f0276190c1fe4117855e143429c40f9a166012c000882f012e03e449a86fb079503e600090b30e660f2a074cc0517722e544998a6881cb096429588e281b70c24185846a815b17bc1f7409b8dfa0b9200bc01701f100fe01f85da811f1d3433b406f80de045a046c0b904bd01d6168833280e70fac2f540638db248bc1f5806300e614bc03a870709ca12ec51a88da80eb0fac817942503ee0792039c3eb035e111431b83bb0809013e0068003098a013c1f58023a3ca111401483c500c606bc383844102c20054011863707721012027c0010006143c2bf84cd0033030c16b400d8d7213140018659212e143c00c8a5900524ef4289800d0d02))) (q (q (ReplayFast.packedGroup 6 0x296406d91b70f6500260028053154a002424b91990d761a9454b88f106ed008686887d10eea1f343b78053278e29849708b6f216a001400084c5037a296432c84310f660dc418483ff21ea11ac2f285228033014c5ea8a631766030c05d821105e61cb459b8aa90fa21f243ba87bb00322fcc55f819f17fe06fc09080f314b210c43d9865907fe0fb40f58371189e01ac8cb4019880e03b4216880110522cdc0028bd501862aa45d9805314c60844070849907d645dc0508b61003213148b88ba5243e01ba00cd363185e114c5b8400b81c24ed2002c029000216c4002801900a600ac00584670d520084a008527277a0844281835e801750742ee802b0d92002c01480010b6200140a885930032014ca00852705b64ef41088397216a1c8c3e680c30f6e0b5c1c081c302420b7c18b8489058a2e6c2e893b2805700a400085b102a2006401085270afe0b6c0158c4b14b213ec22e80de805700a40058693000a119c2a58839027100860058029000216c4349800500320084136941d08ce1ecc2a586bb21ea04e2010c0290002051c01585b10d3e00e4051941d08ce027415d837d06c223fc0b04005800a00641a28029000216c43498aef0176030406184c502a203b40108ae30366312c1c8857d005a04d4818402d8b960ae2010c0290d3e030c0a882e70199001607a80292166131407d815100a600042d88147005e1a4c34f80fd005a0204a0286d500420b9c28f82eb022a001402a82a718962f6a010c029216603ec262802d0102501436a80010b621a7c186814702a2006402488751056018c03380bb00da101403b81bd07fa312c34886bb005610c429780a30a6a00840db40778002235c1f5857e80db000403080650c1d019e00c800317a9018e0dc80c300061352016c0f5005200040164049805200042d8868101ea42cc26280fb009200b6031842f0059018e014858701ea023406180bf00da0632024c08106fe5012016c0fd005200042d88019005a0ac42338099039e14d48ff8107016a1012021c0671e4500b601486930002018c15e918726160d6c9bc853b080a4ed425c8304805300640168af7003200b40008af9008629fc02480530e564f5c014920f15ea122499b84dd078900a6016800115f2240400c93d70e56010c53f804900a6125c03b8029241e2bd2024c02d15dd010e01680c315dd00b607d809b005a006402180e10091010e119804303b600b2021c02d0032010c05780690093030c16d404381f640c404d402d8016003c02480af01f6014c01682751ff6010c54285971f4616ec059863924d20ea417386c90316001c09382be8167003c0578043057200648db841d0a4d010e024802d0b2e010a007c001001d02be07d809b80164fd2024c0fb1cbe1824730404384ea3e8c14c8ffa80735074218402b800200bc234832e8033002c247801904a2014c00080390c5e010c8d380c1018602ec05c859722ea1bf409a800f038e0c041be891503f200ac02481650866052455f815280932bf42cc80e88057000400780530055010e31781de8073123c11280430072453c02980010a0e02ba01cc2e70086123c00c822505720ac402483170072055c1b8809b0a9500e615c82b10b2e0b9c00085b101ea0a6c1da90310071012624780010b620064024845d02ae00e628380388087000407a80190466089402991a7018602ec05c859701660484243917502821bf42868607033206040078189126e1db40218a9a8173030c8d38380816703048d380190466089418b811500620a6c286403981f603b47fd8e611e421f047f64019816600040ca8af90032117c226846108b2001c01c858d0c1203447fe84f31fe5006607d8195016600048e880ed0306189407d80ed003102ce07d800102264fd2044c387036102069fa8151095e398a03cc0450ae901de2f985f7063501d699984ff092d018e0d2822e80b71eac082850b0c36095c3fb404b80021b643004045808a000496e40458096000406580010096011436c8137229a0ae40e681c906ea0d1c1a7859f00a303ac16d4045808a012c399800101960ae401b8013055e151404c9188809701442b6804b00021b64028909703c61aec35b86a90e66235c15c805b03fe1594044806100ca44e406381010bda075c0d18395058a020202dc051009604fc15c909710721ccc46b854923fe07ac035404b80a2425c00086d903c6011439988d700b6018400985490382127c0f5804a80b7014484b86bb0002011439988d7048e016c0ff85650fd6019408f9139089a0b2202dc0130a92127c0b580eb014615141bb405182a20432027c163008a0932025c6eb0b0a0372023ca1d140618d4101925304862862012c01d07260854510400f85862ed40078bfb004a011ca0c90b4808f003c0618050801f011c60184eb008e300c39a9153143e123c600804b15562ed40238491032e1f3443f88130ede1f24532820b004a2fd40cf9385070a121c5f6815b06d621b40ba9183001e50ec2de807701a6040a023cbb50096011c2488a648097016c50f80c317ad0096025848f176a012c0128c03229a2aac39a804f14ca121c5f68c0110da0a4c5b9404f8922012a012c04b0922013c025848717da123c012405b890e2fb48a68491091e300c012cc010e3a299410789a713562ed4a1580250f9a1f4c03e81868097) (ReplayFast.packedGroup 6 0x38fc0468099090246cc73140998022395402d80111caa026405085731cc5028673085bb0aae174c30490b31cbd02660468e5d00223954429904f1a2a126c04ac44d1cb5024600884611ca9023600881771ca9021e00890eb1ca9016e0d48e588023398403f83ad002203240074011810e18742cb80870c3a387c41c84bf0156001c72a8559073a004c718801102a2119c731810f20ee3b043eb805b0b56365c72740879caa14942ac808707661f6c83e85971c7e0e0c2ff800e810f387c00881511cc639549948006802338c472f8579002608ac72a85590c12036404883af1c3e1f746cd824710be001c29291b316720b9c73180110b9e0e6a025c61106f2012c1d5407983260282034d03100d100462ae801080b3003c01cc03909ee061424882db007207740e5403980f20164086803880b301e4248837500b101e603c821b02a2021c19e83432892313c00b81c900c202f406284ab262e0d0ca2482f5067a051415c8611071a179c07c844707f9021e03c804506f101e6249836f002e02f4062806d011a0d1c15c82b3055e24ac4164059807206141b7801700f207240628129123611340a2803910460c1c01e864b030a0dbc03c830b05ce06e40b88087076e1f8409780590bfe0ae415980eb0a4e019c04a80e50235021e15c82b3055e03ac29380670b924f92028c635014500e600b806d0a8a03141bc8493068e47f41ed82b9038a0b64416402b8056038c07381fd005a047405840058072085c0028098808f17fc73e8e2701e2391a002c215000900fe07b8542807b021c01f803c802f006400782b9008e014405a834d002e021405b80b98a8a05bc24b40b783fa0abc47b401780a2003c15c8047016a0d3c1a680190c26005c15785e9092d02d62f88173016e059c16d833f0275014602382b9003207240288464802f003c15c85f10a8a0c941948016808f0c54007401780f6005c0a640018002011a012c0010049024e00082aa8037006c04940b3800205e2058c01b0cc102be000812a8153000405440a3800218f2050c0010321027e0009272813b00042d9409b800203fa04cc001013d017e000805e812f0004067408f80020bea046c01b0f290226000820881030004080407f80020f8a03dc001061d01de000908280e3006c19d406f80020c0a036c01b02bd019e000859a80c700049d1405d8002444a02bc0011469015600d807e80a700042a34049800220ba020c01b056d00e600083a68063000461b402f80361af2016c01b088500ae00d813c8053000404b402380360e92010c01b0295006600080ca801f0004161400d8002089a005c01b006100260008a10800b00044fa40038532063c02e4001801e000c00684e9000600340618739000200246028aaf177245b43e6887f0e5a2bf42cc943b00f500060028003091e0034005801922d61f443e3800116762fdc06185d102aa2ab2000c00b001a00648b587cd10fe1f241c280050006121c38f8001166a2ccc35786630b4650ea00cc053018630d2000c5d1087249643e985d1070a0014001848f0e3e181400086af03ce1a0c2db40018002054a005c00500060034274848f00022c945d880c30ba22a6c2d884cb00150016001800d090e123c0008c75003200145db8baf175a198c2ef843307c9001600680030186006463a8487091e1c7c02980ed186a49643e687d10f9e1dbc409877510ce00145338be516762fbc55692e102b6460c2ef9163277208043e08476800b0034001801918ea121c0028bdd0bbe23b45794005800a003400180c3001249643e6887f0f92014c61a876b018245d437d81d9091e1c7c3318923063a18142e6807f15d206d429a4019801a030c0018487091e014c30485d1164a2ccc59d8c3527910036001805317561cb4006860914b6123c1798bd90f9a21fc243943b17a100360018bab091e2f640298a5b05e61f3443f8211001a159c9d9400d891e0004167400b88664082004d1d10007014c000800305b650049de82110e5a45ac3e888370012108c005857f01862a8c0068bdd119a187c5ef88cb2725003616d8001001615fc0618aa3277a122490990b5029e15ec0068376801700049de82db0186474c55140098006149c00182db001213d400280c300020b5c9de8053280208448b587d10eea1f344098353018202ec005814b0a6a06640df80710cb2445415c84890082015c1308591108617e2005c2db017613d400080c305ae1b244d1899f17c21dd49de8053280208445f5815b00160b9c32c837105722e940ce8089037e103420880d501ae0494091933d0e7a2ff443787310722136c0b6806b2015002e5b8808f10da2ff2004c00300024ef40299401042245ac3e5879f0fa21f1c0d58001000a4ef42bf80532802084416d80c305ae05545f9829d04f61a22001c01b00320024061800280130064395800917562a6c00584c900422ec2005cbab00a6295c54d8a370a2a20d4418883326b6204c40c86b5024206b48ab8b9d004610c49ca800b14b20f745d8917d0161008e00280bb0182014c52b83bf00462ebc0a583cf0bf2180c23c884c80474cf48cc8bb7067e2e22004c0190012000e00193dc8013006400490b500430fac26280228013006401090b5098a06f40048431270646542fa40098032001485a84c521a21f3440983bf001211e4244817d000a)) (q (ReplayFast.packedGroup 5 0x44001800b000e019c2f7880b069e0ae400991fe800f00040058597256a47f40088003008a0ae40038173055e0c941a7807f05ce00f42a2825b002605ec02f81bd126e01f402340139166179420080da801700040018013001601141c0837d0572001c4a18173092d002e00080850006031405e800b0572001c0b982c6802700040428003002a007c15c800702e6008c47b4011800600040268011002600dc05e800700160ae401180e70a89004e0778027009a0d3402a8545010a02dc15c4011809a00a4000800300ee012405383db00f61cdc39d8052800f03bc1a6400389220004022803911ea000415c804500060d0c01c833d0916001c17f80eb0cf61192003c05f013a028c04080a90126007404f866507be05748e987cd0fa22f843db875f01a6022c44d4003800200e402283808003000439b8045000e00442d385a502a201fc349801901060104859802f0026086400d8061062e1b1c2e3905305b64c5c001401b8082012a009c011000242cc003869300fe0544009806500c2090419a82ea80331844008c1bb0001001e24780008007000439b804501920f6c02b807f0075000600391cb000e000402782b90006013401b80bd004601d4157854480070ae400982af000e000402780b88003001c0018001049a01b401b801300d20b6a001d1cb000d000615c800700020dbc09d81d50192125c16d8067017a03140108545055e00b401593f50772006a000c0030572001c0648045264207240e681d106f2125c01880af000206a422f841d050e010c028809c8003000c009859700d212ac03181390102027405191fd0af6029400040078572015c03f80c9008a004400980070076185a003c2b90022004c1548045000e019c17f91ff07020df49a5806a800f0ae400880130552094403f800700060064064804500b6100401a81bd00e6020405189830f9a0df43db857b239a06d4362809f089e00cc91080a8806b001c00180350bfe3f9409c8ff902663e8202dc41d080a02040518527098a260c32087d107021dd4049805f05ce48a403e819b0259004615c85f100de015c00c80c9008a01340d48011012e02b4142861723fa019c05981bd021100ee0a882df287d00462018018800702440088e55011a001c00184810129000e0088e551cc2000c2dc805a8007000c01d80871c3e004472a8e611cbe1824047854f0ba621743c68713012b117c731408f8b2e21e201dc0111caa10f411c80111caa02340a88e63090239842ab8003011e026c003810f037200ec20980948007000c03f80068007004472a845f0132387c01d81211cc2156c71f808d1cc6043c24080028133) (q (ReplayFast.packedGroup 3 0x7f415982af01d613bc344836d0e0a1b8c1a681a1090a002c0068491010100360068491000900361c987cd10fe4e443d28663171d002e248809c8013000400186130c221a94022800d08ca0d3400485d70652050c03d40098002000c35280450c22184c0068465069a02241be81510b2604c403c800b214e197433e8011001200949c887d100ba299c3b88bee801300245dc8bb7175e178452b401195d64e4457d400b808a000400186110c26003403786a5178a01fc0a8800a801b015c1be82b90cf60d8c01f82b480171194098800d00f21302003c00300020114308838106f2059c01c834e8007000400b851d0002) (ReplayFast.packedGroup 2 0x782cb0002000c0a88593008a1a94003806500c20d3c02c849101460274040800504821c749d48398800f000400b800300fe1a940a882b9000e0bd4004803909e207540e481cd018a02f41a6847b094601c2004c001000e0bd415c80030d4a2f142c9804506fa01bc00481f703de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30324 : (runProg 6 (evenMask 217) (s30324,get4 s30324 0) p30324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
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
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h36 h38 h40 h70 h84 h86 h88 h94 h96 h100 h104 h106 h108 h118
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30324 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3692,(R Z7739 u118 118),(R u1 Z3 1)⟩,⟨(R u79 Z753 79),(R (R Z4803 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u70 Z1959 70),(R (R Z5786 u36 36) u100 100),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2860,(R Z6712 u118 118),Z2860,Z2860⟩⟩,⟨⟨(R Z164 u36 36),Z3861,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1027,(R Z5074 u86 86),Z1027,Z1027⟩,⟨(R u108 Z2225 108),(R Z6023 u118 118),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3071,(R Z6881 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4214 u36 36) u84 84) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 Z1321 94),(R (R Z5279 u38 38) u84 84),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6242,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),Z7198,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4534 u96 96),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),Z5562,(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨(R u113 Z2621 113),(R Z6491 u28 28),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3467,Z7367,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3741,(R Z7849 u118 118),(R u65 Z25 65)⟩,⟨(R u79 Z789 79),(R (R Z4866 u36 36) u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2029,(R Z5811 u38 38),Z2029,Z2029⟩,⟨(R u49 Z2930 49),Z6754,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3885,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1129,(R (R (R Z5148 u36 36) u38 38) u100 100),Z1129,Z1129⟩,⟨Z2303,Z6130,Z2303,Z2303⟩,⟨Z3115,Z7072,Z3115,Z3115⟩⟩,⟨⟨Z459,(R (R Z4278 u38 38) u86 86),Z459,Z459⟩,⟨Z1369,(R (R Z5343 u38 38) u86 86),Z1369,Z1369⟩,⟨(R u49 Z2511 49),Z6290,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),(R (R Z7236 u28 28) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4574 u36 36) u100 100),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5664 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2672 u36 36),(R Z6564 u118 118),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3531,(R Z7430 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3769,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z887,(R (R Z4941 u86 86) u96 96),Z887,Z887⟩,⟨(R u106 Z2110 106),Z5875,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2991 u42 42),Z6783,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u70 Z286 70),Z4074,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z5189,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2345,Z6170,Z2345,Z2345⟩,⟨(R u127 Z3164 127),Z7134,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u106 Z495 106),Z4366,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1430,(R (R Z5384 u38 38) u86 86),Z1430,Z1430⟩,⟨(R u113 Z2534 113),Z6340,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,Z7269,Z3319,Z3319⟩⟩,⟨⟨(R Z693 u6 6),(R Z4620 u38 38),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1782,(R (R Z5722 u38 38) u96 96),Z1782,Z1782⟩,⟨(R u49 Z2719 49),Z6607,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3594,Z7483,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z960,(R (R Z5016 u36 36) u100 100),Z960,Z960⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5980,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3023 63),(R (R Z6827 u28 28) u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4144,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1285,(R Z5222 u84 84),Z1285,Z1285⟩,⟨(R u106 Z2381 106),Z6211,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u94 Z3216 94),Z7171,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z543 79),Z4456,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 Z1482 94),(R (R Z5469 u36 36) u100 100),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2551 49),(R Z6442 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3412,Z7299,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z731 15),Z4718,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1892 u38 38),(R (R Z5764 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2815 63),(R Z6667 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3641,(R Z7632 u118 118),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3699,(R Z7774 u118 118),(R u1 Z8 1)⟩,⟨(R u15 Z760 15),Z4822,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1978 40),(R Z5791 u38 38),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u40 Z2871 40),(R Z6736 u28 28),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z172,Z3868,Z172,Z172⟩,⟨Z1048,(R Z5080 u86 86),Z1048,Z1048⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6028,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R (R Z3094 u28 28) u44 44),Z7043,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4238 u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u94 Z1326 94),(R (R Z5283 u38 38) u84 84),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6248 u28 28),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3255 127),(R Z7215 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4542 u96 96),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5598 u36 36) u96 96) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),Z6539,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3493,(R Z7375 u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3746,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4879,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z2050 40),(R Z5815 u38 38),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u113 Z2953 113),Z6761,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z3986 u86 86),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u88 Z1156 88),(R (R Z5153 u36 36) u100 100),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2318,Z6140,Z2318,Z2318⟩,⟨Z3124,(R Z7095 u28 28),Z3124,Z3124⟩⟩,⟨⟨Z473,(R Z4294 u86 86),Z473,Z473⟩,⟨Z1377,(R (R Z5367 u86 86) u96 96),Z1377,Z1377⟩,⟨(R u49 Z2517 49),Z6300,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3271 63),Z7253,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4578 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5676 u38 38),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2694 u100 100),Z6571,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3543,Z7444,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3793,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4948 u86 86),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z2135,Z5915,Z2135,Z2135⟩,⟨(R u106 Z2997 106),Z6790,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R Z4088 u38 38),(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨Z1257,(R (R Z5195 u84 84) u86 86),Z1257,Z1257⟩,⟨Z2352,Z6184,Z2352,Z2352⟩,⟨Z3177,Z7142,Z3177,Z3177⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4384 u36 36) u100 100),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R Z1443 u96 96),(R (R Z5388 u38 38) u86 86),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2538 113),Z6348,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3324,Z7280,Z3324,Z3324⟩⟩,⟨⟨(R u94 (R u70 Z705 70) 94),Z4648,(R u94 (R u70 Z705 70) 94),(R u94 (R u70 Z705 70) 94)⟩,⟨(R Z1788 u36 36),(R Z5747 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2744 113),Z6619,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3614,(R Z7575 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z966 u84 84),(R (R Z5020 u36 36) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 Z2182 106),Z5991,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3035 63),Z6852,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4152 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1296,(R (R (R Z5248 u36 36) u84 84) u100 100),Z1296,Z1296⟩,⟨(R u106 Z2385 106),Z6220,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u63 Z3233 63),(R Z7176 u28 28),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4470 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1492,(R (R Z5533 u38 38) u96 96),Z1492,Z1492⟩,⟨(R u113 Z2575 113),(R Z6454 u28 28),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3420,(R Z7320 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z741 15),Z4733,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1897,(R (R Z5774 u36 36) u100 100),Z1897,Z1897⟩,⟨Z2829,Z6691,Z2829,Z2829⟩,⟨Z3647,(R (R Z7650 u28 28) u118 118),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3716,(R Z7796 u118 118),(R u1 Z16 1)⟩,⟨(R u15 Z764 15),(R (R (R Z4849 u36 36) u96 96) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z1984 40),(R Z5795 u38 38),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u88 Z2892 88),Z6744,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3876,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1071 u86 86),(R Z5106 u38 38),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6106,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3099,(R Z7051 u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z440 65),(R Z4260 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1331 94),(R Z5291 u84 84),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u40 Z2468 40),Z6260,(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u127 Z3259 127),(R Z7225 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u108 Z609 108),(R (R (R Z4554 u36 36) u38 38) u100 100),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5613 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),Z6548,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3505,(R Z7395 u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4911 u36 36) u100 100),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u40 (R Z2055 u36 36) 40),Z5829,(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨Z2966,(R Z6767 u28 28),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z233 65),Z4034,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1162 88),(R Z5157 u38 38),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2329,Z6158,Z2329,Z2329⟩,⟨(R u63 Z3128 63),(R Z7108 u28 28),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4310 u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1387,(R (R (R Z5374 u36 36) u86 86) u100 100),Z1387,Z1387⟩,⟨(R u113 Z2526 113),Z6312,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3291 127),Z7257,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4586 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z5712 u36 36) u96 96) u100 100),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6587,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3561,Z7453,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z917,Z4975,Z917,Z917⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5943,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u106 Z3005 106),(R Z6816 u118 118),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z308 15),Z4116,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1262,(R (R Z5200 u84 84) u86 86),Z1262,Z1262⟩,⟨(R (R Z2370 u38 38) u42 42),Z6195,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3189,(R Z7150 u118 118),Z3189,Z3189⟩⟩,⟨⟨(R u106 Z505 106),Z4408,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1447,(R Z5396 u86 86),Z1447,Z1447⟩,⟨(R u49 Z2543 49),Z6411,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3351,Z7289,Z3351,Z3351⟩⟩,⟨⟨(R u94 (R u70 Z714 70) 94),Z4692,(R u94 (R u70 Z714 70) 94),(R u94 (R u70 Z714 70) 94)⟩,⟨Z1810,(R (R (R Z5755 u36 36) u38 38) u100 100),Z1810,Z1810⟩,⟨Z2768,(R Z6624 u118 118),Z2768,Z2768⟩,⟨Z3618,Z7596,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3845,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z974,Z5035,Z974,Z974⟩,⟨Z2204,Z6000,Z2204,Z2204⟩,⟨(R u127 Z3050 127),Z6860,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u40 Z371 40),Z4172,(R u40 Z371 40),(R u40 Z371 40)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5269 u36 36) u84 84) u100 100),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2389,(R Z6226 u118 118),Z2389,Z2389⟩,⟨(R u63 Z3239 63),Z7184,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z565,Z4506,Z565,Z565⟩,⟨(R u94 Z1533 94),(R (R Z5547 u36 36) u100 100),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2594,(R Z6470 u28 28),Z2594,Z2594⟩,⟨Z3437,(R Z7334 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4758 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1906,(R (R Z5778 u36 36) u100 100),Z1906,Z1906⟩,⟨(R u127 Z2841 127),Z6700,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3663,(R Z7666 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R Z7817 u118 118),(R u65 Z21 65)⟩,⟨(R u15 Z768 15),(R (R Z4862 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2024 u104 104),(R Z5806 u38 38),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2920 49),Z6748,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z194,Z3880,Z194,Z194⟩,⟨Z1083,(R Z5129 u38 38),Z1083,Z1083⟩,⟨Z2295,Z6118,Z2295,Z2295⟩,⟨(R u108 Z3111 108),Z7058,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4270 u86 86) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,(R (R Z5329 u86 86) u96 96),Z1341,Z1341⟩,⟨(R u108 Z2493 108),Z6280,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3263 127),(R Z7230 u28 28),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z618,(R (R Z4568 u36 36) u100 100),Z618,Z618⟩,⟨(R (R Z1630 u24 24) u30 30),Z5639,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2665,Z6559,Z2665,Z2665⟩,⟨Z3517,Z7422,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z864,Z4920,Z864,Z864⟩,⟨(R Z2104 u42 42),Z5863,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2986 u42 42),Z6775,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u70 Z275 70),(R Z4058 u86 86),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5162 u38 38),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2341,(R Z6164 u118 118),Z2341,Z2341⟩,⟨(R u127 Z3153 127),(R Z7114 u28 28),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z488,Z4338,Z488,Z488⟩,⟨Z1392,(R (R (R Z5379 u36 36) u86 86) u100 100),Z1392,Z1392⟩,⟨(R u113 Z2530 113),Z6320,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3296 127),(R Z7263 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z671,(R Z4606 u38 38),Z671,Z671⟩,⟨(R u106 Z1755 106),(R (R (R Z5716 u36 36) u96 96) u100 100),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2706 49),(R Z6595 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3578,Z7460,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3814,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z934,(R Z5008 u96 96),Z934,Z934⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5964,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u106 Z3010 106),(R Z6821 u28 28),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z320 15),Z4132,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1273,(R (R Z5206 u84 84) u86 86),Z1273,Z1273⟩,⟨Z2376,Z6202,Z2376,Z2376⟩,⟨(R Z3200 u30 30),Z7162,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4432 u36 36) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 Z1478 94),(R Z5422 u38 38),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2547 49),Z6428,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3357,Z7294,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z727 15),Z4704,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1815 u100 100),(R (R (R Z5759 u36 36) u38 38) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2778 u38 38),Z6660,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3633,Z7611,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z149,Z3854,Z149,Z149⟩,⟨(R (R Z995 u24 24) u28 28),Z5053,(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R u108 Z2217 108),Z6018,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3061 127),(R Z6872 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u70 Z390 70),Z4184,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1317,(R (R (R Z5274 u36 36) u84 84) u100 100),Z1317,Z1317⟩,⟨(R u106 Z2393 106),Z6231,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3247 63),(R Z7190 u28 28),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R Z4520 u38 38) u96 96),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),(R Z5553 u38 38),(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨(R u49 Z2598 49),(R Z6484 u28 28),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,(R (R Z7341 u28 28) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4775 u38 38) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1920,(R (R Z5782 u36 36) u100 100),Z1920,Z1920⟩,⟨(R u127 Z2850 127),Z6707,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3670,(R (R Z7683 u28 28) u118 118),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3694,(R Z7746 u118 118),(R u1 Z4 1)⟩,⟨(R u79 Z755 79),(R (R Z4816 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u70 Z1968 70),(R (R Z5787 u36 36) u100 100),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u40 Z2862 40),Z6731,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R Z165 u36 36),Z3863,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1031,(R (R Z5077 u86 86) u96 96),Z1031,Z1031⟩,⟨Z2230,(R Z6024 u118 118),Z2230,Z2230⟩,⟨Z3073,(R Z6883 u118 118),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4216 u36 36) u84 84) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1323,(R (R Z5280 u38 38) u84 84),Z1323,Z1323⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6244,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),Z7199,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4536 u96 96),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1553,Z5563,Z1553,Z1553⟩,⟨(R u113 Z2622 113),(R Z6492 u28 28),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3488,(R Z7368 u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3742,(R Z7851 u118 118),(R u65 Z26 65)⟩,⟨(R u79 Z791 79),(R (R Z4867 u36 36) u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u40 Z2038 40),(R Z5812 u38 38),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u49 Z2932 49),Z6755,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3886,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1148,(R (R Z5149 u36 36) u100 100),Z1148,Z1148⟩,⟨Z2304,Z6131,Z2304,Z2304⟩,⟨(R u108 Z3116 108),Z7078,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z460,(R Z4282 u86 86),Z460,Z460⟩,⟨Z1370,(R Z5348 u86 86),Z1370,Z1370⟩,⟨(R u49 Z2514 49),Z6291,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3268 63),(R Z7237 u28 28),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4575 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5667 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2673 u36 36),Z6566,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3536,(R Z7431 u28 28),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3771,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z888,(R (R (R Z4942 u36 36) u86 86) u100 100),Z888,Z888⟩,⟨(R u106 Z2113 106),Z5886,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2992,Z6784,Z2992,Z2992⟩⟩,⟨⟨(R u70 Z288 70),(R Z4080 u96 96),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z5191,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2347,Z6172,Z2347,Z2347⟩,⟨(R u127 Z3165 127),(R Z7135 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z496,Z4368,Z496,Z496⟩,⟨Z1436,(R (R Z5385 u38 38) u86 86),Z1436,Z1436⟩,⟨(R u113 Z2535 113),(R Z6343 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,(R Z7270 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R Z694 u30 30),Z4630,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1785,(R (R Z5724 u38 38) u96 96),Z1785,Z1785⟩,⟨(R u113 Z2738 113),Z6608,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3595,(R Z7484 u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3827,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z961,(R (R Z5017 u36 36) u100 100),Z961,Z961⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5982 u28 28),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3024 63),(R Z6828 u28 28),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4146 u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1286,(R (R (R Z5225 u36 36) u84 84) u100 100),Z1286,Z1286⟩,⟨Z2382,Z6212,Z2382,Z2382⟩,⟨(R u94 Z3219 94),(R Z7172 u118 118),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z544 79),Z4462,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 Z1483 94),(R Z5476 u38 38),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2569 113),(R Z6444 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3413,Z7304,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z732 15),Z4720,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1893 u38 38),(R (R Z5765 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2820 63),(R Z6668 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3642,(R Z7643 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3701,Z7775,(R u1 Z9 1)⟩,⟨(R u15 Z761 15),Z4823,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1980 40),(R Z5792 u38 38),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u40 Z2873 40),Z6738,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨Z178,Z3873,Z178,Z178⟩,⟨Z1049,(R Z5086 u86 86),Z1049,Z1049⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6102,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R (R Z3095 u28 28) u44 44),Z7044,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4242 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1327 94),(R (R Z5284 u38 38) u84 84),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6254,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),Z7217,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z605,(R Z4544 u96 96),Z605,Z605⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5608 u36 36) u38 38) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),Z6540,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3495,Z7376,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3747,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4881,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),Z5824,(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u113 Z2956 113),(R Z6762 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4010 u36 36) u100 100),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u88 Z1158 88),(R (R Z5154 u36 36) u100 100),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2319,Z6148,Z2319,Z2319⟩,⟨(R u63 Z3125 63),Z7097,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z480,(R Z4298 u86 86),Z480,Z480⟩,⟨Z1381,(R (R Z5369 u86 86) u96 96),Z1381,Z1381⟩,⟨(R u49 Z2518 49),(R Z6304 u28 28),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),Z7254,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4579 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R (R Z5708 u36 36) u38 38) u96 96) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2695 u84 84),Z6572,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3553,Z7450,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3794,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z4969 u36 36) u100 100),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5918,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3002,(R Z6791 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),Z4098,(R (R u70 Z297 70) u86 86),(R (R u70 Z297 70) u86 86)⟩,⟨Z1259,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1259,Z1259⟩,⟨Z2358,(R Z6186 u28 28),Z2358,Z2358⟩,⟨Z3182,(R Z7143 u118 118),Z3182,Z3182⟩⟩,⟨⟨Z502,Z4390,Z502,Z502⟩,⟨(R Z1444 u84 84),(R (R Z5389 u38 38) u86 86),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2540 113),(R Z6402 u28 28),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,(R Z7281 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u70 Z706 70),Z4680,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R Z1789 u36 36),(R Z5748 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2745 113),Z6620,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3615,(R (R Z7576 u28 28) u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3831,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z967 u84 84),(R Z5024 u38 38),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 Z2187 106),Z5992,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3037 63),Z6853,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4158,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1297,(R (R (R (R Z5258 u36 36) u84 84) u96 96) u100 100),Z1297,Z1297⟩,⟨(R u106 Z2386 106),Z6223,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3235 63),Z7178,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4476 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1493,(R (R (R Z5542 u36 36) u38 38) u100 100),Z1493,Z1493⟩,⟨(R u113 Z2576 113),(R Z6456 u28 28),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3432,(R Z7330 u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z742 79),(R Z4740 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1899,(R (R Z5775 u36 36) u100 100),Z1899,Z1899⟩,⟨(R u127 Z2834 127),Z6692,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3649,(R Z7657 u28 28),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,Z7804,(R u1 Z18 1)⟩,⟨(R u15 Z765 15),(R Z4855 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1993,(R Z5802 u38 38),Z1993,Z1993⟩,⟨(R u88 Z2903 88),Z6745,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3877,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1072 u86 86),Z5110,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6108,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u108 Z3105 108),Z7052,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4262 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1332 94),(R (R (R Z5317 u36 36) u86 86) u100 100),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨(R u40 Z2469 40),Z6264,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u127 Z3260 127),Z7226,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u108 Z610 108),(R (R (R Z4556 u36 36) u38 38) u100 100),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R Z5614 u36 36) u100 100),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨Z2647,Z6555,Z2647,Z2647⟩,⟨Z3510,(R Z7397 u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z35,Z3759,Z35,Z35⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4912 u38 38),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),Z5853,(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨Z2976,Z6769,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z237 65),Z4038,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1171,(R Z5159 u38 38),Z1171,Z1171⟩,⟨Z2330,Z6160,Z2330,Z2330⟩,⟨(R u63 Z3140 63),(R Z7109 u28 28),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4326 u96 96),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1388,(R (R (R Z5376 u36 36) u86 86) u100 100),Z1388,Z1388⟩,⟨(R u113 Z2527 113),Z6314,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3292 127),Z7259,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4588 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5713 u36 36) u96 96) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6588,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3566,Z7457,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,Z3810,Z88,Z88⟩,⟨Z922,Z4978,Z922,Z922⟩,⟨(R u106 Z2169 106),Z5958,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3006,Z6817,Z3006,Z3006⟩⟩,⟨⟨(R u15 Z309 15),Z4120,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1264,(R (R Z5202 u84 84) u86 86),Z1264,Z1264⟩,⟨(R Z2372 u38 38),Z6196,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3191,Z7151,Z3191,Z3191⟩⟩,⟨⟨Z506,Z4422,Z506,Z506⟩,⟨Z1464,(R Z5410 u86 86),Z1464,Z1464⟩,⟨(R u49 Z2544 49),Z6412,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3352,(R Z7290 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u70 Z715 70),Z4694,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R Z1812 u100 100),(R (R (R Z5756 u36 36) u38 38) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2774 u38 38),Z6627,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3619,Z7602,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z139,Z3847,Z139,Z139⟩,⟨Z980,Z5047,Z980,Z980⟩,⟨(R Z2211 u44 44),Z6006,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3051 127),(R Z6861 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4174,(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5271 u36 36) u84 84) u100 100),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2390,(R Z6227 u118 118),Z2390,Z2390⟩,⟨(R u63 Z3241 63),Z7185,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z567,Z4512,Z567,Z567⟩,⟨(R u94 Z1536 94),(R (R Z5548 u36 36) u100 100),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2595 49),(R Z6472 u28 28),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3452,(R Z7335 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z746 79),(R Z4759 u38 38),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1911,(R (R Z5779 u36 36) u100 100),Z1911,Z1911⟩,⟨(R u127 Z2846 127),(R Z6703 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3665,(R Z7675 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R Z7838 u118 118),(R u65 Z22 65)⟩,⟨(R u79 Z785 79),(R (R Z4863 u36 36) u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2025 u104 104),(R Z5807 u38 38),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2921 49),Z6749,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3881,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R Z1097 u6 6) u24 24) u30 30),(R (R (R Z5138 u36 36) u96 96) u100 100),(R (R (R Z1097 u6 6) u24 24) u30 30),(R (R (R Z1097 u6 6) u24 24) u30 30)⟩,⟨Z2300,Z6120,Z2300,Z2300⟩,⟨Z3112,(R Z7066 u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4272 u86 86) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1363 u28 28),(R Z5335 u86 86),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2504 u104 104),Z6284,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3264,(R Z7232 u28 28),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4570 u36 36) u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1659,Z5647,Z1659,Z1659⟩,⟨(R Z2668 u36 36),Z6560,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3524,(R Z7424 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z875,(R (R Z4921 u84 84) u86 86),Z875,Z875⟩,⟨(R Z2105 u42 42),Z5867,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2988 u42 42),(R Z6777 u118 118),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u70 Z277 70),(R Z4060 u86 86),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5164 u38 38),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2342,Z6166,Z2342,Z2342⟩,⟨(R u127 Z3154 127),(R Z7115 u28 28),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 Z489 106),Z4350,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1393,(R (R (R Z5380 u36 36) u86 86) u100 100),Z1393,Z1393⟩,⟨(R u113 Z2531 113),Z6328,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3298 127),Z7264,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z678,(R Z4608 u38 38),Z678,Z678⟩,⟨(R u106 Z1756 106),(R (R Z5717 u38 38) u96 96),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2707 49),(R Z6596 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3589,Z7465,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z937,(R (R (R Z5012 u36 36) u38 38) u100 100),Z937,Z937⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5968,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3013,(R Z6823 u28 28),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z328 79),Z4134,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1274,(R (R Z5207 u84 84) u86 86),Z1274,Z1274⟩,⟨Z2377,Z6203,Z2377,Z2377⟩,⟨(R Z3201 u30 30),(R Z7168 u118 118),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4436 u38 38),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1479 94),(R (R (R Z5454 u36 36) u96 96) u100 100),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2548 49),Z6436,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3359,(R Z7295 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z728 15),Z4708,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1817,(R (R (R Z5760 u36 36) u38 38) u100 100),Z1817,Z1817⟩,⟨(R Z2779 u38 38),Z6662,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3635,(R Z7621 u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z155,Z3858,Z155,Z155⟩,⟨Z1023,(R (R Z5057 u84 84) u86 86),Z1023,Z1023⟩,⟨(R u108 Z2218 108),Z6019,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3062 127),Z6878,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z4185,(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1318,(R (R (R Z5275 u36 36) u84 84) u100 100),Z1318,Z1318⟩,⟨Z2394,Z6232,Z2394,Z2394⟩,⟨(R u127 Z3248 127),Z7192,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4522 u96 96),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R (R u94 Z1549 94) u96 96),(R Z5554 u38 38),(R (R u94 Z1549 94) u96 96),(R (R u94 Z1549 94) u96 96)⟩,⟨(R u49 Z2606 49),(R (R Z6487 u28 28) u118 118),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3463,(R Z7342 u28 28),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z750 79),(R Z4780 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1922,(R (R Z5783 u36 36) u100 100),Z1922,Z1922⟩,⟨(R u127 Z2852 127),Z6708,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3689,(R (R Z7685 u28 28) u118 118),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R Z7766 u118 118),(R u1 Z5 1)⟩,⟨(R u79 Z757 79),(R Z4817 u38 38),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5788 u36 36) u100 100),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u40 Z2865 40),Z6733,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R Z166 u36 36),Z3864,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1045,(R (R (R Z5078 u36 36) u86 86) u100 100),Z1045,Z1045⟩,⟨Z2241,Z6026,Z2241,Z2241⟩,⟨Z3082,Z7037,Z3082,Z3082⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4218 u38 38) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1324,(R (R Z5281 u38 38) u84 84),Z1324,Z1324⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6245 u28 28),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7200 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4538 u96 96),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5577,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2623 113),Z6535,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3489,Z7369,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3743,(R Z7852 u118 118),(R u65 Z27 65)⟩,⟨(R u79 Z793 79),(R Z4871 u38 38),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u40 Z2039 40),(R Z5813 u38 38),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2943 113),Z6756,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z218 u6 6),Z3902,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨(R Z1153 u24 24),(R (R Z5151 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2313,Z6132,Z2313,Z2313⟩,⟨(R u108 Z3117 108),Z7079,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z470,(R Z4290 u86 86),Z470,Z470⟩,⟨Z1375,(R (R (R (R Z5363 u36 36) u86 86) u96 96) u100 100),Z1375,Z1375⟩,⟨(R u49 Z2515 49),Z6292,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),Z7248,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4576 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5668 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2678,Z6567,Z2678,Z2678⟩,⟨Z3538,(R (R Z7432 u28 28) u118 118),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z889,(R (R Z4943 u38 38) u86 86),Z889,Z889⟩,⟨(R u106 Z2115 106),Z5890,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z2994 106),Z6785,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u70 Z291 70),(R (R Z4084 u36 36) u100 100),(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1235,(R (R Z5193 u84 84) u86 86),Z1235,Z1235⟩,⟨Z2348,Z6176,Z2348,Z2348⟩,⟨(R u127 Z3166 127),Z7136,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z498 106),Z4370,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R (R Z1441 u84 84) u96 96),(R (R Z5386 u38 38) u86 86),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u113 Z2536 113),(R Z6344 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3322,Z7271,Z3322,Z3322⟩⟩,⟨⟨(R (R Z695 u6 6) u30 30),Z4634,(R (R Z695 u6 6) u30 30),(R (R Z695 u6 6) u30 30)⟩,⟨(R Z1786 u36 36),(R Z5726 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2739 113),Z6615,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3596,(R Z7486 u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3828,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z964 u84 84),(R (R Z5018 u36 36) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u106 Z2179 106),(R Z5984 u28 28),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3025 63),Z6845,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4148 u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1287,(R Z5230 u84 84),Z1287,Z1287⟩,⟨Z2383,Z6218,Z2383,Z2383⟩,⟨(R Z3224 u118 118),Z7173,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z545 79),Z4466,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1490,(R Z5477 u38 38),Z1490,Z1490⟩,⟨(R u113 Z2570 113),Z6446,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3417,(R Z7305 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z734 15),Z4728,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1894 u38 38),(R (R Z5766 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2821 63),Z6671,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3644,(R Z7648 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3703,(R Z7792 u118 118),(R u1 Z10 1)⟩,⟨(R u15 Z762 15),(R (R Z4828 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u40 Z1981 40),(R Z5793 u38 38),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u40 Z2876 40),Z6739,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R Z188 u84 84),Z3874,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1063,(R (R Z5092 u36 36) u100 100),Z1063,Z1063⟩,⟨(R u108 Z2274 108),Z6103,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R (R Z3096 u28 28) u44 44),Z7045,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4254 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1328,(R Z5287 u84 84),Z1328,Z1328⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6255,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),Z7218,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4548 u96 96),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5609 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),Z6546,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3496,Z7392,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3749,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4907,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),Z5826,(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u113 Z2958 113),Z6763,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4012 u36 36) u100 100),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u88 Z1159 88),(R (R Z5155 u36 36) u100 100),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2321,Z6155,Z2321,Z2321⟩,⟨(R u63 Z3126 63),(R Z7105 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4306 u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1382,(R (R Z5371 u86 86) u96 96),Z1382,Z1382⟩,⟨(R u49 Z2524 49),Z6310,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3273 63),(R Z7255 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4580 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1712,(R (R (R Z5709 u36 36) u96 96) u100 100),Z1712,Z1712⟩,⟨(R (R Z2696 u84 84) u100 100),Z6579,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3559,(R Z7451 u118 118),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3797,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z914 u84 84),(R Z4970 u38 38),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5922,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u106 Z3003 106),Z6792,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),Z4100,(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨Z1260,(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),Z1260,Z1260⟩,⟨Z2364,(R Z6188 u28 28),Z2364,Z2364⟩,⟨Z3183,Z7144,Z3183,Z3183⟩⟩,⟨⟨(R u106 Z503 106),Z4402,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5392 u86 86),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2541,(R Z6404 u28 28),Z2541,Z2541⟩,⟨Z3326,Z7287,Z3326,Z3326⟩⟩,⟨⟨(R u94 (R u70 Z711 70) 94),Z4688,(R u94 (R u70 Z711 70) 94),(R u94 (R u70 Z711 70) 94)⟩,⟨Z1808,(R Z5750 u96 96),Z1808,Z1808⟩,⟨(R Z2750 u118 118),(R Z6622 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3616,(R Z7577 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3832,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z969,(R Z5025 u38 38),Z969,Z969⟩,⟨Z2189,Z5996,Z2189,Z2189⟩,⟨(R u127 Z3045 127),(R Z6854 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z353,Z4160,Z353,Z353⟩,⟨Z1298,(R (R (R Z5259 u38 38) u84 84) u96 96),Z1298,Z1298⟩,⟨(R u106 Z2387 106),Z6224,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3237 63),Z7179,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4478 u38 38),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1499,(R (R Z5543 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u113 Z2577 113),(R Z6460 u28 28),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3433,Z7331,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z743 79),Z4750,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1900,(R (R Z5776 u36 36) u100 100),Z1900,Z1900⟩,⟨(R u127 Z2837 127),(R Z6695 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3651,(R (R Z7658 u28 28) u118 118),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R Z7813 u118 118),(R u65 Z19 65)⟩,⟨(R u15 Z766 15),(R (R (R Z4859 u36 36) u38 38) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2015,(R Z5803 u38 38),Z2015,Z2015⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6746 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3878,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1074 u86 86),Z5111,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 Z2287 108),Z6110,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3106,Z7053,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z446 65),(R Z4264 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1334,(R (R Z5318 u38 38) u86 86),Z1334,Z1334⟩,⟨(R Z2477 u44 44),Z6270,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3261 127),(R Z7228 u28 28),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4558 u36 36) u100 100),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R Z5616 u36 36) u100 100),(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨Z2656,Z6556,Z2656,Z2656⟩,⟨Z3512,Z7413,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4916,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2083,Z5857,Z2083,Z2083⟩,⟨Z2978,Z6770,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z238 65),Z4048,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1181,(R Z5160 u38 38),Z1181,Z1181⟩,⟨Z2338,(R Z6162 u118 118),Z2338,Z2338⟩,⟨(R u127 Z3151 127),(R Z7110 u28 28),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4332 u36 36) u100 100),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1389,(R (R (R Z5377 u36 36) u86 86) u100 100),Z1389,Z1389⟩,⟨(R u113 Z2528 113),Z6316,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3293 127),Z7261,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4590 u38 38),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R (R Z5714 u36 36) u96 96) u100 100),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2700,Z6592,Z2700,Z2700⟩,⟨Z3572,Z7458,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3811,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z925,(R (R Z4981 u36 36) u100 100),Z925,Z925⟩,⟨(R u106 Z2170 106),Z5960,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3007 106),(R Z6819 u28 28),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4126 u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1265,(R (R Z5204 u84 84) u86 86),Z1265,Z1265⟩,⟨(R (R Z2374 u38 38) u42 42),Z6198,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3194,Z7159,Z3194,Z3194⟩⟩,⟨⟨Z512,(R Z4426 u96 96),Z512,Z512⟩,⟨(R Z1470 u30 30),(R Z5413 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2545 49),Z6416,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3353,Z7291,Z3353,Z3353⟩⟩,⟨⟨(R u94 (R u70 Z717 70) 94),Z4696,(R u94 (R u70 Z717 70) 94),(R u94 (R u70 Z717 70) 94)⟩,⟨(R Z1813 u100 100),(R (R (R Z5757 u36 36) u38 38) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2776 u38 38),Z6628,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3620,(R Z7603 u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,Z3848,Z141,Z141⟩,⟨Z986,Z5050,Z986,Z986⟩,⟨(R Z2212 u44 44),Z6008,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3056 127),Z6862,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z4176,(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨(R u94 Z1315 94),(R (R (R Z5272 u36 36) u84 84) u100 100),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u106 Z2391 106),(R Z6228 u118 118),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3242 63),(R Z7186 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z576,(R (R (R Z4514 u36 36) u96 96) u100 100),Z576,Z576⟩,⟨(R u94 Z1545 94),(R (R Z5549 u36 36) u100 100),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2596 49),(R Z6480 u28 28),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3456,(R Z7339 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z747 79),Z4764,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1912,(R (R Z5780 u36 36) u100 100),Z1912,Z1912⟩,⟨(R u127 Z2847 127),(R Z6704 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3666,(R (R Z7676 u28 28) u118 118),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R Z7840 u118 118),(R u65 Z23 65)⟩,⟨(R u79 Z786 79),(R (R Z4864 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2027 u104 104),(R Z5808 u38 38),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2926 49),Z6751,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3882,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R (R Z1100 u6 6) u24 24) u30 30),(R (R Z5139 u38 38) u96 96),(R (R (R Z1100 u6 6) u24 24) u30 30),(R (R (R Z1100 u6 6) u24 24) u30 30)⟩,⟨Z2301,(R Z6122 u28 28),Z2301,Z2301⟩,⟨(R u108 Z3113 108),Z7067,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4274 u36 36) u86 86) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1364 u28 28),(R Z5336 u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2509 49),(R Z6286 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3265 63),(R Z7234 u28 28),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4572 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5653 u36 36) u96 96) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2670 u36 36),(R Z6562 u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3525,(R Z7425 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z876,(R (R (R Z4927 u36 36) u84 84) u100 100),Z876,Z876⟩,⟨(R Z2107 u42 42),Z5870,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2989 u42 42),Z6780,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u70 Z282 70),Z4062,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5171,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2343,Z6167,Z2343,Z2343⟩,⟨(R u127 Z3162 127),(R (R Z7116 u28 28) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z491,Z4354,Z491,Z491⟩,⟨Z1423,(R (R (R Z5381 u36 36) u86 86) u100 100),Z1423,Z1423⟩,⟨(R u113 Z2532 113),Z6336,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,Z7266,Z3317,Z3317⟩⟩,⟨⟨Z684,(R Z4610 u38 38),Z684,Z684⟩,⟨(R Z1761 u100 100),(R (R Z5720 u38 38) u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2712 49),Z6599,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3591,(R Z7466 u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3817,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z940,(R (R Z5013 u36 36) u100 100),Z940,Z940⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5970,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3018,(R Z6825 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z331 79),Z4138,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1282,(R (R (R Z5212 u36 36) u84 84) u100 100),Z1282,Z1282⟩,⟨(R u106 Z2379 106),Z6204,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u94 Z3210 94),Z7169,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z531 15),Z4450,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1480 94),(R (R (R Z5464 u36 36) u38 38) u100 100),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2549 49),Z6438,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3366,Z7297,Z3366,Z3366⟩⟩,⟨⟨(R u15 Z729 15),Z4710,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1871,(R (R Z5762 u36 36) u100 100),Z1871,Z1871⟩,⟨Z2806,Z6663,Z2806,Z2806⟩,⟨Z3637,(R Z7630 u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z158,Z3859,Z158,Z158⟩,⟨Z1025,(R (R Z5062 u84 84) u96 96),Z1025,Z1025⟩,⟨(R u108 Z2223 108),Z6020,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3063 127),(R Z6879 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z4188,(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨(R u94 Z1319 94),(R (R (R Z5276 u36 36) u84 84) u100 100),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2401,Z6234,Z2401,Z2401⟩,⟨(R u127 Z3249 127),Z7193,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4524 u96 96),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),(R Z5555 u38 38),(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u49 Z2608 49),(R (R Z6488 u28 28) u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3464,Z7359,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1923,(R (R Z5784 u36 36) u100 100),Z1923,Z1923⟩,⟨Z2855,(R Z6710 u118 118),Z2855,Z2855⟩,⟨Z3690,(R Z7686 u28 28),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3697,(R Z7768 u118 118),(R u1 Z7 1)⟩,⟨(R u15 Z759 15),Z4818,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1977,(R Z5790 u38 38),Z1977,Z1977⟩,⟨Z2870,Z6735,Z2870,Z2870⟩⟩,⟨⟨(R Z167 u36 36),Z3866,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1046,(R (R Z5079 u38 38) u86 86),Z1046,Z1046⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6027,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R Z3093 u28 28),(R Z7041 u28 28),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4222 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1325 94),(R (R Z5282 u38 38) u84 84),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6246 u28 28),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3254 127),Z7201,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z603,(R Z4540 u96 96),Z603,Z603⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5581,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),Z6536,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3491,Z7374,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3745,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z810 u96 96),Z4877,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u40 Z2040 40),(R Z5814 u38 38),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2947 113),Z6760,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z3982 u84 84),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1154 u24 24),(R (R Z5152 u36 36) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2314,Z6136,Z2314,Z2314⟩,⟨Z3119,Z7081,Z3119,Z3119⟩⟩,⟨⟨Z471,(R Z4292 u86 86),Z471,Z471⟩,⟨Z1376,(R (R (R Z5364 u38 38) u86 86) u96 96),Z1376,Z1376⟩,⟨(R u49 Z2516 49),Z6298,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3270 63),Z7249,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4577 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5669 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2684,Z6568,Z2684,Z2684⟩,⟨Z3539,(R Z7433 u28 28),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4947 u86 86),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u106 Z2116 106),(R Z5907 u28 28),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2995,Z6789,Z2995,Z2995⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R Z4086 u38 38),(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨Z1236,(R (R Z5194 u84 84) u86 86),Z1236,Z1236⟩,⟨Z2351,Z6182,Z2351,Z2351⟩,⟨Z3175,Z7141,Z3175,Z3175⟩⟩,⟨⟨(R u106 Z500 106),(R Z4378 u96 96),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5387 u38 38) u86 86),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2537 113),Z6346,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3323,Z7279,Z3323,Z3323⟩⟩,⟨⟨(R u70 Z702 70),Z4638,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R Z1787 u36 36),(R Z5730 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2743 113),Z6616,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3613,Z7487,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3829,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z965 u84 84),(R (R Z5019 u36 36) u100 100),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u106 Z2180 106),Z5990,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3030 63),(R Z6846 u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4150 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1288,(R (R (R Z5237 u36 36) u84 84) u100 100),Z1288,Z1288⟩,⟨Z2384,Z6219,Z2384,Z2384⟩,⟨(R u63 Z3232 63),Z7175,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4468,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1491,(R (R (R Z5532 u36 36) u96 96) u100 100),Z1491,Z1491⟩,⟨(R u113 Z2571 113),Z6448,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3418,Z7306,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z739 15),Z4732,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1896 u38 38),(R (R Z5767 u36 36) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2826 63),Z6672,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3645,(R Z7649 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3704,(R Z7794 u118 118),(R u1 Z12 1)⟩,⟨(R u15 Z763 15),(R (R Z4839 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z1983 40),(R Z5794 u38 38),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R Z2881 u24 24),Z6740,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z189 u100 100),Z3875,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1070 u86 86),(R Z5093 u38 38),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6104,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R (R Z3097 u28 28) u44 44),Z7049,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4258 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1329,(R Z5288 u84 84),Z1329,Z1329⟩,⟨Z2454,Z6256,Z2454,Z2454⟩,⟨(R u127 Z3258 127),Z7219,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4552 u96 96),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5611 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),Z6547,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3498,Z7394,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4910 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),Z5828,(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨Z2965,Z6764,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z232 65),Z4018,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1161 88),(R (R Z5156 u36 36) u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2326,Z6156,Z2326,Z2326⟩,⟨(R u63 Z3127 63),Z7106,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4308 u86 86),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1383,(R (R (R (R Z5373 u36 36) u38 38) u86 86) u100 100),Z1383,Z1383⟩,⟨(R u113 Z2525 113),Z6311,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3274 63),Z7256,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4584 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z5711 u36 36) u96 96) u100 100),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6580,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3560,Z7452,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z915 u86 86),Z4974,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5942,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3004,(R Z6806 u28 28),Z3004,Z3004⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),Z4104,(R (R u70 Z299 70) u86 86),(R (R u70 Z299 70) u86 86)⟩,⟨Z1261,(R (R (R Z5199 u38 38) u84 84) u86 86),Z1261,Z1261⟩,⟨(R (R Z2369 u38 38) u42 42),Z6194,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3188,Z7148,Z3188,Z3188⟩⟩,⟨⟨(R u106 Z504 106),Z4406,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R (R Z1446 u84 84) u96 96),(R Z5393 u86 86),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u49 Z2542 49),Z6410,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3327,(R Z7288 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u70 Z712 70),Z4691,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1809,(R (R (R Z5753 u36 36) u38 38) u100 100),Z1809,Z1809⟩,⟨Z2762,(R Z6623 u118 118),Z2762,Z2762⟩,⟨Z3617,(R Z7595 u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3842,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z973,(R Z5028 u38 38),Z973,Z973⟩,⟨Z2203,Z5999,Z2203,Z2203⟩,⟨(R u127 Z3049 127),Z6859,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u40 Z360 40),Z4168,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1308,(R (R (R (R Z5268 u36 36) u38 38) u84 84) u100 100),Z1308,Z1308⟩,⟨Z2388,(R Z6225 u118 118),Z2388,Z2388⟩,⟨(R u63 Z3238 63),Z7180,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4498,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1532 94),(R (R Z5546 u36 36) u100 100),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R Z2593 u118 118),(R Z6464 u28 28),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3434,(R Z7333 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z744 79),(R Z4757 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1901,(R (R Z5777 u36 36) u100 100),Z1901,Z1901⟩,⟨(R u127 Z2840 127),(R Z6696 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3661,(R (R Z7665 u28 28) u118 118),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3724,(R Z7815 u118 118),(R u65 Z20 65)⟩,⟨(R u15 Z767 15),(R (R Z4860 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2016,(R Z5804 u38 38),Z2016,Z2016⟩,⟨Z2912,Z6747,Z2912,Z2912⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3879,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1075,(R (R Z5117 u36 36) u100 100),Z1075,Z1075⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6112,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u108 Z3107 108),(R Z7056 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4266 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1338,(R Z5323 u86 86),Z1338,Z1338⟩,⟨(R u108 Z2492 108),Z6272,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3262 127),(R Z7229 u28 28),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z612,(R (R Z4560 u36 36) u100 100),Z612,Z612⟩,⟨(R (R Z1629 u28 28) u30 30),Z5638,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨Z2662,Z6558,Z2662,Z2662⟩,⟨Z3515,Z7420,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4917,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2095,Z5859,Z2095,Z2095⟩,⟨Z2980,Z6771,Z2980,Z2980⟩⟩,⟨⟨(R u65 Z239 65),Z4052,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1218 88),(R Z5161 u38 38),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2339,(R Z6163 u118 118),Z2339,Z2339⟩,⟨(R u127 Z3152 127),(R Z7112 u28 28),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z486,(R Z4334 u38 38),Z486,Z486⟩,⟨Z1390,(R (R (R Z5378 u36 36) u86 86) u100 100),Z1390,Z1390⟩,⟨(R u113 Z2529 113),Z6318,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3295 127),Z7262,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z669,(R Z4604 u38 38),Z669,Z669⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R (R Z5715 u36 36) u96 96) u100 100),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2701 49),(R Z6593 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3575,(R Z7459 u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z926,(R (R (R Z5002 u36 36) u96 96) u100 100),Z926,Z926⟩,⟨(R u106 Z2171 106),Z5963,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z3008 106),(R Z6820 u28 28),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z318 15),Z4130,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1267,(R (R Z5205 u84 84) u86 86),Z1267,Z1267⟩,⟨(R u106 Z2375 106),Z6200,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R Z3199 u30 30),(R Z7161 u118 118),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4428 u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1471 u30 30),(R Z5414 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2546 49),Z6420,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3355,(R Z7292 u118 118),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z726 15),Z4698,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1814 u100 100),(R (R (R Z5758 u36 36) u38 38) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2777 u38 38),Z6659,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3632,Z7604,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z146,Z3849,Z146,Z146⟩,⟨(R (R Z992 u24 24) u28 28),Z5052,(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R Z2214 u44 44),Z6016,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3057 127),Z6870,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4178,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1316,(R (R (R Z5273 u36 36) u84 84) u100 100),Z1316,Z1316⟩,⟨(R u106 Z2392 106),Z6230,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3244 63),Z7187,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R (R Z4516 u36 36) u96 96) u100 100),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),(R Z5551 u38 38),(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨(R u49 Z2597 49),(R Z6482 u28 28),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,(R Z7340 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1919,(R (R Z5781 u36 36) u100 100),Z1919,Z1919⟩,⟨(R u127 Z2849 127),Z6706,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3668,(R Z7682 u28 28),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R Z7842 u118 118),(R u65 Z24 65)⟩,⟨(R u79 Z788 79),(R (R Z4865 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2028 u104 104),(R Z5810 u38 38),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2929 49),(R Z6752 u28 28),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3883,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R (R Z1102 u6 6) u24 24) u30 30),(R Z5144 u96 96),(R (R (R Z1102 u6 6) u24 24) u30 30),(R (R (R Z1102 u6 6) u24 24) u30 30)⟩,⟨Z2302,(R Z6124 u28 28),Z2302,Z2302⟩,⟨(R u108 Z3114 108),(R Z7070 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z455,(R (R (R Z4276 u36 36) u86 86) u100 100),Z455,Z455⟩,⟨(R Z1366 u28 28),(R (R (R Z5342 u36 36) u86 86) u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2510 49),(R Z6288 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),(R Z7235 u28 28),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4573 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5663 u36 36) u38 38) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2671 u36 36),(R Z6563 u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3528,(R Z7426 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z877,(R (R Z4928 u38 38) u84 84),Z877,Z877⟩,⟨(R Z2108 u42 42),Z5872,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2990 u42 42),(R Z6781 u28 28),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u70 Z284 70),Z4072,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z5179,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2344,Z6168,Z2344,Z2344⟩,⟨(R u127 Z3163 127),(R Z7117 u28 28),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4358,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1424,(R (R Z5382 u38 38) u86 86),Z1424,Z1424⟩,⟨(R u113 Z2533 113),Z6339,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,Z7268,Z3318,Z3318⟩⟩,⟨⟨(R (R Z692 u6 6) u30 30),(R Z4616 u38 38),(R (R Z692 u6 6) u30 30),(R (R Z692 u6 6) u30 30)⟩,⟨Z1765,(R (R Z5721 u38 38) u96 96),Z1765,Z1765⟩,⟨(R u49 Z2713 49),Z6600,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3593,Z7475,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3820,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z941,(R (R Z5015 u36 36) u100 100),Z941,Z941⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5972,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3019 63),(R Z6826 u28 28),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4140,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1283,(R (R Z5213 u38 38) u84 84),Z1283,Z1283⟩,⟨(R u106 Z2380 106),Z6210,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u94 Z3213 94),(R Z7170 u118 118),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z539 79),Z4454,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 Z1481 94),(R (R Z5465 u36 36) u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2550 49),Z6440,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3397,Z7298,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z730 15),Z4716,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1885,(R (R Z5763 u36 36) u100 100),Z1885,Z1885⟩,⟨(R u63 Z2814 63),Z6664,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3639,Z7631,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3860,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1026,(R (R (R Z5063 u36 36) u84 84) u100 100),Z1026,Z1026⟩,⟨(R u108 Z2224 108),(R Z6022 u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3068,Z6880,Z3068,Z3068⟩⟩,⟨⟨Z406,(R (R Z4190 u84 84) u86 86),Z406,Z406⟩,⟨(R u94 Z1320 94),(R (R Z5277 u38 38) u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6236,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3250 127),Z7194,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z594,(R Z4532 u96 96),Z594,Z594⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z5556 u38 38),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u49 Z2610 49),(R Z6490 u28 28),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3465,(R Z7360 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4790 u38 38) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u70 Z1957 70),(R (R Z5785 u36 36) u100 100),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2859,(R Z6711 u118 118),Z2859,Z2859⟩,⟨Z3691,(R (R Z7687 u28 28) u118 118),Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30324 ok30324)
