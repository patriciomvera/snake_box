import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s11437 : Store4 := (node (node (node (node (node (lf 90117) (lf 35738222026805) (lf 109964250480692) (lf 909817290588504100)) (node (lf 1155085) (lf 65426915254343) (lf 12214255656) (lf 1155085)) (node (lf 10335993998) (lf 13429788193594314408036) (lf 6051162634893771505672) (lf 10335993998)) (node (lf 133603213615283) (lf 3244331) (lf 1044925280483049492) (lf 133603213615283))) (node (node (lf 7158066364012550996100) (lf 1441187619047669792) (lf 1597552) (lf 828755793951522858)) (node (lf 1140957193) (lf 1892581) (lf 983080) (lf 1140957193)) (node (lf 1026919682161262724) (lf 68727597867123) (lf 747672308961034248) (lf 1026919682161262724)) (node (lf 33538930286613) (lf 3260741) (lf 97863783038996) (lf 33538930286613))) (node (node (lf 2617368583) (lf 128106595147913) (lf 13422100508) (lf 1044932977333436466)) (node (lf 1243008891726479364) (lf 860261) (lf 12214337590) (lf 1243008891726479364)) (node (lf 57728185999397) (lf 8389615675) (lf 909801897425715208) (lf 57728185999397)) (node (lf 134152768102564) (lf 3285391) (lf 108858899480596) (lf 134152768102564))) (node (node (lf 9731907717) (lf 13893189830) (lf 8053587996) (lf 1044946171204288572)) (node (lf 1507478) (lf 15638257863) (lf 13825065024) (lf 1507478)) (node (lf 1351821) (lf 3260685) (lf 8560027917512914272268) (lf 1351821)) (node (lf 66524816023607) (lf 3383707) (lf 801730897652367396) (lf 66524816023607)))) (node (node (node (lf 155659) (lf 68723570860061) (lf 113262784528448) (lf 801731997163995174)) (node (lf 1206980094371930116) (lf 14430027926) (lf 109963645501480) (lf 1206980094371930116)) (node (lf 303139) (lf 1639378441600868452) (lf 630578720528236552) (lf 303139)) (node (lf 8929061901273685835922) (lf 3424567) (lf 91263491948564) (lf 8929061901273685835922))) (node (node (lf 73733) (lf 2654308) (lf 9663905808) (lf 1044928579018129450)) (node (lf 1204243) (lf 1876131) (lf 109963242897460) (lf 1204243)) (node (lf 88859811120685952352403462) (lf 13724936101522781798452) (lf 765686707470549000) (lf 88859811120685952352403462)) (node (lf 64325255864341) (lf 3162443) (lf 909828284765110292) (lf 64325255864341))) (node (node (lf 10134560903) (lf 127556839325832) (lf 11677319196) (lf 1044936275599523896)) (node (lf 1243022086335799300) (lf 7315693605) (lf 100063880609846) (lf 1243022086335799300)) (node (lf 10920940896786378424328) (lf 1711436586065690684) (lf 1044909887589253128) (lf 10920940896786378424328)) (node (lf 93696104730989123407757334) (lf 3277173) (lf 1098989367538040852) (lf 93696104730989123407757334))) (node (node (lf 2885787659) (lf 7583948817) (lf 14362001436) (lf 127550597431356)) (node (lf 6107144219) (lf 66528037642281) (lf 983104) (lf 6107144219)) (node (lf 11745452199) (lf 3277077) (lf 7748434228663000907788) (lf 11745452199)) (node (lf 66524279119913) (lf 107212047908880) (lf 828752495416639524) (lf 66524279119913)))) (node (node (node (lf 1335429) (lf 68723570810909) (lf 113263121031246) (lf 1044926379994873894)) (node (lf 3154255887) (lf 778331) (lf 8053588008) (lf 3154255887)) (node (lf 1351843) (lf 7584194665) (lf 828737101985120264) (lf 1351843)) (node (lf 31339638579221) (lf 3375425) (lf 828755793682972692) (lf 31339638579221))) (node (node (lf 2483200005) (lf 21744091140) (lf 98965710602256) (lf 891810587452342322)) (node (lf 5570453523) (lf 1892515) (lf 109963243388980) (lf 5570453523)) (node (lf 1035927981061849222) (lf 66528306077785) (lf 801715507710803976) (lf 1035927981061849222)) (node (lf 64324987297813) (lf 3391835) (lf 1098979471933243412) (lf 64324987297813))) (node (node (lf 11208417415) (lf 1486246157188947978) (lf 100063611633692) (lf 909828285704781880)) (node (lf 1237127) (lf 16443580645) (lf 109963646042170) (lf 1237127)) (node (lf 12550791339) (lf 3219847) (lf 828739301008375820) (lf 12550791339)) (node (lf 101167352135830) (lf 3424633) (lf 1099005860212703252) (lf 101167352135830))) (node (node (lf 10403029131) (lf 1522279351986053138) (lf 1015836) (lf 945866978328461386)) (node (lf 18143888187405) (lf 128108541542600) (lf 1638512) (lf 18143888187405)) (node (lf 1433745) (lf 3408159) (lf 8560117989505461846028) (lf 1433745)) (node (lf 1531963) (lf 10939269148) (lf 9002839860469435924516) (lf 1531963)))) (node (node (node (lf 1597575) (lf 516143) (lf 13826023502) (lf 91266713583654)) (node (lf 13892968591) (lf 827427) (lf 13422755880) (lf 13892968591)) (node (lf 1351717) (lf 111830139851395719213236274) (lf 1098953083653881864) (lf 1351717)) (node (lf 29140480991253) (lf 3547567) (lf 828760191729549332) (lf 29140480991253))) (node (node (lf 11074084997) (lf 118211393167559) (lf 79173159223312) (lf 1098976173398392882)) (node (lf 14161240211) (lf 8929278100447367282850) (lf 12080513076) (lf 14161240211)) (node (lf 31338833174537) (lf 13872496543863466164312) (lf 1044909887320457224) (lf 31338833174537)) (node (lf 134702591025317) (lf 3162467) (lf 5906071572) (lf 134702591025317))) (node (node (lf 1188959098322862084) (lf 1695823) (lf 102262098051100) (lf 101162318233656)) (node (lf 12282159239) (lf 1892455) (lf 102262903865402) (lf 12282159239)) (node (lf 8633913991695749628042) (lf 3211529) (lf 1098955282677137420) (lf 8633913991695749628042)) (node (lf 35737953558581) (lf 3391869) (lf 747687705345048612) (lf 35737953558581))) (node (node (lf 13624270987) (lf 1761367) (lf 98960341893160) (lf 127550597431384)) (node (lf 86441664369572614215221262) (lf 7315742795) (lf 14362034262) (lf 86441664369572614215221262)) (node (lf 92487031301390908245950482) (lf 3326245) (lf 801730896981164052) (lf 92487031301390908245950482)) (node (lf 102816283967642) (lf 13423370280) (lf 1044925280483246116) (lf 102816283967642))))) (node (node (node (node (lf 155653) (lf 35738222026781) (lf 102265520652346) (lf 1044925280483475492)) (node (lf 1206973497100812292) (lf 65426915254295) (lf 100063611633704) (lf 1206973497100812292)) (node (lf 2214830097) (lf 1639371844329750628) (lf 6124949611188743929864) (lf 2214830097)) (node (lf 6863008549520194945170) (lf 3440943) (lf 1098968476816801812) (lf 6863008549520194945170))) (node (node (lf 872488965) (lf 1630403) (lf 1597564) (lf 7453313361573549899818)) (node (lf 9731956873) (lf 1925349) (lf 8322482216) (lf 9731956873)) (node (lf 1368103) (lf 68727329415221) (lf 747672310840082440) (lf 1368103)) (node (lf 64325524332597) (lf 3293509) (lf 1098976173398310932) (lf 64325524332597))) (node (node (lf 2617434119) (lf 15570903238) (lf 327708) (lf 1098976173398786098)) (node (lf 1243022086335799314) (lf 7047258149) (lf 100063611715638) (lf 1243022086335799314)) (node (lf 57727112224777) (lf 68727732084845) (lf 945830694444744712) (lf 57727112224777)) (node (lf 1499191) (lf 3482023) (lf 1098987168514752532) (lf 1499191))) (node (node (lf 13490004101) (lf 13893189774) (lf 1638428) (lf 1044950569250865212)) (node (lf 1507464) (lf 15638257831) (lf 14362001472) (lf 1507464)) (node (lf 11409850508) (lf 3293453) (lf 6789149493632830849036) (lf 11409850508)) (node (lf 66524279136297) (lf 3441023) (lf 801730899531415588) (lf 66524279136297)))) (node (node (node (lf 9518673074317735018500) (lf 35738221977629) (lf 13087146048) (lf 801731999043043366)) (node (lf 9731940491) (lf 118211594469526) (lf 102262903357480) (lf 9731940491)) (node (lf 319523) (lf 7584211023) (lf 8559919828922833928200) (lf 319523)) (node (lf 1482805) (lf 3473723) (lf 1044926379994693652) (lf 1482805))) (node (node (lf 1409392645) (lf 2654212) (lf 79173158928400) (lf 1044928579018358826)) (node (lf 1543675923) (lf 1925351) (lf 12080119860) (lf 1543675923)) (node (lf 819750800901554310) (lf 134706416615604) (lf 765686709349597192) (lf 819750800901554310)) (node (lf 33538661720085) (lf 3162451) (lf 101160975794196) (lf 33538661720085))) (node (node (lf 11208302727) (lf 15570903176) (lf 109963242799132) (lf 101162318004280)) (node (lf 3691175955) (lf 958565) (lf 109963645550650) (lf 3691175955)) (node (lf 10994736881380318601250) (lf 14093861976347205419070) (lf 738667307118788620) (lf 10994736881380318601250)) (node (lf 101717107957927) (lf 3309941) (lf 7248478228) (lf 101717107957927))) (node (node (lf 5033271307) (lf 1728595) (lf 737308) (lf 1099005860212703292)) (node (lf 12550627475) (lf 13282160193960349040680) (lf 1015872) (lf 12550627475)) (node (lf 11745452175) (lf 3326229) (lf 801717706734059532) (lf 11745452175)) (node (lf 66524816023593) (lf 10939924496) (lf 828752497295687716) (lf 66524816023593)))) (node (node (node (lf 1597573) (lf 532543) (lf 117661167542358) (lf 1098969576328626214)) (node (lf 5301739535) (lf 778327) (lf 8322023464) (lf 5301739535)) (node (lf 1368227) (lf 1990771) (lf 74770817384456) (lf 1368227)) (node (lf 33538661834789) (lf 3408193) (lf 93462515236884) (lf 33538661834789))) (node (node (lf 172037) (lf 47834057990151) (lf 837748699823554576) (lf 97862440943666)) (node (lf 12013723795) (lf 1990891) (lf 113261777895476) (lf 12013723795)) (node (lf 31338833174565) (lf 66528306077753) (lf 9002812823478508863496) (lf 31338833174565)) (node (lf 101716973740197) (lf 3490139) (lf 108856349261844) (lf 101716973740197))) (node (node (lf 13356032135) (lf 128656686538946) (lf 109963645501468) (lf 945857082723811384)) (node (lf 1499287) (lf 15638241445) (lf 12483166266) (lf 1499287)) (node (lf 11745452171) (lf 3252619) (lf 76969840640012) (lf 11745452171)) (node (lf 101167352037526) (lf 3449251) (lf 134148204101652) (lf 101167352037526))) (node (node (lf 11476770955) (lf 1089988771729391762) (lf 113258019799068) (lf 1044946171204403274)) (node (lf 33537050976269) (lf 15638249672) (lf 1638520) (lf 33537050976269)) (node (lf 1425552) (lf 3490079) (lf 1044912086343712780) (lf 1425552)) (node (lf 33539064487979) (lf 13423370268) (lf 909817289648865316) (lf 33539064487979)))) (node (node (node (lf 1204363) (lf 11806208975238779568160) (lf 14362894422) (lf 1044926380263669798)) (node (lf 7600842263877932630150) (lf 876647) (lf 13422788648) (lf 7600842263877932630150)) (node (lf 10773348921001831055364) (lf 16443662515) (lf 738665109706276872) (lf 10773348921001831055364)) (node (lf 64324987412517) (lf 3178821) (lf 97860561813524) (lf 64324987412517))) (node (node (lf 90169349832837) (lf 8486466157489772093634) (lf 100059182333980) (lf 909824987169898546)) (node (lf 14161436819) (lf 1876069) (lf 12080578612) (lf 14161436819)) (node (lf 57728185999399) (lf 13872496543863466164280) (lf 74774038937608) (lf 57728185999399)) (node (lf 101167217918116) (lf 3211625) (lf 127550328635412) (lf 101167217918116))) (node (node (lf 1188972292932182020) (lf 5302214727) (lf 102262634922012) (lf 1098979471933505592)) (node (lf 14429905047) (lf 7047274567) (lf 1638464) (lf 14429905047)) (node (lf 1400997) (lf 3326217) (lf 6125057699778824273932) (lf 1400997)) (node (lf 31339772813353) (lf 3416479) (lf 6789167521225479897124) (lf 31339772813353))) (node (node (lf 11476885643) (lf 48934106587207) (lf 109963242799144) (lf 134148204101720)) (node (lf 1269911) (lf 7315742763) (lf 74771019038728) (lf 1269911)) (node (lf 92487031319405306755432466) (lf 3162407) (lf 828752495148040212) (lf 92487031319405306755432466)) (node (lf 12550815914) (lf 1335336) (lf 90167201726500) (lf 12550815914))))) (node (node (node (node (lf 286725) (lf 68723839311931) (lf 102265521143866) (lf 1044925280752042020)) (node (lf 1206980094371930122) (lf 14430126278) (lf 100063880069160) (lf 1206980094371930122)) (node (lf 4362346525) (lf 1639378441600868458) (lf 6567671468958578475016) (lf 4362346525)) (node (lf 8929043885775664726162) (lf 3457327) (lf 801731996492808212) (lf 8929043885775664726162))) (node (node (lf 1409359877) (lf 1663171) (lf 837748699420655632) (lf 828755795830571050)) (node (lf 9731940489) (lf 1990885) (lf 11677466670) (lf 9731940489)) (node (lf 30239724216359) (lf 68727597867061) (lf 747672312182259720) (lf 30239724216359)) (node (lf 31339638464533) (lf 3342661) (lf 101159096746004) (lf 31339638464533))) (node (node (lf 4765048839) (lf 13490503816) (lf 8053391388) (lf 909828284765143096)) (node (lf 1243022085866012676) (lf 7852630117) (lf 109963377573942) (lf 1243022085866012676)) (node (lf 57728185999369) (lf 68727329366077) (lf 1044909887320686600) (lf 57728185999369)) (node (lf 31339772796967) (lf 3424627) (lf 111056580591636) (lf 31339772796967))) (node (node (lf 13490069641) (lf 13893157006) (lf 13422788636) (lf 127550328864828)) (node (lf 1269787) (lf 15503777959) (lf 737344) (lf 1269787)) (node (lf 1433647) (lf 3326221) (lf 8560036924712169029644) (lf 1433647)) (node (lf 35737953542185) (lf 3506559) (lf 8560090981101837107236) (lf 35737953542185)))) (node (node (node (lf 1106053) (lf 68723839311925) (lf 10939760704) (lf 828753594928267302)) (node (lf 9731940485) (lf 23086432345) (lf 13422297128) (lf 9731940485)) (node (lf 352291) (lf 7584210991) (lf 747672307484491784) (lf 352291)) (node (lf 33538930286643) (lf 3506491) (lf 91266713174036) (lf 33538930286643))) (node (node (lf 2483134469) (lf 21744091140) (lf 109960826781712) (lf 828760191998033970)) (node (lf 3422724115) (lf 1990887) (lf 13423247412) (lf 3422724115)) (node (lf 1035927981531652258) (lf 8121147479) (lf 801715504489578504) (lf 1035927981531652258)) (node (lf 64325524299813) (lf 3211609) (lf 1044936275599491092) (lf 64325524299813))) (node (node (lf 13355786375) (lf 50033081278475) (lf 12080021532) (lf 1098979471933276216)) (node (lf 5838921751) (lf 7852564517) (lf 12482773050) (lf 5838921751)) (node (lf 10994736874783047434250) (lf 3162371) (lf 765688905285664780) (lf 10994736874783047434250)) (node (lf 101717107859607) (lf 3252619) (lf 134148203937812) (lf 101717107859607))) (node (node (lf 5033517067) (lf 50033618214931) (lf 917532) (lf 134148204101692)) (node (lf 12550627467) (lf 15638249700) (lf 8322482240) (lf 12550627467)) (node (lf 11745419407) (lf 3490077) (lf 9002812825677532119052) (lf 11745419407)) (node (lf 12416639157) (lf 13087408144) (lf 8560118002699601379364) (lf 12416639157)))) (node (node (node (lf 1138823) (lf 516155) (lf 13423370330) (lf 909818390100131878)) (node (lf 11745222795) (lf 778319) (lf 1638440) (lf 11745222795)) (node (lf 1400995) (lf 7852679219) (lf 74772696432648) (lf 1400995)) (node (lf 33538661834773) (lf 3440961) (lf 93465736462356) (lf 33538661834773))) (node (node (lf 303109) (lf 1468229558850871302) (lf 837748703850086416) (lf 1044932977064640562)) (node (lf 14161207443) (lf 1990851) (lf 117659824472116) (lf 14161207443)) (node (lf 22542605918217) (lf 66528305946681) (lf 828737102253850632) (lf 22542605918217)) (node (lf 134702591025331) (lf 3318163) (lf 111055640952852) (lf 134702591025331))) (node (node (lf 7305658333200028598407) (lf 1053955576127045770) (lf 12482723868) (lf 8560235107285029503032)) (node (lf 1761431) (lf 16443547813) (lf 12483264570) (lf 1761431)) (node (lf 12550758539) (lf 3285391) (lf 76971719688204) (lf 12550758539)) (node (lf 100617260679318) (lf 3187075) (lf 747687702123823140) (lf 100617260679318))) (node (node (lf 13624254603) (lf 2007251) (lf 8322482204) (lf 1098989367538155594)) (node (lf 10478020867438799962124) (lf 15638233288) (lf 1638524) (lf 10478020867438799962124)) (node (lf 1466419) (lf 3178789) (lf 945832893468000268) (lf 1466419)) (node (lf 94905178124558541550665754) (lf 1597468) (lf 945846087204700196) (lf 94905178124558541550665754)))) (node (node (node (lf 1335435) (lf 1441187619047702584) (lf 1597530) (lf 801734196187250730)) (node (lf 1187857) (lf 942187) (lf 13825065000) (lf 1187857)) (node (lf 88255274414891845003001860) (lf 16309182643) (lf 738665111585325064) (lf 88255274414891845003001860)) (node (lf 64324987412501) (lf 3195205) (lf 97862440861716) (lf 64324987412501))) (node (node (lf 1105927) (lf 8486430125394151096454) (lf 102258474024988) (lf 1044932977064869938)) (node (lf 945853788618670227) (lf 7315726437) (lf 12080611380) (lf 945853788618670227)) (node (lf 57727112241161) (lf 8389615731) (lf 1098953083654209544) (lf 57727112241161)) (node (lf 134152768102578) (lf 3244397) (lf 7248248852) (lf 134152768102578))) (node (node (lf 9731907719) (lf 7449731143) (lf 13422297116) (lf 1044943972181000252)) (node (lf 12416376969) (lf 7047274535) (lf 13422755904) (lf 12416376969)) (node (lf 1400973) (lf 3178765) (lf 6789140486433576091660) (lf 1400973)) (node (lf 66524279136309) (lf 3539325) (lf 765702100633337892) (lf 66524279136309))) (node (node (lf 13624369291) (lf 65426915254355) (lf 100059853537320) (lf 1099005860212736104)) (node (lf 1269903) (lf 7181262891) (lf 134148203733012) (lf 1269903)) (node (lf 102816619602099) (lf 3424553) (lf 90163980304404) (lf 102816619602099)) (node (lf 12550815898) (lf 11678277678) (lf 1098968476816998436) (lf 12550815898))))) (node (node (node (node (lf 90119) (lf 68723570860085) (lf 13423370304) (lf 9003056033251550101540)) (node (lf 1206980094170578948) (lf 118211594469526) (lf 102258876825640) (lf 1206980094170578948)) (node (lf 4362346513) (lf 1639378441399517284) (lf 630578718649188360) (lf 4362346513)) (node (lf 8929061900174174208146) (lf 3162419) (lf 828753594659684372) (lf 8929061900174174208146))) (node (node (lf 2483101701) (lf 1728707) (lf 79169132396560) (lf 909820588183748650)) (node (lf 79724123619464) (lf 1876163) (lf 819754092523339828) (lf 79724123619464)) (node (lf 56628540137479) (lf 13724918087124272316468) (lf 6567806576947399835656) (lf 56628540137479)) (node (lf 64325255864357) (lf 3162439) (lf 891813885987192852) (lf 64325255864357))) (node (node (lf 9597689991) (lf 127556839325832) (lf 8321826844) (lf 101160975827000)) (node (lf 10182836931262867980292) (lf 893029) (lf 12214796342) (lf 10182836931262867980292)) (node (lf 10920940896786378440712) (lf 1711436586065756220) (lf 74774039166984) (lf 10920940896786378440712)) (node (lf 93696104730989123407855638) (lf 3178869) (lf 111057922768916) (lf 93696104730989123407855638))) (node (node (lf 900799099506311300) (lf 113813011087502) (lf 13825064988) (lf 134148203937852)) (node (lf 3959660571) (lf 1908841) (lf 917568) (lf 3959660571)) (node (lf 11142328850567594819598) (lf 3178773) (lf 801717703512834060) (lf 11142328850567594819598)) (node (lf 66524816023605) (lf 13423370275) (lf 9002812838871671652388) (lf 66524816023605)))) (node (node (node (lf 1204357) (lf 68723839311901) (lf 1638595) (lf 828753596807315494)) (node (lf 79174300680324) (lf 12765696389844703002650) (lf 524328) (lf 79174300680324)) (node (lf 417827) (lf 7584211053) (lf 801715503818244104) (lf 417827)) (node (lf 31339638579237) (lf 3350935) (lf 1098969576328445972) (lf 31339638579237))) (node (node (lf 106501) (lf 21744091140) (lf 9664004112) (lf 8560118010396182773810)) (node (lf 5570207763) (lf 1892547) (lf 109963243290676) (lf 5570207763)) (node (lf 1035923583015338118) (lf 8121147447) (lf 801715506368626696) (lf 1035923583015338118)) (node (lf 64325524299797) (lf 3277145) (lf 101162317971476) (lf 64325524299797))) (node (node (lf 11208351879) (lf 1486246156383641610) (lf 100059853537308) (lf 891813887195267128)) (node (lf 1237139) (lf 827429) (lf 102262634971194) (lf 1237139)) (node (lf 10994736881380117200906) (lf 3187075) (lf 801717702841499660) (lf 10994736881380117200906)) (node (lf 100617327796375) (lf 3408249) (lf 127550597431316) (lf 100617327796375))) (node (node (lf 9597722763) (lf 63227757748243) (lf 983068) (lf 108858899628102)) (node (lf 15944730714125) (lf 128108541542600) (lf 1638490) (lf 15944730714125)) (node (lf 96218677297294) (lf 3522845) (lf 828739303156154380) (lf 96218677297294)) (node (lf 12416630964) (lf 102265520603164) (lf 828752498637864996) (lf 12416630964)))) (node (node (node (lf 1204359) (lf 516151) (lf 13825761358) (lf 1044926379995103270)) (node (lf 11745222791) (lf 876645) (lf 113263120072744) (lf 11745222791)) (node (lf 1466531) (lf 7718199347) (lf 1044909887320129544) (lf 1466531)) (node (lf 64325524299827) (lf 3506497) (lf 1098971775351734292) (lf 64325524299827))) (node (node (lf 9463472261) (lf 1468229559387742214) (lf 9664200720) (lf 97863783120946)) (node (lf 12013756563) (lf 1597603) (lf 12080332852) (lf 12013756563)) (node (lf 57727112241189) (lf 66527500640313) (lf 828737104132898824) (lf 57727112241189)) (node (lf 134702322573477) (lf 3514795) (lf 115454224334868) (lf 134702322573477))) (node (node (lf 1122313) (lf 128656485138570) (lf 927843783054671900) (lf 1044936275599753272)) (node (lf 12282159251) (lf 134155989721252) (lf 927843786141843514) (lf 12282159251)) (node (lf 15772115115) (lf 3318163) (lf 76973061865484) (lf 15772115115)) (node (lf 1515577) (lf 3219847) (lf 747687704002871332) (lf 1515577))) (node (node (lf 11476787339) (lf 1999058) (lf 819754091852234792) (lf 115455969394770)) (node (lf 221199) (lf 1925227) (lf 13825163342) (lf 221199)) (node (lf 32439284424723) (lf 3309861) (lf 1044912086343942156) (lf 32439284424723)) (node (lf 102816351084699) (lf 10939760668) (lf 90165859549220) (lf 102816351084699)))) (node (node (node (lf 1597587) (lf 1441187619047702560) (lf 1335408) (lf 9002812842170206535722)) (node (lf 1140973581) (lf 13060808272824844976162) (lf 917544) (lf 1140973581)) (node (lf 10773348927598900822020) (lf 2007157) (lf 738665112927502344) (lf 10773348927598900822020)) (node (lf 33538930286629) (lf 3227973) (lf 1044932977064558612) (lf 33538930286629))) (node (node (lf 4764803079) (lf 8486466157489704943750) (lf 4295295004) (lf 97863783350322)) (node (lf 29139004465157) (lf 7852597349) (lf 109963377115190) (lf 29139004465157)) (node (lf 31338833158153) (lf 8389615707) (lf 891787498916200456) (lf 31338833158153)) (node (lf 134152566751396) (lf 3309933) (lf 134148203708436) (lf 134152566751396))) (node (node (lf 13490004103) (lf 113813078204559) (lf 524316) (lf 111056580591676)) (node (lf 1228936) (lf 6912794663) (lf 13422788672) (lf 1228936)) (node (lf 11476967565) (lf 3244301) (lf 738667308729532428) (lf 11476967565)) (node (lf 35737953558569) (lf 3359103) (lf 6789203550022498926628) (lf 35737953558569))) (node (node (lf 13624500363) (lf 48934106587159) (lf 109963377033256) (lf 13624500363)) (node (lf 1237135) (lf 15772246187) (lf 134148203995156) (lf 1237135)) (node (lf 102816485367955) (lf 3162411) (lf 90165859352596) (lf 102816485367955)) (node (lf 12550750362) (lf 13087653934) (lf 891802892078989348) (lf 12550750362))))))
set_option maxRecDepth 524288 in
private def p11437 : Prog := (q (q (ReplayFast.packedGroup 6 0xfc60f683dc823b0b0c08e43bb80560eea181c2bd0605039e10480e683b704140ed4371821a0dc2110c10904410fbe1f883ef080a080c1fb43ef840a083c1f743f18806103410483f08b3b01a417d814c86d30b2c117432f85c60da20e3c32f038d15fe2f1859d032615fa2f1c1ab032a178a36fc31502f11b760da81848db70c6c19546d9839607ba36bc1b905151b5601b80a500cd1b4e17382428da3072c0c28017047d04760a1811c85ab0b540db83d28d87043415e86c28d071a0c34f435386a608ba363c25b0d2504ae02581cb02d204aa351c3a506ca021a1f0c6a307c21a62349c04505be08d21aac3550741031606283a487570c6c0c3439d87560e721a8c2270d250d2619f8348864f0b1c36342eb86a20baa15fc2bf064d1b3e171823e86d305a4097423d85c208f21b0c0c706d20d821ddc1af01e60eea17fc2ff04ad0c0e17c83110605087e035821e847f072c09840c586d6031211dc23b047e013412546cd859e00d408f417b801205ea365c6cb077e0c1a365c3a308f9006e007801b011d1b2617d86c784621a0c18144c3806a130c08e46c580d2020a361c2fb04291b0617e824e802b005404746b783161aae16780350986047a193c331064d1a9e05d831d03111a8e034808686830bec351423785b600fc11b40db806a036a138c317016209c217ac315064d0a2e01c82d5024107d6025812a823700d411483db02350176030805d0041039e073834103e9036e167822e8173036c14540b5817202d4080426581320992179c2f305420bd234ac15103fd0a2606d828887cb0354144436f86de03d21f1c0d504710f861b283a486a30d441ce415782ae07fa1efc31f04d609da1c7c38f01d20cfc07c827f051d0f7606980e083b7083c0ed434983b60d241dc839287b70de41d241d181a607421b7c36f07b90f6607f80de87af012c09743d585c604ba1e9c0390241012601c8048808f011c03343cd85c61aaa1e4c33f051d01261698120808f011c0248100878b0b2c35b423984720a221e1c0bb063a061a1e0c02501890ede01486a0876b0864353437185fa1a52110c03106e1085e1098220829704340a5414f821a053a0a6c10d0299072610b81c88253042c09441678432059a08ec1090239047e084811e82f7043c0bd421d8426087210dc21304350ece019822a81f30edc07c436d876e0db21c7c3b707650de61c7837886cb0e3c1b2435b871e0d6a1b1c3b506c50e161e18384853f0f4c14f43b987b60f621d8c3db07610c661f08318875f0f041e443ad87820eba1afc3cd06bd0eae1eb83ac842b0f5410a400b87aa002a1b9c3d507550d2e1f2834a869b0f8c1a5431987be0d2a14fc3c5063108561dc829e81f30dcc07c400b869a002a0fac21503e90a3e148828e8d57044c355449185ca1242349c31d0d251ab6164802c824304440904253844a094a098c113026104b6089812c8307045c0c14185822e0612139c22704e504ae089812a8313045c0c44187822e061a0acc11502b108fe111823e847b088c11e423b844608ea12bc22504ad0ade15b86ac86af045c1ab46bf81a6037a35ec0af0d611aee16882ed0d730ab4195437d87a60df21c4c3d307111ade193822f07460f2a35ac0ad0d61025e04b809500410e661578019025d0dbe1cc836e85e30b8c17843d187a60f42359c2e305d91ac601980c50d371a6c11746af844e09da356c2af003204c2355c04b02611aa60a881fa82f3043c0bc41d381a6074a353c09102cd1a9619283468d470434034814e8d430b04117435d85f604340348697029e0e041ae469f805e1a6234ec0fb01bd0dfe16382fb021a01a4017837e87470ed41d1469b874a0dae1c7836a83bb0b940ee4699858e08b234bc0690d1919fe162867e8d2b01b40a6438787aa0e1a349c0bb04e5071e10b81c68d2300a4116805906030c041ce465b805208b2248c1cb03b904be089812e83bb044c0ee437785a20bb21acc09904c50d5e18e80bb03090c1616f8045046d0c061eb835885770aec180865705a60b442f5865b006a0c14180865706ee0d5c1d182d309211a3601183bd8142020a182c3050c8d0d4e1cf831106a60ef4181468b86f60e6a33fc345060d0c0633f865b060217ac346868a805b0424016811e8d1f0be4181468d836216aa345c68b06ee0d5c1d1830109211a2e18085eb006a042415d811e860b04240d6811e860319fc32d86590622196415d83050ade057c3238625068a0bec18083bd06a60e7c23e85aa860b00bc118839f06a60ef418283450c8d1a2617d83028d0f0d141824685845a0c1c341c39f0d030f341de467f8cfe0b542f5803502120aec08f85ab0356191a33fc37706ae0e8c16a84918bd600d4248435586aa0f24194437f829e0d3e1bf834f073608c2261c37706ae0e8c1184491857608c2241c02f04610ea61d483d5073511f6165803304610eee05780c686e30b340d8811e86d30f041b4430981f20ec41ed837084ab089412a430586120a5c182425585fe01fc12a43a787aa0ea21bdc34f074d00160028003032e0dea1c0c3d506fd0d461a883ba86f707cc18a817a843f0be412741e987aa0dea06cc3cd0701035e06c80d70041034606880cf00410776029813083b7084c10f41d983b6079c0ec81e50905076e0ee84c303b612420eec1dd03d211f208dc1090235) (q (ReplayFast.packedGroup 6 0x5c41f5841f010a024c13484168127026427b4085810a05ca048c6130bfa04d429e408582e20ff2038c20d08e10046008861a80d703fc070401982fa06ea005c0190015012607d80e0803f0a341ce822a8033012400f840f084600641f684210506107419f806b05260fd408180e9071e09f2035c09301220942024c21304320fa41ff401f81aa106a00cc065084d004e109838f072e076a005c2250016197c112800b003e01c402486750dae19441138671010a00bc00c82a7055e004c090818b036e171431d80af01e6031c1b3838702f2070c0e281310c290126042802f059608c40058227044a19c404283a506d60eec2e2400b810a01ac0178071003e088c11380b1052e0a6416582c7058219ec33786770cf201240db800b0c7d02c60428223016219bc12d848308320e6c133837b0d260e6430c40b1810a01ac01780b109060e941cf83650d02020c134868e8173096c058c4830752087a042c07102c2021427c8576810b01c415380130242089c04285750582062c35e8554810b0584038c071010a02c406d83a506f20ad415380b90656199a05cc2210b7102c603880850d560a9c2bf86db0d5d002e058822b07360e9c1b9800b049e08cc138408583161aac038c223044a18042ff825b09f2090c1308410803f007c2138071056e061411b80b907f2185c09c8135010a180a05cc3f90286051409e860f0172175a0c2c42707f208dc2918545026e04ec28e80b90a6d01c621383f900e2061411b8545058204ec0a085230a3a0e640b0816502d214242a3852b049b00bc1a7859c846f109c1264185803e07b429b4071884e007c03881ed084e06141fc8223044a194432783db0732099c219418587f20a9c157813f028a0bbc301407180520fe41f38223044e05840ad824d00e2021405c86530c9e15bc32c862505b601a41db839b046e1b0a05cc1b90d5d02161138657037209da038c225028a04e431586730cf2185c163865b07320e6c0b28084803f109c00f8071051e17da00fc427051e02e4200801f030a064c1fc8143049a199200fc427051e02e400f811b028604fc09a824d0cae072c30b424d854e0abc1774185854e0abc08d814305de18f200fc2b5003e061412683f9026a0adc305424d8802064c0cc85b88173109c20082b5003e147405c8185049902e628e83090a6e0b3c17e8427080202e4126c52f0332145205cc4270446089c05c8413044a15042a1853f07ce072c2918045082a09b4117839b06f6002c12686928613109c20081a50a290bf601480350a390a3e153801302410a0e186830b04a30ffc133841880db01b417e825084fb0d2c13e828306120a3a1f4c17107d1066e0cd867c850f11d40a184d881ab088c11380d5050d0fa61338409081609a41f442678446089404c82668dbf1b7c0d6867c8dbf1b7c2c181970af11b7e0ca81af0bcd1b0635585ec8bcb16040ca85e482f717b419885f0829f07cc0bd814e8d3705440b744a783c6129a028c0d300a109be34d80c2846f00fc1bd800b04de08da342c15b02dd066e0cd81ad0362166a33ec67d033206ac31c467d8b7e064c2d1462d81fe018c06f4127870e042c18a80ad042a002c09386de8c4711f40ce80ad006603120b6c16d025d05e605881788c37045408881628a930b1c16082cb0cf90aae15582a305d913e615782a705d913de08a8548899b00ac0798086877b0824266436f85f60c1a086c10d00d2002a14ac65b074a0d941de429189f20a5414884f6862f00dc18b434786de0d1a27cc4f905220f8c277460581aa038227cc293052213e2029c16900a5178e025832e862f01d40104179862e05e22ecc0390096019a17fc07f05fd0ec61d886a48a93044c0b7451f809a019a064c0d303a9030e064800301851376170824105dd131e102843c898b122422082030919121e21f84930412121a25fc1550a3d114e167845280a70b94029438f85220e3a240c481098a12fc27444c583be07ac26344bf83c6130224cc499098a078c0f584be898b13140ef84dc828f051c1be839489a7139c269820308d9149606e810089870b3c261451f81da07fa053c0a701bd1266246849903c211fa285c2f905f6188a240c4a1091e0784240445588aa186c30281350a91115622a851f026e149222ac14308a9140e03686c089b3158409a856489af140c09b850a88eb158409e855a88ab176409e860488a70b1c160860484a30e6c1d38250887310e429c851b026e148221cc4390bf204f42ea4439826a050c30843db8a6e17ac09a860e80b7196c014805a823b14ec33485fb00520edc1ed811c8867096c208411b859e046a053c0ff014d109e1118244884b02ec13b440d881a0814107845a881b11d410184d8880f10e419cc339084e08242194343806e023a19cc205041e109200ec5a50c5a06642f4401586320d0c19c401180220074047400d801a0052202c20508a90fce10184d6879f0814229431d8636061211dc31b047501c620383f304161002037c07100de040211dc31d04ed07f611d8242830306040fe431d822e089c18e82b887630ee41e741c98712072210dc105041e086a180c3b1072502260d886aa80a30144098405380a604ba02dc30100b502161c08370800302240008084847b0904026823c85d70bac1164403854a0a840e5823f002e06221fbc2c70d09) (ReplayFast.packedGroup 6 0x21c2cb4109821205e612082f28213042412c82cf006a170c1328227045a0bac2c74109859e00d411e85c30212172412d822d07360dec1d386c70a06163c2f18596821308f42e186ab02f2173401a82cf045a0e6c1bd85d30306163c18282810d2609740a782df073e1a0408482550b2d042608484ff09fa0bec15a8215067a0d3414f81750335060e08c81b701e905e60c1858f079a1aac0bc80e083070c042d8417b82d205942ce859682f307340e785b1031e03620b8c1eb03be13220aac00102e5053618885ec807b001c01e814d02ca04ba089c3570226101422f4113841e0ef2080c2d30d65036606c80f50bcd03de02586d481eb045435540d981b2190a076c02f010f021c1cf869e81b318e40b0856d02b6168c01580f307c2187a043c06901b20d7c3408341010e08241b740cf806600bc2ac40a785f60d4a051c15d02f1027607b809f01e90236298852d068a14ca045c17b066e0cd43034083854a0a84368407b8002019e01c851e801f003c00b806680cb033c070405d85f60182000c001014a0172030c2c50d950176000808b0022023406f400180ba0f7405380650932029c030801100ba01ec07080cf01a2020c03282f30316027416682750c9216b42b880010ca9020e0de84bf031101ee02e860500ba029c03d828b07a60a9407080cf057101ee0b180a700ca0184008805d01c2033c068815503060bcc04182cd05e20bcc16e86c080bb029c02e86d704ee09ac03281d702250176053806501ba00440b180a302e20bcc080807b01da0a1402e82a305660b3413d832b031604e41db411388c613d426d811309dd091611585e5064906be165835481db03b413041a9851209420cec5130b76050c2be40ff85b6120a006c16f01fe0212005c00d0015049e0ce81268027041400941a786120d2a0d1c1af034e068c0d4857c8347068c0d08582835f091415485f1035e15ea19cc06300be008216dc02f0d450a1e35585e8834f06940cf81a70b7d080e2038339086a080c215401b868e139a005c0110036002a061c36b0185015602a8020827304e414382db03e2082409c43bb8d7e07ba1dbc6ab0bf10ece09b850c875303cc2c040c9819207ba1cec34b02e50a1e14384de82ff05fc042437d886212e413484b282930df4355814883b300d40ec439984ca07741a541e3879a077412141e183c2078c0f581df08a10e3e17d82f90c4d0a0e01980290a2501560688054841b0834141436785f60c9a047c06f011d0d86163823086b31aac2f5434b813205ba122c2450bd10c5e059818684230a5c269834b05d20c5c267820909d9083610684df042211721abc4d509d6080c238420d841a082c232434b852e134c174840c868f10dc19dc26909c10cce10783f280e301c4255844d041e12f20c4c0b90311045636f811480e301c4275821108bd01c61058070864b08ac2fc4317881a1182184c2ff06b10c06099811a85fb06ac36640b785421ae2059c0b3016d0bc62d685ed033218ba16ec4bb08f60ba4257412985ba04a2177c49d093e09a421741d9805e0762175c68b0d25086e156821a85b7083c26542cd892a13cc17484f0857309cc13b42b785d2116a115c22b0356064c2cf422b8c6a06642dd4197857a08aa08bc197022d0ad6164836e856300bc1f040b9856602e2157c31b0db90496252848f024a1302154c1ab035a16c2098c6a704ed01de03b8130816f02dc08042a78c9e15bc32c80970ca10a66220849b041e12320f1c46103c6113a14bc297090e083c101848a852f111c263843e852b05fc0fc42938afe16e42fb81990c650a3e192833a850f080c268428580f60562141c44b0952083c2584145850605142fc813f0a7105160a081450a350a0e32485e9028614d20eac1d50bd2175409d85f883ab07540a081330c2109f62898589026a15f2130c0eb00b9075630681370c91035e06b8021020202dc0ea417d82fa09820ecc0330a95031e063855c8107076404141e1888a10ec0f0843e84f702d413b423b806a0b7409b823a84df0344070426d8cda16f431186368107020c25d81eb094d099e242849303c2128a130c1ed03a109461ab8284813701dc04d424f849e094433583350cc9094619983370ccd093e32686490662191a122c64d0362169211dc2c105d508de06e806e835306a42fe40e981d20cfc1a340ff81fa03fc05e40af85920b342e94001815e03cc01583610001051e0a38216846703b4075802080fb01f412b4115833604542be4085810a05ba118c0290529020e0ec84770976078423c40038012000c041422b86221a22113c04b07a9089616f8214844705a40b1421b854a0bb210cc1eb081907ee12282f0838b0d4413b41b780961b3a062c033018a0eca0c2c03304dd05e60b78172829f09ec182413d86520a7433f413988ca0f3c22e413180f6149208bc315058a0d1417d8329078e0e041c3814e80db01b406d40df81a2037a08ac5fd033a1782089c0e907920c0410d400b80160c5a02ec00b00b9035e00580d681a3002c068402180160082088c00b057103ee1e583a30d3d03561638690818f158c09b857081730a940634097858e02e2042c00b02ca021404b40c7855a08ea008c0c707de0fec08882a902260ac408a801102c602941768438818f045c08a81fa8163041c10b4093850e135c2804085810a))) (q (q (ReplayFast.packedGroup 6 0x9940b286590ade0a9c01482550c4900ae1ac81ab0059009e0d581ad004d009601580250a0d00b62d7802d02c204ca016c57b0d56062c01683110b5a1aec0d1402d805e1644016815d0aa100be017857b006a0d9c2d7402f825a00b601681170a2100b601780870af601842d782c700b616b4017804b0b0e120c355832707360e940c5829b05f20bec1bd83790b52164401682410b4e011411a825904a900b6000800f03a60c742cc802d0b49012e2d7804b044e0cbc0b280290b21016e017808d073e1a0402d85af032e04bc2c885a50d0e0c9c181802705ee16a403f815b02d207d41eb8159003202da02dc02f0a22016c0a1811e80b70b04050805a825f161c06c857b025e04ce2a8802f010d04be2c380d902c215ea096c1610aa1047e043857a822f015c071408782c2056c2d785a50aa216441638086813311bc236846308e2117c04c833f08d502660008429020e045c234832d042604bc10b8391072604b41dc830d06161124233809904c604cc352844d07e2047a099c071022605440be8398825f07ac2214117800210a408b83e308cd0056148801481f30a4407c412d85220c62067c0cf0769047e17f8398818f031c08f81330282159208fc5610276156a08bc26908d9043e2b083a90bf1042e02686d4821308dc1a140ff8206041407ac001086d00b60c9802c815f06fc00281bc815b00141e940038b7a02b42dd80f50aa602341cf8681032e164c0ad85bd015a16ec07a8553011a0e7c34081970b260e941bc80af0a26000c025857d02361ab40a0818b02d2169409781f505420ab40e5832b022903d605685bb0b7a0c4416381610afa036c1cf86810d1205742c940c5858e0d3c1b840ad8b7a02bc2898003044e0594025832f0b2600a42a981610afa1aac0c586bb0306068a014c2c70499000e05785130b7a0b1c2c480c5015a0584014855302b616cc0178593008a0bec116832707360e941bd810d06ca1a4c1348002815b16ec06280ad0b7a0314084808c818b162406285b305be15f408585bd058e036c1cd839f06f61a0434982590d8e16d42dc814f04aa16dc2c982fb056a0854355832304ea009a062c57d0b1216f406285bb01b30c4411d40c5815e05e428940af815e15f42de82c7018a154c32d83a506ca1a5c07f40c5815e05842be40af815e046402b819d023502be08c8057023604fc13e85a505c60ddc05786ab0316020e04186b2815f046407a40ad82c2154a04bc19f031a06842bc408d8582120a042c11900c3068c35540598d7600160028059015a062c0624059810a06cc03081b9011a14b408b80d9000a062c02c815f00ba149a030c005036606e406c8117023e0b4c042809700c202bc17082ec815f0094162822f07360dec318830503f61822030c005036606e406c8025022e0b14030822e812f06cc0dc80d9000a009408b82c5045e0e941b5818b030a0f0435e80a9012e04f40d98005004a062c0dc80d9022e0b140c286bd045e0e941b583c10152025c057810e812f09e40d981b901b2001408b818b068a03cc04b831302c209cc2b44117836606e406c82cb000a06cc0c58117030901661a280590a09047e0d981b901b200140c5811f02ce036423e83a1075e13cc27a8345064204b431a416788fa0e841d686410c7e0cc4146411782c2045a09ec1610acd04b615f8632823f02141254061873e1a041d083af0316018208bc63701e615aa087c15b0c3903ee239820508ad03ae342817280c30d14162813c80b3016414e8060810b00040ad81ed007200140c5817301d6003c2ec808481d7078c04280a90189025e0d78368804710f415b8458800b025c01181b9004e06cc0c585cb0b4216f42e78549062a0cc417a83c5078e00bc1c38557000a057c2ca409780460b4c0dc80270d660aac176858d05b20b842e082cb045201141cd837b0d8e08d42e3825904a5008e0dc80270316025c1a280eb0046016616280fb0651008e0b081b9004e025c0d9854f022e056c2a640078142008c1ad836500b2001c34640eb82c206e40138097068a0b140d9829d062a153c3418306812f05840dc8027058a154c017822d07360dec07581ed0366166c18a810f023e16ec1e680290b1216cc1128693012e0bec12c85b504aa164a08fc1b9004e0b142a9802f045a04261cf8681032e03fe0ad859281d7154c0ad85930a2606e40138069058a08c2067c1c9070503061868166815f01a41b040a783660f0a027c04f02d901ee07582948053090403d4009845a0e941b580ff00120302013c0af0b06046c01485d10212009c28c4029815e160c08d86ab0286050409b85190b62163c01481f503960452014c0290ba60b1c0538559045a0e6c1c0817a814f029c05785830212146401380ce814f174401485d3058e05740538596819f02bc08d8582815f174c1638188805300d40148583019e1462013c135027e163c2d880af02d2165c01381f1031e03640f985be804f174c171811f025a040401340af82020b8c09680278396160c05781090a32009c11683a506f216fc36f86cc823f042428c816502d2165c17d81b70ab205842c18027015e052c1c08375023e062c3598083022906de084835d0a31063e20186b2819f04242e885d3062204242e885d3057a056c0b08597019e1b22084c5d3058e04242c1818982c2056c2ac80cf0b7e) (ReplayFast.packedGroup 6 0x5ac03b804c805f04640058162801f004c08c802f00a6003c0aa800b023201841d540538026016c02a8155001604641118119048a04dc02981ab00b9014e001819300a5016e08c802e809f006c02d84d304d2013a029c053045501760cc860880b316042c581350a2d014e09b8584809f0ccc07d4045800203dc01a40438d36055201ac22302a900760dd801d002500ae0d181c10027004c25c40158056038a009c043095609a425e84ad0966026403883e303b612d41cb836d002a021c00984b6802b12b425d84bd013201c413484b307c612d40ed839507a20cb41c88107042600541a484b6802b0c4418780148003000401a403180de0172015c025005600c43558024805700ac01280db074a0de401682fd00020a1c0038055034500ae01280db074a0de401682fd073e1a04188823b01421b4c30680530c410096000802b00aa01b41218001093e17bc0168033008a0574029855d004a0022022c5ef06ce176a015c051000200b401985ef058e08bc1d083ad0056022c146400980660b1c004400180020b5400086d703a2078c00086d700d6019a000c15b00ca011407e81ff00ca02b4151815b008a000403c8256800301940028277078602b4150815b008a03740288059009e00040fe4045815a0a941518277000a037429280b5008a01f415c831700b308e404c805102260164034800704da02fc1c7809a80cb01fc0de83d3054a09dc302806504e501fe21282770172181413940738bea1af4001402f84ee04540d1818b078602ec1a881a9005e042c0308154805f004403b823702c5006e03984e309d20cb427380f5003601fc2608481005e03342528125061a033a03fc4eb09ca0cfc24784e709d20ba403984e3065a034c07083f103ae12ac03883b1051d01ce26d80f507c60cec27340498302055c024402580e60752000c001004900460088338808b0044022406980020df2033c00101d5003e000800e8037000400d405d80020d0a02dc0010405013600880d68097004406f402180220082024c0110221011e000842c808700042184039800e0c4408e403580720004033800f006a0a2c09082a5008e07bc14482b8806b0014023402582b60e7200bc53b006a009400b851b00aa14f4162815b0a521a241df83a308fa000a01ac53b000e005c021851a804b012400b851b000600d4296804b0a4201540b0853d0a0e00940ad853b059614a423e82fb00d2049c1cd404b802e040428d4049800e0c4429d4035802e146c01a80070a76010e1418699073e1a040cb815b0a5100d602a80170a360584141800302ea141c29d853d08fa0e941b2839b0702005c28d84fb02b614a4158836706fe01742ce86c501e203bc073809f071a0e2c07c838501560304021810c802f005c0258535001a14f40448002802f14ec00380d90a420c4401a811902ba005c2834035800e14a401a80cb0a7500fe0f281e7094100f616182bd0bf5007e1888006802f02040b184f100a6091a003c01f0bf21aac01e8573000e19ac00f86690bf2062c03f82450c920c6c34f839b04ea19941bd83a70cc6058c01e8573002e00040958611029e1974026803f00b6096412f8048807f14940fb8316807b00f4324809d002d00f600f808d0bf1005e334801f0bf20b2429c865b01460e6c1d2839f08720e041bd83790d021b3404a862905f6028401e801704d2035200bc01f0872051401f865d046a0b641228007039608fc3358017055d00fe00f8439028a1244122403d807e00f4172865c812b007c0518439005300040b48172803f19a40b0857302aa05940148096800f000c01982cb08fa0e6c1d28379044217e4003801f0c9205842b98097015a0a8433483df0cc60e0403483410b3a0bec0f88165014e0f5c31a81270c21001e23e83a506f208842fc8539000e025200fc00303ae00cc18f8665049e007a051c11b0bf1025e0ad8628812b05842b9408f8932034c0eb80e0803b007404b802d035606542ef40598226000a02ac00d00a2038a006c2d10002016435982f30d7606d4176827505c205cc047800d02d6054c028869d00a9023e00080630c5a028c01d40558022015406880bc80af05441a5405180ae0144000809d00d6028a028c03700020b8c028808e80af00040b9805702a602540b78101018d015e02b82f30022018c137405785e60904000817304ca015c17381d707ca026407f82ef0036051c09180e90d76071406440e9831603fc0eb801b042e05241ca40cb85f6026a063c22302e502de0a9806f02c502960bb80cb038d02861648688813b0294084409b85820d4a043c103013901ce07980c680db05342f7400b814a042400586ab00fe00c601681ab0c95002e052834300e604240058081011a142c01680310d5606ac0d880990c8a1884036808707ed023603f86aa810f03fc074407f834a067c001406182a2058a02dc16b0135012610f8660803b000c00e81a503221782023c05b0002038c024804680b700e4071404b83ae038a022c05f00c608ca017c1a702d20e62015c647005e00ac2f5402f805e195c0b0815b0cb215bc3128647057a0c440348689077e0d8c26685aa805f1964163802f02c2056c2b7864701da1892017c5eb01b60e7c340839b07020d6432c800102e60594017815d0c4a191c17d82b5040e052a017c1170a6e0aec26e800102e6)) (q (ReplayFast.packedGroup 5 0xc440044005800a0bcc001c00700a2000a003c0e300060144007800307b21a74003810100cd001e0068115043600340108425000d003e34e8003001a003c01080290025003e0f680128017002c2f64009801617ba003c18b030d000e0018001003d000e00f800f001200140aa80030012004c00d802300320784107817104cd000e005801d02ca001c00185f7002e00cc19b80bb09420044017815300ea0052011c01b04320a5a00fc00501c5003e0058005004a092a004c03f003500160058009000a062c106801f09e20004007401f800a062c1dd400f803e17ea004c02304960374018824b01ba055400080b7002200140b2816302d6054429280b3016a039412281d90d420e6c0f483730016000412282930036084c0c581d703de003c0e185e10abe000c2ea85fb0bea0874004812904e209fc1cb8105008203e2011c24b01ba0004018803480431a540aa4015801617ec2ee80c50be5003e100820b00450016009800f002a12840aa801b093e07b400281d70042011423f804701620e541c48269092e015c2628489014a00b2010c013001e005406e8155000a018c02f80b7004202a4013815d00f60a5c016c007007a1ac400140278026003c00a80dd02aa001405b806300be00840b1815102d602d414b80178016001c01e8072802b003c0098005093e005414c8038802b005400983d903da05740aa824903ba05ba00ac01302aa00140b181530076012a007c013000a003c229801502aa009c0ae802d02a207b40148211036a005a016c00b021e06142c04029826202ba013c013000a07b40b180370696004c0028453004e06d400b86a9009d009e005834b08a6004c057817f009e1a9c039401583da07741218044801f003c0ae802902aa054400980050126115434f83a50026001421c800b0422043c0618580801f004c00781b50029005e00580030d6a178200ac69d03f2092c09c82cd000d003e009800505ae00b4057400b801e1aac00b800b001a130c00a819a8017002c1258494802f00540cd8017001a050c1154017802a002c00b81ab0326143a00ac043002a015408c8027010600aa013c0150236010c009805500160464013800303620242021c01500aa0554005800f03da1a7434a8130802b010c00786d9002a010e0078119036a0b5c005802d83da0f6434e842504ee02e43538049008609cc17283e4802b004c0058119002a06ac08d805902860eca00ac00b023210e408d400f81c6002e08d800b00aa003c042400b8d6e004c007801502aa002c08c802d035600be11181d4802b023c007801b002a0794355400f8d6e0554029800f00c6017c0f786d9005e) (ReplayFast.packedGroup 0 0xc000800501c5000e00184f1000a00ac02a808f0016))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11437 : (runProg 5 (evenMask 217) (s11437,get4 s11437 0) p11437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h36 h38 h40 h74 h76 h84 h86 h88 h94 h98 h104 h106 h108 h112 h118
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u110 := (R u112 (R (R (R (R Z2502 u80 80) u104 104) u108 108) u111 111) 112)
  have u128 := (R u112 (R (R (R (R Z2505 u80 80) u104 104) u108 108) u111 111) 112)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u112 Z3293 112) 127) 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u96 := (R u128 (R u127 (R u112 Z3300 112) 127) 128)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u106 Z2375 106) 110) 112)
  have u102 := (R u112 (R u110 (R u106 Z2385 106) 110) 112)
  have u78 := (R u112 (R u110 (R u106 Z2387 106) 110) 112)
  have good : Claims4 f s11437 := ⟨⟨⟨⟨⟨(R u1 Z4 1),Z1501,(R Z4384 u36 36),(R Z7267 u108 108)⟩,⟨Z247,Z2197,(R (R (R Z5238 u38 38) u84 84) u102 102),Z247⟩,⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R Z2775 u22 22),Z6714,(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,⟨Z1268,Z3521,(R Z7050 u74 74),Z1268⟩⟩,⟨⟨(R u65 Z34 65),(R (R Z1631 u24 24) u64 64),(R (R (R Z4612 u38 38) u102 102) u120 120),(R Z7423 u94 94)⟩,⟨(R u40 Z366 40),(R u113 Z2525 113),(R (R (R (R Z5283 u38 38) u84 84) u102 102) u124 124),(R u40 Z366 40)⟩,⟨(R Z914 u84 84),Z2966,(R Z6768 u94 94),(R Z914 u84 84)⟩,⟨Z1300,Z3637,(R (R Z7105 u74 74) u118 118),Z1300⟩⟩,⟨⟨(R u1 Z100 1),Z1854,(R (R (R Z5063 u36 36) u78 78) u84 84),(R Z7630 u118 118)⟩,⟨(R (R Z481 u12 12) u42 42),(R u49 (R u34 Z2544 34) 49),(R (R (R Z5599 u38 38) u96 96) u102 102),(R (R Z481 u12 12) u42 42)⟩,⟨Z985,(R u63 Z3128 63),(R Z6858 u108 108),Z985⟩,⟨(R (R Z1340 u74 74) u94 94),Z3823,(R (R Z7143 u74 74) u118 118),(R (R Z1340 u74 74) u94 94)⟩⟩,⟨⟨(R u76 Z178 76),(R (R (R Z2024 u104 104) u111 111) u119 119),(R (R (R Z5146 u78 78) u96 96) u124 124),(R Z7709 u94 94)⟩,⟨(R (R (R u76 (R Z614 u74 74) 76) u80 80) u108 108),(R u113 Z2623 113),(R (R (R Z5717 u38 38) u96 96) u102 102),(R (R (R u76 (R Z614 u74 74) 76) u80 80) u108 108)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z3376,Z6914,(R u88 (R u86 Z1114 86) 88)⟩,⟨Z1401,Z3881,(R Z7216 u94 94),Z1401⟩⟩⟩,⟨⟨⟨(R u1 Z12 1),Z1510,(R Z4524 u96 96),(R Z7321 u94 94)⟩,⟨(R (R Z273 u22 22) u38 38),(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R Z5248 u36 36) u84 84),(R (R Z273 u22 22) u38 38)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z2779 u22 22) u38 38),(R Z6726 u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1287,Z3575,(R (R Z7057 u74 74) u94 94),Z1287⟩⟩,⟨⟨(R u34 (R u1 Z39 1) 34),(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R Z4759 u38 38) u78 78) u102 102),(R Z7441 u94 94)⟩,⟨Z406,(R u113 Z2529 113),(R (R Z5532 u36 36) u96 96),Z406⟩,⟨Z943,(R Z2990 u42 42),(R Z6782 u94 94),Z943⟩,⟨Z1304,Z3661,(R Z7110 u74 74),Z1304⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1868 u98 98) u108 108),(R (R (R Z5093 u38 38) u78 78) u102 102),(R Z7640 u94 94)⟩,⟨(R (R Z485 u12 12) u42 42),(R u49 Z2548 49),(R (R Z5652 u124 124) u126 126),(R (R Z485 u12 12) u42 42)⟩,⟨(R Z996 u24 24),(R (R Z3201 u46 46) u64 64),(R Z6881 u118 118),(R Z996 u24 24)⟩,⟨Z1366,Z3847,(R Z7151 u74 74),Z1366⟩⟩,⟨⟨(R u1 Z200 1),(R u40 Z2040 40),(R (R (R Z5159 u38 38) u78 78) u102 102),(R (R Z7730 u94 94) u118 118)⟩,⟨(R u15 Z622 15),Z2665,(R (R (R (R Z5723 u38 38) u96 96) u102 102) u124 124),(R u15 Z622 15)⟩,⟨(R u88 Z1156 88),Z3417,Z6965,(R u88 Z1156 88)⟩,⟨Z1409,(R Z4008 u96 96),(R Z7227 u94 94),Z1409⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1519,(R Z4560 u36 36),(R Z7350 u94 94)⟩,⟨(R u15 Z308 15),(R u63 (R u15 Z2417 15) 63),(R (R (R Z5266 u84 84) u96 96) u124 124),(R u15 Z308 15)⟩,⟨(R u113 (R u65 Z847 65) 113),(R u40 Z2871 40),(R Z6736 u74 74),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1291,Z3614,(R Z7070 u74 74),Z1291⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R (R Z4817 u38 38) u102 102),(R Z7579 u94 94)⟩,⟨(R u1 Z426 1),(R u113 Z2533 113),(R (R Z5550 u36 36) u126 126),(R u1 Z426 1)⟩,⟨(R Z967 u84 84),Z3085,(R Z6816 u118 118),(R Z967 u84 84)⟩,⟨Z1308,Z3735,(R Z7117 u74 74),Z1308⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1896 u33 33) u38 38),(R (R Z5125 u78 78) u124 124),(R Z7662 u108 108)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u113 Z2569 113),(R (R Z5671 u36 36) u126 126),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u86 Z1051 86),Z3320,(R Z6889 u74 74),(R u86 Z1051 86)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3860,(R Z7171 u74 74),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z2107 u33 33) u42 42),(R (R (R (R Z5164 u38 38) u78 78) u102 102) u126 126),(R Z7803 u108 108)⟩,⟨Z682,(R (R Z2697 u84 84) u124 124),(R (R (R (R Z5758 u36 36) u38 38) u102 102) u120 120),Z682⟩,⟨(R u88 (R u86 Z1211 86) 88),Z3462,Z6979,(R u88 (R u86 Z1211 86) 88)⟩,⟨Z1447,(R (R Z4146 u78 78) u96 96),Z7237,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 (R u15 Z1573 15) 63),(R (R Z4592 u38 38) u102 102),(R (R Z7390 u108 108) u118 118)⟩,⟨(R u79 Z346 79),(R u49 Z2513 49),(R (R (R Z5275 u36 36) u84 84) u124 124),(R u79 Z346 79)⟩,⟨Z864,Z2935,(R Z6747 u74 74),Z864⟩,⟨Z1296,Z3620,(R Z7095 u74 74),Z1296⟩⟩,⟨⟨(R u65 Z64 65),Z1796,(R (R Z4858 u96 96) u126 126),(R Z7587 u94 94)⟩,⟨(R u65 Z450 65),(R u113 Z2540 113),(R (R (R Z5556 u38 38) u102 102) u120 120),(R u65 Z450 65)⟩,⟨Z978,(R Z3092 u64 64),(R Z6836 u94 94),Z978⟩,⟨Z1329,Z3765,(R (R (R Z7123 u74 74) u94 94) u108 108),Z1329⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1977,(R (R Z5135 u78 78) u120 120),(R (R Z7680 u108 108) u118 118)⟩,⟨(R u79 Z555 79),Z2594,(R (R Z5707 u124 124) u126 126),(R u79 Z555 79)⟩,⟨Z1075,Z3352,(R Z6900 u74 74),Z1075⟩,⟨Z1395,Z3874,(R Z7186 u118 118),Z1395⟩⟩,⟨⟨(R u65 Z233 65),Z2189,(R (R Z5224 u84 84) u96 96),(R (R Z7846 u108 108) u118 118)⟩,⟨(R u15 Z741 15),(R u49 Z2706 49),(R (R (R Z5802 u38 38) u102 102) u109 109),(R u15 Z741 15)⟩,⟨Z1259,Z3496,(R Z7040 u74 74),Z1259⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z4216 u36 36) u84 84),(R Z7245 u94 94),(R (R Z1494 u94 94) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1503,(R Z4470 u96 96),(R Z7284 u108 108)⟩,⟨(R (R Z270 u22 22) u38 38),Z2199,(R (R Z5245 u84 84) u124 124),(R (R Z270 u22 22) u38 38)⟩,⟨(R u15 Z760 15),(R (R Z2776 u22 22) u38 38),Z6715,(R u15 Z760 15)⟩,⟨Z1282,Z3539,(R Z7052 u74 74),Z1282⟩⟩,⟨⟨(R u1 Z36 1),(R u113 (R u65 Z1701 65) 113),(R (R (R Z4620 u38 38) u102 102) u126 126),Z7426⟩,⟨(R u88 Z385 88),(R u113 Z2526 113),(R (R (R Z5312 u84 84) u124 124) u126 126),(R u88 Z385 88)⟩,⟨Z917,Z2972,(R Z6774 u108 108),Z917⟩,⟨Z1301,Z3639,(R Z7106 u74 74),Z1301⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R (R Z5064 u38 38) u78 78) u84 84) u102 102),(R Z7632 u118 118)⟩,⟨(R (R Z482 u12 12) u42 42),(R u49 Z2545 49),(R (R Z5606 u96 96) u124 124),(R (R Z482 u12 12) u42 42)⟩,⟨Z986,Z3182,(R Z6869 u108 108),Z986⟩,⟨Z1341,Z3830,(R Z7144 u74 74),Z1341⟩⟩,⟨⟨(R u76 Z182 76),(R (R (R Z2027 u104 104) u111 111) u119 119),(R (R (R (R Z5148 u36 36) u38 38) u78 78) u102 102),(R Z7720 u94 94)⟩,⟨(R (R (R u76 (R Z617 u74 74) 76) u80 80) u108 108),(R u113 Z2624 113),(R (R (R Z5719 u38 38) u96 96) u102 102),(R (R (R u76 (R Z617 u74 74) 76) u80 80) u108 108)⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),Z3378,Z6920,(R (R (R u86 Z1127 86) u94 94) u118 118)⟩,⟨Z1403,Z3883,(R Z7222 u108 108),Z1403⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u33 33),Z1512,(R (R Z4544 u96 96) u120 120),(R Z7327 u108 108)⟩,⟨(R u86 Z276 86),(R (R Z2241 u111 111) u123 123),(R (R Z5257 u84 84) u126 126),(R u86 Z276 86)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u63 Z2814 63),Z6728,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1288,Z3594,(R Z7065 u74 74),Z1288⟩⟩,⟨⟨(R u1 Z40 1),(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),(R (R Z4767 u78 78) u126 126),(R Z7480 u108 108)⟩,⟨(R u1 Z408 1),(R u113 Z2530 113),(R (R (R Z5533 u38 38) u96 96) u102 102),(R u1 Z408 1)⟩,⟨(R Z964 u84 84),(R (R Z3013 u124 124) u126 126),(R Z6788 u108 108),(R Z964 u84 84)⟩,⟨Z1305,Z3697,(R (R Z7113 u74 74) u108 108),Z1305⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R Z5105 u36 36) u78 78),(R (R Z7641 u94 94) u118 118)⟩,⟨(R u15 Z524 15),(R u49 (R u34 Z2549 34) 49),(R (R Z5653 u36 36) u96 96),(R u15 Z524 15)⟩,⟨(R Z1045 u22 22),(R (R u63 Z3247 63) u64 64),(R Z6884 u74 74),(R Z1045 u22 22)⟩,⟨Z1369,Z3848,(R (R (R Z7165 u74 74) u108 108) u118 118),Z1369⟩⟩,⟨⟨(R u1 Z201 1),Z2083,(R (R (R (R Z5160 u38 38) u78 78) u102 102) u109 109),(R Z7731 u94 94)⟩,⟨(R u79 Z656 79),(R Z2670 u36 36),(R (R (R (R Z5724 u38 38) u96 96) u102 102) u126 126),(R u79 Z656 79)⟩,⟨(R u88 Z1158 88),Z3420,(R Z6969 u118 118),(R u88 Z1158 88)⟩,⟨Z1412,(R (R Z4014 u38 38) u102 102),(R Z7233 u108 108),Z1412⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u63 (R u15 Z1563 15) 63),(R Z4568 u36 36),(R Z7352 u94 94)⟩,⟨(R u15 Z309 15),(R u63 (R u15 Z2420 15) 63),(R (R (R Z5267 u84 84) u96 96) u126 126),(R u15 Z309 15)⟩,⟨(R u113 (R u65 Z853 65) 113),Z2912,(R (R Z6737 u74 74) u94 94),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1293,Z3615,(R (R Z7071 u74 74) u94 94),Z1293⟩⟩,⟨⟨(R u34 (R u1 Z44 1) 34),Z1783,(R Z4838 u96 96),(R (R Z7583 u94 94) u108 108)⟩,⟨(R u65 Z446 65),(R u113 Z2534 113),(R (R Z5551 u38 38) u102 102),(R u65 Z446 65)⟩,⟨Z972,Z3086,Z6817,Z972⟩,⟨Z1316,Z3739,(R (R Z7119 u74 74) u94 94),Z1316⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1918 u102 102) u109 109),(R (R Z5128 u36 36) u78 78),(R Z7673 u108 108)⟩,⟨(R u79 (R u76 Z544 76) 79),(R u113 Z2571 113),(R (R (R Z5677 u38 38) u102 102) u120 120),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u86 Z1052 86),Z3322,(R (R Z6890 u74 74) u94 94),(R u86 Z1052 86)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3861,(R (R Z7172 u74 74) u118 118),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z226 65),(R Z2135 u109 109),(R (R Z5171 u78 78) u126 126),(R Z7809 u108 108)⟩,⟨Z688,(R (R (R Z2698 u84 84) u120 120) u124 124),(R (R (R (R Z5759 u36 36) u38 38) u102 102) u124 124),Z688⟩,⟨(R (R (R u88 (R Z1233 u84 84) 88) u96 96) u120 120),Z3465,(R Z6989 u94 94),(R (R (R u88 (R Z1233 u84 84) 88) u96 96) u120 120)⟩,⟨Z1452,(R (R Z4152 u36 36) u78 78),(R Z7240 u94 94),Z1452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1627 u24 24),(R (R Z4600 u38 38) u102 102),(R Z7395 u118 118)⟩,⟨Z349,(R u49 Z2514 49),(R (R (R Z5276 u36 36) u84 84) u126 126),Z349⟩,⟨(R Z887 u22 22),(R u113 Z2947 113),(R Z6753 u94 94),(R Z887 u22 22)⟩,⟨Z1297,Z3632,(R (R Z7096 u74 74) u94 94),Z1297⟩⟩,⟨⟨(R (R Z87 u74 74) u98 98),Z1812,(R (R Z5060 u78 78) u84 84),(R Z7607 u108 108)⟩,⟨(R u65 Z452 65),Z2541,(R (R (R Z5557 u38 38) u102 102) u124 124),(R u65 Z452 65)⟩,⟨Z979,(R Z3093 u64 64),(R (R Z6837 u94 94) u118 118),Z979⟩,⟨(R (R Z1335 u74 74) u94 94),Z3794,(R (R Z7125 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩⟩,⟨⟨(R (R Z167 u12 12) u36 36),(R u40 Z1978 40),(R (R Z5136 u78 78) u124 124),(R Z7681 u108 108)⟩,⟨(R u79 Z557 79),(R u49 Z2597 49),(R (R (R (R Z5708 u36 36) u38 38) u96 96) u102 102),(R u79 Z557 79)⟩,⟨(R u88 (R u86 Z1103 86) 88),Z3359,Z6901,(R u88 (R u86 Z1103 86) 88)⟩,⟨Z1396,Z3875,Z7190,Z1396⟩⟩,⟨⟨(R u65 Z237 65),Z2191,(R (R Z5225 u36 36) u84 84),(R (R Z7848 u108 108) u118 118)⟩,⟨(R u79 Z747 79),(R u49 Z2707 49),(R Z5985 u94 94),(R u79 Z747 79)⟩,⟨Z1260,Z3498,(R Z7041 u74 74),Z1260⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z4218 u38 38) u84 84) u102 102),(R (R Z7246 u94 94) u118 118),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1504,(R Z4510 u126 126),(R Z7290 u118 118)⟩,⟨(R (R Z271 u22 22) u38 38),(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R Z5246 u84 84) u126 126),(R (R Z271 u22 22) u38 38)⟩,⟨(R u15 Z761 15),(R (R Z2777 u22 22) u38 38),Z6718,(R u15 Z761 15)⟩,⟨Z1285,Z3540,(R Z7055 u74 74),Z1285⟩⟩,⟨⟨(R u1 Z37 1),(R u113 (R u65 Z1704 65) 113),(R Z4756 u78 78),(R Z7429 u108 108)⟩,⟨(R u88 Z391 88),(R u113 Z2527 113),(R (R (R Z5455 u38 38) u96 96) u102 102),(R u88 Z391 88)⟩,⟨Z922,Z2978,(R Z6777 u118 118),Z922⟩,⟨Z1302,Z3641,(R (R Z7107 u74 74) u94 94),Z1302⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z5071 u78 78) u84 84) u124 124),(R Z7635 u94 94)⟩,⟨(R (R Z483 u12 12) u42 42),(R u49 Z2546 49),(R (R Z5615 u36 36) u124 124),(R (R Z483 u12 12) u42 42)⟩,⟨Z990,Z3195,(R Z6875 u108 108),Z990⟩,⟨Z1343,Z3837,(R (R Z7147 u74 74) u108 108),Z1343⟩⟩,⟨⟨(R u76 Z185 76),(R (R (R Z2028 u104 104) u111 111) u119 119),(R (R (R Z5156 u36 36) u78 78) u126 126),(R (R Z7724 u94 94) u108 108)⟩,⟨Z618,(R u113 Z2636 113),(R (R (R (R Z5720 u38 38) u96 96) u102 102) u109 109),Z618⟩,⟨Z1129,Z3380,Z6929,Z1129⟩,⟨Z1405,Z3885,Z7224,Z1405⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1513,(R (R Z4550 u96 96) u126 126),(R Z7332 u94 94)⟩,⟨(R u86 Z285 86),(R (R (R (R Z2268 u12 12) u36 36) u42 42) u48 48),(R (R (R Z5258 u36 36) u84 84) u96 96),(R u86 Z285 86)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u63 Z2815 63),(R Z6732 u74 74),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1289,Z3595,(R (R Z7066 u74 74) u118 118),Z1289⟩⟩,⟨⟨(R u1 Z41 1),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R Z4774 u36 36) u84 84),(R Z7567 u94 94)⟩,⟨(R u1 Z414 1),(R u113 Z2531 113),(R (R (R Z5542 u36 36) u38 38) u102 102),(R u1 Z414 1)⟩,⟨(R Z965 u84 84),(R u63 Z3024 63),(R Z6807 u94 94),(R Z965 u84 84)⟩,⟨Z1306,Z3726,(R Z7115 u74 74),Z1306⟩⟩,⟨⟨(R u65 Z118 65),Z1886,(R (R (R Z5106 u38 38) u78 78) u102 102),(R Z7642 u94 94)⟩,⟨(R u15 Z531 15),(R u49 Z2550 49),(R (R (R Z5654 u38 38) u96 96) u102 102),(R u15 Z531 15)⟩,⟨(R Z1046 u22 22),Z3317,(R Z6886 u74 74),(R Z1046 u22 22)⟩,⟨Z1375,Z3854,(R (R Z7166 u74 74) u108 108),Z1375⟩⟩,⟨⟨(R u1 Z213 1),Z2096,(R (R (R (R Z5162 u38 38) u78 78) u102 102) u120 120),(R (R Z7732 u94 94) u118 118)⟩,⟨(R u79 Z658 79),(R (R (R Z2695 u84 84) u120 120) u124 124),(R (R (R Z5752 u96 96) u124 124) u126 126),(R u79 Z658 79)⟩,⟨(R u88 Z1161 88),Z3456,Z6970,(R u88 Z1161 88)⟩,⟨(R u76 Z1423 76),(R (R Z4016 u38 38) u102 102),Z7235,(R u76 Z1423 76)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u63 (R u15 Z1569 15) 63),(R (R Z4572 u36 36) u109 109),(R Z7372 u108 108)⟩,⟨(R u79 Z340 79),(R u63 (R u15 Z2421 15) 63),(R (R (R (R Z5268 u36 36) u38 38) u84 84) u102 102),(R u79 Z340 79)⟩,⟨(R u113 (R u65 Z856 65) 113),(R u49 Z2921 49),(R (R Z6743 u74 74) u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1294,Z3616,(R (R Z7080 u74 74) u118 118),Z1294⟩⟩,⟨⟨(R u34 (R u1 Z45 1) 34),(R (R Z1788 u33 33) u36 36),(R Z4848 u126 126),(R Z7585 u94 94)⟩,⟨(R u65 Z447 65),(R u113 Z2537 113),(R (R Z5553 u38 38) u102 102),(R u65 Z447 65)⟩,⟨Z973,Z3087,(R Z6818 u94 94),Z973⟩,⟨Z1318,Z3756,(R (R Z7120 u74 74) u94 94),Z1318⟩⟩,⟨⟨Z139,(R Z1920 u102 102),(R (R (R Z5129 u38 38) u78 78) u102 102),Z7675⟩,⟨(R u79 (R u76 Z545 76) 79),(R u113 Z2576 113),(R (R (R Z5679 u38 38) u102 102) u126 126),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u86 Z1057 86),Z3324,(R (R Z6896 u74 74) u108 108),(R u86 Z1057 86)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3866,(R Z7177 u94 94),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z227 65),(R u110 (R u106 Z2168 106) 110),(R (R (R Z5192 u78 78) u124 124) u126 126),(R Z7811 u108 108)⟩,⟨(R Z695 u46 46),(R (R (R Z2699 u84 84) u120 120) u124 124),(R (R (R (R Z5760 u36 36) u38 38) u102 102) u126 126),(R Z695 u46 46)⟩,⟨Z1235,Z3488,(R Z7022 u108 108),Z1235⟩,⟨Z1470,(R (R (R Z4156 u38 38) u78 78) u102 102),(R Z7242 u94 94),Z1470⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1628 u24 24) u64 64),(R (R (R Z4604 u38 38) u102 102) u109 109),(R Z7412 u94 94)⟩,⟨Z353,(R u49 Z2518 49),(R (R (R Z5277 u38 38) u84 84) u102 102),Z353⟩,⟨Z888,(R u113 Z2958 113),(R Z6759 u108 108),Z888⟩,⟨Z1298,Z3633,(R (R Z7102 u74 74) u108 108),Z1298⟩⟩,⟨⟨Z88,Z1814,(R (R Z5061 u78 78) u84 84),(R Z7624 u108 108)⟩,⟨(R Z455 u74 74),(R u49 Z2542 49),(R (R (R Z5558 u38 38) u102 102) u126 126),(R Z455 u74 74)⟩,⟨Z980,(R u63 Z3125 63),(R Z6838 u94 94),Z980⟩,⟨(R (R Z1337 u74 74) u94 94),Z3813,(R (R (R Z7126 u74 74) u94 94) u118 118),(R (R Z1337 u74 74) u94 94)⟩⟩,⟨⟨(R u76 Z172 76),(R u40 Z1983 40),(R (R (R Z5138 u36 36) u78 78) u96 96),(R Z7702 u94 94)⟩,⟨(R u76 Z599 76),(R u49 Z2598 49),(R (R (R Z5715 u36 36) u96 96) u124 124),(R u76 Z599 76)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z3372,Z6905,(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1398,Z3879,(R Z7191 u94 94),Z1398⟩⟩,⟨⟨(R u65 Z238 65),Z2192,(R (R Z5236 u84 84) u96 96),(R Z7852 u118 118)⟩,⟨(R u79 Z748 79),(R u49 Z2719 49),(R Z6165 u74 74),(R u79 Z748 79)⟩,⟨Z1262,Z3510,(R (R Z7042 u74 74) u94 94),Z1262⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z4334 u38 38) u102 102),(R Z7247 u94 94),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z1507,(R (R Z4516 u36 36) u96 96),Z7291⟩,⟨(R (R Z272 u22 22) u38 38),(R (R Z2237 u108 108) u111 111),(R (R Z5247 u84 84) u96 96),(R (R Z272 u22 22) u38 38)⟩,⟨(R u15 Z766 15),(R (R Z2778 u22 22) u38 38),(R Z6720 u94 94),(R u15 Z766 15)⟩,⟨Z1286,Z3553,(R Z7056 u74 74),Z1286⟩⟩,⟨⟨(R u1 Z38 1),(R u113 (R u65 Z1705 65) 113),(R (R Z4757 u78 78) u96 96),(R Z7436 u94 94)⟩,⟨(R (R Z401 u80 80) u104 104),(R u113 Z2528 113),(R Z5510 u96 96),(R (R Z401 u80 80) u104 104)⟩,⟨Z937,(R Z2989 u42 42),Z6780,Z937⟩,⟨Z1303,Z3642,(R Z7109 u74 74),Z1303⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1867 u98 98) u104 104),(R (R (R Z5072 u78 78) u84 84) u126 126),(R (R Z7638 u94 94) u108 108)⟩,⟨(R Z484 u42 42),(R u49 (R u34 Z2547 34) 49),(R (R (R Z5623 u38 38) u102 102) u124 124),(R Z484 u42 42)⟩,⟨(R Z995 u24 24),(R (R Z3200 u46 46) u64 64),(R (R Z6876 u108 108) u118 118),(R Z995 u24 24)⟩,⟨Z1364,Z3842,(R (R Z7150 u74 74) u118 118),Z1364⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z2029 u111 111) u119 119),(R (R (R Z5157 u38 38) u78 78) u102 102),(R (R Z7726 u94 94) u108 108)⟩,⟨(R u15 Z621 15),Z2647,(R (R (R (R Z5722 u38 38) u96 96) u102 102) u120 120),(R u15 Z621 15)⟩,⟨(R Z1154 u24 24),Z3412,(R Z6960 u94 94),(R Z1154 u24 24)⟩,⟨Z1407,(R Z3934 u36 36),Z7226,Z1407⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1516,(R (R (R Z4556 u36 36) u38 38) u102 102),(R Z7338 u108 108)⟩,⟨(R (R Z295 u78 78) u102 102),(R Z2318 u46 46),(R (R (R (R Z5259 u38 38) u84 84) u96 96) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u40 Z2862 40),(R Z6735 u74 74),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1290,Z3613,(R Z7067 u74 74),Z1290⟩⟩,⟨⟨(R u34 (R u1 Z42 1) 34),(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42),(R (R (R Z4775 u38 38) u84 84) u102 102),Z7575⟩,⟨(R u1 Z415 1),(R u113 Z2532 113),(R (R Z5548 u36 36) u120 120),(R u1 Z415 1)⟩,⟨(R Z966 u84 84),(R u63 Z3025 63),(R Z6813 u108 108),(R Z966 u84 84)⟩,⟨Z1307,Z3729,(R (R Z7116 u74 74) u118 118),Z1307⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1894 u33 33) u38 38),(R (R Z5116 u78 78) u96 96),(R Z7655 u108 108)⟩,⟨(R u79 (R u76 Z539 76) 79),(R u49 (R u34 Z2551 34) 49),(R (R Z5661 u96 96) u124 124),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1048 u22 22),Z3318,(R Z6888 u74 74),(R Z1048 u22 22)⟩,⟨Z1381,Z3859,(R (R Z7170 u74 74) u118 118),Z1381⟩⟩,⟨⟨(R u65 Z221 65),Z2099,(R (R (R (R Z5163 u38 38) u78 78) u102 102) u124 124),(R (R Z7789 u108 108) u118 118)⟩,⟨Z676,(R (R Z2696 u84 84) u120 120),(R (R (R (R Z5756 u36 36) u38 38) u102 102) u109 109),Z676⟩,⟨(R (R Z1181 u95 95) u119 119),Z3458,(R Z6977 u108 108),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R Z4142 u78 78),(R Z7236 u118 118),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u63 (R u15 Z1572 15) 63),(R (R Z4590 u38 38) u102 102),(R Z7389 u108 108)⟩,⟨(R u79 Z343 79),(R u49 Z2510 49),(R (R Z5269 u36 36) u84 84),(R u79 Z343 79)⟩,⟨(R u113 (R u65 Z857 65) 113),(R u49 Z2932 49),(R Z6745 u74 74),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1295,Z3618,(R Z7081 u74 74),Z1295⟩⟩,⟨⟨(R u65 Z62 65),(R (R Z1789 u33 33) u36 36),(R (R (R Z4850 u38 38) u96 96) u102 102),(R (R Z7586 u94 94) u118 118)⟩,⟨(R u65 Z449 65),(R u113 Z2539 113),(R (R (R Z5554 u38 38) u102 102) u109 109),(R u65 Z449 65)⟩,⟨Z974,Z3091,(R Z6824 u108 108),Z974⟩,⟨Z1323,Z3763,(R (R Z7122 u74 74) u94 94),Z1323⟩⟩,⟨⟨Z141,(R (R Z1922 u102 102) u109 109),(R Z5130 u78 78),(R Z7679 u108 108)⟩,⟨(R u79 Z550 79),(R (R Z2593 u98 98) u118 118),(R Z5686 u126 126),(R u79 Z550 79)⟩,⟨(R u86 Z1058 86),Z3326,(R (R Z6899 u74 74) u118 118),(R u86 Z1058 86)⟩,⟨Z1394,Z3868,(R Z7183 u108 108),Z1394⟩⟩,⟨⟨(R u65 Z232 65),(R (R u106 (R (R Z2186 u74 74) u98 98) 106) u108 108),(R Z5222 u84 84),(R (R Z7835 u108 108) u118 118)⟩,⟨(R u15 Z732 15),Z2700,(R (R (R Z5791 u38 38) u102 102) u109 109),(R u15 Z732 15)⟩,⟨Z1247,Z3495,(R Z7028 u108 108),Z1247⟩,⟨Z1490,(R (R Z4186 u78 78) u126 126),(R (R Z7243 u94 94) u108 108),Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1630 u24 24) u64 64),(R (R (R Z4610 u38 38) u102 102) u120 120),Z7422⟩,⟨(R u40 Z357 40),(R u49 (R Z2524 u33 33) 49),(R (R (R (R Z5282 u38 38) u84 84) u102 102) u120 120),(R u40 Z357 40)⟩,⟨(R Z889 u22 22),Z2965,(R Z6762 u118 118),(R Z889 u22 22)⟩,⟨Z1299,Z3635,(R Z7104 u74 74),Z1299⟩⟩,⟨⟨(R u1 Z92 1),Z1817,(R (R (R Z5062 u78 78) u84 84) u96 96),(R (R Z7625 u108 108) u118 118)⟩,⟨Z476,(R u49 Z2543 49),(R (R Z5598 u36 36) u96 96),Z476⟩,⟨Z984,(R u63 Z3127 63),(R Z6851 u108 108),Z984⟩,⟨(R (R Z1339 u74 74) u94 94),Z3816,(R (R Z7127 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩⟩,⟨⟨(R u76 Z176 76),Z2016,(R (R (R (R Z5139 u38 38) u78 78) u96 96) u102 102),(R (R Z7707 u94 94) u108 108)⟩,⟨(R (R (R u76 (R Z613 u74 74) 76) u80 80) u108 108),(R u49 Z2610 49),(R (R (R Z5716 u36 36) u96 96) u126 126),(R (R (R u76 (R Z613 u74 74) 76) u80 80) u108 108)⟩,⟨(R u86 Z1108 86),Z3375,(R Z6906 u94 94),(R u86 Z1108 86)⟩,⟨Z1399,Z3880,Z7215,Z1399⟩⟩,⟨⟨(R u65 Z239 65),Z2193,(R (R Z5237 u36 36) u84 84),(R u65 Z239 65)⟩,⟨(R u79 Z751 79),(R u113 Z2745 113),(R Z6167 u74 74),(R u79 Z751 79)⟩,⟨Z1267,Z3517,(R (R Z7048 u74 74) u108 108),Z1267⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z4336 u38 38) u102 102),(R Z7260 u108 108),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11437 ok11437)
