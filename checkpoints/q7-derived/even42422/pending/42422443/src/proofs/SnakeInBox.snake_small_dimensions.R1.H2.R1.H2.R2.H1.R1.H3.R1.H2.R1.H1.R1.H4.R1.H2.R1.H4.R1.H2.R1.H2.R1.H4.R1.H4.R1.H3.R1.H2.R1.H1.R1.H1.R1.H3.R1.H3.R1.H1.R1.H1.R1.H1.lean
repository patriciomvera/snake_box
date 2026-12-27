import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s32144 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293449) (lf 8117396131735627300876) (lf 57349)) (node (lf 88859811120682653817520134) (lf 107214598144054) (lf 9002947960054632546364) (lf 88859811120682653817520134)) (node (lf 57730333745223) (lf 1008898681950535720) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852597349) (lf 1080987063388209216) (lf 7852597349) (lf 7852597349))) (node (node (lf 7453250302387237781643) (lf 3440961) (lf 846758099712180244) (lf 7453250302387237781643)) (node (lf 4094009357) (lf 1135020368882270286) (lf 4094009357) (lf 4094009357)) (node (lf 62127843434569) (lf 927837185984806956) (lf 62127843434569) (lf 62127843434569)) (node (lf 138554573168874) (lf 122606552645640) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 14295474325) (lf 3457393) (lf 11006705700) (lf 14295474325)) (node (lf 33538930286629) (lf 95661806960656) (lf 33538930286629) (lf 33538930286629)) (node (lf 65426915254355) (lf 1008922871206674476) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104664576213) (lf 13289119814) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 103914386137229) (lf 954852741669879836) (lf 846774593460338738) (lf 103914386137229)) (node (lf 9224227824150620029098) (lf 837755296490553372) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51132995575837) (lf 123151745384500) (lf 51132995575837) (lf 51132995575837)) (node (lf 2072701) (lf 11945787400) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1204363) (lf 3391773) (lf 9395961868) (lf 1204363)) (node (lf 57727112241189) (lf 963877535123947578) (lf 114362765934666) (lf 57727112241189)) (node (lf 50033081294923) (lf 981877083783725096) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911047) (lf 8265096218100487585864) (lf 16040911047) (lf 16040911047))) (node (node (lf 3154255887) (lf 3457357) (lf 1062930883168370708) (lf 3154255887)) (node (lf 855780147877691534) (lf 1117012567442522202) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 123709085573321) (lf 136347495333932) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040911023) (lf 1062972117002059788) (lf 16040911023) (lf 16040911023))) (node (node (lf 101165808402580) (lf 3416479) (lf 990882084955062308) (lf 101165808402580)) (node (lf 93696104730989123407855654) (lf 136347495333904) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 1080959575597154350) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 16376127604) (lf 7986667575) (lf 7986667575))) (node (node (lf 778263) (lf 1008913530189774888) (lf 9002956961756329164850) (lf 778263)) (node (lf 35738221977629) (lf 900805692213329948) (lf 35738221977629) (lf 35738221977629)) (node (lf 1135030266232520860) (lf 900819986133090358) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067180253) (lf 1098981670956531720) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 90169886736517) (lf 3162407) (lf 1098955282677694476) (lf 90169886736517)) (node (lf 101166412513444) (lf 131954482479168) (lf 14764703832) (lf 101166412513444)) (node (lf 59929625501773) (lf 900812289551695912) (lf 59929625501773) (lf 59929625501773)) (node (lf 1925227) (lf 981897974504865868) (lf 1925227) (lf 1925227))) (node (node (lf 82209907356971112272592904) (lf 3211609) (lf 9002776810074652622884) (lf 82209907356971112272592904)) (node (lf 3020234769) (lf 1080949679992307728) (lf 3020234769) (lf 3020234769)) (node (lf 118211795902611) (lf 5100797996) (lf 118211795902611) (lf 118211795902611)) (node (lf 16175186128) (lf 1004400584444756004) (lf 16175186128) (lf 16175186128))) (node (node (lf 12550643867) (lf 13086654480) (lf 1062940778773151782) (lf 12550643867)) (node (lf 35737953558581) (lf 131948912050192) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398212635) (lf 8265042160611307880494) (lf 51133398212635) (lf 51133398212635)) (node (lf 66528306077753) (lf 846753699786227720) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2214830097) (lf 119859854393388) (lf 114361557975096) (lf 2214830097)) (node (lf 532543) (lf 900805692481929244) (lf 532543) (lf 532543)) (node (lf 106389051217826615441096736) (lf 7822320309438543102010) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1007727) (lf 1098999263142838280) (lf 1007727) (lf 1007727)))) (node (node (node (lf 9740205152083120300038) (lf 3359031) (lf 6936777493816350752788) (lf 9740205152083120300038)) (node (lf 1053937981793255562) (lf 123156241842252) (lf 8707800062571324244042) (lf 1053937981793255562)) (node (lf 131405666967755) (lf 8265096200508301541416) (lf 131405666967755) (lf 131405666967755)) (node (lf 1941613) (lf 1135039055815114828) (lf 1941613) (lf 1941613))) (node (node (lf 14161240211) (lf 3195235) (lf 8707691955289546227748) (lf 14161240211)) (node (lf 102816619585683) (lf 100059182366736) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133264076821) (lf 1117002666804314156) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846315699) (lf 11945893938) (lf 16846315699) (lf 16846315699))) (node (node (lf 85837127537679366701088780) (lf 136352529055760) (lf 8707773023381373927466) (lf 85837127537679366701088780)) (node (lf 1531963) (lf 1080977167783411728) (lf 1531963) (lf 1531963)) (node (lf 53332555817037) (lf 1135009369000722484) (lf 53332555817037) (lf 53332555817037)) (node (lf 8389615731) (lf 11006148616) (lf 8389615731) (lf 8389615731))) (node (node (lf 1466531) (lf 954870335063883822) (lf 1062950674377801784) (lf 1466531)) (node (lf 47834058006599) (lf 8043744272225569259548) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925349) (lf 131948912148544) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 6936723446222775697420) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 90119) (lf 3293453) (lf 103363488743436) (lf 90119)) (node (lf 100616656707719) (lf 963877534855512118) (lf 9003002003250161090620) (lf 100616656707719)) (node (lf 48933703852041) (lf 783718697629237288) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852564517) (lf 1135043453861691456) (lf 7852564517) (lf 7852564517))) (node (node (lf 42333143965709) (lf 3162439) (lf 9002857866071852417044) (lf 42333143965709)) (node (lf 59927477723173) (lf 1080980471888609364) (lf 59927477723173) (lf 59927477723173)) (node (lf 62127843434513) (lf 1008901980485435436) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211023) (lf 1826824) (lf 7584211023) (lf 7584211023))) (node (node (lf 3691175955) (lf 3277173) (lf 891802892078989348) (lf 3691175955)) (node (lf 64325255864357) (lf 954858784151683088) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254295) (lf 1008923970718318636) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664461525) (lf 14966980688) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6936696433977169445004) (lf 981891931620196380) (lf 111062620389426) (lf 6936696433977169445004)) (node (lf 1548349) (lf 927827290380140572) (lf 1548349) (lf 1548349)) (node (lf 139103322218715) (lf 1080980466318344244) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329366077) (lf 990889780730806280) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1597587) (lf 3522845) (lf 134149814779916) (lf 1597587)) (node (lf 57728185999399) (lf 1135014320964337722) (lf 13556842570) (lf 57728185999399)) (node (lf 99740291233317385788735498) (lf 7379517376979811090472) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15503777959) (lf 8265105225299742343240) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892706443) (lf 3457359) (lf 9003074038853966594068) (lf 13892706443)) (node (lf 8781505959233624260750) (lf 1117015865977405536) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1080987069898670280) (lf 100060658843692) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946281) (lf 1004400583371014164) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12349341846) (lf 3359103) (lf 9003074047650059616292) (lf 12349341846)) (node (lf 101717107957911) (lf 954863182198259728) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348809) (lf 900815587818078254) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130743) (lf 1062972121162809418) (lf 16712130743) (lf 16712130743))) (node (node (lf 1319055) (lf 10939170860) (lf 1062947375842918450) (lf 1319055)) (node (lf 68723839311901) (lf 1134992876326256668) (lf 68723839311901) (lf 68723839311901)) (node (lf 794719) (lf 1008906378532192310) (lf 794719) (lf 794719)) (node (lf 139104664527037) (lf 14093533192) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 79187223900077411688054791) (lf 3195179) (lf 9003074034455920082956) (lf 79187223900077411688054791)) (node (lf 12349415588) (lf 927851487487967304) (lf 14764802140) (lf 12349415588)) (node (lf 12249124504285802504266) (lf 8043681228427855724584) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 8255266859) (lf 1008922871206674508) (lf 8255266859) (lf 8255266859))) (node (node (lf 3422724115) (lf 3473755) (lf 7305712384087305895972) (lf 3422724115)) (node (lf 7583670289) (lf 783718697226534928) (lf 7583670289) (lf 7583670289)) (node (lf 8043744303020015894674) (lf 119852807749676) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679251) (lf 14966620196) (lf 7852679251) (lf 7852679251))) (node (node (lf 12550627467) (lf 109964249595920) (lf 8707691958588081111082) (lf 12550627467)) (node (lf 66524816023607) (lf 927851479636181008) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357961242) (lf 8265123225404600696878) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445950943288) (lf 1062926485121237000) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6509830161) (lf 131948911886371) (lf 12348883000) (lf 6509830161)) (node (lf 1564859) (lf 9298059818845317169180) (lf 1564859) (lf 1564859)) (node (lf 123709890896033) (lf 1135009369000869946) (lf 123709890896033) (lf 123709890896033)) (node (lf 2056415) (lf 6789068428839538032652) (lf 2056415) (lf 2056415)))) (node (node (node (lf 5033271307) (lf 3506487) (lf 7748434233061047418900) (lf 5033271307)) (node (lf 4094009387) (lf 138546787221539) (lf 9003074068540780544074) (lf 4094009387)) (node (lf 113813078204559) (lf 9150548923247225389096) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727060930605) (lf 8265123246295321624660) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 29139004465171) (lf 3178857) (lf 7674692301558441803812) (lf 29139004465171)) (node (lf 1089971177395601554) (lf 5100634128) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134705007206611) (lf 117653516156972) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528306159669) (lf 1062972119552196658) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 85837127663781805736230924) (lf 85766403620892) (lf 1062942977796407338) (lf 85837127663781805736230924)) (node (lf 67623924949035) (lf 1080981565829988368) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718605909) (lf 117653516058676) (lf 68725718605909) (lf 68725718605909)) (node (lf 8255332443) (lf 90166933094408) (lf 8255332443) (lf 8255332443))) (node (node (lf 88255274378863047984037892) (lf 107214866432052) (lf 114361826410556) (lf 88255274378863047984037892)) (node (lf 127007486189767) (lf 9298140883638609985564) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925351) (lf 1080977167783411776) (lf 1925351) (lf 1925351)) (node (lf 8657969249) (lf 7305676342096147333132) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1138821) (lf 3522833) (lf 846753701665669132) (lf 1138821)) (node (lf 6715398561535624495238) (lf 1116999922186387510) (lf 111063962566726) (lf 6715398561535624495238)) (node (lf 99135754527527676485877768) (lf 9150368779262130241576) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 134156258156708) (lf 1008916274136842312) (lf 134156258156708) (lf 134156258156708))) (node (node (lf 81000834017453136196747268) (lf 3457353) (lf 120956211920916) (lf 81000834017453136196747268)) (node (lf 3154468903) (lf 1008923977362178134) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192781) (lf 100059182432300) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449731119) (lf 1004392886252634124) (lf 7449731119) (lf 7449731119))) (node (node (lf 1499287) (lf 3424633) (lf 7748542328248197529636) (lf 1499287)) (node (lf 64325524299797) (lf 1080959575597105168) (lf 64325524299797) (lf 64325524299797)) (node (lf 103367511432038389123694614) (lf 1135026961187029036) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1117027414004498644) (lf 1826904) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 8117414155484147122316) (lf 1135014318951071772) (lf 120958225186866) (lf 8117414155484147122316)) (node (lf 68723839311931) (lf 1008892084880769052) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053766813) (lf 1135039055815114804) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658419772) (lf 101160975794184) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1409359877) (lf 3490079) (lf 8707754992490189996044) (lf 1409359877)) (node (lf 7046766629) (lf 113262784528448) (lf 120960238452816) (lf 7046766629)) (node (lf 1053955576127045770) (lf 900812289283194920) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66528037642313) (lf 8265123239698251857992) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 927837190347636870) (lf 3277139) (lf 9002758795676143108132) (lf 927837190347636870)) (node (lf 7583686701) (lf 1135043458626453624) (lf 7583686701) (lf 7583686701)) (node (lf 1080987069898670280) (lf 102258876825644) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8657969261) (lf 1004411578487455764) (lf 8657969261) (lf 8657969261))) (node (node (lf 1946378251) (lf 3473791) (lf 8707691956389057855526) (lf 1946378251)) (node (lf 100617327796375) (lf 954865381221548048) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769429) (lf 963865983540789294) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577781943) (lf 129757338239064) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269903) (lf 10939269164) (lf 7305757431078695960632) (lf 1269903)) (node (lf 68723570745373) (lf 9297996768450533867548) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843423) (lf 900822184887844922) (lf 1843423) (lf 1843423)) (node (lf 1139548161054703804) (lf 16375513096) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13355901063) (lf 3359023) (lf 90169885884436) (lf 13355901063)) (node (lf 90068884478223274941366282) (lf 1008916280780783688) (lf 16375513192) (lf 90068884478223274941366282)) (node (lf 44535523106831) (lf 9298059825442386935848) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906726091) (lf 1008923970718318668) (lf 15906726091) (lf 15906726091))) (node (node (lf 5570453523) (lf 3375457) (lf 8117369123332002562084) (lf 5570453523)) (node (lf 7583834129) (lf 92364077334544) (lf 7583834129) (lf 7583834129)) (node (lf 1744981) (lf 138546787123244) (lf 1744981) (lf 1744981)) (node (lf 111830139851395719213236274) (lf 122606553071652) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 33537051025429) (lf 116559171977232) (lf 8707709972986590625834) (lf 33537051025429)) (node (lf 66524279119913) (lf 1080973869248479248) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510733373595) (lf 100059853537332) (lf 121510733373595) (lf 121510733373595)) (node (lf 113643749955257345633878072) (lf 9932275720) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1843361) (lf 138549404860460) (lf 891813887195267128) (lf 1843361)) (node (lf 96718788228421268288241696) (lf 981870486714155036) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 123709957996704) (lf 981894675969933376) (lf 123709957996704) (lf 123709957996704)) (node (lf 2023615) (lf 6272631652368769122316) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10403029131) (lf 3391803) (lf 8707664924895688933396) (lf 10403029131)) (node (lf 24741897609229) (lf 963883580894396494) (lf 1098999263142838360) (lf 24741897609229)) (node (lf 8781650092566125265038) (lf 9150666016837537234984) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110016824881924623630630956) (lf 9150593984532266614870) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10182981046450943836164) (lf 3342697) (lf 8707709969688055742500) (lf 10182981046450943836164)) (node (lf 31339638579237) (lf 119852807585808) (lf 31339638579237) (lf 31339638579237)) (node (lf 134155184283858) (lf 136347495530540) (lf 134155184283858) (lf 134155184283858)) (node (lf 66528305913909) (lf 12819333180) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 103914386186381) (lf 878301993364799516) (lf 7305739413381651562546) (lf 103914386186381)) (node (lf 94905178124558541550600218) (lf 1135039055815114768) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605853) (lf 136347495432244) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599003) (lf 846767993437601800) (lf 16980599003) (lf 16980599003))) (node (node (lf 92370051022980) (lf 113262784528436) (lf 12617318460) (lf 92370051022980)) (node (lf 8486466157489772093634) (lf 837761893560320040) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990891) (lf 1080980466318344256) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 8707628891700623392780) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 108861046964236) (lf 1138823)) (node (lf 8486322024707295297670) (lf 107214866579514) (lf 120959567364166) (lf 8486322024707295297670)) (node (lf 1646790) (lf 900812289283096616) (lf 1646790) (lf 1646790)) (node (lf 7047274567) (lf 8855365006862502707272) (lf 7047274567) (lf 7047274567))) (node (node (lf 10470137994) (lf 3293515) (lf 7453376399873705295892) (lf 10470137994)) (node (lf 96218744414351) (lf 1135024766928781398) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750363153) (lf 5100699692) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194287) (lf 891789696731439116) (lf 16175194287) (lf 16175194287))) (node (node (lf 14429642887) (lf 3187075) (lf 990882084149723172) (lf 14429642887)) (node (lf 93091568025198314593337364) (lf 4295393296) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951430) (lf 1117024657037197356) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147507) (lf 852063) (lf 8121147507) (lf 8121147507))) (node (node (lf 270351) (lf 900827139132686376) (lf 891810588660383794) (lf 270351)) (node (lf 33539064438813) (lf 783712101364776988) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053717661) (lf 963870381587300406) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792886373586534460) (lf 12616957960) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2483200005) (lf 3227941) (lf 9002920912068589207564) (lf 2483200005)) (node (lf 7046897705) (lf 123156241842240) (lf 120960372670546) (lf 7046897705)) (node (lf 44535388921869) (lf 1008898681950699560) (lf 44535388921869) (lf 44535388921869)) (node (lf 108807456308923179341512744) (lf 8855446071655795523656) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 44531361882121) (lf 3408215) (lf 7674611236765148987428) (lf 44531361882121)) (node (lf 4362461201) (lf 85765396856848) (lf 4362461201) (lf 4362461201)) (node (lf 63227623530515) (lf 1008908577555300396) (lf 63227623530515) (lf 63227623530515)) (node (lf 132507192107217) (lf 1004423673115541524) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3959644171) (lf 10939105296) (lf 11140792358) (lf 3959644171)) (node (lf 9076653869361651925142) (lf 116553870213136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900403601495457864) (lf 1116988373153087534) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 66528440393785) (lf 129749620686911) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1564823) (lf 109964249595948) (lf 8707709980683172020280) (lf 1564823)) (node (lf 16912982202) (lf 981870486714056732) (lf 16912982202) (lf 16912982202)) (node (lf 1843297) (lf 981886979388473402) (lf 1843297) (lf 1843297)) (node (lf 1056891) (lf 1062963868517138440) (lf 1056891) (lf 1056891)))) (node (node (node (lf 40134926016521) (lf 3227955) (lf 738671709728833556) (lf 40134926016521)) (node (lf 129204361715851) (lf 113262784528460) (lf 8707773038774536716358) (lf 129204361715851)) (node (lf 100948774286038799349235726) (lf 1080956277062467624) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846250187) (lf 1135026961187029068) (lf 16846250187) (lf 16846250187))) (node (node (lf 14161191059) (lf 3490145) (lf 6936804524210208047140) (lf 14161191059)) (node (lf 32439284441139) (lf 1116985074618007568) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045651) (lf 963880277192015916) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662515) (lf 12819185706) (lf 16443662515) (lf 16443662515))) (node (node (lf 51129237020685) (lf 123156241842192) (lf 11409358890) (lf 51129237020685)) (node (lf 136901614297257) (lf 123151745384464) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956933029609626) (lf 102258876825652) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905708437688) (lf 765702099425329160) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 417827) (lf 95668450885678) (lf 9002947957855609290808) (lf 417827)) (node (lf 1630403) (lf 1134992876326453276) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 116553870311488) (lf 876647) (lf 876647)) (node (lf 1126035162746568894) (lf 738667310608580620) (lf 1126035162746568894) (lf 1126035162746568894)))) (node (node (node (lf 13624270987) (lf 3178813) (lf 8707691946493453205524) (lf 13624270987)) (node (lf 59926403964941) (lf 1008919579315667022) (lf 1099008059235991656) (lf 59926403964941)) (node (lf 53331750412365) (lf 837765192095219756) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091621) (lf 1826879) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10182981059645553156100) (lf 3342701) (lf 114360215797796) (lf 10182981059645553156100)) (node (lf 64325524299827) (lf 138546786959376) (lf 64325524299827) (lf 64325524299827)) (node (lf 1098999269653364884) (lf 1008919572671741996) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 112434676543674628493180980) (lf 122608163684412) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 121506840682645) (lf 900827138327379996) (lf 103366038880306) (lf 121506840682645)) (node (lf 138001394393259) (lf 8264898035527627112476) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725987057741) (lf 1008916274136809524) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846250203) (lf 846770192460890120) (lf 16846250203) (lf 16846250203))) (node (node (lf 1368103) (lf 123158389325876) (lf 7748524327043827548220) (lf 1368103)) (node (lf 8486466157489704943750) (lf 927833887449907240) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990819) (lf 1080981565829988416) (lf 1990819) (lf 1990819)) (node (lf 3457287) (lf 7453286323483111211020) (lf 3457287) (lf 3457287)))))) (node (node (node (node (node (lf 90117) (lf 3326217) (lf 828739304229896204) (lf 90117)) (node (lf 100617059377319) (lf 927841589735833654) (lf 990895278289256508) (lf 100617059377319)) (node (lf 48933166964745) (lf 1080956277062205480) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047258149) (lf 1117015860944044096) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 3506497) (lf 8117414150532183326740) (lf 1155085)) (node (lf 7315365933) (lf 963886881576763476) (lf 7315365933) (lf 7315365933)) (node (lf 44535523123217) (lf 954858784151683116) (lf 44535523123217) (lf 44535523123217)) (node (lf 138554371817700) (lf 122607492284424) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 14295408773) (lf 3482023) (lf 129753378816036) (lf 14295408773)) (node (lf 33538930286613) (lf 900815587817930768) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106587159) (lf 1080980466318344236) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104933028069) (lf 14966898758) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 121506572181645) (lf 954870333855924252) (lf 8707709977384637136946) (lf 121506572181645)) (node (lf 9224227824150620029082) (lf 85766202294300) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556701) (lf 138546787221556) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727732084797) (lf 891810587452260360) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1335435) (lf 3440925) (lf 120955675049996) (lf 1335435)) (node (lf 3825541159) (lf 1008913531397734458) (lf 115462277578826) (lf 3825541159)) (node (lf 58829174317131) (lf 1008898681950601256) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040911015) (lf 9150539933640156676168) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301739535) (lf 3359055) (lf 1098959680724205588) (lf 5301739535)) (node (lf 1071961176664260774) (lf 1135026965952036954) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 132505178595529) (lf 138546787024940) (lf 132505178595529) (lf 132505178595529)) (node (lf 16040714415) (lf 1099000914021089292) (lf 16040714415) (lf 16040714415))) (node (node (lf 10738647188) (lf 3441021) (lf 9003001990056021557284) (lf 10738647188)) (node (lf 93696104730989123407855638) (lf 138546787024912) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 1135002771930906670) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130803) (lf 16376389748) (lf 16712130803) (lf 16712130803))) (node (node (lf 86441664369572614215221262) (lf 1080956280485314600) (lf 97863514914866) (lf 86441664369572614215221262)) (node (lf 68723839311925) (lf 85767007666204) (lf 68723839311925) (lf 68723839311925)) (node (lf 1135028616763703452) (lf 7822320307239519846454) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139105067180221) (lf 13288128520) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 2617319431) (lf 3211559) (lf 9003001976861882023948) (lf 2617319431)) (node (lf 11342758052) (lf 136352529055808) (lf 852056) (lf 11342758052)) (node (lf 51132727140365) (lf 7600959370658021179432) (lf 51132727140365) (lf 51132727140365)) (node (lf 8255283307) (lf 1008919572671742028) (lf 8255283307) (lf 8255283307))) (node (node (lf 1204243) (lf 3342681) (lf 6789203550022498926628) (lf 1204243)) (node (lf 7583670313) (lf 1116978477548142608) (lf 7583670313) (lf 7583670313)) (node (lf 133605361361107) (lf 113254932676652) (lf 133605361361107) (lf 133605361361107)) (node (lf 16175169744) (lf 1004403882979688484) (lf 16175169744) (lf 16175169744))) (node (node (lf 14698127515) (lf 107214597963792) (lf 9003074048749571244070) (lf 14698127515)) (node (lf 31339772813353) (lf 136347495432208) (lf 31339772813353) (lf 31339772813353)) (node (lf 67626072629275) (lf 9298059828740921819182) (lf 67626072629275) (lf 67626072629275)) (node (lf 66528305946681) (lf 9395339272) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 4362346525) (lf 123156241842220) (lf 115461069619256) (lf 4362346525)) (node (lf 516155) (lf 7896107269240841109532) (lf 516155) (lf 516155)) (node (lf 106390194929471084095537184) (lf 7896107285733515526202) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 115457138689183988937637950) (lf 129749620686856) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 9740205152083120300036) (lf 3408183) (lf 97866467393556) (lf 9740205152083120300036)) (node (lf 1053944578863022218) (lf 123158389325900) (lf 8707809069770579001418) (lf 1053944578863022218)) (node (lf 114912858300559) (lf 9150539916047970631720) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722712141) (lf 8855446074954330406990) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 14161436819) (lf 3228003) (lf 9002839860469435924516) (lf 14161436819)) (node (lf 133603213631667) (lf 102258474057744) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327403610133) (lf 1135017065582231596) (lf 64327403610133) (lf 64327403610133)) (node (lf 16309182643) (lf 12819251250) (lf 16309182643) (lf 16309182643))) (node (node (lf 85837127663781805736280084) (lf 138551552344080) (lf 936842187961401386) (lf 85837127663781805736280084)) (node (lf 33539064487979) (lf 1080980466318344208) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057755) (lf 109955995140148) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615723) (lf 891802890870751240) (lf 8389615723) (lf 8389615723))) (node (node (lf 1351717) (lf 963877534318641198) (lf 9003074058645175894072) (lf 1351717)) (node (lf 56630151028807) (lf 8265105201110486532124) (lf 56630151028807) (lf 56630151028807)) (node (lf 1990885) (lf 136347495530560) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 6789167508031340363788) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 155655) (lf 3375377) (lf 7305757406889440149516) (lf 155655)) (node (lf 127005875314855) (lf 981891933365026870) (lf 1062952873401057340) (lf 127005875314855)) (node (lf 57729796874249) (lf 783718698434543656) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 927851479636213832) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217707533) (lf 3293511) (lf 108861583835156) (lf 42334217707533)) (node (lf 59926403915789) (lf 1117009268907638868) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750395977) (lf 1080959575597105196) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584210991) (lf 122609103093768) (lf 7584210991) (lf 7584210991))) (node (node (lf 5838921751) (lf 3309941) (lf 891802893152731172) (lf 5838921751)) (node (lf 64325255864341) (lf 963865983540641808) (lf 64325255864341) (lf 64325255864341)) (node (lf 47834326425623) (lf 1080981565829988396) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298276040563618513108) (lf 14093533247) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8117288054694580748428) (lf 1008913529384468508) (lf 114361155321906) (lf 8117288054694580748428)) (node (lf 35738222026805) (lf 954848888547016732) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890977949) (lf 1135023662652096564) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329235005) (lf 97863514603528) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 7453376395475658784780) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 109955995164736) (lf 129755928952906) (lf 57727112241161)) (node (lf 129207314800843) (lf 8855256902879259574312) (lf 129207314800843) (lf 129207314800843)) (node (lf 1108016365720617126) (lf 8855401035659521736776) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11745222791) (lf 3490127) (lf 6936723459416915230756) (lf 11745222791)) (node (lf 3154485289) (lf 1135030264486920288) (lf 3154485289) (lf 3154485289)) (node (lf 123159329751240) (lf 954863182198259756) (lf 123159329751240) (lf 123159329751240)) (node (lf 7584211053) (lf 1004406080929234964) (lf 7584211053) (lf 7584211053))) (node (node (lf 12349341844) (lf 3383707) (lf 6936741474914936373286) (lf 12349341844)) (node (lf 135802102669491) (lf 1080963973643681808) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526963769431) (lf 95662612414510) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880279) (lf 122609505861712) (lf 16577880279) (lf 16577880279))) (node (node (lf 1564833) (lf 13086654508) (lf 1098976173398753330) (lf 1564833)) (node (lf 33538661785629) (lf 819740899189112860) (lf 33538661785629) (lf 33538661785629)) (node (lf 778331) (lf 9150539923744552026166) (lf 778331) (lf 778331)) (node (lf 139104664395965) (lf 720904) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 11208351879) (lf 3244331) (lf 6567779561946705330196) (lf 11208351879)) (node (lf 1400875) (lf 954873085252239432) (lf 129757136912476) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 8265042157312772997160) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7181262891) (lf 1080980466318344268) (lf 7181262891) (lf 7181262891))) (node (node (lf 5570207763) (lf 3490139) (lf 7674647265562168016932) (lf 5570207763)) (node (lf 4362412049) (lf 92362466721808) (lf 4362412049) (lf 4362412049)) (node (lf 8929188018558074372242) (lf 123151745286188) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679219) (lf 1004411579561197604) (lf 7852679219) (lf 7852679219))) (node (node (lf 14698111115) (lf 13086851088) (lf 103365502009386) (lf 14698111115)) (node (lf 66524279136297) (lf 954873077803057168) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825608357357895706) (lf 9298140893534214635566) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445950812216) (lf 738671705165299720) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6510092321) (lf 131952334995500) (lf 129754720993336) (lf 6510092321)) (node (lf 1564855) (lf 927827290380402716) (lf 1564855) (lf 1564855)) (node (lf 123709958095056) (lf 109956263641152) (lf 123709958095056) (lf 123709958095056)) (node (lf 2056383) (lf 81373255860236) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2885902347) (lf 3522871) (lf 801722103438393364) (lf 2885902347)) (node (lf 3020251149) (lf 138551552344140) (lf 1062963868517335120) (lf 3020251149)) (node (lf 8781650092566125297862) (lf 8265123222106065813544) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722466349) (lf 9150593983432754987092) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 29139004465157) (lf 3211625) (lf 846766895805202468) (lf 29139004465157)) (node (lf 1089973376418857106) (lf 113254932512784) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510330785941) (lf 119852807847980) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727329415221) (lf 1099000916571226162) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 86322065875085) (lf 107212853051420) (lf 9003074050948594499626) (lf 86322065875085)) (node (lf 94902964506261946789871642) (lf 1080983764853276688) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51133398294557) (lf 119852807749684) (lf 51133398294557) (lf 51133398294557)) (node (lf 8255135803) (lf 1062939679260966920) (lf 8255135803) (lf 8255135803))) (node (node (lf 88255274414891845003001860) (lf 13086752820) (lf 115461338054716) (lf 88255274414891845003001860)) (node (lf 127008023060679) (lf 783718697226567720) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990887) (lf 1117005965339246656) (lf 1990887) (lf 1990887)) (node (lf 8657838145) (lf 7674611223571009454092) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 846753702739410956) (lf 1204357)) (node (lf 8486322024707362447522) (lf 1135014320695902262) (lf 114362497499206) (lf 8486322024707362447522)) (node (lf 13960290502) (lf 819747494782468136) (lf 13960290502) (lf 13960290502)) (node (lf 1892455) (lf 1080973869248512072) (lf 1892455) (lf 1892455))) (node (node (lf 85771370446980) (lf 3539273) (lf 9932963860) (lf 85771370446980)) (node (lf 25841409253391) (lf 1080981569252753494) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750395921) (lf 102258474123308) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194347) (lf 1004406080392364044) (lf 16175194347) (lf 16175194347))) (node (node (lf 1761431) (lf 3449251) (lf 936838889426518052) (lf 1761431)) (node (lf 64324987297813) (lf 1116988373152940048) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 1080987063388209196) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135041812513980628) (lf 14967079004) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 8117414157133615890572) (lf 92369915838504) (lf 11946229810) (lf 8117414157133615890572)) (node (lf 33539064504365) (lf 1080949679992438812) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103322218709) (lf 900819985864589366) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792889672658288700) (lf 101162049536008) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2483101701) (lf 3522847) (lf 7748542315054057996300) (lf 2483101701)) (node (lf 31338833158153) (lf 116561319460928) (lf 13959495760) (lf 31338833158153)) (node (lf 1053962173196812426) (lf 92364077531176) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 66528037642281) (lf 8855419050058031251528) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1140973577) (lf 3293523) (lf 6936741473815424745508) (lf 1140973577)) (node (lf 4362461225) (lf 756690501989793808) (lf 4362461225) (lf 4362461225)) (node (lf 131956429430984) (lf 900822184887795756) (lf 131956429430984) (lf 131956429430984)) (node (lf 7584194641) (lf 1004413777510744084) (lf 7584194641) (lf 7584194641))) (node (node (lf 3959660571) (lf 3506559) (lf 103365233573926) (lf 3959660571)) (node (lf 135801968418983) (lf 109955995140112) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526426865737) (lf 981880382318706734) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577650871) (lf 134155384815704) (lf 16577650871) (lf 16577650871))) (node (node (lf 1564827) (lf 4496818220) (lf 7674692312553558081592) (lf 1564827)) (node (lf 95509714830349899919687724) (lf 900805692213428252) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1827035) (lf 102259682181178) (lf 1827035) (lf 1827035)) (node (lf 1139548161054572732) (lf 108857557303304) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13356032135) (lf 3408175) (lf 7305649324896429572116) (lf 13356032135)) (node (lf 90068884532266470469812234) (lf 1080973874818842696) (lf 134156257230956) (lf 90068884532266470469812234)) (node (lf 61028197556295) (lf 954855485617045544) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726059) (lf 1008926169741606988) (lf 15906726059) (lf 15906726059))) (node (node (lf 10134659219) (lf 3408225) (lf 801730900605157412) (lf 10134659219)) (node (lf 11216124835161132335144) (lf 963862685005709328) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 51133264076883) (lf 109956263641132) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577896691) (lf 1099000915631702052) (lf 16577896691) (lf 16577896691))) (node (node (lf 33537051025421) (lf 116561319460880) (lf 9002857878166480322602) (lf 33537051025421)) (node (lf 66524816023593) (lf 1117002666804314128) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029675210) (lf 900819985864507444) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775554745) (lf 1062930883167813640) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 303139) (lf 138551552344108) (lf 9002902921859335503928) (lf 303139)) (node (lf 581699) (lf 1008892084881031196) (lf 581699) (lf 581699)) (node (lf 843877) (lf 1080973869248479296) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 6936714439023520940044) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11476770955) (lf 3440955) (lf 9002812830075578630164) (lf 11476770955)) (node (lf 59926403964965) (lf 963883583041880142) (lf 129749620686936) (lf 59926403964965)) (node (lf 8781650092016033906830) (lf 9298239969427482083368) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016382146554406048989228) (lf 9298239996915272777818) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10182981059645553156114) (lf 3178861) (lf 9002857874867945439268) (lf 10182981059645553156114)) (node (lf 64325255864371) (lf 123151745122320) (lf 64325255864371) (lf 64325255864371)) (node (lf 120960574963860) (lf 138546787221548) (lf 120960574963860) (lf 120960574963860)) (node (lf 68727329169461) (lf 14966816828) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 121506572230797) (lf 878304192388087836) (lf 7748461271151486107698) (lf 121506572230797)) (node (lf 103916399648939) (lf 756690502258327580) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555767885) (lf 138546787123252) (lf 53332555767885) (lf 53332555767885)) (node (lf 16980598971) (lf 11140382728) (lf 16980598971) (lf 16980598971))) (node (node (lf 125355601207458) (lf 116561319460916) (lf 129754989428796) (lf 125355601207458)) (node (lf 7896134315035445444742) (lf 92363272060968) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925315) (lf 1117009263874179136) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 9002776796880513089548) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3293461) (lf 111060070252556) (lf 1204359)) (node (lf 1384489) (lf 927843788759089210) (lf 13288407110) (lf 1384489)) (node (lf 13960290502) (lf 92364077432872) (lf 13960290502) (lf 13960290502)) (node (lf 7047274535) (lf 9150512912042392404040) (lf 7047274535) (lf 7047274535))) (node (node (lf 85771370446980) (lf 3342667) (lf 9002902902068126203924) (lf 85771370446980)) (node (lf 131403384971431) (lf 1008926176385433690) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843385361) (lf 116553870114860) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040943823) (lf 909804095509356556) (lf 16040943823) (lf 16040943823))) (node (node (lf 14429905047) (lf 3219847) (lf 90166933520420) (lf 14429905047)) (node (lf 93091568025198314593222676) (lf 5100699664) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 999917328870719638) (lf 1135039055815114796) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147495) (lf 1826920) (lf 8121147495) (lf 8121147495))) (node (node (lf 221207) (lf 92369916100648) (lf 891810589734125618) (lf 221207)) (node (lf 68723570860077) (lf 783712102170083356) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135030266232520916) (lf 1008906378532094006) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139105067245805) (lf 103359999082504) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 10000375941) (lf 3260709) (lf 936825695286984716) (lf 10000375941)) (node (lf 7046766601) (lf 123158389325888) (lf 14093713490) (lf 7046766601)) (node (lf 59929625469003) (lf 1080956277062369320) (lf 59929625469003) (lf 59929625469003)) (node (lf 108807751456828358694338600) (lf 9150593976835685220424) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5435957261) (lf 3424599) (lf 765702102512386084) (lf 5435957261)) (node (lf 7583834159) (lf 85766202163216) (lf 7583834159) (lf 7583834159)) (node (lf 102158438020455122562727954) (lf 1080966172666970156) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 132507124990160) (lf 1062972117538930708) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 6107389979) (lf 13086588944) (lf 11140923430) (lf 6107389979)) (node (lf 9076653869361651826838) (lf 117653516058640) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 1135002771931004974) (lf 1794139) (lf 1794139)) (node (lf 70926621122665) (lf 129749620686943) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1826967) (lf 13086851116) (lf 9002857885863061717048) (lf 1826967)) (node (lf 138551150198940) (lf 1008892084880932892) (lf 138551150198940) (lf 138551150198940)) (node (lf 70925010313305) (lf 1008908577555349562) (lf 70925010313305) (lf 70925010313305)) (node (lf 1056887) (lf 120952453791752) (lf 1056887) (lf 1056887)))) (node (node (node (lf 9740061023700435124228) (lf 3326259) (lf 8707601874500905631764) (lf 9740061023700435124228)) (node (lf 129205167022219) (lf 116561319460940) (lf 1098987168514900038) (lf 129205167022219)) (node (lf 100949364644900102929465358) (lf 1134999473396219944) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250155) (lf 1080987063388209228) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013723795) (lf 3514795) (lf 101166076067876) (lf 12013723795)) (node (lf 63225878470707) (lf 1134999473395925008) (lf 63225878470707) (lf 63225878470707)) (node (lf 51132995624981) (lf 981894675969933356) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880275) (lf 14966669354) (lf 16577880275) (lf 16577880275))) (node (node (lf 51131384569877) (lf 123158389325840) (lf 129753781469226) (lf 51131384569877)) (node (lf 16711622839) (lf 131948912148496) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956382669815962) (lf 900822184887795764) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712122552) (lf 801730896981164040) (lf 16712122552) (lf 16712122552))) (node (node (lf 1351843) (lf 95662008434734) (lf 101162049798200) (lf 1351843)) (node (lf 1663171) (lf 8043735265026314502172) (lf 1663171) (lf 1663171)) (node (lf 942187) (lf 117653516156992) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 738667311682322444) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11476885643) (lf 3350935) (lf 9002839851673342902292) (lf 11476885643)) (node (lf 4094009381) (lf 1080977171206242382) (lf 4094009381) (lf 4094009381)) (node (lf 62127843434573) (lf 95661806960684) (lf 62127843434573) (lf 62127843434573)) (node (lf 1135039063399416036) (lf 14965997631) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10537312403) (lf 3285391) (lf 115459727441956) (lf 10537312403)) (node (lf 29140480991253) (lf 95661001654288) (lf 29140480991253) (lf 29140480991253)) (node (lf 134155184283796) (lf 1080977167783411756) (lf 134155184283796) (lf 134155184283796)) (node (lf 112434676557187076642734132) (lf 1004423675799896124) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 103914654638221) (lf 107212853313564) (lf 7674692309255023198258) (lf 103914654638221)) (node (lf 138001260109995) (lf 783712100156801052) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555702301) (lf 1135017065582231604) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846250171) (lf 11408850952) (lf 16846250171) (lf 16846250171))) (node (node (lf 30239724216359) (lf 138551552344116) (lf 891816086218522684) (lf 30239724216359)) (node (lf 1646665) (lf 954855485616783400) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 1117010363385823296) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178761) (lf 6936804511016068513804) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155653) (lf 3195149) (lf 8707691942095406694412) (lf 155653)) (node (lf 96218610196615) (lf 954863187500105782) (lf 103361073053756) (lf 96218610196615)) (node (lf 57729259986953) (lf 1116985074618040360) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 1117024657037197376) (lf 7852630117) (lf 7852630117))) (node (node (lf 42333143932939) (lf 3522881) (lf 846758100785922068) (lf 42333143932939)) (node (lf 7315234829) (lf 981901280086278228) (lf 7315234829) (lf 7315234829)) (node (lf 62128917192783) (lf 963865983540641836) (lf 62128917192783) (lf 62128917192783)) (node (lf 138554573168868) (lf 122608163454984) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 954848892909928580) (lf 3424627) (lf 134151425392676) (lf 954848892909928580)) (node (lf 64325524332597) (lf 95662612267024) (lf 64325524332597) (lf 64325524332597)) (node (lf 65426915254343) (lf 1117009263874179116) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104933028053) (lf 13557555274) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 121508719730837) (lf 963859940924637212) (lf 9002857882564526833714) (lf 121508719730837)) (node (lf 9224227824150619963546) (lf 900805692213264412) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718491165) (lf 963886874261880884) (lf 68725718491165) (lf 68725718491165)) (node (lf 70926889558077) (lf 945853783786012680) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 1597579) (lf 3473693) (lf 9396092940) (lf 1597579)) (node (lf 2751782921) (lf 1080966176089964602) (lf 13556711498) (lf 2751782921)) (node (lf 58829979623499) (lf 1134999473396023336) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577781959) (lf 9298113886230101524552) (lf 16577781959) (lf 16577781959))) (node (node (lf 5301985295) (lf 3408207) (lf 1062930883168501780) (lf 5301985295)) (node (lf 1071961176664260750) (lf 1080987066810892384) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 132506252353743) (lf 100059853537324) (lf 132506252353743) (lf 132506252353743)) (node (lf 8855513644349823500462) (lf 1004392886789505044) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 101165808402580) (lf 3506557) (lf 1062939679261524004) (lf 101165808402580)) (node (lf 93696104730989123407757334) (lf 100059853537296) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106603593) (lf 819750793988456494) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712130791) (lf 1004418179181199434) (lf 16712130791) (lf 16712130791))) (node (node (lf 1319067) (lf 95668450738220) (lf 1098976173398622258) (lf 1319067)) (node (lf 35738221912093) (lf 954848888547082268) (lf 35738221912093) (lf 35738221912093)) (node (lf 1135030266232471708) (lf 7896107283534492270646) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139105067049149) (lf 13556596744) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4764803079) (lf 3309863) (lf 1062926485121990668) (lf 4764803079)) (node (lf 101166412513444) (lf 138551552344128) (lf 15838576728) (lf 101166412513444)) (node (lf 59928820162573) (lf 7822320299542938452008) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742795) (lf 1080977167783411788) (lf 7315742795) (lf 7315742795))) (node (node (lf 1543675923) (lf 3359067) (lf 6936777502612443775012) (lf 1543675923)) (node (lf 4362444817) (lf 1134992876326060048) (lf 4362444817) (lf 4362444817)) (node (lf 133605361377491) (lf 116553870213164) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986913395) (lf 1004406082002976804) (lf 7986913395) (lf 7986913395))) (node (node (lf 12550627475) (lf 10939269136) (lf 97867943788586) (lf 12550627475)) (node (lf 66524279136309) (lf 138546787123216) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608357357961290) (lf 1008901980485681198) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66527500640313) (lf 891789696731021320) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6509830173) (lf 123151745310764) (lf 12348751928) (lf 6509830173)) (node (lf 516151) (lf 8855337961075482624028) (lf 516151) (lf 516151)) (node (lf 106390194929471084095471648) (lf 9298059835337991585850) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056439) (lf 134148204068872) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1138699) (lf 3424567) (lf 7305712375291212873748) (lf 1138699)) (node (lf 8633913991695749628042) (lf 131954482479180) (lf 1062960569982451786) (lf 8633913991695749628042)) (node (lf 131405666967751) (lf 8043744278822639026216) (lf 131405666967751) (lf 131405666967751)) (node (lf 68726792478797) (lf 8265105231896812109908) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7748434236364146507923) (lf 3309923) (lf 103365099356196) (lf 7748434236364146507923)) (node (lf 837769598262853778) (lf 4295327760) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327672045589) (lf 113254932774956) (lf 64327672045589) (lf 64327672045589)) (node (lf 9224480056519836713138) (lf 14966734898) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85837127663781805736280076) (lf 878294296783290396) (lf 8707800044979138199594) (lf 85837127663781805736280076)) (node (lf 33539064487963) (lf 1117009263874179088) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332555816989) (lf 5100798004) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615707) (lf 90165859352584) (lf 8389615707) (lf 8389615707))) (node (node (lf 29140078370853) (lf 1080971124630487086) (lf 108864268189756) (lf 29140078370853)) (node (lf 98531217821732469624815622) (lf 8265123215508996046876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876163) (lf 138546787221568) (lf 1876163) (lf 1876163)) (node (lf 8658034785) (lf 6936741460621285212172) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457297) (lf 7453331359479384997900) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 1008913531129298998) (lf 1098981670956892220) (lf 100617059360903)) (node (lf 57730333745161) (lf 7379481348182792060968) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676901) (lf 963880277192048712) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217805837) (lf 3375433) (lf 115458653700116) (lf 42334217805837)) (node (lf 59927477723149) (lf 1135023667417153620) (lf 59927477723149) (lf 59927477723149)) (node (lf 62127843418185) (lf 1116988373152940076) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449960527) (lf 134155384815624) (lf 7449960527) (lf 7449960527))) (node (node (lf 1237139) (lf 3252619) (lf 8707755005684329529380) (lf 1237139)) (node (lf 33538661720085) (lf 981880382318559248) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151126) (lf 1117010363385823276) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135043461982863588) (lf 14094426194) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 8117414157133615939732) (lf 1080971123422527516) (lf 115460666966066) (lf 8117414157133615939732)) (node (lf 35738222026797) (lf 963856087935975452) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053766869) (lf 1008923970718318644) (lf 139103053766869) (lf 139103053766869)) (node (lf 68726792364093) (lf 1098976173398310920) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1089541) (lf 3408159) (lf 7748524300655548481548) (lf 1089541)) (node (lf 3825541157) (lf 109964249595968) (lf 134153975529546) (lf 3825541157)) (node (lf 1053962173398212802) (lf 9150404808059149271080) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66528037642343) (lf 9150548940839411433544) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13892706439) (lf 3539279) (lf 91270471270436) (lf 13892706439)) (node (lf 4362461229) (lf 1117024657037197347) (lf 4362461229) (lf 4362461229)) (node (lf 131955422773448) (lf 1080963973643681836) (lf 131955422773448) (lf 131955422773448)) (node (lf 62129722695761) (lf 12819005460) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1269787) (lf 3408255) (lf 97867675353126) (lf 1269787)) (node (lf 101717107859607) (lf 1116992771199516688) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882121) (lf 927837185984954414) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577880247) (lf 1062972121699680338) (lf 16577880247) (lf 16577880247))) (node (node (lf 1826977) (lf 107214866432044) (lf 9003074055346641010738) (lf 1826977)) (node (lf 68723570810925) (lf 837755296893321244) (lf 68723570810925) (lf 68723570810925)) (node (lf 778327) (lf 9150548930943806783542) (lf 778327) (lf 778327)) (node (lf 139104127525053) (lf 851976) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13355835527) (lf 3309867) (lf 6789140490831622602772) (lf 13355835527)) (node (lf 32438747504683) (lf 963880284506996808) (lf 134155183489116) (lf 32438747504683)) (node (lf 1695823) (lf 8855337967672552390696) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 1135023662652096588) (lf 16040960235) (lf 16040960235))) (node (node (lf 5570224147) (lf 3539291) (lf 7748434241857140441124) (lf 5570224147)) (node (lf 7583834153) (lf 92363272028176) (lf 7583834153) (lf 7583834153)) (node (lf 8929206032956583854226) (lf 131948912050220) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255332403) (lf 1004413778584485924) (lf 8255332403) (lf 8255332403))) (node (node (lf 14698373275) (lf 113260637044752) (lf 846770194340085802) (lf 14698373275)) (node (lf 35737953542185) (lf 963880277192015888) (lf 35737953542185) (lf 35737953542185)) (node (lf 121510733439179) (lf 9150666020136072118318) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643491687329514818043960) (lf 801722100888010760) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1319069) (lf 131948912074796) (lf 134152767569976) (lf 1319069)) (node (lf 1564847) (lf 954848888547278876) (lf 1564847) (lf 1564847)) (node (lf 123709958095008) (lf 954873077803057216) (lf 123709958095008) (lf 123709958095008)) (node (lf 2023663) (lf 7453151215494289850380) (lf 2023663) (lf 2023663)))) (node (node (node (lf 5033517067) (lf 3277113) (lf 8117369114535909539860) (lf 5033517067)) (node (lf 7315234859) (lf 954876381639639118) (lf 1062964968028831826) (lf 7315234859)) (node (lf 8191291231262545068174) (lf 9150593959243499175976) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68726792233005) (lf 9298167936022699835476) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46732801187861) (lf 3228009) (lf 8117414159328276348964) (lf 46732801187861)) (node (lf 8929061901273685835922) (lf 116553870049296) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704470319253) (lf 123151745384492) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867093) (lf 1004423675531460664) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 103914386186389) (lf 878297595318222876) (lf 6936804531906789441586) (lf 103914386186389)) (node (lf 94905178124558541550665770) (lf 1080987063388209168) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605901) (lf 123151745286196) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599027) (lf 1098968476816801800) (lf 16980599027) (lf 16980599027))) (node (node (lf 88255274414894044026257412) (lf 109964249595956) (lf 12617187388) (lf 88255274414894044026257412)) (node (lf 118210990497927) (lf 92362466754600) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892547) (lf 963886874261880896) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 765688908372852748) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 8707709956493916209164) (lf 1335429)) (node (lf 8486285992611741450374) (lf 107214866481210) (lf 115462009143366) (lf 8486285992611741450374)) (node (lf 13960290502) (lf 837761893560385576) (lf 13960290502) (lf 13960290502)) (node (lf 7449944167) (lf 7896134315027861192776) (lf 7449944167) (lf 7449944167))) (node (node (lf 85771370446980) (lf 3162443) (lf 129752305074196) (lf 85771370446980)) (node (lf 61026049810471) (lf 1080981571400237142) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843418129) (lf 4295393324) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194343) (lf 12818939916) (lf 16175194343) (lf 16175194343))) (node (node (lf 14429642899) (lf 3506553) (lf 8707800041680603316260) (lf 14429642899)) (node (lf 93089501971846011145191444) (lf 1135002771930857488) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 118211661586583) (lf 1117015860944044076) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135043461982748884) (lf 852031) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 270363) (lf 878301994170105896) (lf 129754318340146) (lf 270363)) (node (lf 33539064504349) (lf 1116978477548273692) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890928797) (lf 100060658925622) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792889672121417788) (lf 1062950674377408520) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1409392645) (lf 3178789) (lf 909804096448970764) (lf 1409392645)) (node (lf 57727112224777) (lf 117660831105088) (lf 129756331606096) (lf 57727112224777)) (node (lf 51132727140427) (lf 927833887450071080) (lf 51132727140427) (lf 51132727140427)) (node (lf 66527500509225) (lf 9150566955237920948296) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 18143082815497) (lf 3490133) (lf 93469494558756) (lf 18143082815497)) (node (lf 3154452497) (lf 85764859985936) (lf 3154452497) (lf 3154452497)) (node (lf 1728595) (lf 954865381221548076) (lf 1728595) (lf 1728595)) (node (lf 7584161873) (lf 1004418175557320724) (lf 7584161873) (lf 7584161873))) (node (node (lf 6107144219) (lf 3539327) (lf 7305757421183091310630) (lf 6107144219)) (node (lf 7010591510958326464662) (lf 5100797968) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769417) (lf 1008901980485582894) (lf 66526963769417) (lf 66526963769417)) (node (lf 9150697582724241866934) (lf 1062972122370768988) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1826971) (lf 13086752812) (lf 846777890921480248) (lf 1826971)) (node (lf 139100906021021) (lf 85767007764508) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827031) (lf 954865381221597242) (lf 1827031) (lf 1827031)) (node (lf 1139548160517701820) (lf 1098987168514752520) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 891803995751956615) (lf 3244337) (lf 7674584206371291693076) (lf 891803995751956615)) (node (lf 102816082649227) (lf 1117002671837872200) (lf 7748542346939895201862) (lf 102816082649227)) (node (lf 43435743043599) (lf 981877083783921704) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943819) (lf 1080983764853276748) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403094675) (lf 3440993) (lf 8707664933691781955620) (lf 10403094675)) (node (lf 11216124825265393434640) (lf 1008898681950502928) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 64327403610195) (lf 927851479636181036) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846332147) (lf 12819152934) (lf 16846332147) (lf 16846332147))) (node (node (lf 33537319477269) (lf 117660831105040) (lf 108863060230186) (lf 33537319477269)) (node (lf 11511056563710617616424) (lf 113254932774928) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 8191345281055680184474) (lf 954863182198259764) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712122612) (lf 1098959680723648520) (lf 16712122612) (lf 16712122612))) (node (node (lf 319523) (lf 107214061076526) (lf 9002920936257845018680) (lf 319523)) (node (lf 614467) (lf 1080949679992700956) (lf 614467) (lf 614467)) (node (lf 876645) (lf 1117002666804314176) (lf 876645) (lf 876645)) (node (lf 1958079) (lf 90169349013516) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13624254603) (lf 3506491) (lf 6936804515414115024916) (lf 13624254603)) (node (lf 33538124898317) (lf 981897981551394894) (lf 134148204068952) (lf 33538124898317)) (node (lf 1712209) (lf 95661001654316) (lf 1712209) (lf 1712209)) (node (lf 110016824868412175078228012) (lf 9298240000213807661152) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10182981059645083369476) (lf 3244397) (lf 108862657576996) (lf 10182981059645083369476)) (node (lf 33538661834789) (lf 131948911886352) (lf 33538661834789) (lf 33538661834789)) (node (lf 1098999269653364884) (lf 954876376337989676) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 112434676557187077582258228) (lf 1004413780195098684) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 88521223348365) (lf 85766403784732) (lf 8707691962986127622194) (lf 88521223348365)) (node (lf 138001394393267) (lf 7379454319987958022172) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725987057749) (lf 954873077803057204) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846315739) (lf 91266444738568) (lf 16846315739) (lf 16846315739))) (node (node (lf 1026913085091496068) (lf 117660831105076) (lf 134153036005436) (lf 1026913085091496068)) (node (lf 8486430125394151096454) (lf 900812289283031080) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925283) (lf 1135023662652096576) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 6789203536828359393292) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335431) (lf 3326229) (lf 114358605185036) (lf 1335431)) (node (lf 2751782949) (lf 954870335869190202) (lf 129755660517446) (lf 2751782949)) (node (lf 1704137) (lf 927833887449972776) (lf 1704137) (lf 1704137)) (node (lf 7986798631) (lf 7896161336625625464904) (lf 7986798631) (lf 7986798631))) (node (node (lf 10470137988) (lf 3375437) (lf 9002947938064399990804) (lf 10470137988)) (node (lf 131403384971407) (lf 1080983768276009050) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192721) (lf 123151745187884) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040943791) (lf 122604942458892) (lf 16040943791) (lf 16040943791))) (node (node (lf 12416376981) (lf 3375485) (lf 1062939679261392932) (lf 12416376981)) (node (lf 1499191) (lf 116553870114832) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 1135043453861691436) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147479) (lf 15839256684) (lf 8121147479) (lf 8121147479))) (node (node (lf 221199) (lf 954870334661230632) (lf 9002902918560800620594) (lf 221199)) (node (lf 68723570860061) (lf 837755296490618908) (lf 68723570860061) (lf 68723570860061)) (node (lf 1008927827197329564) (lf 1080963973643763766) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139105067245789) (lf 103361072824328) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 11074117765) (lf 3309861) (lf 990868890010189836) (lf 11074117765)) (node (lf 101716168335525) (lf 131952334995520) (lf 129756465823826) (lf 101716168335525)) (node (lf 51132458688525) (lf 1116985074618204200) (lf 51132458688525) (lf 51132458688525)) (node (lf 108807751488355205487591464) (lf 9150666034429723279432) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 2214731785) (lf 3490135) (lf 765702103586127908) (lf 2214731785)) (node (lf 7583686673) (lf 900805692213133328) (lf 7583686673) (lf 7583686673)) (node (lf 120410953392339) (lf 1135009369000722476) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175186156) (lf 1099000914557960212) (lf 16175186156) (lf 16175186156))) (node (node (lf 10537361555) (lf 95668450738192) (lf 134151559610406) (lf 10537361555)) (node (lf 9076653868811560468630) (lf 119852807749648) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 900815588086579246) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926621122649) (lf 1099008066416705644) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1826959) (lf 117660831105068) (lf 108863999754296) (lf 1826959)) (node (lf 138551150198940) (lf 1080949679992602652) (lf 138551150198940) (lf 138551150198940)) (node (lf 53332555800609) (lf 1080966172667019322) (lf 53332555800609) (lf 53332555800609)) (node (lf 1056879) (lf 134148203937800) (lf 1056879) (lf 1056879)))) (node (node (node (lf 79791760605864921497911300) (lf 3375413) (lf 9002749779680795328532) (lf 79791760605864921497911300)) (node (lf 837765199679471754) (lf 117660831105100) (lf 1098987168515031110) (lf 837765199679471754)) (node (lf 100949364644900102929432590) (lf 7822347321140702724136) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 1117015860944044108) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161207443) (lf 3539297) (lf 7674674287159932289060) (lf 14161207443)) (node (lf 92487031301390908245950482) (lf 95660598984720) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135158293) (lf 1008916274136809516) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 860290894866645042) (lf 16577880243) (lf 16577880243))) (node (node (lf 51131384569869) (lf 131952334995472) (lf 134151828045866) (lf 51131384569869)) (node (lf 16711622825) (lf 136347495530512) (lf 16711622825) (lf 16711622825)) (node (lf 1810525) (lf 102259682132020) (lf 1810525) (lf 1810525)) (node (lf 16712106168) (lf 828752495148040200) (lf 16712106168) (lf 16712106168))) (node (node (lf 1368227) (lf 107214061174830) (lf 1062950674377670712) (lf 1368227)) (node (lf 1728707) (lf 8265096193911231774748) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 119852807848000) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067569) (lf 8707601870102859120652) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13624369291) (lf 3375425) (lf 103364025614356) (lf 13624369291)) (node (lf 3020201997) (lf 1080977173353726030) (lf 3020201997) (lf 3020201997)) (node (lf 44535523155985) (lf 900815587817930796) (lf 44535523155985) (lf 44535523155985)) (node (lf 1135039063399416036) (lf 122604941836296) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14295408787) (lf 3375473) (lf 11006574628) (lf 14295408787)) (node (lf 64324987412517) (lf 819750793317302288) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 963886874261880876) (lf 1761367) (lf 1761367)) (node (lf 139104933028083) (lf 1062972120223285308) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 121506840682637) (lf 927831143905607708) (lf 846774592386596914) (lf 121506840682637)) (node (lf 138001260109979) (lf 85765396987932) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725987057693) (lf 116553870311476) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846119099) (lf 1062942977795899400) (lf 16846119099) (lf 16846119099))) (node (node (lf 88858040197222780681601030) (lf 107214598045750) (lf 7748542341442337062972) (lf 88858040197222780681601030)) (node (lf 57729796874311) (lf 963862685005742120) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876069) (lf 1135024762163740736) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 101164465455116) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 286725) (lf 3244301) (lf 9002839847275296391180) (lf 286725)) (node (lf 127005338443943) (lf 954870335600754742) (lf 1098981670956761148) (lf 127005338443943)) (node (lf 57730333810761) (lf 1134999473395957800) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315693605) (lf 1135039055815114816) (lf 7315693605) (lf 7315693605))) (node (node (lf 24740957921293) (lf 3547567) (lf 8707709960891962720276) (lf 24740957921293)) (node (lf 33538124849165) (lf 1008922877850550356) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750412305) (lf 981880382318559276) (lf 53331750412305) (lf 53331750412305)) (node (lf 1957999) (lf 1564680) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 3539315) (lf 7453376408669798318116) (lf 1237015)) (node (lf 31339638464533) (lf 927837185984806928) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 1135023662652096556) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641205973) (lf 14966931530) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 121508719730829) (lf 963877533110681628) (lf 108863597101106) (lf 121508719730829)) (node (lf 9224227823600260169882) (lf 85767007600668) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890978005) (lf 1008922871206674484) (lf 123709890978005) (lf 123709890978005)) (node (lf 68727329366109) (lf 97862440861704) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1335443) (lf 3490077) (lf 129751768203276) (lf 1335443)) (node (lf 7046766631) (lf 1116999922454822970) (lf 120959835799626) (lf 7046766631)) (node (lf 99740291233316286277107722) (lf 819747495453573160) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577781927) (lf 8043744296414825070664) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222795) (lf 3440975) (lf 1098959680724336660) (lf 11745222795)) (node (lf 1071961176664227982) (lf 1080987068958376032) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 132506252353737) (lf 900819985864507436) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 1004393986301149204) (lf 1974385) (lf 1974385))) (node (node (lf 12349259924) (lf 3539325) (lf 1098968476817358884) (lf 12349259924)) (node (lf 101717107957927) (lf 900819985864507408) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882133) (lf 837765192497971246) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130775) (lf 122609103208522) (lf 16712130775) (lf 16712130775))) (node (node (lf 1319063) (lf 107214061027372) (lf 9003001997752602951730) (lf 1319063)) (node (lf 68723839311917) (lf 981870486713958428) (lf 68723839311917) (lf 68723839311917)) (node (lf 1826911) (lf 9150485880549023481910) (lf 1826911) (lf 1826911)) (node (lf 139104664527069) (lf 13959299080) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4765048839) (lf 3162411) (lf 1098955282677825548) (lf 4765048839)) (node (lf 12349415590) (lf 109964249628744) (lf 16375513176) (lf 12349415590)) (node (lf 59929625468941) (lf 7896107275837910876200) (lf 59929625468941) (lf 59929625468941)) (node (lf 7315742763) (lf 981901273039798348) (lf 7315742763) (lf 7315742763))) (node (node (lf 1812111379) (lf 3391835) (lf 97867541135396) (lf 1812111379)) (node (lf 7583834157) (lf 92361929850896) (lf 7583834157) (lf 7583834157)) (node (lf 8929206034056162730178) (lf 117653516058668) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8255348851) (lf 12819136548) (lf 8255348851) (lf 8255348851))) (node (node (lf 14698111123) (lf 13086752784) (lf 6936804527508742930474) (lf 14698111123)) (node (lf 35737953558569) (lf 109956263641104) (lf 35737953558569) (lf 35737953558569)) (node (lf 104575551798932480008470554) (lf 8855392014166615818286) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 113643749955258445950943320) (lf 76972793364488) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 4362346513) (lf 123158389325868) (lf 120958627840056) (lf 4362346513)) (node (lf 516143) (lf 9150485866255372320796) (lf 516143) (lf 516143)) (node (lf 106390194929471083827036192) (lf 1008908577555447866) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2056431) (lf 1099008059235991560) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2885787659) (lf 3473719) (lf 7674647256766074994708) (lf 2885787659)) (node (lf 3020251173) (lf 136352529055820) (lf 1098989367538286666) (lf 3020251173)) (node (lf 114912858267791) (lf 8265105207707556298792) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727060930637) (lf 9150548947436481200212) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1220629) (lf 3342691) (lf 7453331372673524531236) (lf 1220629)) (node (lf 1089973376620322978) (lf 109955994976272) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12544308438262711230484) (lf 116553870311468) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 2007157) (lf 122607492595762) (lf 2007157) (lf 2007157))) (node (node (lf 85837127663780156267462668) (lf 89620667007004) (lf 1062942977796276266) (lf 85837127663780156267462668)) (node (lf 67624059232307) (lf 1135023662652096528) (lf 67624059232307) (lf 67624059232307)) (node (lf 51133398294605) (lf 116553870213172) (lf 51133398294605) (lf 51133398294605)) (node (lf 8389615675) (lf 990882084149297160) (lf 8389615675) (lf 8389615675))) (node (node (lf 88255274414894044227608610) (lf 1116999921649516590) (lf 111063291478076) (lf 88255274414894044227608610)) (node (lf 118211393167559) (lf 9150566931048665137180) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876131) (lf 954876376337989696) (lf 1876131) (lf 1876131)) (node (lf 8658034753) (lf 93467883945996) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1106053) (lf 3490065) (lf 7748479264659274694668) (lf 1106053)) (node (lf 127005875364007) (lf 1080963977066709046) (lf 9003074060844199149628) (lf 127005875364007)) (node (lf 12101460473106039095304) (lf 8855220874082240544808) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16443547813) (lf 981894675969966152) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000834017446539126980612) (lf 3408201) (lf 9932832788) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 981902379597906006) (lf 1433647) (lf 1433647)) (node (lf 44535388905489) (lf 1135002771930857516) (lf 44535388905489) (lf 44535388905489)) (node (lf 7449927759) (lf 1004384090159480844) (lf 7449927759) (lf 7449927759))) (node (node (lf 1237127) (lf 3375481) (lf 9002902910864219226148) (lf 1237127)) (node (lf 64325524299813) (lf 1008901980485435408) (lf 64325524299813) (lf 64325524299813)) (node (lf 103367511432038939215052822) (lf 1080983764853276716) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135043461982863572) (lf 14966997074) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 8117414157133615939724) (lf 1116999920441557020) (lf 11946098738) (lf 8117414157133615939724)) (node (lf 35738222026781) (lf 981870486713892892) (lf 35738222026781) (lf 35738222026781)) (node (lf 121510733455517) (lf 1135030259721961524) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672658419804) (lf 12348489736) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 872488965) (lf 3440927) (lf 891789697939456012) (lf 872488965)) (node (lf 2751766537) (lf 13086851136) (lf 13959364688) (lf 2751766537)) (node (lf 981897982089117834) (lf 7379535391378320605224) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66527500738633) (lf 9298122893429356281928) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13892968591) (lf 3211601) (lf 747687705076613156) (lf 13892968591)) (node (lf 3154485265) (lf 1117024662070427760) (lf 3154485265) (lf 3154485265)) (node (lf 131956429430990) (lf 1116992771199516716) (lf 131956429430990) (lf 131956429430990)) (node (lf 7584194665) (lf 14966489108) (lf 7584194665) (lf 7584194665))) (node (node (lf 1946378259) (lf 3441023) (lf 6936804525309719674918) (lf 1946378259)) (node (lf 135802102669479) (lf 102258876825616) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332425) (lf 954858784151830574) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577781975) (lf 1099000918718709842) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269911) (lf 4295327779) (lf 103366441533496) (lf 1269911)) (node (lf 68723570810909) (lf 7379535384781250838556) (lf 68723570810909) (lf 68723570810909)) (node (lf 778319) (lf 9150593966940080570422) (lf 778319) (lf 778319)) (node (lf 1139548161054703836) (lf 15838576648) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11208417415) (lf 3326251) (lf 6936714443421567451156) (lf 11208417415)) (node (lf 90068884532267570048622626) (lf 981894683016511560) (lf 15838576744) (lf 90068884532267570048622626)) (node (lf 61028331806791) (lf 9150485872852442087464) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846266603) (lf 981902372551442508) (lf 16846266603) (lf 16846266603))) (node (node (lf 3422773267) (lf 3318163) (lf 801730899531415588) (lf 3422773267)) (node (lf 7583637521) (lf 900812289282998288) (lf 7583637521) (lf 7583637521)) (node (lf 8929206034056095482002) (lf 136347495432236) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 1004418176631062564) (lf 7718199347) (lf 7718199347))) (node (node (lf 1286173) (lf 113262784528400) (lf 846770195413827626) (lf 1286173)) (node (lf 66524816023605) (lf 1008916274136809488) (lf 66524816023605) (lf 66524816023605)) (node (lf 138003542139091) (lf 9298239972726016966702) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445145505848) (lf 846758097832804360) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 15100813469) (lf 131954482479148) (lf 7674737348549831868472) (lf 15100813469)) (node (lf 4362575929) (lf 963856087936237596) (lf 4362575929) (lf 4362575929)) (node (lf 1013431976714698912) (lf 963880277192015936) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2023647) (lf 666609716570521612) (lf 2023647) (lf 2023647)))) (node (node (node (lf 9597722763) (lf 3359035) (lf 801722104512135188) (lf 9597722763)) (node (lf 33538124898341) (lf 954876383787122766) (lf 1098993765584797778) (lf 33538124898341)) (node (lf 8781650092566125297806) (lf 9298167911833444024360) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016824881924623630630988) (lf 8855419057754612645974) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10182836931262867980292) (lf 3309929) (lf 846766896878944292) (lf 10182836931262867980292)) (node (lf 33538930286643) (lf 117653515894800) (lf 33538930286643) (lf 33538930286643)) (node (lf 134705007206549) (lf 131948912148524) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727597867061) (lf 1062972119954849848) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 121506572230805) (lf 107212853116956) (lf 101167015591986) (lf 121506572230805)) (node (lf 94905178124558541550665754) (lf 1117024657037197328) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398229021) (lf 131948912050228) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980599019) (lf 801731996492808200) (lf 16980599019) (lf 16980599019))) (node (node (lf 125905424130181) (lf 13086851124) (lf 120958896275516) (lf 125905424130181)) (node (lf 127008023109831) (lf 819747494782402600) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892515) (lf 981901273039798336) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 765688909446594572) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 3227925) (lf 9002857861673805905932) (lf 1597573)) (node (lf 8486322021408760414342) (lf 900827140340645946) (lf 13288276038) (lf 8486322021408760414342)) (node (lf 13960290502) (lf 92363272126504) (lf 13960290502) (lf 13960290502)) (node (lf 7986815079) (lf 8265069196502723313736) (lf 7986815079) (lf 7986815079))) (node (node (lf 9463480452) (lf 3260747) (lf 134150351650836) (lf 9463480452)) (node (lf 91277957943849737030778894) (lf 1117010368419266646) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192777) (lf 109955995041836) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194319) (lf 14966423564) (lf 16175194319) (lf 16175194319))) (node (node (lf 12282159239) (lf 3539321) (lf 9002947946860493013028) (lf 12282159239)) (node (lf 93091568025198314593337380) (lf 100059182432272) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116066455) (lf 1135030259721961516) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 1564776) (lf 2023543) (lf 2023543))) (node (node (lf 270359) (lf 107213658521640) (lf 134152364916786) (lf 270359)) (node (lf 68723570860085) (lf 1134992876326191132) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218653) (lf 954863182198341686) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852565098911132447113276) (lf 1098979471933243400) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2483134469) (lf 3195173) (lf 8117477196528920117260) (lf 2483134469)) (node (lf 3825541129) (lf 119859854393408) (lf 14093582418) (lf 3825541129)) (node (lf 59928820162635) (lf 963862685005905960) (lf 59928820162635) (lf 59928820162635)) (node (lf 108807751488355205487820840) (lf 9298140907827865796680) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1140957193) (lf 3359063) (lf 7305676355290286866468) (lf 1140957193)) (node (lf 7583686697) (lf 783712100156669968) (lf 7583686697) (lf 7583686697)) (node (lf 50033618231379) (lf 981886979388424236) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991999184976) (lf 122605479329812) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 3959644179) (lf 107212852920336) (lf 7748479278952925855782) (lf 3959644179)) (node (lf 9076653869361651925158) (lf 113254932676624) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210438565960) (lf 1080959575597252654) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2039929) (lf 1099000919389798492) (lf 2039929) (lf 2039929))) (node (node (lf 1237135) (lf 109962102112300) (lf 846777891995222072) (lf 1237135)) (node (lf 12685099164) (lf 954848888547180572) (lf 12685099164) (lf 12685099164)) (node (lf 1827023) (lf 963872580610555962) (lf 1827023) (lf 1827023)) (node (lf 1139544861982818492) (lf 114356189265928) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 40133315338247) (lf 3162419) (lf 738671708655091732) (lf 40133315338247)) (node (lf 129205167055019) (lf 1135017070347386952) (lf 909835982286176326) (lf 129205167055019)) (node (lf 100949364644900102929465414) (lf 1008898681950797864) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943787) (lf 1117012562409111628) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013707411) (lf 3473761) (lf 9002812838871671652388) (lf 12013707411)) (node (lf 1466419) (lf 1080956277062172688) (lf 1466419) (lf 1466419)) (node (lf 48933972369429) (lf 954873077803057196) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662547) (lf 14966636582) (lf 16443662547) (lf 16443662547))) (node (node (lf 33537050976269) (lf 119859854393360) (lf 114360618450986) (lf 33537050976269)) (node (lf 12416639145) (lf 116553870311440) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029675162) (lf 1008906378532012084) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905708437688) (lf 747687700647411720) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 352291) (lf 95661806960675) (lf 7748569360841078079544) (lf 352291)) (node (lf 680003) (lf 1116978477548535836) (lf 680003) (lf 680003)) (node (lf 942181) (lf 1135017065582231616) (lf 942181) (lf 942181)) (node (lf 1827007) (lf 7674584201973245181964) (lf 1827007) (lf 1827007)))) (node (node (node (lf 11476787339) (lf 3522875) (lf 101165002326036) (lf 11476787339)) (node (lf 59927477723179) (lf 1008919577168183374) (lf 1099008059235991640) (lf 59927477723179)) (node (lf 44535523156041) (lf 819750793317302316) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091627) (lf 9298276037806919712880) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 83418980840616371454885892) (lf 3309933) (lf 111061680865316) (lf 83418980840616371454885892)) (node (lf 33538661834773) (lf 136347495268368) (lf 33538661834773) (lf 33538661834773)) (node (lf 134154714497172) (lf 981897974504865836) (lf 134154714497172) (lf 134154714497172)) (node (lf 112434528969722038816768052) (lf 1004418178241675324) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 103914654638229) (lf 107212853215260) (lf 9002839868166017318962) (lf 103914654638229)) (node (lf 103916399583387) (lf 756690504405811228) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555767837) (lf 963880277192015924) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846315707) (lf 1062940778772611080) (lf 16846315707) (lf 16846315707))) (node (node (lf 125355399856260) (lf 119859854393396) (lf 7453376421863937851452) (lf 125355399856260)) (node (lf 8486466154191170060422) (lf 92364077367336) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990851) (lf 981902372551442496) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 6936777489418304241676) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3375389) (lf 115458116829196) (lf 1597575)) (node (lf 22542605918217) (lf 963872585778118714) (lf 134153707094086) (lf 22542605918217)) (node (lf 1663051) (lf 954855485616848936) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 8043735289215570313288) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171471) (lf 3391821) (lf 990873288056700948) (lf 1171471)) (node (lf 131403384938639) (lf 1080983770423492698) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553901283135817486237712) (lf 131948911951916) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040911055) (lf 1004423672578670604) (lf 16040911055) (lf 16040911055))) (node (node (lf 12416458901) (lf 3391869) (lf 1098968476817227812) (lf 12416458901)) (node (lf 31339772796967) (lf 131948911951888) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553853078) (lf 95661807009838) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147447) (lf 15839518828) (lf 8121147447) (lf 8121147447))) (node (node (lf 778267) (lf 963877533915988008) (lf 9002947954557074407474) (lf 778267)) (node (lf 35738221977645) (lf 85766202359836) (lf 35738221977645) (lf 35738221977645)) (node (lf 9298167940976811344028) (lf 1116992771199598646) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139105067245757) (lf 1062952873400696840) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 11074183301) (lf 3326245) (lf 1062926485121859596) (lf 11074183301)) (node (lf 101166412513444) (lf 131948912074816) (lf 134154512400466) (lf 101166412513444)) (node (lf 59928551710733) (lf 1134999473396121640) (lf 59928551710733) (lf 59928551710733)) (node (lf 108807751488355205353373736) (lf 9298276015816687157320) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5435957257) (lf 3539287) (lf 8707628904894762926116) (lf 5435957257)) (node (lf 4362444841) (lf 954848888546885648) (lf 4362444841) (lf 4362444841)) (node (lf 133605092925651) (lf 109955995140140) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507124990160) (lf 1004393987374891044) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10537361547) (lf 107214061027344) (lf 7748542329347709157414) (lf 10537361547)) (node (lf 1515577) (lf 123151745286160) (lf 1515577) (lf 1515577)) (node (lf 67626206978123) (lf 7896107279136445759534) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528306077785) (lf 765688905285599240) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8191210140627507527822) (lf 119857706909740) (lf 111063023042616) (lf 8191210140627507527822)) (node (lf 16912982172) (lf 1134992876326354972) (lf 16912982172) (lf 16912982172)) (node (lf 106390194929471084095537232) (lf 1135009369000771642) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1007735) (lf 120953259130888) (lf 1007735) (lf 1007735)))) (node (node (node (lf 9740205152082650513412) (lf 3424565) (lf 8707610881700160389140) (lf 9740205152082650513412)) (node (lf 1053944579064422562) (lf 119859854393420) (lf 936859780147445834) (lf 1053944579064422562)) (node (lf 114912858300615) (lf 7896161319033439420456) (lf 114912858300615) (lf 114912858300615)) (node (lf 9224444023324234301610) (lf 1135030259721961548) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013756563) (lf 3162467) (lf 828752498369429540) (lf 12013756563)) (node (lf 92487031319405306755432466) (lf 3490021392) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672078421) (lf 1080973869248479276) (lf 64327672078421) (lf 64327672078421)) (node (lf 16846315731) (lf 1004406082942500914) (lf 16846315731) (lf 16846315731))) (node (node (lf 85835946946058649289785356) (lf 131954482479120) (lf 7748542331546732412970) (lf 85835946946058649289785356)) (node (lf 136351858475176) (lf 1008919572671741968) (lf 136351858475176) (lf 136351858475176)) (node (lf 53332555817045) (lf 954865381221548084) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056315) (lf 846766893925957640) (lf 2056315) (lf 2056315))) (node (node (lf 1400995) (lf 107214061273134) (lf 1098979471933505592) (lf 1400995)) (node (lf 1630279) (lf 9298113862040845713436) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 123151745384512) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 9002749775282748817420) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13624500363) (lf 3408193) (lf 7674692292762348781588) (lf 13624500363)) (node (lf 7315234853) (lf 1117005970372755534) (lf 7315234853) (lf 7315234853)) (node (lf 53331750412361) (lf 95662612267052) (lf 53331750412361) (lf 53331750412361)) (node (lf 131957302051044) (lf 122605478772744) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10537312389) (lf 3441009) (lf 120957285662756) (lf 10537312389)) (node (lf 64324987412501) (lf 837765192095219728) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106587207) (lf 981901273039798316) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641320661) (lf 1099000917242314812) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 121508719763613) (lf 927848736091652124) (lf 8117414167024857743410) (lf 121508719763613)) (node (lf 7010609527555859234970) (lf 819740897712635932) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718556749) (lf 119852807847988) (lf 68725718556749) (lf 68725718556749)) (node (lf 9298289549712696230074) (lf 846774590507466760) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 88859811084653856798556166) (lf 900827140072210486) (lf 9002920938456868274236) (lf 88859811084653856798556166)) (node (lf 44535120453641) (lf 981877083783659560) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315726437) (lf 1080983764853276736) (lf 7315726437) (lf 7315726437)) (node (lf 3227913) (lf 828739303156154380) (lf 3227913) (lf 3227913)))))))
set_option maxRecDepth 524288 in
private def p32144 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16d428c451b8b6a146a2e6c5b10b99156e2d9855a8aaf16cc2ab45558b6615522acc5b30ab14a2e1ed928a8b9716c42e545cf8b62173a9c9c3d927254e3e1ad938ea5eb183497a534d87ba4d3299dc1df26754eae307812aa55f16d495752d383c24b4a958c3cb25614ea634c86c0905b20b40d153a781b2034c99192f8a74b044c09148bd91b622f2432c91310c94e8e34c86bca74304441af81268427073409141f58422084c00785df03e9242e40d890aa73f012c9c88214a73b189c3ab539b83a204a29ccc6770cf217ea9cbc05308314e563ec829f037d4e4e029862907f14e4605580a700554e3e1e5872902220ce29c6c5a90fd6170a9c5c5930b994bc624892f0a7130b041618b40a70f4e1c26a84e321194e1e91b84dd211d4e163b885910f654e0e0e1838f0266058a9c0c4dd24714dfe26e923aa6fb1f94298857726d64dee0e288dd02c620a64438828a6f34de456382c715ad4de616282d118054dde09d876b096e15229bac77307014dce87d905109b643fa2e3c5a90b8d4dc6298852718cd4dbe34a86930bf50cd61e5811106694db646a8911922624429b5c5a9038a15dc2e153699be237e425b8dfea6cf425c92384d7247d4d963e287aea6c70f7427b53618b6a1cbc1f5851ea6bf4b5c31185faa6bb106420e845f07f14d6e1ed865d0bf54d562d8935487070f241c15359834a4d5e0d78120a6ab07442e6484f90f6213a9a9d2bb26a307340d7818ca69f0364266534d8b6616d426346238c4e188c3ec42dd83b20b72265c3dd01b2132a9a5c77307054d261ee84caa68f186402293458c76017c9a1c8ef1003233c400534182220cea1c2c3c907094cfe1e4877307094cf60a0818ea677197403f8262a6731f6c3778792854f0f3415341f783b6183c0fb5337a66e3f941369014a66f0a0c1348ff099730a0465c533585464cce350869d0bf514e627f8538a663075c03382528ba3129c2e8532f883a106423283f897832d1c5e0808719a54cb69218405242d4cae81190270876406a994c4430872489a993c7c50eb5398672a8e610ac6396a992c7dd0f254c8e089851ca6430f2436a86d9070d4c7e21e924aa63b06940d78122a637075c0368252a627076c9895319834a06bc09453178c1e1c3240dc8cf10354c5601e81f0a62700f40fb53118c161ea4386481d90f62072987c5e90bd61dfa616c62918594c360768162a61714c42e153098fc20f42966c60500664b32983c00710694c1604e87d8a6070f642db85b507f14c0627180f4a5ff01b412848579232215a97ed2fd0cd219ac72f52fd99da199c68b412b83b600fc0fa4127824e069c09552fb81c6133a191c3c506454be61ec804d015e0fe297bc32718594bd601e88a0a5e701d421752f1893a12145aa485192562142977c5a90b8a0584976c8d31043248441052eb822604a204ec76f0eda17ea04cc0990022027210ac1dd04294ba603a8430985b077461652e5a46a4b9491052e7826a152a972c43f203911be2db80af08dd4b8e03a8432a5c348d4223901ca5bf220c46cc8db11b14b7601d80d300554b6e3b5813b06dd4b661e4877b25af1a4c3ec52d58b6216542e652d38dc6038c17441938da617ec3928710832306440d28192a5a3180c0f543e58c3e011c1f252cf80ba1ff641b891b0ff91afe34c86bea59b074c187828903d94b2e01d8094a593006404a52c78076060c04e52c58ee61f62961c18701354b0611a81e8a57f1eb434052bd8462099c0f452bb839a049295cc09302d605d40df52b786ee06fa47ac90d11e94ad618786f98f121be2959c23103d14ac6399811b06714abe399811b0a394ab60e281a30b8620ac49588d0903320ec47d8818a557068c463892110594aa634c82a6a54f1dc42ab52a580e6024a951c5b10ba103561ed80d4a543047c94fc11d037d035632e807f0861034e06a80d3037d4a760ed823d03e111be351846e854b0f3415252958b6e1a8c23948eb83c24a5244ac8e90c75222e467888a9113246444a47ef8fde2222450c1db03e9211e48188a0800f24644234003800e000c32382509163044c0df47f38fe622c23f8c7f111d5210e48d88429133183492742a1879a0a823fbc7f711312166421891b1091210648c884090972164486884aa537076c0fb480d91ae1a16481880c8d031a142f08680a533043c086802a9b3f1dc40a18556985b014c10b471581ae0ba2387c7150bc61c3a613cc27069e0d041a68c2c984f309c6cf83431879309e1a28351184d36ee13f827d04ce3fc26dcd11d050a3f6265cc28504d6454265bcdb9073e0e2c65b8cb90abe32d26dcd2991b720e4c664855f199536e66dd855f1b714a666629297872636d294ac0d70db20ba2949c1a7035e063a948c1cd251b0444094528b827e050c21951bfa37e10fc8e55283835206c40c741e983a607a28bbc1dd0bd60b8c10c50c3a18645dc94190f305e24612861d0c3060a0bbc18090d6a5070bcc18490c493cb4a0c4f282b912bd45de94590c3a2ee0be418790c2a2ef438c17a9176a51743648b682fd23754a169459285251a4a3e708849d168d4a3624b84811c854a2e9458e5b16b61264709528ba50e4a2671c849316a14a1e245848f08ee2d7a942c48d092211ec70b528385760b4449f52818096013c0df527f86ae0444093527d8076041293dc1cb07a1) (ReplayFast.packedGroup 6 0x516e16c836ea8b3405c05b8fa0a8af035c17254558236147aa29c5c3270e1e4a9c4c7df271151469c385c4a89f4e44153455587ba0f6c2aa544d815e0a9aa25c72106455126237933b025d511e094812702064a629f9d3f3114d511641588aca887042c390935ca8834f640b24875904e21d2a1fc03b2549237e3f888dea877080c15182a10f9a50eaa1ec203054e50ee0db833aa74f12f4957412f815e4e9a074c0e9025d50e60e785d0a81f0f24a075437a70e170aa1ac62507ed50ce43d81350eca068c2818548a863023480a542fa53204a2a16c5e10be21c42a15c60f03e550a60f881f30022178413054278c1a4a6aa12c1652847209c4415421839a0622a0fc1a925450b86170802aa7ff04cc9ff413d827a04fc015541d8226147a9ffc39d27fd506e46388a4a833050499f54178f8a1ed2a0ac72b0fb1504e21094118d22116aa07c77707061b7636e87d8a81b00fc94d540b8c7650263f88836a80f220c46c85c6a80b073409454038afa1f7c2e254018f8e0e129ffc76706e14ff6329825e9fd709f47f548b18b6a22c29fdc79527f3242443f48919122235a9fbc0ff01f600aa9fac185024d4fce45d850ea7e304040934d71897a4c8a650c2a1054e1a741314b21964232841628d70a7df16242e653ed8ed610842a553eb814a11729f4c55d26a94f9e3be855a825f04bc0b153e5835206dc09053e387c24f86390810b0a1d4f7e0888338a7bb004c17453c78cce1f742c281350eca10843ca93c70a954f6e410882ca7b320a449353d782761dac1b853d5835206dc0915389a71217129e9c1cf0b2e173a9e8c1cf25454f3e30681f2a79b050c2ac53cb8d12116a9e4c62907ed4f1e43d8924a78b1ea427d53c3829a1df42ac53c186e2092c15253bf901e220a9dec59727614eee0738122a77304441af53b7a5be17129dac111024901d603a809aa767059497685c4a763073c2e653af90222332405c8a310154eb634c82a4a74f1a8c152539f914611729cac7650a914e360808122a717242448253898f2a4e1e48488d2a6ef213c41853678fea23429afc00d105d4d760d188e6a68f0f9c28f53418eca236a99ac6970d814c7e34c82a2a61721dc46e530990de0dba980c0e30dc60baa97fc00f00360412977c9090f314b9e3c986050f294b861e693a6a5af07749af52d1879a4e5295cc03b25714af61ed935ca55b16a495652b587964d0293dc3cd266924d6202934692670714977493183ba4e7a497d38726cd24b6018930092571f9498549298c124ad2490d2e12461247e2d8938a92370afc9c449198b564dda489c43f263d1dbe3b792d6921b0f0498449038c964bfa46dc5ab25cd233e0e992d09197180c95e424f83ae093a129c1d704a509460eb825088530f5421445c58b521712192c3c5064908060ea820083ff07540ff41fd83aa07f2190c3c506410db61e1836c852f0f1c14b41eb83a607aa0f3c1d303cd07b60e981ec85bf076416f4887878249ea1e8c3c107a1151e2d585468a9716ac2a5445b8b5e116a2a2c5ab0a8920ae443882a910b221c4424877910e21da435c88710d5204644388108347236c0d148b591b622d2413c8db104d22ae46d88aa90f7236c465480f91b6203a41fc87b107d200e43d880290b721ec42d400d919e0032404c8cf101122ce46788b28093240c024490192062402454c90311512246481889091c3244c470485f9226217a45dc91311752426490891e918f2484463489f9242227a438c92110e1238e49588e28feb24ac3fa48c59256231245bc92b116d228e49588a290df24ac43748619256218247dc8fb121121b647d886c90ab243442a4807921a201a460c91b118122be48d88ae9067246441947ed92321fb23e1c9310f85241e49a87c2920b24b43e148e792661f0a472c92f0f85238e49487c28da3241c36848e1920a1b422eec8e30bb9237e47085dc9067237c2ee483191ce1772417c8e50bb9068e41881a2905720cc0d147f9905e068a3fac82b034501263fc8048801b1fd400647ed8fda00321b5c3c306d50dbe1e1836e86e30f0c1b845498b561522286c5ad0a1914462d685108a1f16b428744598b5e116222bc5af08ad11762d7845c884f0f5421344bb87ae12ea2e1c5a90b8516fe2d485be8b8316a42e0537583964e329adc3c926e94a9e2d992a68ba316c42e853238b6a4c8a9a7c1df26b54d2e1e4934aa6370f749a752f78c524bda98ac1db26294bee325931aa5e70f6c97952e98dc64bea971c3db25c54b560e792d4a5b70f0c96d43e587b64ba21e9c3d307c94aa61e692a89b3f16446cf529d807e4a72151c3cd05450aa61e682a883e3076c0f841f383b607ca239c5b708e509760ef825c84c3077c130425f83be097a2a9c5b30aa510be1ed842e885b0f6c216471583c21c52236c5b708d911ae2db846a88e316dc238433787960cda19dc3cb06750cf61e5833c898f0f74263438787920e1a1c0c3c907010dfe1e4837e842f077410b421983ba0862131c1df04c50b960f082e485d3078417444cf87ba133a264c3dd099108460ee821087ef0f641fb45218b6a148228fc5b50a3d14762da851c86730f2c19c42ed83c20bb2173c1e105cd0bae0f082ea84cb077c13243f987b20fe21fac3d907e90fc61ec83f087e70f641f9443187b610c2219c3db086513361ee84cc8a33)) (q (ReplayFast.packedGroup 6 0x3c3c7838f130a7a244c3228e4f1ca63d6c29588971cae1fcc3ad835b097623ac7724ba791d63ba20aec60b2b3e13b404187c90b6216d40d681b50b66063c7888f0f1e0e3c4c779853d02ba2f845f28be70e0a2e9c5f483a31771567e3d49556ab3b16cc2db92f2ab3716c42da8e29090a38aaaccd36d0e9d565e45d87f8aa37177ca8d4ba39b022e8c2b28d7eab2b1e9c2d885b309de166a5f3c5b10b662f942958be6ab2753843d755918f56167aac7c6d905d556360738806ab171154229935cab131ef42e25587a7f21e42ac2c60f2625560e2da85b32ae556061b983b6aaff06ec0d68128aafb1f4c35e4807837606b409147ff900e1ffa482c76b120a5172abdc1cb0fd61d942b183a329824fe43c95503805e02dc13e950300c555e606c84ce8257183409555778b6a16ccaba534d8dae4d32abac0d9099155ce1ee92e8aae30c4c0f5556f8c1a5032ab6c5b30b6e55ae328842caad316c42d987ad0b35559e3ef8798aacb07740ed8240a793014c9e44bb98aba158c2ab8bb8925716a42ba86ed1256558e9b6874aaac30d5c19d550984765422a91c04703fd3d6e034843d2a453d36438836e9e973d3417e82ff1e953d367a683131eb5556625a855d2ab1557e187828703d955763d69556a9eb1824187828729ea07b2aadc7710aa555662a9853d087a391aaabc6530d055556329867eaaa7194421855518cba10caaa7c59b0b4a55360a1855aaa974abc1745549864e085aa37c61b28dd551e19382e8aa8b044c28d54938e66524aaa1c03700663d0aa9ec0d105ea0b7ca9e81ecaa5300eca948104aa83210c41b553f87925332a9ec857106954ee3fa887c8977034436784baaa731e9ca9bc60b0e2554d61c88c9490b7221448b483185be216c41855338a7a12eaa98c84103fd54be0098021012d54b600c8096aa57004ca94c02101291be626e86c90df1549e1e483cb28ad549614581e8aa4714f4213534380ba4d0c31c5521855e0b1469b4ed58c3218e2467c6d7269107d676a88cf03ea08f4a6553778c964ddc97d41f583ba0f2c1e681f4aa3f2b7c63a82b91929547610c800f2535546e2f48682a9f70f241e583cd04be53ec12e48cf919e3c5c3018ec6919f233c76a5519879a545e5f582b917e5544e2f4867aa9630b4415e8d2e9e0319441f248cf919e3b1a743c7411641233e467951329fe3c0478b8e87046a00cc20280452961544e1e495131d8e3b8ca8b82f51e425334778550b8dae03642769348919f233ca8595132a2f3b1ca88c2fd1dc5542ea7f8f011e2e3b1c78e86191d0e101411a80332a1607aa467c8cf2a215456022805eaa270f241e583cd05ce0b942f5801b043154461e483cb1e42539c77148cf919e3c5aa87c00f012d233e74388cf046a3b1a467d4ff1e023b1c202804500663c74a8283c9119e07a417d82f51d5a3bc41db828b03023a52a86c0452a01099632e807f04c9542e41b87f12a131abc31c492d8c8e20ca485c90b1259541e1e483cb29cd502e301940b119d54163fe805eaa071ff40f455018ff6017a70bcb49250e385c23e8b4ea9ff0f2c1e694fd8c52014c10c54fb8bd253e600c8218a9ef194497154f5907a202404854f388be0352a78c0e30dc60bb2a77cb43055e34e2a6bc3c9079a535aa76c3c9079a4ff237bc34901ea242c37b54eb8bfe53a63578672a9cf1b6417354e58c1a4c4aa71c38f1ac1538601f81f6a9bf0d7409454dd86ba1d6a93ec18324f9536e3d3870ea9b32e7c5ce83911751535e039825c85b70b6c41954d58fa21d6aa69c743164153460f686f7299f23ec41d54c5a98a0d7aa66c7a90771532e0dc81ab0251532636b931aa98f06e40d58122a98b1f443aa54c38c1e2282a60c3a31219356ea608d630722356aa60c397074636c2a5fc39102161c8416c834106462434430887ca97b077c0ee82a28dbb1b8436e54bb8e3e0b641a28320a9731d9c3ca54b7811207040b25411814a5042a5ac4af083952ce3e686bca8c3072405194610b8d52c602f87fd03d552be0a6877d0aad514e382875882631f7ca294085810a04c40b254ad82661d9c1b754ab8e620cf2a54c4ad2545529e0e484990b8d5296390810b0649437e4328872920b21c44824f93a70e1e627aecf5d047608bc86f4f5d9f2608c47ae54a38ece4e22a4dc86b11b94b7603981df25b94bf6a4d92fd1a25528638f8324a93f0a1413f8fdaa93b449413e9044a9374bf473a866d1cb55266a4c91e10e8649e2a4cc73f0e8a478aa3fc133073a1d9ca3f4fcf82b605747e754978e3a524448a88d9117a171c0cb850c9b7336e4a4ac27f04fa40faa49c11b0a41524638e874aa44f4cac4899226a91f038406e81bea91b063c99e813f04c5522e2bc857b0ae62f7aa44c6690cce33c2964c00f2591521e1e48141037d52160a083849bd72d0c2438dea88e31a8c0578470a897042ca2553d7871a09349eb50c3a8ae430aa41c0732903194c1305419876a5062a3fc86f06e12d2623c849309162d22a3ec14126952cb61a08b2ca8f74d2ca3cc6d90e214c3609a856b261951de4348322841b02ac10682a6a8eb03f4081802aa8e712f428e54718c161c32a37c04304015136351944ca8db0a840db833ca8d7196c131546982020632a33cb431c0a0b2466754658eca1e52a31c87502c5518622d945f9152235aa2ec2d925b5) (ReplayFast.packedGroup 6 0x38ce2958e329d173d947c382f51f3539ee16c83189cef197403f8591086539d636082430d2a086234dc69b0bf539ce05184890d1211722a8c07d0aa210ca737c07304c539863e387ae9c9f04b40d893c09c7304d471c4e3d838a058a71cc1c502c938de16382d115e538ce3f294909c6308f49e74be386260bfc7604be18b6a16cc2bd85651c9d2f3e2d885b50b662f3c5f0856117c538663d483be9c1f032ca994c6198be14ac63049358dae133a33ac9110e9512a60dd81ad27763c4422a86750fa616d42d9809108a2201c2858e971d9212a478f8f0f09fe24d42778f132b3a3c1c29e86bd0d5e39ba49ac6031e22115433a83df0b6216d47448419046a00cc7148e1d0a6224d2704c6d90e192286307823d114133de1ef8418913716d42db889a98d700cc301950904fe23c441f8ea698cb4c1c97d4bc5876a1eca22ac5b50b6e11525e1c181259529a638283be925b00e407a484f8e0a16823fbc1830b391fce01995048f1b01cc04b478b854e520a3c3c5f10e77178c34146ad83ae09a414889028a1711442858ec88c6f01cc130450b900e142caca8f128a17201c04885b31d2e53dc31b850b1e0d18de2548f0e8a1714f4228850b0c6e3c6c2d885b50b6616dc20c9393048608c46328c6b1e2214ac30185bb1d123b5c11880330fed18de2d885b50b66387c7188e271c1e15e47888e370a561c1471a450b89a63c42254c4ed2aed114675784258c6e53942128637030616c42d9859d084a2fa478784250c6e1144781850b0b6a16dc254450b830600f420c93130136177c00c930289530fc42ef931288a31f3c21284ef0eaa18dc0c1855d1e361f4c1ef84190cea1e1c28584ff1e663cc425486bb1e561144356873b1c7912a63e985b10b6e1af425444519e6239ec78d87d30b6216cc2db86bb1e561ab45e28e191c7238cc09a845125591e1e04887d30b6216d42d985b71c5a2f0c70a8e271c521f9409a893308ea1aecacd467588023c4231bc0911d2d17760eb85ff125910963e484250bba564c2ee8425012218dc3c38675007e07dc3c5878c8f0f3a7c750878729c23a8a3c6cf3d1e6e1e3477f478b8fe61e1c3c58ea10cea3bf23f9ce9f1e6a1e2477d867583020efa337c2e9070d18de2ee84250fa61af401f8f1b0f9e07dc31b87570cde1abc79e8eef0e8234741638e088cdf19bc2d885b31ce619d473a466f9e6a3cdc77686af0e8239da31bd29d281a17842f187f31e2606f43e982a70b6216cc2db842d0c6e19bc97e86af0ceb1584730466f9e5214f479646379a2239cc1588d4a8bbb10940488f1b0f9216d42d985b71d1e213c75d8eb90bfe18dc75e87af0f0e4bcc75983d50c8a10ec5348a6b1cb214f475a92e91d521b2c2ee88f50cdd18de04895851d1d1096048956f29ca3a3a209c8df0c6d0576274934c81230244ab680910fa61af42d885b30b6e10bc21680190bd24c0c25787d30d7a16c42db8413250a3c22048c15d100e024421286751e3d23de2d885b31d9519d678d81d30c0600dc13e8e8b1e0e10fc322806917d219d42778ebe884b3c6c47b8be90b6216ccaca95690b3a053c745883504fa00dc30181d30b6616dc7838f0f0b763c8c77983d500d21b2441994f5084a108c67b48f79e36180c27788f70d4e08c474588370fe23c442dd8f230e7e18da745c0370c0609f495948f7806e180c2d885b70b763c8c788827d04621cfc0f488370fe218ec1fd840709523c22048c091005e3a22048c09111ee3c7a556c7ad0b4123de403956f1d910246403815d1e361f4c33086bd155a0244404c4ef1e450246745843f0c8a01a42ff85b10b660a14a7488f710120242745cbe90b6a16cc79286af1d1602dc75840918122053c2ce4ecb830a1672556cecb050a2ab2765c6451e0d2ab678387cf0dce057440387550fa6198435e8f1b17d20f5421f85ff1e1e16ec78886c90e7e53a435788f3155a20ca75fc3d5106a3c3c79185bb0d9220ca33ac5b10b6620f441c880911ea024433a814f0f02167a75bc61b008608ac0ff4eb196c62dac25b8b689d4f180c9604e79830a16c42d984ef2b21386e329826297d313acabb489b9d7e4e4c765466f8d5e19ba44bc7ab0e25213e2da85b70c36186475393931d61192e5eb85651cb916f6a22845a8b7716d42db861b0c32115676b93931e050576789815d08aa3c1a2a0c5410a7e4d7222acf1b1e463c4439f8e790f9e1d542d885b50b4e16cc2db8e89005e10343258ed727263c0c20c8e1b1c7638d4716845508a616f42dd85410a7e141c282935c8c973c442068f230e7e180430d864a8fef010c9a247f38b6a16ccabc464b808608ac9a2415d82ba192c78987f31e0d12ee2d885b30ad612ea3f9c43d269a020c3e485b1035a06d42d98f0f0a7a556472985750aee39645e8818f0f523c7c67594e105163b22325d34d010606b40da85b31d723acc0c58eb50a7a192c5ed84d31d6d192e7598eb9269a3ad429e843d0f9255642d885b3097715dc729415d9d5e13b40ae8edb0c963c7c13c864709762f9c1b09331109a3c3c7838f130fee3d6a25dc64709da13447898f071e1e14f47ad88970fe612ec772464b9e261344276815d1db63c1c3258f0f0a7a3d6c44d8897109e1fcc25d8ee517ce0d84998956f04e23b225f3c6d91773035c175415d89da13442d885b50f9e16cc0ae8f1f1e22))) (q (q (ReplayFast.packedGroup 6 0xa0c35785e10f8e1f343d8875705c2527487990d9216601cc3a0823904c231c414d824085c31f343ab826d05060a14357833b03de316417082ad1856091c14d914a985735346a78e871a410b862f285e11c0a35bc6158345202e454c6ce80731cde4f7c08b82e098b30cec1368283050a17847fd914700e6450c1304c2b9c0e38143778d6e86771f343ab826d05061abc62c8239187631c41a487411856454c08894450675316613682830d5e451ca22912f044e31627cac6af1f2a183c87090daa32b327c8c1c3a31a35438630782390492300a843caf50572322a7cac6af199a1f1c3e687b10eae346c68c8f95079e1e24a4f90e29f2b1abc64f8e878dde0d3c8dd46658cca183c88146658cca104c3e687571d0e43c4870912904d208e41e78741217e30f4702824105364652743c7cd0eae1f1c3d88f9504d2421c6c882c705623a1c8b5d13122870a6c12351319a3e0eb469d4e87a29245ac1828e86a10f3e5413487c70f62421ca648239226251148a450878f8e1ec416382c322853e563e687570bca178c3e3920f23721d0411c8f9503de2c84179830b2306421c06b8bb905d2045c0158149070a09548ca8e05055a35328cac2c7056234e27cacc71058e30f2332c4130f9a199487890e1079e1d6c88e8745199d19963e6860f0eae19948ca949f048e1f1c3d88f4f1f2a0aeca9283a328a954963e38ca318ea0ea414d948516f93e563e387b1192a33446678c738dde494a332c7cd0c1e1d5c3e387b10cca31cc7ca913117e630141e7946fa9324772a2ac3a1191e2e5c14d94849e9f3d3c65ed45507460e2c65e545599620e5c6685195a41e46e43a08d19199e2c8415d8341191a32bc10192b4a263089c11c91309f2b183c3e687570cca1f1c3d89445070a51bc11c823b1f2931cea2a8c730c660b346674c7397e6301c1c88bf08ccb483c8dc874104723012209c5e118e64654209828304da1994a4e9533216519966399195082607bc3328283050a3d7c804466584da0a0c14285e1229639bc80444138d5e104ca8486648dd743dc21f8fd48ccb3dfc87244138d5e27244e68cef043617f43e3860f047a527c3d88c9f1a3619948fa91330dd61bbc30d8412a32b31cc2f091952a4a183c878949d04d242fca99c07304c20a6c1215525a32a31cc30881ef2a4a3d7c8f995298502409aa92c5e123e60a04134915b1cde409a8cad19518e5542612194138bc617842ef87c728260c9c174801b028a086414d8384a32b46548815505830654a27bfcc9f1efe32ea8cac60f23e6527c2f190ab24a60be41889195212a0d5c38a513d8de61bc468e50ab95be0b4464a4f5f8f8e1e347af505f81b60ba27afc385290a052404d4f4f994654d46494c7398e63d3c3578f71044e08ec7af828304da42aca2290b29ebf3d7c64f8f7f197652b48564f7f871633327b8cc03050643927a7d10318e71f1c30787b120be1abc639828329ea346ca2a82270f1252b489e4c73a0be1abc3e3860f0f623d3c1428c59044e08ec7b89445262a4cda62ccc590cda31ca7a7c6af1806089c11d9133292e183ca5693ed193e3e847a782ff1efd540e23083e4a0bf1f1c30787b120be47cca7bd4f705863642a7bcd91058e450e61f83ad182d417e3e3860f0f62525c8f994f5044e53dca2a94ad2286417c1888c9ea9ef47cc3e3860f0f6253d416686330f9a1d5466754f5980e2fb41d18bf2a8df301ca7a8bf1028251baa7ac39117e553a615e8ac6a99331cc1d38c3aa95b178c2f087c7288a504c1c2832701be0ba26c8cd91075a0e9c6b74d919b220e7c703549f8f8e183c3d89461a8c2346aa4ed49d05060a047ee549d9fa60a1487854458bc2177ca225497807e07c2a37cc0716e60ea45f95461993e0e8c66654559a3632ec1c88ccca88b0a6c10a801904c1504e3e3838107060a6ca01c07b04c14fb62f185df064e552400d82eca7831b3ca9e537787aa4dda9dfc52b292d4d363e386c0a68b08bca8146f986221be2495c7db12554cc62ff9508a60f121ca305303a93e527271cc5651c714bf601b95249c1f136c70752c587924b12974c0a528253d6e09d93ec841309e47ad4117822e0822753c0331d4d12ee2c084baa58308aca3752b382225582956c39d29594a760e29402a50f0744975490383ae240a443c7eb110d10960738424a42713b4a644d9f8b66367a8d5c47d0146071c48693bf0181429e1dc909b877e05041c34f5d802a005c9b7422d9eba08b411c8f689eb7019c32382509e6f15342194f35830a0412069c0d302093cc63999454925714c44954f258b1e3c92796c71f06453cae039806f05493ca62e2945f08b93c9625e8efd8286155a77dc1cd27193bbe3e687c70dca4dba776c05107e53b5e24c849708fe2d82765c62107e904663ea87cd0b6a046428f8ec1809a06fa75fd28716aa2d642418e4296ab126423f8b549d773aec24c849709162d6a75dcebb16da12345ac4ebb8936123c72d420984120cea75cc2371eb90ffe16482d1197d0ff675c83fd080a0ffa1feceb91f4e0ff47d64eb99f460ffc205921287ff0ffc9194eb38c3607fa758ceb105f60c4c8cf4eb1a13a0bf48334eaf9d5e0bf417d909a9d5f4194189919c9d473a8c8d5831320dd3a8e17e82fb214d0ffe20583ff24353a863119281042d3a7e36e82ea9d1f07741ec86290139) (ReplayFast.packedGroup 6 0x53de01d8122a9d343f47b0840321e953260e592d0a95b1194a4fc05307e95276038817101354fb6256911383a24a8a886cf950d460cec1218205221a4fb435986af222612bca44c35d28ab4d54a22c5e50bbe184499787ab02260efc77d870ea7db44347ca833b0486081435185e50bbe1f3489286b5222a12bc1ae9355228e447439f91290f564cbc38791e189d24c8a886cf950676090c10286a31d96411c21386b30d5e12b48894427a24a109c7b5504787fe2b9a7afc6af22253d1ea0e8cc68ed32fe43b48bf4912322442e348ff8fc623fa6c8c37700f6328244cc37704c51da61f08bfc884f101488640bb9132109c30787cd199a327c05d87571a320d3c8e440bb9132088c2138c9f0c1e3a1c68c8c5906ae32b438f876901762bd23b4cccd1a320cfc64f838915ea1f9c34382b9038e322c1e886a31102220c67d89111156028c3a4845d0ed20f7c20c8d131b22337a05dc0bb017e3f147af8f469f2f411c05b8fc48ed31f1c3b448999132109c30787cd0eae451c8558f9723920cec95989cc9f2f42ac7ca87cd0eae451c19d8203239227361a2834f1949226621388991f5927260e28d909133088c3078899084e0cec11e81ef139242ac19f86b10d660e244e682d106ae2b8438f8f970386072c55a8af3277a30ac3338ae89f2f0b443e383d11102220c48888d90e921bc4377916b18561ebc2ae85930b8a2bca4e6cf950e6e17843e38ae5016e0d5c7cb85e50bc627348f081230e2a060496583b7254a01c41c351e1836e4a64897c07305413e5e8979046939b06a40bd92a50541272630789c88a1f0f8428749c98f9a1d548a344279132183c11183890f9a1abc21387571a32316464f91e1139a1abc8f089c91f2d273612386af0bfa33344768af493931cfc8e248ed8fce0f0435789c9139a1a1c15c81c719160f443518203110621f467d8cad115616bc38f88ed11c51da637886ef1a06482c68d4427844622649f686af0c1e33341708d1906ae32b438f84268c87072c29a92d0884f1f9c1e086af193e0cfc4e489cd071217f43438af50572071c64583d10d462204441887d19f6244440788ab0b5e238ca2288ed084e02ec7a144278c86028c060845b08ba10fc03486190ce623cc44488330ed2109a476c64301461abc05f845d0c32101499888e911da20cc47a87610ce1511657a8c8b0d4633ec051860f0d0e3d7ca2a874b017e1034a2254558c1e3d7c7d8544588ba33dc66f54078c6e45729f6c6af18b3300c66682cb15e9226662c8898a3c30d3c6664f5f8f8e1bbc7af8d1aa2d72bb41688cc498b331648f0860f0f9a1d5c8b58d18a3c331648f08222a5bf4dd496f8886a5a31faca038886a4c302ec05f8f48a3c333347438d1915ea183c64f833f07121f1c0e387e707a2220c46c91e124a61cfc37786f10b8e346c6818d132417164c3d751e1817e3eba8d4c3e524c1024e3e38092a32b1a8c257516ba93247148b4c74124ed451e667914385a22bda8a0c17b0131024e101829b214a1ebc0c38093076e0084038866ea14b0a6c3e387d30f9a0ee41df814102f642949684f719936341c3778d0498b3183c2f08c591d0e1ad43e38f950d46494c89782d115be2bdc37786f118562bb43d785930b1a3dc4574512f9f2a1a8c3e38c95199e1bbc3788c2b198a1ebc2c9858d19823dc621684af25c931661118e870c1e3dc48708c5915be1bbc57b4c5985a23164a3350e18c1e494a852d05f070d3e567ca82bd05762b927cacc7b05a22b727b8c7c718563d7e3d78f3b830e026279ccf3905a22b7c3798aec9e7332543798cc49d0f183c170c7cd0ea908e6a748bea844708e417082229b2314d4690d5990b8d31c610192b285c30b8430791008e731ce457442e18f8e1ec41708d21050631c468d8789224d31c63e387b105c234841418c71224d353e38f874e9a9b43fc21d90f69a430b848724c3b858a0b0461d473985a23302332c48719f50cee19d8ae5059a2b1a19dc2cf05a22fca170c7c70f620cec0f782e1050609b48a782850cca404a170c7c70f620b8439c949e98e31e2461547398e7230aa61ad36d0b8d30ae668878585a22be239cc2e10cce33041688c2a85c348343e682e11a36327c37787551a310b8617082d115f248343e6866719321bbc3aa94888ccb17847af8e6e86770cec1428283262a404a19dc33b23e253d4166919486773334170ccd10cce3302111c2392416199417087c70f6249e48f08305079e088c64a8d9104d20ac48b59168844747841e787cd0eae49e479c8f3b0f8e1ec42f0868718e20a04134904522d201cca22826122821a8c1118c35187e30f461d87850f061ce461987c308f60cea638d1e1079e1f343ab8ccf293249ca332c60f22490b8611c920b05c2199488148ff8e3e1adc3a7891111fd31663778c948ccb1f1c3d892790cca364416382c9168a0eb458c46658bc6527c33282d115f230ae1d18ade920331d41d18c8e8ccb334464a831105f21bbc85291a9199e0d6438a42e18f8e1ec411c920b29ee0b82209c2c705920b0c56642e18472482c17091028677240435b42e18f8e1ec4a4b9279214a0c4464f94f5059a0b848a082251f850b86a2294ad22d24fb46588363235108e62f084130cca1abc7ca828304da0b84307949d21b242cc039823904c20a6c1208f7085c319942098f9504da)) (q (ReplayFast.packedGroup 6 0x333415c8c8b0d4633ec0518cad038e0cfc1fd85e10bfa1a1c5888475013212bc1f2836703d200cc01c8f5303064d521b3c5af078220d441b80070fe2240c932845b0c7218fc45388ad1152176430b87e710ca22143e1824f06420d9c1e84b1199f62c4423e8cee8d6b39cc357821b1f2a0a3c35181e304860a6c35a82030492178c3e38099095e0d749aa90ab1e76060c0b985970b2a0e1438782e71d4539ce10d8f95051e1a8c0f1824305361ad412487c7013212bc1ae935521563cec0b985970b2a0e146158cbd0e1e3ce490746b59f6e1ad458891648d6b1ad47398fc29f6f17842fe86b30d5e3edc8b1803303d220d4003890307ca497a588c5e11f7249ac01988cb106a001c48191a88903024c823848104fe3a1c35184ad1d0e1a8c61d8b11246912068238e871876024c13f82c705921a8c59b84812a4712b491a480d901a030230fc61f2a45411e19d809303c6411c6668af50572322c1248af519be1a8c25686a319f6120c64f835d1a320d5c65685e32a7a090ca098cbb05ce3dfc16c917aa08f3e5435184ad0676411c0495577830e398271bce371995411e0f190468937126c2408aeaaab332941688ae0a08f3e54351904704860814a44cecb07f951560e1930387522432976c8c710fd3e36a4784cc9eab3ebc90e840324893d2e0f18f4b1eaa0bec7c643bd877a15620b3c167032a05a262cc325294a11740838c591a154b86076937ca41709fc13e9026a29302245fb4c5987be147a601c7d50fa60604965811d014e01c40df42c38afa4a74976816884730b0c11c8c0315ea0ad4645433b92360cec62c512f8fa61f349aa81d102464b84275927ca24b4e4c97c82a0a22b0fd405582a088272c941a28b1884470b1c1648b3881770b1c1648b428127104c05d80930446246c12387cd0492183c3ab8e8704060a6c88a95211fc6449416283411655449670283451b393f8e7f1900504d6452288ace870d460b1c1648b2516322d0c1a290870dde1bc45a28b3918e612ba843d007050a478a7f1c28504da3f8a111c7cd12363a1c123829b217a183c3ab841d210d024e20980bb0446445412385e30492183c01e80931d0f3a1c16382c905622c02843cc3b07fa014c76586a31d0e0b1c16482b1210d445648d80baa21f013c10b50bdaaee44ba829d10f20a60bfc8644ed7a76212ba61dced7058e0b245994ad7a2060a147ea42c395ae0b2415882c31591246e61d891b2ab135366a691029eb3014c10a4f579eae089c7b44669809e4492209c669044602ec7ac93030486104c74386a3040a0a6c85e948916a23b2c85b50bd817619a411193030486104c74386a3095e3a1c35185e1256e44527acc669044602ec9818243058a104c2ef8e87040a0a6c7ac80bf016e482c85e95931bc2515410185e30f9a1d5438190a51c0e19b47ee5593a32a3a1a85ed0bd1ba54c0e2098c3aa23b447413690ba88273d7c209824305620b241638b0105364c0c8ca95919e764ec404c5579a2361abc88e50bda95a42de7ac842704da42f420290b6a6074c0c357912fa17e09ac7ee4f6b814e44ba7accf6b04da3d62abbc28504da3f427b6cf4b1ed9445688a920b050a0a6c31b8fd6a56f4adca92cb6116da11e45ad52b7858a37a42438e00a417445413690b896232c445b0847716b534de1e8885b0e9d2c4616284831bd119a669b8669044602ec2f085df256e549425086a5083230ec11e81ef162131ce3e3920a96232c442f285df0faa1f340e88c73264622c49d280d9272140d62109034aa4b4adc69b841908ca12baa2fc6ef2ac6171a95bc41d1a6d364638f892a981f0b147008de91c0a072405184870fca1174a2f85c6962306c46c882a0877b05340a183bc95af303c56b82ab1621303e15782c1181d34de69b8669044602ec61d8e87047a1a8c76b92b7221954866b7939f858a2c7a95bc5df03a2549276bcb51058a374a69bc2230176183c3348d3709621a8c743d52116820ab45884d3787120cfc1708d3716a22db45a08b6f03960ab429a8b1125a21a8c76b4d378d0e0b141578e051ba6380469b87e50a6a0ff424c86a3294e0f7c6f488d101464e7a61dcc3b12362b5a639c6a30faa1f4c1fc92f900324ada334c0bb1d0e0b24163860f18e62c645a1866926aa2d142c98b35167219acab4c6f124a531ce05d956905620b241638b010d4652d2334c66918e554963519524aad33a1c05d82b105920b1c30790878bc21f1c58c8b0116862ccc3518631166e421c2408b450f5e55a42c48597085a2cd4256809925c955a65998b43166e120431884b124d619ac59a555985920b1c566510d895a0ff2843c6690dde49e205dc0bb221a421caac55618f9a1d6aaacc24918b154ce3ed86ef0e95421e11180bb221a3334a99835d1a32421ca9ec357195a090c0fc8ccd067e1f1c14d953d038e2bd2a9ec71f199a1f9c64f838907a222044418865104e0c84a5d82d719760e1c0a0814d077e2e4c687930d1a061c24308553398b2443605d910d2a6554d64e68caf0682333aa99c249067539ce05f8aeb08f62ba215bc7e30c22106437383df0e9239cc4558914847308e415b82cf15b94ade0288ca1256e0a82a92cecb07e20064055811919420ddc150488b90b207fa422c84511160f4a892c32d042d3d7e89286b31ebd449689286b52229443605d910d0445) (q (ReplayFast.packedGroup 6 0x11dc676535f89164d7aa09d4ad0485335666e8cd508f2334a9f9d5630b7d4dee63a82b317d94d7e23f8ce4a15f08ec112822f215d4bf63788afaa17b0ff4a4f82429b7736ec85e4c738e1231ca8ffd1ff16094bbe59b8479166949ae59f82ad161d49962c893cca4c3330415c8c7ea4bf330c15c8c80a46b323c15c8cd09913332c15c8c88a3ff2c1c23c8b0ea37f2bac574847915e546ae38f85ab1209203e38f890482d312ac36140858392028c04583ab0af63ca42e288d311ae2084342808502d20302405c08b010e2e6a3b1c7e5075a19b437785790f3103ae0448b8481d3121c2498ce480af02240e080a10fb61bbc02b874b0e921004206845d1016030202bc585011207042d780a1078e24544878827101e22ac47180e9010a059c060845d0ec21d8c075805707c64d7a8d4c60f2a1105a6022816901d203ac3f6950ca2cb302c5649163a2c60afc1558b00a2c72b941598adc9593302c5638ac9055a2b32605cc0b05820b2c15a8c7a9817545c16282af1815458608d833ca2af1c0c3aa514fa02e09f487950c1a86e559a852cab5056a2dea829c7e50dde3e4a823c8450d6a10147a55041821614327c9c57d253a0ebc7c950399ed63282818c4af1d6124161e289049fdf4dec2e248ed893a23b27b6d0c104d63f7a751c66515e923b62428aea908b3a8c4768845224d3ac6758911720aa0bfc8654f4b9e963db27c5c9092acd23fe31888fe908b0bfc18990d28c3f211430f4f699ed20bf47c54fe986b61d5a7e1c7df0aea170a7dcd3f308b93ede2be83a925bd3df613e90409eef4ef43404f539d0e3e527a4c11509993cfe2c090229e730d743ab400380060cea14fd101045e3eb2127c00f07e9000e24080030c1a090c1278205053e1a8c2f285e30bbe1f543e987cd296a1a040e89355123e4cbc2c48f8d26453abe59582c51b3939ce1cf94c898d715ec6354c8b8fd631ae9db8886849f1204001860d048608143518ecb049e443461d4c598fd2171a481c7e90b7d23b675190588d6b3abc829424f8902000c30587cd0d6a1d5457a8ccd038e1a8c67d80a30c1a090c1018cad040a07e4124833f0d0e1f3468c87e70e3e23b423a824f07a22204441886511563162476c6a3083a522466f46b58006182c3e687550902000c30682430d462c44102860b0bc2451c35a82d111da12bc340873903a24d5448f90ab0b12165c3d68aed085a2bc455a86f108420e848ff48ed85a21a8c20e948915cd1ad68a384810006183412186a31622081430585e115ca1ad425786810e7207449aa891f215616242cb916b085a332404c8b830de2108404490388d9b16242ac46b58d461074a4483fe8d631bc43a546498742532230bd32d1f5512067438f950cc50da61d58bbc8007179c00143679a0e15e467342d3a5de21fa15bd1bf1ff9093e1c494131efd024e1d092de80070cec04983670006078c6dd824305363a1a001c09306760d9c15b8af500061a8c32440038bfa024c19d821b06ce0adc24083fb15ea078c12181f904920cfc2f085df0d4a33ec14d8203195a093c147800325fa02dc41a800704123dea001c09306760d9c15b85fd03c61204124824303f217842ef86a5051e080c666821b07f62bd419f8cfb053632b412780031e7e3fbc7538c6b107220dc2ec88f50fe219c431f878128c223b2127c0a3051e1a1c31681e9106a20e441b800710aa1fc41699261049e02dc7e186b50c72019c2ec8250849f0f142d78ff1208a240c31c863f08b6176430b87e7114e22a412788650f860da4190466395ea192664582b91999184679f8fe9080a3fba2e7c63115ed126ea988834856f482c0f18f95093609241218203040a1ce42e786b10d5e199c61595591f2a07e419f86a31622184437387032156451c38f841d0e9212bc487935510c2511415b94bb28262b8a316c033006e3d222e7cf950d462c4410d849b03c6090c14d873908f6080caac81f904920fec0e985fd2a8607a441a883d1002173c0318fae8b9f3e5435186870b9e1ad405b8ff08b9f0b444d98b110146001c1e2833f0b5e3e5414785fd1206116c45388a31152219447e835d228e1f8c38f86b70f860c8431686490d9a20ca24dcf950d460a3c10d85e10bfa126caa181e9106a001c73984ad0e72198c97280d50862019405382510b9e0a8276bc2d115d139ce7ca86a30936548a588ccc305a22baa47cd0451e92101481846b59efa0a6c7bb45cf8536455a24dc49b19aa122457343678d6a0d9c74386a30126099c13f827b0676078c121829b22a2026479d817b1dae45942e792b68d6b0d9c049833b05923a1c35182c7166e099c13f827b03c617843e382430536454404c83e5166a3cec0b891610842156459e436786761204041821b0126078c2fe824904860cfc0fc86b5199a2bd415c8c8b0d460a6c1018cfb06ce000c20e8099095e33bc47c88370fe23dec1fd93bd0486333415c8c8b04060a6c124833f0436178c2fe9461214a453c476863e91f32c449de8d1a8007322c3518cfb03c63334124833f07f6086c2fe864711f219cc3388b11106a20f400388010006093c12883910012017c8d54b1183ce2c440f448f991e623e4003883f000607a2588c033074646aa1b3caf5199a0ae464586a319f617841b38f7d017e459404c84af19de0f948b084212762162c687436795ea) (ReplayFast.packedGroup 6 0x1f34a2282aa8e37000c34c88df0e36237c47082ad058a05a400186990f9a2b244808b1291c3237c0b480030d321f3456488e1055e53745a148e18f9a537469c48df82d2000c34c87cd11be238410d82b326be31fc63a890522ae323a482c1cb0fd615e49db834d298124061ae87570c1e0922470c8df02d2000c34c87cd1592238415c94dd15ed23863e694dd1919237e0b480030d32333c4288c0b15c921463e694dc901f03a416282ad23fd1c6e16091628dd311fc69443e59986121c57241698dd20f9415682c502d2000c34c8afa8dd30f940b480030d32347c1578b18884715e466043e582d2000c64a83e505722b7a1f2c69918e905a6001869902d2086c605916287c71f9437783ad0e3215742ba857d0ac615e46ee8bb51bb23c9477e871b1bb505a61f285b900061a5c34c8ac907c60abc1568b370dd22ccc23f842302d22d123b1c8d9115616fc9b594110abe2aec20f92651679108e15782ad166e1f1c2118b348ec302c40df471b896a4efa38cc6ef0fca559a374c2af00061a5c1568b37014a1f943e38687166a4bbc2118b450cf21ba459c85310de215cc2df88d110a21c6419f8249048e183c0fc925304da0a5a38cc5310c861c7c4078b248dd31f1c343870908321ebc1ef855d0b323ca40e28aba8c871f94378857327e5108e3f2866d0af21d8c82989251576236445585bf25d214c42958b3d16723c9459d43e380061a6456483e50b721a5c2118cd5000616e434b81690fca1cdc00186970bfa1a1c3e68643067e0d3ca9a8cc315ca334465f89af25664f7c08b80a503921bbc29a81f905ae3b2c98385c711aa234442888a3052e4fac1f183e1198e524c25a930106c24ddc3b0871911c1190e00186970bfa1ba415c8ae715f20e8c32146e98fca1a1c3e68cc315ca334465f89af014a07243778535260e171c46a88d112222144451874b1c664fac38f87190e36331c1ef8ca529260d5c95993df260207e41b09377052d108e001869915920f943f286970f8e1a1c07489010cf2108c19f834f0492330c572860f014a07243d7855d2b31108e001869701d2240433c869915920f943f287c708460ae45748c6b156a1ba4124860f0f624fd43d746e98fca16a43438357190e2b84571871f07162414a648af10a6214ac6cf8aed097a2bba211c0030d322b2434b80e9120219e41fd83e50d4e17f43438cc119862b944d789b3014a07243748423101e3292374c7e50f8e1a1c3e685310a56331466387090226147c3d783df0aba3ca2211c71f03921f9498385c70846235446889111146353c3a593eb1daa186437488de81d316e4074490180060f943f286970d0e24041a78cc119862b946688579014a0724acc490180060f943f2869712020ae40e58ae915f215e41d193b7121924063f286870f9a33046618ae519a215e405281c90dde3ca42e283df11aa24447198f46901f0d5c8e243e5920216e400186970d322b241f28aff101e05a633c8168969334a41628b0295ff2d245aa8d3c901f1f943e386870f9a3f8c407834f068a34b45808d291a4a028c29a94a7022e234476588a308ba0f847988d30901f1f9457f82c5101e44c469d8d290dde14d4a5388d5237e24442ba85631c6634bc7dc8d329fc71f9419f835715fe0b1469d8d291a4a1bbc29a94a70e3e558a57fcb1516022c0c29a9460901f1f9416291311a7634a45cc86ef0a6a529c2be91be87cb000c34c8ac912021f9434b85e10f8e1a1c1fd91a90cf21b0c23a83e50492183c3d887af1e76203c1a7834516023494ace8111030a4aea407d59f1fc60ed412f43e580061a645648901235219e4361847507f61f942d486970bc21a1c19f83572b3e321c12f83e52b420b141cf8aff15fa203c58655a19a4a349c699871f072624121f2c5e10f8e16449328e6107ca183c6dd4c878f8e321a8d4c6992352092430686c308ea5144580834f2b4146a634c833f06ae46a436195a108ea5142ad0cb1516022c141d6888727f21d8aa28c7e503920b146958d3b0af251443b1559fab3a2c045828c6b156d567616289db1a5a275c6958085173146a634c860d0d72090c73a8053082d2406001869917d6000c34c8c7b069e072c34b8c810fca1f3456e8487120231fc6358b7b235231e41c592d10a6214ac6418c852b37044c77d51a98d2e1a646408add090e0d3c3f291a90cf21a643e3824918fe183c63587b1076a2dea8d4c6970d32320456e8487069e1f948d446b192221ac28d4c6790d321f1c63f8c6b16f6321e1da91a90f6131ae0e583a118d5240663d834f039648d448086ef2af64b4464385310a56320c6b88c84a61324740ca9308ab3333dc79455958ae615dc5c349c98fca2722ac9c5730aea33caab3c5bf237f2354469891112121d2c3df933881d303a48df55438c1e4472a9ec3b50f6154c622390209e93147c7a48518aa4701dc130551785664b7c600550d9c7e38943788d7aa23b447431b8db8aa133d6c8b3d41b25d144768b3911ca9770294608c10b182119d638f8674a95b1d9409a879327b34f640b1549f8de62c82a44c6ef0dda307aa30c3a729915116361860b0ea93ee67928d3098230f843908fb88557304415f82ab1a71304660882ad1879459e133827f22cd50de1d192dea6bf301466782b319193dd6118821d1ee93efe7b382311f7d335666a935f19f2))))) (q (q (q (ReplayFast.packedGroup 6 0x7446668cad25460d240e387e70e3e11d42628d0b0a4e042c37285431102346ca608c9e898b07449518475078216bc991941d098a1b5c1ef8d0f08ba22b445488850f860f443b283891276346a3fccb930752346a30fc7db0dda1d2a192c915121e22ac430845d0c3e0c922a1c3c50e3a16bc3e386870dca229c3fc88e508b604b42a1841f0d9a343a480c5a900062b74428869915ea344c0e486a31d46340c67d80a31396273c99986870f9a34643f285310b8e235446888a308ba0f7c638941d199a32b468583490dc91eee00b8025013516a656e88510b511ce61d78b828bfb240466c8ce10a4e335a2d4c5a916aa074435191470b9a1ce400186a10d3a2bfc58890ab0bfa2b943dd916b123e4b542c38c2b156a2bc41d193c68f771a64001869d0cfe1a8c3e685270de22bbc99184c50dae10b4578925308421abc93345fd85a242ac2d48b5503a217348a380030d421a7457f86a316221a6433f87390f7645ac48f8587185610b466486ef0bfa199c21092688f771a64001869d0b5219fc16886a10f9a149c3788cc7283a044c99186d7225e1eea605c10b0a1d2d56001869d0d3219fc92186af24891b9648886e50dce52424d4c9ab135217ea324c3410c911fa61ae86ff0eb116a671b8add10a22d542d445bf91aa16fa2d4cadd0d3a1a8435180030f9a451c5888aff18e255642d4852b198e0b4457745a98e3e12143f485a905a2072c1a48aef18b2235448886e50dce1d2a2d4c3c5090a1fa42d487c70d0e2b9466381c901464c1c0858c59083e235446888bb11c61fd4286812d0a8612d42ad8cc896ab2d5434e86a100061f348a38aff0a6212fc8b54b558fd22b7434e86a10d46000c34387cd228e2c4457f848518e212fca0e93232ab245ac1ef84c50dae1c7c5aa834903961a8c58884850d321a7400187c7299224ac1c4893b18552d565728cc90392028c2af8f2895ff05a416889b1136a17ea28cc3dd07b21462571c11b067a4abc4e3c1e107ba1b8c2fd49c39386271c2fd4add8d320cea372c72102161f1c3e688bb10ca1b92564c34f17d926ce188911e935f0bfc867493b8cfe1ec2482c9051a2a14a468649058a6a14b46844901920214b42928d04920333f42998d0c91c3028c60846e58a1a512c25a82d70dc91eee7cb86af24a51d4629585c711aa219448894a5044e353a25fc4bf26451d369d780c085571d443dd874c845b1eac3874169927624e42fd40579d7208b2001c00300ae11d434c81690556203c34b91131d7d203e40782c5055a49ac5a488df83a21742407c8b503a21744273cd29055e2cca155c05708ea05a4001869922260ef202bc05709ce0ab4162816900061a5c34c85df0f9a45949358b0703a21744a6e8b4916264a8c2e686b9101e183c0f78afb02320e7c155941d16122c2c63992d50a5a0f841df91fa901f000c34c816924d6074495186b90f9a4594a6e8b130ba22d242f085df28264474a0e852d1615139e02b816900061a5c34c85df0d0e1f348b283bd03a21744a6e842711f2139c0f785cd023250744078add15d62bbc56f80a50a5a30441a791c506ae2b8208cc7cd07e20fd499193a500360464275816f0209203e001869902d20ef40e885d1084e1a5c3e6941d11be4b5404c88e089cf000c34c80570f9a45940b483bd29ba23e40e885d109ce1b0c34b85e10bbe504ca0e880e91f32bdc15c8c8c901f07442e68427101e4b542c38099085a23845758ae915de2bc429683e10842495a470c2b924c232046428b7b0a5a0f84044902e901f109c46f8aeb15de203c57648df857232046418c85101f14cc1f092168c6f0d5c10c442798fa0ae457343bd99122bca155c5e10de24384142826d280e40a202bc0030d32015c40787cd05565374a7742ab80061a640b48057116a07442e885e10556109c5998b450cf2247c59c85332a862cd43e387af077a165c0468aba884f000c34c8169116a07442e885e1055e34a46958d3b011619e448f8d2f0a66550c1dec7c70f621ebc79d90208557000c34c816900ae22d40e885d10bc21f341558b35166619b427385cd077a183c88e85330a5a2ce48f08b3a877b1e0458c83ad0dde483c93b83bf0a664b5459c42ab80061a640b48057116a07442e8880f0bc2177c1578d291a56022c33682ab0c16183c361941311f2109c31b826722b50aae02b80030d3205a445a82af1a56022c0e885d1101e1a64695866d1a521a5c69687810bc21f1c68f91310dde0aac3619049241e540c79d9269077a108469948b5a4d60abc69a480f9816458c566405780061a643e68ae51816015ca6e8cce80af000c0b48ccb03a2174465f869915ca302c660805719a2247c6628533277a02645c1871b8112408202bc73715ca1a5c2f080570bfb1e0466081d115ca330c64a870f25aa17341df80991706161c1d78089085a3324210900c80af015c64a44e783a21ae49514057998207442e8869918f61a5c02b43e58a5a304202bc6ef197e330c2fe85df00ae4a1c1f88cc71f6214b499640578dde4fa43ed80a5136626bc343833f06ae329438f83e5198a4b545c183af00ad0f9638f81d10a6630443a58cc7122a4e9445a80e709cd0aae34b85df0c1a1ae485e416980061a5c34c85b90e36203c38d847502d2000c34b87cd05561b0c3058f391bd50aae00186970e360f9423a81690d32) (ReplayFast.packedGroup 6 0x1a4c34a869901d2000c15782ad168a251c58c85fb075a1bbc36c82e30cae0ee4597824d22a50f8e1f186950d32000c470c2472a3a09221f1c69901d2000c19f835711c211d41f188b5161e3d4c69182c5192614ac5854d239602514468f43e388ea1a4c34a86990f8e1f3415782ad24d62d144a28947163217ec1f185310a562ce4639c4bf16752386349800318e51ba65808d2d1a4a1ba44704c939ce6518469146e99a6a1ba469648e191c234c2587cc93058a072c5874c93960234ec6928c931a5d34e64ee82c5127d2c3e58a8afd1b222c2245acb0f058a22d2694c2c506922bf204dc16b013532e61ee84f0994306c41c34c818cda053c0468c809627328458982c51a71328615782ad1685324e0e48d908caf195c12f4c85803202ac6504c81813240fa5b6ce01058a2db263ec0030fd1300e074827f04fa42a46019048939b50346dc49a9812e36ea428c03d25491f0e65c93368ceb0cfc11f4325922a23642e38199032e0c92331d2b71ce5150e2a1895d058a28f22a1c2c705922512262c4c514820b144af44c5858e0b244a3424f83be07740f0946c81d303a4428867482d31ea438940e9898a23e412787c3098a000c34380e903a2247c96a92a308ea198c34b85d1003a109c6428c931a5214b43ed854318fa32040b481c307520d2437288811219150e26280e903a21f0c127891f0b9a198c2e8842700060074642852d25aa34a4649916502220d5c092951f077e13bc37783af240d007634a86970f9a12fc08985190a3e4dbc00e83f481d3000c33a824f13520aac7a98697098a0ef4a8f89cd190a03a4295854302d216a464045438fca1a5c4d889b519862b94652936f0a863222642ccc715de0ae464242ab86ae0aac93f4f538f9a12fc28c8f5d26de4a6c0ee82429dfb029423f8c1085575034124424f898a23e415581d1098a26a42e8824f19aa14cc2134eb981ae49f2751d26115d1093e26282ab03a226a42e8842719aa1a5c343951f0de2046412789cd1d45093e34384c513521a5c33a82ab03a217442138cd52a3e1bc408c928d067e0d5c751411983a2174434a86970f9a50742e6824f02313a8e7518cc315ca120c63e4ea38fce320438f874b122a22f4751925f0572302c6424ea395d6302c5774deb83860e841e84c7d98f6330c66394bb1949109e2138cbe93a31e9c34149a98f86131433142ab898a23e42628deb055614c41de42ab898a0ef4262951f055631f46f586950d2e1a4c26280030f9a26a419f834f139a0cdc9ef8c7b136a330c16b89c70bf60b8c65889d11b3e3324660855f1eb611e48b349d199621bc46688cbd0aea1d9c99c9309026126a633a8c7d1bd61bc41558003135238dc4e881cb0fca1a5c2628c810e3e1d2c48a88d901d2171a640cc7705722b824e8cc7d0d2a1a4c00187cd02220d5c19c89d103961a5c3e381690db203a496891d907121ae43d849d18e1e27441718c8093531bc434b8cc31352329438f8cc108f2190a644c1c9090e171a4d4c9b10d2a1a4c4da85fb0d2e1f3408883570672271c36c82e31902367c2168cff23a919d62629164855731f46f584c500060aaca8f86950d261f1c3e68675067e0d3c4e693df066e045c4da8b83256617ec644917725c204cc65846758de21f944d4867516fe2e0c38f874b122a2364aca93748ceb1bc43f285770cea4daa4d4c6f10d2a1a4c3e387cd02220d5c9598339066e045c16b8ea312d62e0c2fd89a90db245dc1db91ba9d471bc43f2857701da4dac04988d5136a217c2fd8c8906310aae26282ab26f63252155c7e5098a1bc47518eb9214a15dc9b582ab0ceb024c46a867519490aae37887e50d26131400187c70aee03b49b5809311aa26c44da885f12224dbc1558c8904620c6a75ccb7317e62fac2bb83a12a2d3a8e1a8834f17e537ae2628cd498fb1f0c0018d191a26340c6668deb1726346468185310f8e327c1a78e371a3633bc3f48c7c9c6f15d4a1b4deb999a14c42bb8c9f01270d3c04949a7894e1b0a0b4c6950d2613140018169134e0ae44d24d2996aa2ad24d3c6950d261314001816926de0ae44d34cff998633042108cc899eb33d4673842119fd33566628c8305722bb2649d23515f132360d3851c98fb340c2b992df07123dfc3d8814128f526a64d48b11991a2df41c78c9293530e2434a86930f8e31f44d48b11074225aa588c7d50f8e1f4c3e6936f25ae077c0f08b10991b0e841c58b8099130e241ca8c7d1961321e2bc8cee99030ee465e91ba98fb0b8c1c09403070531ce34186c298d705241304b1196220cf24e9c57b19dd27464e889d30bf530ae1d08ade91f323e46674b5597060ae45bd49cf8fb607144e74b11835e0e1a57fc7c70b321c043d7467d8c9a19f219bc1dd03c20cda56ed36d0555273e1d7857d0dde46fc2e1493ba55a0e740999462920300cc9678ea68fd3193433f47c38d4e13147a9469b8d3e1a6a2d4c1cb0f85131635186990b5233ec2d780031396273c9998add0f9a2bd405184c518e2333465683c1038e12fc685810b0fd234641a489011a2607442e6891f25aa161c68d8b931a1e0ea448681352a75240657a81c71d461f0a3f4c7cd0fd11f0e3f583490a56171c2a1c6e511a9131634c85a915ea2b74681890110a21a8c34c85a919f6028c00189cb139e4ccc56e869d0f8e1a1c3e68d1918e2)) (q (ReplayFast.packedGroup 6 0xae44f347638942444a374c3a90a191b9606c84f08d630054011809487c73e6c05b901086d70dac1f18a4909162962336c60b0cf5104644884108cd70b646d446638fce0f4232bd19f05ea445a321d0e922f60bf490045bfa0b60bfc86a45a98db20ba22a1c2fd20e114363f38d36898b47c42068f98898718841f8447787160e841d18bb0883711dc20d84c30a56293223bc4771551130e29a841a82330d3c6d340a5814a046429685271b99120e9978621083111de54b852914a9106e548852d14a10f960e282c287c711fc23c8a4686d7298c53c847714a1057e0e183a11bd6508c0af433783860e84a128dea864b199c929431b8caa10c2171ca2d12f20e844f642ab8db24c5a037c07100de06fa00ec01d01d20aac34c891a855700748b240b1801e00440584297809a0fd2126d0b704ce09fc8ad419998da14a4634408580f606fa00ec0e90f9a00747438c71049a021416282c716de2cac07482c5058e07449518b5b00061fa423a935506921f9c74386a316c2150c26293330d0e2c7c1cf819910be0a5c1558b690a4e2d8c48f92d5077e2dc456080990cda50c2155cb1f000607443f486a101d21f34089941d250e12fc99193a516c644bc36b80e7281a1bc418d8c03229d0a5e3f482970dca2da20ccc881114e37ac1e88ac10332162c22d842116d50a5e0e886a10f9a044ca0e9323274a44bc4e64085849a074400180e9003a150c74384c526661a8c04282c901762cdc58c93550fd22cd414b82ab1676149c111891f25aa161c5a28abb167a0eb49e342ab8cd61f3425f932304461b5cab4429781d219ac9224085849a074400180e9003a150c74384c526661f346388e051d5e54845a087e91bc2022c14b80850a4e37c448f92d51c0e0efc04c83ad0cda4052042c6a10f9a02146fc86f102265074991912f0dae40a214bcb4103a24a8c6f0808b0fd211d49aa86a31bd2028c34e829705560b8c3ed8e070b124ef46ff842d013240d2171cdf10de2042c27e83450e3e1f1c343874b0dca245448788a7117a218422d850d2896107c25a936905b2156c0a68dbc855707446f0891f25aa381c6408bbc852f07443f486a10f9a02146fc86f10226507499193a5225e1b5ca0694951fbd093600180e9003a150c74384c526661f3463886a3049a0b141638b6f16562c7c5b682970a6214ac5b184bf16d10a5e1a482c70cc62db2126c00301d200742a18e87098a4ccc3e68c710d460a3c10d824d07f60a5c16480bb166e2c9459f8b19055614c42958c7304450aae1a2871f078a12142d787e505921f1c34382ab0dca229c46a88e518b2240c0cc81c50aba116c55d841f0a7e4f3459e42ab868a1c7c24287e505921a1c3e68b3b064a12fc3a586f104450a5e00180e9003a150c74384c526661f346388e051c023abca908b41052e14c42958084852f0d1438f87e50d4637a464488d512221b943a586f1010909363e6801d01d23a1c63886a300061a1c61d92850962093416480bb0c622c9459f8b190a6a0d1447f8661050a09fc81d93131ebd09363e6801d01d23a1c63886a30a86000c3438e051c023abca908b411bd21f9429a871f068a303ca5383e111aa1ac404241199baa14946f940a59bf6373c2998dec810b1f345208df11bf212fc999401d81d2000c3e686970d321a54349801d0b7207442e88b13101e04641f880a525660d5c08883370672021416282ad1a722c1c58585fb07c20b8c36c8afb073e0d3c8e991b1049a0ee2042c0030d261a543e681110672271c16b83370d3216e4074880f0d2e1f1c34380851a722c046968d310bf6120c051871d0a5a0f8417186d908ba347c69388a7114a0e4c45d88710a1e4b6c0cd8d3306de1d9c69d85891b3e0edc3d940858f9a044419c833701d2000c0428656814b046434c85b9101e1a4c34a86970d0e02941e082c5055a34a43f38afd1a722c1c49e8b0b0e3e17ec2d7852d0216302c37288bf116e2394435890f0646524416b86e71dde093458a87650c3e2c342618b08849b1a640e8891f25fa2c22052c6990b72203c34b8687014a2c046928d2d1a62120c05183e4814b1a642dc880f0d2e1a1c1578b37164a2cec052852d182211dc59a401d8d3203a400183e316260aac00e40858d261a543e693df138e0b5c0fc86970faa1f1c3e98687055e0ab459b8947014a4b5c1718b19165e0e4c126829710a621c496d836b167a04cc6cf8aba803b1a4c34a86990d2e03a400185bf116a34e400e88e1067e02141628afd15f62c1c49e85fb083611e4582441b8d3239cc2d4853116163d4c58440858d321a54470833f07f61f94349869704361a1c5808d2d13b627644eb8d1f1a4a121c2fd871f0dd234ac0428643173234bc77d8f53021e0fe420d46e98d321a5c696848713ae276c1fd87e50d0e1ae469580850c862e6457f8d2e803b1a6445a8697169214d400e82c51a522bec583847f1ce5007629a87e50d321a5c3438b011a3e349437494a7068a1c7c00e88d50d6234ba2dfc69901d2000c15782ad24d62c6459285bf083a1c7c1a287e50d2e2cdc3e38687166614d423f8efd167600743b145bf8e3e0d1434a8693128a251c2fd87e508ea1ae459a864316723d4c3808b3b1cc214ac372855d0b7d190e2988642961f1a5c255476396721bc43b189150e950f8e34c80e91626000c15583e28caf) (ReplayFast.packedGroup 6 0xc5ca9987490f261e4401c81d309c217fc0848873255a0dbc1b6819d0336067c09b81390c8e09cc796887710ce21ac3548615034218d411a822101e2204c40b881511ea230433985790a6e207441987ed0da213fc024481d938a25d45159439147d068601c81e9107a206c07841098dde1d9c3ed82d9068a2bf448e87910f261c7c48787490bfe217473d9533062e00e40738ac1032a243443283211e5a088430d81070342042443b86870d52207485b8e010cc21af285bc1d102452076270857d0a6a03c440e8638832b0d1416c819495fb21844378afca1670b6495680ed16132c2443950af8286073c2c5818ca15715a448c48b9918e22e2852c7070dfe17ea84ec3cd0d421f62838d36f0d81416e2c492a6828f052c0a3441588ea1052829c5f10e2540fe0898212a077050c0e6818aa06b51043c94ff38f264fe43314fe3829a1df41c14fdf8e4e4d1a0a3c14700553236951872719193f469fd83d08ef305349f347758eea1de42fd443380fa10ca7dcc5e90cfd385e01e809480eb00ec03a4e1189d64c6a129c727264501d60c0807480d7001c0358253026e1fb2705c745081a18fa302c7890c0a19c2645c1cb191521c64388e171c22121c7054fa987961ca43ec4f7f80fe55427b6c0531efd008e7b6827d04ce3fca00ac0150046025a7cdd28104313d667ac831305fa418a7bdd15522b210147bd4f979f2e2b7c0468ab89f2f02240458b7c81d7022c0754f7f8c520fd27bacce3192e1bbc6704f5f8e5e147a260c3dd09824e4235acf4b08061ad27aec37928d53d6682882ff218d38ee34c92a91c760a8a7abc6dd05cd21d609993ff10ea52da7a9d50d1dfa35d43778e229ea31824a684f4d9e9a2a3455886f113f53d3677e8a8b0dde27ca794c019014e085c9544efd8dda527a777c6df0db61f62757c64f0d0539a6aa980d51cc7029c1524e3b814e098a36ac6d50da61f62719c60f0e2538b63b983869c531c9439185fa9c434e6439186fd0ead381e1ad92b49c0b1c9c3aa4dff894a4cd26fcc7710eda1f143aa87050e063d241f5809c9bd311d43604dc58e0a1d526dec3e708e136ce3d6818a91cb1bf43aa40638e4e147a030c06300020182470c8e511c1369e31287d896c7356c5b14d47a63a062a261d3c9054e1a8c2614d3981fe03ec1e69391037e04fc9fb4d37a4a24dfc84942a983ba0aa249ac4fb126a13ca61dc35725212d8e6eb838b1b8907ae01c81eb103203ba59cd0ab193d088e59c822305a20b146814b3996c62ce21ffcc3b15ce0ffc66f4b6f96de0b1468c4cb59a6e34e464d838b196934e61cf838d1abd34de66292971acd2d8e5b182c715d9088e66282231be134d66998c97197e0e8c6714d339a66358c1d38d7a9a670e7c1d68dd68a1f1c74296850e937326e46b782c9163126e6163939e936f26dc4dc802a852f17ac14b4d318bbe544a57fcadf193e0b3c5f6486383c204340888afe832b065c0ca88629583220443e886510de2b041914d2d8b321eda694c7c70d79349e3e2875481f3044419e40f389523c6a002c0f9000a03ca30cc0450d5e17fc11d8619080a4d0a692d275080a496a691c0cb0192463237cc6050df11b363b886cc923f074448f4d218d224faa659c77124c912fe39584be990318a47ac4b71876a51f22a0c5ab0a811bde1a086f6906316aca1945bd8b5e16f20ecc1d91061120e58f848296db32045b88e3b0a4638b20ccc19916d9324e2328eca98e34b94625cc71088a10dc80d431b8d460f6c625831a8b871f942e14c898a2a133a59ec28b16792dc6640853116e132067108e230a563872146ca95153e12dc544428b851a0a2a639c655085931c681384392455312e0119332851b0a3413b82891fa10a2e1458fd304e63f92145c28b189531aea6786fa98cf15bc2bd8e68915f137480f4805915e201262ccbf3180a0d245f74c4b84f20a3485946a58c4211943524271a02243ac138914c981f42bc7ba8f5698170d4c1a58ca49807180c303924e977b473426e91c297633d447d884dd1f512ebe296853315052dc62938e2896db313c625852b188d06660cc852d0a6a319a5b5cf9923e2102c8f44b69a48a494c26a923c96c336ec0744b4196822ecc65f83991b612d262b28e4696832d041d2838f19652d065c2838d175d2cf680a915104e243c259bd48f09912cbe09a85651c792cb638f832096574d6c635934a963f0f6420c4b1781c613da58ac76702664f643ca489f8896227c4694b13a53a4c2c9ff4b0da8e61682169c3a305a637aa585c4750d852c2642f8e7a960f1f94a2f4b018fca14ac61a8e3295ff0ba42fb929888c31954230842c90c7218c796490783a20d5c946487787861c7c1a282d9120e21ac43b8afd9e5a2b060cd836e93cf07244f341318dda14c42ba813092274cac9138913088e48aa53cc58b276129561cb8db293cf02242bd93b285a71614169485b90b654ca431cf4d10c5276e1ca8397177d207640e88f093af13148f6432d84920cb412149cd88fa398a481c6ef0fb6071c1a794c110b6524247fc30d21392396a588df10572351a470cb3916c60aec58448b58396171a453c55b0b39203640685c4914b1f9438e852b1a4122461f38f30882722442098b42912322441a78349162d22465968b2090e3385c75f8b468a1b0ea438f83490a19214e3ef8f28901f))) (q (q (ReplayFast.packedGroup 6 0x116a7f8d3a314813cde0128017012d2c4e4a38a2f1482009400b80971f2a28c423e83db162628dc2b08421206e26d604589b496270f6c1ee87791e6e15542a98a1512ee06c43b893ad148a092c5894a419482251c16489b49fbb162c79b4fb7873a52e265cc70519713e5635183d907b602bc23945198e4e14627c6c3d907ba55127c5c3dd0a5e14cc2928aa904a62a427acc69708d53cde0a1855493bb251c4da82af13b927864f082bd15113cb605792949e430c3c8674f1d8bbe17ac1144f1786b64ed262dcc5b18ad32066408ad495932fcc5648c049e1b0734a4346eb8dd6440a782cae7059632fa778cb8305962ad2771c3a9102511de409847729c53b868ec91170602480276cced9061e217276cced920ba0be48254ed985ee0c4486b4ec78f421f62586cb0d0b493ace3058c749d5b3bbc2664e958a6a0d3ca644c5b96ee3edc62d4e0b8f46546a703c1c50aca3fba700c3912971104629a863508212f6e2b0857b0ae62f6a6d9d0f7006e406a647c54f0efd03367ac80cc991315f498183a91f1621fa641c64d0c9e1f62640c2c518711d86037876098ff305c56582b918112b8e1f5873315c531ee64a8adf05962fb263cd0a320ae0bf48354c7797ee0b146194ac5874a2b1263ad3330bf6194c1524c6996862b6415f8af698bb1e6c3d084fa98071ca4a2946158c2a415a332caf50cca344a5dec20901c64aba08ac11508bd2dbe36b84cc967f300c88185ff22012bf637e87030bf52b068b49272947f073469c81248177519c5b780bb2285279e8f6907d09c647d24e2c3af1b7d25d6298852318d1240684b84df212123cea70875c912b0a9c95480030cf9097e329825e8fdb416417b90d28e932cfc2958b3a8c8f28f416789448bbb3cac04b454d803a1b020a8cbf719820b2c57440f782a2031c07b44b9818a24b212fce1b04be01dc153445f8e4e14721ebc1c50aca17121a5c6531cdd0a561a58d508527044488741398d960bcc09c427981d21af2104c73322c1033618f9104816b0e5c16c945d21be512a035c0b5231e01ac86386071f0223cc1fd934480d701ac066916f047a25d2066c06b1f0223c410d91930bfe1abc70540b580d6086c4018f8111e60fec030c0b700c101ae7c0874911e611148c5819f1dca111c8c8843f231201ac8c6854d1116523c20c845f085e10b403e85f1191206fa035d193138a22548cb83d7096a00bc8c988f307f63b84222918b088e464421f918929e6117c8a282ed03ae09e40338647225a08ac02185dd2a02001c03587ed0412348c06684b9052a0a4c83193ab09de431c62e8901016a16f22eec0430456186c1eb802f0bba540244ac3d7096a464c2ff88f307f611148c5843f23121b244f3918729e6117c8c791450e7e0bb4896861b0456177444a42ed85da4e4a4f3c13723251d26222918b035223cc21f918923261d2489689e7094603549d68ac108324e4ca7e8a3f25612b066408418947f4eb4515c35729f9279e2239191088a462c2e488f3087e462420c845f095d03ae0758ae6938b04dc8c348f391e625d689691930e9311148c5843f23123e0402181370e92461ca7991448e93089c3a482911092210c75948f3a32610fc8c48445231623cc8c38f81026f00bc09b48f388be3db2460cf7f025e10ba445c07908c610ba43bc6c91ea1219e17e830f0626418242ec85d05f60c348c2485da1120bd4839485784060a9a40ec7291c0d205e099839d02c920562f09052898b131430b4813a9b211dc4ed8bac8f230f240d581b3076e36cc1dc474985220822368c2d922d91aa62da94148cf71834124467389f63cdc27b46198c12557a30ac61509ca138488f4615a246138c88c45d58926279a29bc5df0bd61c4a024c397009109760578eef1f19021612e807701091376394875a89372ef483b444188861104813436fa08a1d04824436d9fba09bc7f8431f83c63d648cb82fb212d0c662fa85e70cf50c5e2f985e50cf50aa60ef82a885db4abc61642dd879a1a643ec42db869e0e8c3778318846b0d643ad4229a6de1af2100c0b7011d0756019805a834332a4660834919e1067e100822905760f241e6819f04be17c41e5825d00420bb477181a11e3a535c74a828526763c1421f83d50c8207d40ea87d51e2e1af430d94eb0bfe32b465d82db11e508a60d08f1d033e535c74a8285079a3e540d08f1d033e535c74a82850faa1af4666420183423c740cf94d71d2a0a141e4933b1e0a10fc1e68c7e833f068478e83c907960f3476c819f04da31e463b820118ea515c16c8ee28403080477883cb079a31dc1e48c791d5a08a477182d918e908a63e583c907960f34a7895071e1a3c841dc83b709ba1ebc2cc8c8284030f341e48c7918f61f2c1c4839106c6323c77195070f6106861e483cd034253b476c819f04d231ec63c838b18e9068677894ed1db2068413382011d8d068677894ed033e54fc79082011d8e0684a634201879206ac0d9956f07720edca728db283430f241e583cd18ea515ca88419f83ea0a4476c419da48a425426b923c832b2f34726857d1c9104e630d831f045218ec474884110ae080400582dc826f02dc30c41098fbe4302078c0f10baa174c445825081e307a407888350bb2001c12840f1893607a2024c34505b21c7c3b387db0dde2b0457e819510ba243c48e890d1cf6) (ReplayFast.packedGroup 6 0xc4c1848a45142a0ada16dc897003e2a0c28c89fd07b61cdc5d7852b14962a1c16d8f4d0f5a4ef4433876313062a1452d895314de1bac044842106263f3216dc8df0bca17dc388802907ba3cfc17489070c663fc427f926e803f17dc2f2801f0e6e0b6c9b187ab0e190b6e00f851909de061416d89870a5614b44c589790b2607442e8897b13220c5c4c686ef06490b6e28c82db003d0c56117951485b7061407383890aba25dc1a787e703860f44440888310be209c16d8a0b12e214ac5088f351545007e28c83890aba0f6c1ee8e4f067e249c073818512ee007c1ad898f062a220c41393831416289c3bc8aa0862b221ca2a8aa9123e2ac200fc18512ee039c19f83890aba17dc00f85ed0e2a235c1ae821712ca267c4c389711046217c521831492e30f6c1ee9383141628843bc8a8e92cb007c2f682171b3e2594a258a431329259600f85ed042e25dc1c4855d10d22184413887d110e28444b88a0b12ca290e117821d1edd28461c4855d123e16344c58a9b1417070c09a816291af0e2454b898f1422367c0e1944b10d2209c0b3816304fa235a493ce4f067e17dc2f293630f561c34771938f124e25c61c489771e6a2a3c5518a0b2896218443e888728aa2a6c2ca8988924f146472793630dce1eac2fb85e50e1a3b8c9c7833f071225dc4b8892314862a62491c55d2af63cdc491892710ca2214a259455152216544c349718aba284cabd8f37141a249c2ca888528aa25c279bc7650fc21e4a79ac3db07ba1de42c783ba9dc74d8c2fb85e50f561c340148a149c9f14642fb802907b60f7479a8e4f05d20bac3bc8ee3152e300c3948f371e2e07442d04f3789de1d62771cf37146e3b8c7ac83d9237a0c1c8454ee387ba13fc77190fb07ba0c1c8464f3787ba3cdc7f884ff247d3fc61ec921e9e6f0f6479b8f59061246f27acc3d921e93cde1ee84ff1dc60c2487d4ee387ba470a727c51907b20f7479b8ee31b3e13bc79f83091c9d3cfe1ec83dd234213fc8ce4f378a322a5c9c78a0912ee0d048b74f358a3217dc2f2818502fe16542c7859926c61c343738f351dc62a645488a8f1e2e28244bb83412af53cd62fb80291e2e0ba2771c3d907ba29146cf83071c9f45c427f91729b3f0f641ee90cd09fe4322522c3d907ba41a427f90648a3314645228c659f1a27d2522c5f70052290c1748a450a5a2c84589c35b0e521d62522cb1f13d9290e1ec83dd231a13fc8c34a4187b20f6c1ee949302222a0c09281a503a20734543859f0a56156c9938a8a8a3317dc01485e50f5628dc386851905d20d6c09345198bee17941ee870d0a3227d452084ff231929061ec9186912f1344014801707ba225c79a892e912f13442fb85e5112d28ee0da87d8946f13bc4fe484b81a20b7e1b182df10964bea51ac14106fd28ce168897693e3040427949d593e23e544ea4a31861e0c3485144779dc611da517d245244a10fc8104a2d8bee179496a8712942f0e844bb4a1586b60ba24fec029002e3cd24dbc9b7163e0f6430b8a46936f0f6430b80250052007c00b8b1f136e252404b808b204127ae52484ab08423f7452749dd8bca005c94d49c198ca07a211ac729046926ee08389de936b26d416389ba936b041c4ef82b113751a263458689135b277c7ca8a58933b1f143ac49978f8a1ec22b0c5612a1125de08389dc8a0314042a4482587b20f6c7ac450991ce140428492ab0a9111ae1ec83db0d2e129423546bf8d7e20944c84633933a2a243198a8a90cf162440b485d90ce21724a3c32f042d235e1ed83dd026a04cc4e08779135922761ed83dd142e1de45274875829e1682423c2852051209655585651545205e1ed83dd2ab51e56044857b20451afe35f85710afa2a6a35fc98b0ac62622342c6850b0615f45434685930615d44c54521a08602dc7e04107820e1a64520444ba796506c46d41079f2a28c44a383db07ba28bc0838a150ef21afa083c44b1476251c7ca8a31145e041c2908a450d0a25dc7ee86bf946e108479b89b507b6406a342ca2f128e009400b814f0112025479f891f14651486083844b1476251c7ca8a31145e009400b83db0ece4ec44bb8095038202242c2839d0b8240dc40f842110de393c2aa8a36820f112c51d89471f2a28c45178a4107b20f6c1ee8521148a041c0e089771fba237c51b8a2d084248441f09545146914864a38a2f004a005c1ed85970b1225dc04a8a3708930224210901a820f15741e18f95146211f405185af07b20f6c1ee8767089225dc0448133073a21d42e0824b103e209443788c50fea1a147ad8107018228dc72782a30ab61f142908a35021627f410188df132e016451644498aba0f0c7ca8a3108fa028c2d783d907ba3f7451b84211eb604ec46488cd1056211c454810708b2112433086bf094e28b428d83e114691706044881688972c4c2ae89471f2a28c4517847d0392170452287df0b8a234c48483dd07b6112c51b8779142a29043ca866127451e563b38795072e27aa2e0c3dd07b6112c51b8779142a0f0c2d98b130aba251c0e48f95146228bc23e80a30b5e0f346cf87710b1a25dc3ec855b1466022409981a5035e170452187e5277624ca2e0cfa90e4e27f451a852302164d9c2e0444b962615744a381c91f2a28c4517847d014610847f88661113a26d4225489d913a211c45188d72b12)) (q (ReplayFast.packedGroup 6 0x164c548844914b901ae01b8987003e157439b897700d62a642c9858d15222a3c192843880d70b5c4fa806b271e2822035c7e107520f6c1ee82d906822884a2a8779110621fc547882712121d9450582ff0f2500de00f855d100a16542c78a991522297454789f512ee0f6c1d183d714e611e42108c8b05e2439a00fc5f70bca007c7c680370a8e261c402806b124e01ac40283dd071e040427b438f953213bc37389f50b1e2a3c0e68f1712ee28241d1838e80d720140358a9912ee0e8c4fa406b92ee2974431806b1fba2a3c2108a731f2a11ac4f2486387b6479a035ca83100a2a642ae85f7005217941ed83dd1522166c0e583d70ef25534539875f08f24e2438982eb00d61862402c3db0b3232cc5418a5d151e25dc40283d714e610848f348058bee4ef45488531152e25dc0e68029004a005c4fa838b14422dc4174886306b604a22edcaab0a462a322a3c01f1f1a00dc22b83db07ba11b446b854709a2148c2cd8aab0ef2248c511454791ae007c2368547100a2a322a3c01f006e11b42a388d70bee179449388d7003e00dc23685470bb627ec08081cd031225dc0a0839113d1176e2fb80290bb60ba408081cd1e2d176e6cf85db061e13bc79f4933955627e41d18976924f04040474923872225da46bc01f006e3e3422b846d0a8e166444b88c79f16148c58f8a50912f0f6454385290832292a2a3c97712de0e7c4b5445788ae151c9de89830a4a07444bc85d1126e28cc4c6454788ae0f6c1ee854713222a347ee8525154629ac52b84b70ec62a0421092228a8f115c2a3897b10ef25dc52d8823145a27bc1d191f490471bcc4f7454788da115c1ed83dd0a8e168c3bc8977072225ca2a3c46d07b60f747ee93d1104620b42a3846b100a149425b89eb244520164bb83a313e5151e7ee8823105a0c5c2a388051f2a213c4f08952909f0c5c1ee85251042294a416ca850a4a293a411d3d1039e3f741ee85d109420c5c2a38805150a2a7c410c667145a2da2402c3dd084229bc53e84b70c67199c91e454787b60f7424f8667051a488a24fc3d907b60f7424f44578b2a164c22b449fa4c613fc92c4457932211b44bb83a312dd00de22b8547006d115e01b8a17093e27bc0448940811f1c349b14037806e3e3400f808f152214c43f28a8314ba2a440e2814f0aba0f6c1ee8449153216843bc8a2112760e74956876708ad11264aa858d151e04d42ae83db0baa0224249893301ce4d8c3d389f5061a1baa047c3db011e2a64433859314ba2a3c5d78a4d0ec625542248a72811f25544028a5d0112402201bcf8d003e0f6c01b8633011e2a0c2c9858714ba2a645478805101e29cc210900d01122552407cf9508d6278c4aa82bd152920161d789f4811f053c04787838f0625da047c4d10052005c047810520f91e0e1d089f48c67151c4bb83a1074a26aa30cc3dd0bdb407c26a90288bb729141868d9e8a8f007c236438f8682248a01bcf8d003e00dc282846d029e0f6c1ee85db12ee0e3c2a38a1c8bb7053c1ed83dd0a4625dc1c78547144514160a7855d07b60f745418a911f1629344bb8505071e28842a3c7790b3914164bb87eb07b20f5c539808f0a0a2a3c09a8507882a381a282c1c507b60f743bc8a2102663fbc23c8a5c811f0f7426b91ea806f3e342ae83db07ba023c01b8a91151e07143bc858d14422a643b392ad0fbe0e7449d845790de039c48e93630dce1e4a01bc08f003e115c01b849f87ba127c27f901e893f0f6480c403787b20f6c1ee846d006e054e91184ff242101a61ec83db07ba441c27f9110806f055c1ec806909fe00dc277908a806f13fc26883d921ea487c1878287006e21da034c4d107b20f7424f84ef242a054c0e285ad0a0a141c2a387df075e0ec403483dd21f63c2c91f80370f0618647a888350bb62224ac584288a8f0f7487d923f061e00dc3048c6b0c31127e0ab83dd211911b61ec83dd0575115e1ec83db07ba2a6c3bc858d14462aac1ce82bba3d613fc8f2408f9f1a007c0478a9112ee146415d895b0112298a047c5471f1a25dc047843994e60f5e4aa8f950572278a047c01f0a8e25dc2f6808f07ae0aec21c894f0112296221ccf95127e02244ef43d787422752047c2b9011e0e844a0408f811e027c3f581c5026a15741ec83db07ae3fbc23a846d129d0f5e29d814f01ce213c9b142bb87b20f7480584ff201d023e31984570a521fac1e081c5026a16ac15682bb105a1fd441088d11c722cbc1eb8069006a10e40478805093d18ce1ec83dd0a06141c8fc45ed94fe3e5440789608a970ea43f581c5026a3fbc2e280e711a64d8c48486e71e6d14062d581a3105a239c46385008a8f14ec0a78f8d003e15742d083251522298c4bb842108ae14662fb85e50be617b41d289c288af0f641ed83dd23ee13fc8fe4325826a0f641ee81c5064a297453385290e0a291c27b897701ce1fac4f783a1082a3fba192c97708f210840e281350fd6171446888c508ae228c19244578fd607141ee8a970e0a13dc0738fef07423192192c54b0a8e1f0427f845685b710849a0401f9f1a146444b85f70052179400f89fd15060b6c54583250e2618cc174835b148118ce5228d9f06263cfa192c7ab112e007c16d8a8b150617dc01483251e7e2c4c17443258f5a225c00f82db15162a0c28c89fd14b617dc01483db0dd6) (q (ReplayFast.packedGroup 6 0x9400b8095029e3f742ea828d148e0594524428d803e0bcc19b828c85e7009400b82f2851b3e34146808e866f3e340478525056211ac00f8025002e02540a78fdd0baa059440242b1803e009400b82b105e7165404a42b1803e009400b80951f1a023c58f82b1029e3f742ea83370a4a05941794337951228cc4a942b1803e17dc2f283dd020e060c2ca93bd101e296a083c7bb003d023e4bb801f010615744fa83c315221fac1e382b1152e0d3c0478987071e0cdc0838a98811f17dc2f281830b32023a1e3c3c3152227d400f855d0bee00a41eb845705d228241e3838b074228845b8898688af007c1ad8729180610e43ac89870f5614121ebca9113ea15742fb802907b60f7454c83a307ae29cc1e38a09271e0bac3bc8a8f0872261c2cf8b1f0a9611fc5264439830605f478b43c787ae29cc58f8341149a11fc64543c3803e0f741e187bb03061654516892f15050f0e00f8025002e4ef404a438f87461bbc1a787e707b60f740e183371fe604b409a875f0ab62a3a192c6cf10950c5e0e6935703110af64f6834113fd0ac65418531152d054e5418f8b1499041e09a858d151d01a61a08a0c803f277400f4037859a25da01ac35d024d007e58f803700d203442f285f30d06007c01a8a511f162a1c01b806901a21eb42cc846d131614644bb401f806e01a4068803509fa007c2918529163e106c525810702a61eb4171846c82a70b5c9c789ff0b4214ec44e82d913d9041e2f285f30b321a0a050c3a912ed01a601a803714c614a458f8a46806b00dc01a88df00d20c5c068854700d200dc01a88df062e0344535801f05ae252c53286890fba041c52f8765014216b42ae815314b616544bd81c1026a20c4284415380d200dc01a88df062e0344535801f05ae252c53286890fba041c52f87650b5a157426885270b4610e4411938f10ee28041c4872127164c92083c0a10b5a0f6c1ee87790b0e3f7450c8a5b12f60f0c09987670a4e0704533938f28862802050c0a3014226b2068c3d907ba0c940a9843f0f06407a034c037006a237c43385930ec601a4068810712ae253c0b2c42102a5034601b83dd01a229d42818a6e820f164c9de84fd07ba022422b89830f560e3a068c037003e0f6c24f8421150a18643d587a708da1bac17a89f680d326d45324035806e007c0348a470a4a00d42c98a5a806b0b5c523852d0aba0ac42ca858712f6299c52f8a6b271e444c50084751296042c1e28765026a070401a8a591f2a11ac4ef8a650d1602843ee8500806b0704390810b078a1d9409a85250b5a028c1f0883110561fd44418925117e22b440f85111a42117406886cf13be1ef408383a928aa3cdc50592e702ca00d437b42b1948e0a362928a5a80d30a3401b806912a614944a4428d806e01a415e828d003e15741ed85930b0e0c5c15886ea82a70f641ed83dd02a50c961ec83dd247a13fc90e42b187b60c5c6258c710b5a0b5c4a4895f095a258c4ab852d1f2a199c3ee81350eca258449f862d271e0f1c34589430e42238c47388fd123a21ec35b82b128ca3edc2a4860327810af61ec83db08d625244a7852507c2254c2c3895708424842146c93712921654292895280d300dc27e83d900d20c942e082f30a4a444c4028f9508d616f4319831709fe0af42ca828d151a199c90e45bda77a164c2de480594de16544bf4633895a3e543198595057b263415e896c8c670c5c1ee8a8d0c662a22179c2f312f229249de846b109e295a2e0c03707b202242e0878389fe40622e0c3dd203d140e25b901e864b14ec2c388671fba16f4192852514de3e5423589e0864b02241924069806e15741ed83dd00d214ec3bc858710ce3f742de80890a060c9644e8a4b14ae0e7419245038112070405185ad07b20f7429283e1143a2a348168e990266170428193da8b7b25e4292898280d300dc27e801f0bee17941ee85bd08ae175421080690f0620145258979277a0614407c713125d20161ec83db0a4a0f844c1818521320bec4f9478387b20f6c26882f307c248422eac9890b2a20b22dec3d90112127c2108a4f07c240622a3c3c1078e26ea24fc3d907b60f7481584ff2065112609a84211d3616f221cca6715620f6c18b8aaf18e2199c250849f084229fa01bcf8d006d0bce525859512f100de1ed83dd006e2a0c1798a910872261c7ee93bd151e2974224846b14e6108491184d5145a48b2224d3bd153229741ee8a95062e208221cc03715061e0c4aa8a5d01120c921c7c9fd125d0c961ee86192012407c51b84d71f950bce01b8a8305e314bc58f8a4c806f17dc2f2803707120bc41798a97064a0e3c4c38185011d0e3e5488a990fb60f6c1ee88750ef2288452e81330baa2552192ca990fb60e242ae85950b0e261c52e8a8f0eca04d44aa81c1011240d437789f485e700dc1788a99071215741798a910b2a161c4c38a5d151e203c09a8a7308424d044668829296e2552179c01f006e0bc44bb81cb15320e2416b83dd13ea3cd454783250dce0bcc17f84f7298206144418987104e2cba192ca8f153255ec9c7834114110bc61c4855d07b60f743d587ad0b32164c2c684f7130e2a445478a5d01ce071409a8c4b1fde01ae3f58976806f01ac54b80371532164c17887e5152100de0358037130e1e0454b85f70bca27d438683af0dde47d2178c037130e) (ReplayFast.packedGroup 6 0x17ea20ac3a928aa4fe420a4505a79e1af2281c50304ce3faa281d0b904d63f5a280c0d5118231cc73143bba54e0eea26ec1b3147505963f0816488370ea420d433789be0cda16dc56d05b5134e1c48ed8893f53943c844859d7e21c223fc7eb116911e634c885685bb16c416e446d8e462392235c0731eb9115e00b828f002a4e42225c39d16290b4e3f082d288931f7c7c9431b8b02319a127c38b13b508760979124820f00540838939002a0ae44d84133811a3f92083c2ad055e2512078c38b06821b42031c143039a51a2013c11300c5005622b8015004e04cc078848706362572013c457004e07740ef931f12ba25141638938804f115ca5e81dd03be4c7c08380271479041e00a821d08ae1124168836101e20c6c4d18107014607240ed81dd03be52f415087cd0d0e1f1c0d881b7049e283c33a87eb0782221c64588830aba22ac22e845b07be107c28f855915262a74390810b0a81112622b82d103c207740ef94bd263e0a843e38ca1144903c607881dd03be4c7c53d4015802a115c18d8aa512b20b4451c431b83ba077c98f421d88ae07740ef931f04390c662988fc2855338b41db421d843a25741658a3c843b0b343234133802a115c078821d0266256210ec01508ae03c424e848914ed04ce242894c820f272c51e838d144903c605786a30551019e45c8918804f0b240744015802a009a023c721020d009e0ed81dd181e090c4cd401583be077422b82a1297a06a498f81db002a1ac42e680270b26011a013c45703ba077c98f94bd054206a400a85cd0d62076c0138589008f0c645b040278bce115c0ee81df263e52f42fc831b002a1ac401381db099a019c6dd8c71008e26fa033c5e70bea19fa023c5ab0bce115c0ee944d03be4c7ca5e87c7054206c40d485f9063607841c380150b9a157435887cd049e06dc04f86870bde11d428e92f90896112425b80470842280c4a68a1b12fa0f1408581c102664aac48c404783b607740ef8db32066457c888913f24aa09ac033821d008e03c2224c6b1130225445028a6d0112070408584488897287c4c28a9314e21dac210844a802b4ec40ed81df0b2e0c6400a8b6088af26944ec82c5127910e690490ed05fa45fa20dc5711e6d10563cc87b90f2d0f763f28d4e87b72b64569852b15a90f6635c86d487af4dc463043c7835206c42cb83b50319088630d8603044218ea1e1c49d09222ba21c7ce1f1b82389470e80b51b450dae6b18dcf1b2637446eb80b51b610cde26a923885e7137c269923e85e30e746b942e3838a15ec249808910190b0e16183a307422f7a161cd8b07522e92050c72101410af63e387b285631f143d941659c024e1c9ba4163a4a648b421f9028820f028445c90aa81a31bc401240a1896e4102047c4790ac101ae1fd84b280d31a5c35e4029803a1af2012c1cb069e2c0200fc3a3069e221a00bc9b71f1a007c1ee808f004a01a49aa898b002e13c427980d10dce039c4fc8aab075e00a435f8a9b00d6209c4928f3712ed01ae09a81630382256a014c025003e01a49aa801701a22aac047898b13f20ebc1ee84f301ce13c437385f700520f6c3bc855314460bac9c78a0d05b24ab4439885f1cf60cfc9934017802e023c0148025003e4d5454380a100d62aaa050c025003e4d54543808f131600a400b8817153615ac0b2406b8d0a0592034c2b1163e106a012c069011e007c2fb85e507ba16e4291852b004a2a2c20d898f09e213cc0738b210e1a205c5508a17026a0f644bb87eb0a0d00960348529011e009458f8978804b01a42918025014225dc1d089fb01a227ca012c06b003e0f7408384f10dce13cc07382c3057a023c012801712c602543ca8a6a858715940e287df29590af6068810780d2148c08340d1803e32e2035c1c5057a01ac06842bd80d2148c2dc801f07b60f742788a850ef2205c2a98a1d0bb626741ad897713e652fc50340d180d2148c00f80d1102e1c1454240d18dce01a4294801f0bee17941ee871309e6039c06882e30afa2c7c52b40d1838a01a42948a4f154627dc15e82c31f26020c33080d114bd0b8e07386e707b60f743bc85550aa62f9c096875f271e38f440f882710de24943c989fb1452516c5094069811e007c1ed83dd130e01a454184f109e61b9c07389f505622a440e282e30e0a2a642be87df075e52b4547877914422f9c49d938f05b22822171c08f130e01a454182b1152207141ee801f09e627d407384f10bee179454b870d08361f9440b8a8f026a159415e8fef075626f215ec3d908290ac600f935480d3007c178806882cb041400f83dd02a7424426b9238811f023c00f93b102ca2c7c0a94165803e4ec44638164851b0d6c26e4165811e007c9d88896820f14a458f8a4a811f007c1ee89f080d34d54548403789a6423200fcf8d02ca2c7c047801f006e29447c58a87020e061c2cc893308d900de01b81651f1a2c7c20d808f0a4614a45258977051a01a423a882506d50a364f682bd069a08d44cc40698aba25dc3f581cb0b8a237444289ed19165304171859914ad00de7c68b1f011e00dc2948a531466252201bc165154e00dc0b28b1f154e12cc0b28f8d163e106c1ae8a5113f2023c00f8025002e298c246828d012a10e40348976806f00dc4d0428d87b20f748e784ff23ad059615888df003e0ac42358f8d011e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16d40da95730db204ecab78be711d6057c0f28c5708f2056c2b88bd30f520eac229838529063a4a0adc7bb037a11e4080855d035a06d42b481692832520c0c7413b8b6616d4ab9813b022e16cc2db956b0b620fc42278ced0ae22f4c3d483ab1d56056c77a413b822e1b642d883f1089e33b42ae81ad036a063409d931082bf3b3429e8ece827716c43e7875b06ba14146ef41178b6615742da81170ae215a409d815f2ae6040427a415f82021e5209dc1ad036a5394ab7818a822f16c41f8844f022e377c19f85b10f9e0d3c3ab8e5c822f16c41f8844f0b66394c3e4855d0f6604ec1c48ced0f7606f429f8197022e0ed46ef8dc7090a1dac43e886f27ae0dc46a2824b2759045e1f885b1089e16d4728853f021636a42d98e530f9215743d9813b0f7619e433b85b72ad629846768bd3022e315c0f981e51d9a3b0c29e835b1d9e377c72e95830fce1e44229815e822f06f40dd87cf08f20d5c959811704160edc19c91770a0d14fe2d883f1089e16cc72987c90aba1ecc09d83890a7e377a09dc13502762f4c1da8dc68a7f14fc0e38b588a7f0f042d885b71c8633b42d384851106068c0518b588a0b0afc62b44858b621f3c3318e5d057e3ce462b44538b62021c5ac444f890a2014227853f0aca1eec1f887d3037a16cc2db85f5170e2ddc3488b9b0f32140428282a703ca07e476684531135113e242853f0aca1eec0dd81ad271a0fc43e981bd0b6216cc2fa8571179e2f445da87b90d22192c5cd852b08f20a9c5d581f90692529443488d9117a11fc22793e0890b1eec35386bb043612141fd8f1b0b761b44301863911de200474480332a2a017c02184548da3157425d957d0f06539476446bb8b660fc435d84bb0aba1b4476481ad036a4c54212818a8da31b442af8ceb03ca3152368cce703ca314a29fc5b307e220342ae853f0fba1aec3c188070b661eec2ae87c90b62060477987b50f6632dc33c80f316e207e43684783835a06d40c58e9701ce0242242c5b10b6e12143c1480d8a7e20160dd8efa8feb546c10b47f383f203ca35dcd7f0abe35f229fc56507e212ec2b887b917ae14fc5da834f0f3114fe2b283f10f762e1c5da853f073e1e6229fc3c1179e0fc425d85710f722f5c38e87e50a5616cc5e887d30b4e16dca64888708ea21f435d88e32ad614fc79347b98f9e37122b2c7bb07e21f3c2d9814f0f7215945f084bb1bba1fcc6e28e568fe716cc2958d7f0b6633ac3e9834f1bd239ca3ddc3f10b661eec3f985650fe915a61f885b10b661f747298e5f0ad239223ddc7bb100e04041f887f3100a339c72582c71bb120161f885b30abe1fd672a8ceb058e37723f9c5b11cb6377c2d882c719d91f763ee85750abe39623eece4d0ac6391a3ddc3f1170e2f541638bb48ae30fc42d885b30f76397c729857117a51eee3dc8bd90ac62f423dcc5650afa39623ccc3f10b6216cc5d147979e5e0c4c76747958f223af475282fd1d511e465f18eeb05f63b4a25dc3f10b6612ec3c5c78b0aee2d223c5cbd10abe2f323bac5f10bc619fa2fac3f10b6216cc2db8e411c8615945e5415b87e216c42d98e5317a614f40ad8ef687e317d4783843507e216c42db84af1e1117d6ab68774808b010c022845487e317d42db85b307e210b478345f58bea10d43c1c5b10b6e12ac78445f58bea10ec78f45f5887a3a5ca7287d3037a33dc22a81f90f160fec0dd81ad181e17d49dd850a8beb3c6c2dd83fb0d4e17d431c88f1107e3b6c7448ec90066232a1f8c7830ca20fc47834641801e54b21f8c43d07e23a5a2fac6010c063b4a1f8c7831e3606f432993ad0bd217c42fa85490c821a9c76d83f10f2200ec40343f183ae0f542dd85b10b6a16dc1f88f031d12101411d8795052212a479186011daa23a441986c90d963c3cac18ee48f2b35042bc8d428f231e0c3298edb03ae06f49d685e90be217d42a486a70b6216d42d983fb2a5e025c26780191e1e14f43c88f2301e60a446a485791a951e461ea8f1b0b7617a432086010d9220cc41788e9116618e4707821b0462089c228821521591e0e3ba8f1f08763c1a3bac5b30b6e4bcc78f84471d2d12ee2d885b309762f745e9856717c912ee2d885b309760c6c72444cd899a1b5c3b687b28e1b0f242d887730c41097635185b7079a09722dfc7212081150e2df83130a851bde2bc8c8a8da351e440e88ea8d9f02a4056859e8d7f1a5c25186c08d6f1fcc75346b1893a2c02005c57100151a6e284812282d3182c0b4468b80a23b02344c7c70d751a1e0fc80f30c451a16584945c8ceb43cc17f90c48b1f02b40154131839204c207ac2c5159d018e2c78062801704d49ca92ed28a90006000800b01e9026e038809a8c7f1f343ab463d89d6132a2e9c63f0ba618f2310c6211b4d019e03380a08c8f0d3c42d94c0802f005c51f4633802e31d2316c0171d65186e00b8afc8c33005c78e45fb802e513a2fcc017214917de00b87748453005c1144147802e051a2f9c01720e104f600b813c8bdf005c6fc45e5802e38822edc0171c51175600b8d388b83005ca1745bd802e1a6a2d5c01727ed167e00b94748adb005c96e4561802e4cca2aac017288d152e00b89308a93005c9cc4547802e4dba2a0c01725ad146600b927a8a23005c9824193802e064a04ec0170139142600b92988057005c0154507802e) (ReplayFast.packedGroup 6 0x2d6c1638b34809f01cc02792ca8ba709ec2e987d98506440a33ecabb07622d12326c7cd00060074326867d0c361d5a3e7cc7d054d1f2613d87d90ba51b761e685110c59174e13d90e488f34ea433f427b84fe09ec2e991f2809f01cc2288175009e11e207ac0f5057e0b0459945d38f921f3c404865304f61e64147880d0ba64aa404c878d036206a401d818d105244cc8f88f9923ea41f475b95410db920a630589d08ba7041c3cc83cd0f92194c40488290f9e1fcc13d880d23e247d44eb86a70f1a00ec2e9907c8fe7182c3c186828ba71b7441b87f10fe6174a415cdcd058a2d2a414c79927522022412c1cd1161208e8dd831320e9208663b8ad0903b4f243148e8f102f1aa42a4480f81ae1aea3c1c67907b21e6c3c140f581ea30c236ac6d524012036118822f1f390ce62ed833890131f3c3e4834b0d020cec3ba80992a5e2dc41248807aa8e090a3f9c73f23d91f5e19586ba8f331f5c14187f30f32440a402c2190a16050496448038d7a12023f9c7990fe6520c3fbd0e504d242d23f9c7990fae1f661408fd48faf1e6487247d3966a0ab458247998f9e09fc13d91f304f6520c3cc47cf84f609f480447c984ce09ec8a547bb864e53f2185c30b21e51ee63a090168f33099c8a544e789ce0b141568b028f2f55843604795867a08623c8c06f012d1e0e19e85068ef31d6c3ae860b0bb51dbe3058682827b04f40de476b81ae00aa3b0cb2716a60d245994759868a366a3a7d535192232541a48b208aaf051c2ab4723858a0b246b742b5856a0b2c68f46e38f96156236ec609007255c208bc11716411b56189907e8da30c4c90346bb89520ba2347c13501460f122fbc5f70ab1045e08b85350a5a3632346cc7906260bec8d2462f920a338466c852b19b9145e0a48365828a00aa191c7590e460ba20ecc5172869033e38e87e718220f149f1834902161a3c34688bf116e21ac442890f0646198ca48874f0d96033c1b2862f03b11ade1e5811103791a2e84d83808d0f044c00b467590ba19d4827466b84aa0524a0082a48b5f161c2e643c58b5e0f14296810b2b2e4f8a325c113024918ee027804b037918e607186e32a8d188e27595748c43034c0b581bc8beb13bc93e45d5a122423426c90968b7701ec0de45b7938e1de22dacc2718262c841a48c16808b011434545b3808a18821ecc04507b116c60228f568b4f01143b04571808a320a2b6c0451d5915a60228f0c8acb01147634017808a005a042c0450109157e022909c8a83011459b453f808a3a7a29ec0450ba901be022806e8a7301147774511808a1b52285c0451f3514160228fa881a7011406944f5808a3a8225dc045258912a602286dc890b0114a434479808a15b222ac045291d114e022940e88a3011495c444f808a1dba212c0450a810cf60228622867301142884315808a4b62115c04525410886022929e837f01143ec41bd808a06fa0ddc44f18c506b62cc84fa832f011434583f482d30ea464541179af214ac6bb40f38a52399a022cf111d1203cc0cb8045022e3c4c0dd81ad1642048c0de880902d106f602285b10b6a06d629885271b19065e02280f3036a2c820b4c0450b6216d40aecd870a563612079c73701e6114402281bb035a1f3c78d87550b7612a40b4815d27760cf20aec033281503ce2068f1a812317ac3884045837606b4022842502450116788815d008a03cc764833909a23a247878033012214e40cb88c28123024479181b58e7e3c6a0cbc803062903ce78880911d92065c0798f22832f06f478d40f39d12115423c880311e23c6c39f8220808b011408b8f13037606b447b81228123011408b8f131cf2201a022c19708a206d408b8f13008a3a147408e83061a39fc27780d724fa024473e4045832e045c7898045090a06d408b8f1301e608ac04888071dce3ae474e422b861a3be2079c4511da101160cb80452b1a0cf2022c4bb1e3610340cb80f3045616ec0da8603100e039c229850b008a18ec47488f1108220fc9608ea7063a0a245d34045881a08ac022957f036a16c42da83d706ae23ac35b82891dd112ee0cb81171e2612162778806832f3c8c0cb8ef288f300cc021821f00bd065e18784511d91057608b8f13096a05745f4819688a3109440341b5836a0be417b82f5067a3af42128ed2867b045c78985b10b661144403809109de1fdc74841b5ab1a0b5c0da8807022e3c4c73c82d708f20bf479981171e2606142428e790679121608b8f130b6216cc556433d9e3616ec79e827f067a10347539409266111e62128ec8836b114c0da84511d89114e75581171e2613bc2d885b301221fdc749444f92ea31b21f8c25707090dc612a82a486730ce478841b5836a3bfc17a8eea867b3a3417e8e828673100c74441bd9e22103474441b585fa0c3c76f41978b6616d43ca95730f2e3ad20b4c23104563a020afc52d1cc9056e0e5852b0e3a191a09dc5750abe344208bc3f10b62113c6c081172afa1eea08bc3f1089e045c305813b02b6065c2d8816902be36a20cbc7c9036a2dc4aab838682d306ec3e787f30679057e2d88ced1b8e0e4c16c94cd1dbd056e09d81170b620fc42278a6119da1eec3eb87c9037606d43e784bb0ae22f4c38087a90a920eac76f83830d0e371c19e866a8277045c2d985b72ad616c41f8844f1ca633b43dd87c9037a)) (q (ReplayFast.packedGroup 6 0x67602e8187030205c400e8f2b051e005402e93a50d36106410e92bd00260b1c2358d4d0ab209fc49a822309920672391d14100b91c369058ad6849b0fec0978f6d04991b76a74827f1ea918562f08e6e8c230d7400e45d38ea606fa13ed0db04fa3ff2011c24906ba008a164c3fb025e3db4a7482671ef50a0ea74861704fa409420684011e89008e1248243040a0a0c1fd805d017626e42e986810f5a1ea430882c90046247c37882228c2326e402e829904f613ec11185330de23df430a45d387f61a043d485d3025e3db488645d385320d2c1b9827b0199140e12f82a28963194c28342c9825e4a142588502855b2c941648d9c85070ffc12182050406081c124835d05050a761f384ae8507017420e801d051e00541e68419050606c40d481b70532048c29e83b7077e203c716428380ba4afc1478015079a0a94a7986dd0d021e8c0df827b263a13ec2ac8223125e14e428984c684f70a3c00a83cd023a047c29e81bd06ee0eda134c37700f6386a0d6c7a3037d017613d8269035a017498a85d284f709a40d6805d262a1d22134c1ad279e017602e827b0f85017602e81ad0c1a4a6c008948104f60ab402e81ad0c1a4a6c008948104f61f5a02ec27b04d201742e942819b260d146ea405d835a0a0402e956f101606b4306929b00220a04123820700ba1a643e4405d850206b4306929b048e081c007826900ba1d0c26283f52aaa04ba140c1ad0c1a4a6c00983cd047a1d140d6823d289a183494d800f04d201743a184c516d63b2c1fa84b10546097c3868d3084d309ec1418281204e06b414e828104d209ec02e82470e461f3c417812f1eda1842417c60d25361a64123820700221f26ab781070ca6386c3e485068f9f1c8c34c829d035a183494d8247040e0044ab7805d020e34cc2a487cf10174f949d647cf9c361f269ac84528e470a741238207050209ec41f87231ffa0f3c55d83ab16310a76140828304f6409c0d6823d079a183494d8013053a1d1634c931f2552194c12f81b10d061f2425d429d835a183494d800f047a0a04134827b00ba1d0c3a2944d1d96184414e87ce8e8b06b4306823d2aaa0a8a3a1c05d07fd076602881d8855f0abc3a2920d0e8648123a2c7410e8a481a3fdc7d50d791a86341876d0a0d19f62ed875686df02340458abc80bb06b402e931503e618343e142afa37646dc39f91b482731d04300813880bb01741b781ad04f61f0c306929b002219f4a4082ae8cfb183441782a725521fa223cc5710aca1a0a157c7d7055b4024135914a80bb086c1b7824700ba02643e1413381aa31c202ec1ad06de0fec30694e525360044016847929021f5c33e86a10bba0174157880b20110176021805d0ff6210442582ad052204cc55d484b956e3adc04690128faf09a41408fe688f306b4306836f020e11e498f87750a3111e61e681ad0c1a4a6c009801106de194c70d84790cfe1a0c35c92a9097606c43e4c7d726951c8e16287228f87174c3a4c2832a510b1e16382c505923782350d12b04d63f82326c6a10c9919f67bc826b1e810dbe1b7867d04f606b43a487c303e207cc008803f0bc2098c0a094208e9306b49e7836f8cfa09ec0d6823d0f920dbc2408317281a000c35e44858c7e1af21b7c27b035a08f433e8317035a09ec3e487c30536080c11e94e10d7a1d24242875d06dd20fe08381ad0c1a20bc3ba8632905f06c40d4956f031119f633e882f22c920c62ef8216905f19f448d93a3035a19f49e747b98c4e251a33ec27b0f921ee40d6823d020e1204416867d0ba520b635e8003003a151c37e863e8f7309ec3e487c30536080c0d6823d0e921ee435e84858e9206b424282851f3e02dc20987d391e600d2242c7d9090a1f4a3dcc6bd0f711f66a70812686df0a04141836f20920c1459047b98f7253841b787d38eba02ea3e4c1ad047a55bc09347b9879e00d4209872385920da4391467d8cfa0b141578d3b07622e6233ec7d90cf90dbe141828106dd1d263a4828305024012242c7b9202509ee0d6848504f64c4c001880284f706b401e827a8f3307e40fa84a9066615c428345dd8fa60b141578d2a84f709ec2ee47499ff60a148dc45d3a3e60a148044597a7261062242d4e5035909ee0019312835b09ec87281ad0ba50f1e5a382c51b9506b60d687c904f61e642cb944d1ed61d2424284ab012e026498f92a9001e00ec121834b01ea0f1ca74951b07e920263f482a28b2f09ec2cb90e48fef06c40d4818c8b2f1f243cc81ad04f60f3404c859729d24f247b6812f015e0d2c0a088248b2f09ec2cb87f70f9202643cc8699020e0d2c0a08453101212ec3138548901306b469945978f921d240d6879918fa3cac242c681096612b404b8099039e165c09780af00764d44242834a8e931d249d487988e9306b43e4827b0d0202649e983ff1d7643e20d6c1ad0f32202495481a9036e1f2434c8f2b29ee025a1edc3db058a0b0461c8c3d0a5630da1edcc6907b60afc3a4482982fa05cc0de4809883210743e48799035a1a64795809700760264251903f27251f661d38ac48ba709ec3ec41ad835a090c19d41ad8ba61f2404c841d0f32041c3408c7d0eea0cec7958207012e00ec40482990c5a1dd4340952f013210649de94f3095e32cc1f384cf035a20364978222901304bc15284af036206a42cb818c858f) (ReplayFast.packedGroup 6 0x15821edc699051e00541e683798cee19e43d182bf84fe06fa090c02300aa0a3c00a83cd12364c7c9d6804b042e177c2f485eb0c4e04842f987550fe64e8a090c05d0046015448d93ad263e012c10b85df03e6189c2f583cd024236ec15f802300aa246c98f93ad00961fd2090c0550046017448d93ad014e06dc0d48bc306be0482162c3cd05460a9402587228583012c10b42bf8f461092142c59f0245015613e8055274509a6134827a84fb008c48d4269850a3d520f2c1f103e6003c418405580ba01543d1865300460cec0f2802300ba01543d1833b0cf207cc14780150ca60f3434c81bf04fe1d041af80570b6a0ed404c827c83cb386c00c869a80ab0174134865300460f341dc83bf06e60de4341860d0c16015415f82c116322d140f281cd058a4e3c19ac4f5181d0b1658c8b4306a21bbc89390e3044e0d7c85882990d6d0156011805d04d20efc1dc82550d02546c32986830c16183434c8373051e00541e681cd066a237c36080f5094a065c16290470b5602ac31d810f00a90b1660b82c515950cd6011805d04d20efc1dc825506f21a041b981cd0d320a3c00a83cd0d820cd49c784f5112a06dc055868e866b11d4340869900ba0ee41bc83cd037e1c5c13483bf1902073434e86530d06178c1b987450d6e1ccc14c83db066a0cfca308acd187a305c0e48b068e8b1a0434c83cd037e0734a8d828f002a13d41af8735112a044c05580168e831a641478015079a176c0df469b851e00541e686990cf21a6c71d473b8392528a171c0a305c51c8e19e82168d3b30fc1628ada8d3706fc19e827f042d09ee80c9025080a3d0a011c69b004609ec98f93ad0096029c0db81a9051e005402e868f076d1a6e011827b263e081c9d681b10d320a3c00a83cd0d3638b49d184a90a911a6e011827b263e4eb402580a7036e06a4147801500ba0efc347c5ab02451586387805d07121a2c9a6877d0eee11d4263859b0ac203343084561a6e603341338b210ac21bb48ae468d8c9e18fe3bb85068ac335cc1628b2289f31aa4397850689371d6470144138e3e0d145834139a48e47148c79243027244e21f5d31109f50f1e63c868d135e447a163c3eb0c5509ee13d80230d320a3c00a83cd00ba0b1c9d1860d2ade194c13487a30f5a1ea40df827f0bb61584a72929b0022386c1da869b047a081c14c86330a721aa495384f927923dfc94a83c708260b145db8df31b2e37bc6f38ded1b9a07043474413882618fa1e3c3c709351a6e02e802327461eb49d4944d0cb34d5425543c5826a0f121e3cbb11a6e19641e3876101160b143a08dd48cb3101490a921f09b2486231fcabf16ae02347fe456180ba008c13d82c72746183414780150d320f343d193a909464a6c00784190b66205c1fc4131839204c43df892a858f008c16393a286ef0de41dc42c784f61834aab427b8ac2090c14c82050406081c12480230d320a3c00a83cd00ba0ddc9d493a30ca609a416387a30a921eb425485390d5209ec95393c90cb23dfc94a863f277a12aa31fc28f002a0edc12a802b013201021bbc24904860a64101820700460f3402e83bf0772095c1bb837906ba20949d18699079a06fc39d87348c23359c6c58d870dee35f2024cb67163a2d9459480491661158602e824300461a64103828f002a0f342b093a30f46152435483388ac30174121829900460f341df83b9039a0ddc4588339883210742519392858f1a641478015079a19e419c41ef894e1b02011c02303de1a6c163828f002a0174308943b048e081c10287230e8a0a943e380030c7e158434e86d9214d1d169f280a7051e00542d547239372007415280a70e8a1c8ca7093e48e8b00f404b4611804607bc11e8611054509b67bd826d1ea91d0e0db81a902511a6e01181ef058e01741db83bf0ee61a6ca1d8247040e1a7415289b90362029c1c38e170e924c849ee81f68d3b0a3c00a801d0d3a186c31f469b80ba0efc01181ef051e005411e82a300061d0a30ac77b0a0d0ab61e685b325f10876a4c8ac083df0b1c011805d03de0ab434d83b5267618549fa821c8d370ab402e83b9048e095415681ef051e005410285ab024d0ab60f781cd00460a3c00a823d06ba007415381b7015614f4091429b807a1e320f7c023058e1d141238023058e1d1402e83b704ae0dcc42883bf13720a3c00a83cd040e080c14d87c3007e07bc19c850701760ab4288869a8f87080c01182c70e8a21444dc929b0c1e1d263ae872381761c8c156c345069e0ab23a2c23d06ba007415381a9036e1d1401f81228e8b08f41ae801d054e02ac0db81a9017601741db825510a226e41478015253617ec30781230b3e03641118b690de2211a34dd0870d360bfc8ba82851fe9185630a93128e87007423685608e8340a43a090248e5b14e422a93488e47421c386828528dd1c367ff873f20051a6e7e4828520f11966010810d1eba03940df85390e69193627184e124990b1e011805d2ade18341478015079a4c4c94d8013058e1964326943b054a06c40d4846b257e062a32cc2c70046183411e8808899316cc1fa446b876e0efc35d8e2c858f008c306955484ff1cc43968506833b4bc40ce424d8cb206fa10ec913058d067624995248047008c386824906ba1c8c1218205040e008c1e6805d013205c40ce83ff049a0a6445893c90db9))) (q (q (ReplayFast.packedGroup 6 0x1d4c2b885f8834f069c0c4404fa9f6013a319c1070c6518b6083862c873b1bcc1ce453d839a14f221ac475086909c61388b1089cf139c39c469d873e1a72138c39f04e101560dc805480470a6401145fba97a17ea13cc00304f1211e00195188a33041c28c42d580060b52335c0a70cd520fe33c8677020e141a19ec1f9067910463f28410873b0e7485941c5838a3222418cae31e6120be0e68d468f1b33145fd82cb15d909d613a8c6e8b0b1e342c28bdc902f0c34187907a90172bb41658cc48c9b202c32689009017490492384e5211d202618782f921a120166f2857d176910d621a868c89b7136c91f47fb841e4aa231ecdf5075e2eda2fbc7db1fe50a062ad863d0bed0466140834102311fd61a783451b2904de7c891d123ba3ffc09b91da8faf1c7c32347cf81be06f20afc15f1cd519be01081490cdd16162c085851cd91f260e186928f8710f47d246938fc23f4230cc7e12b0e2432178c2f11ab1184630882c31acd093e12789c488d7186435e869308d51efe92693810ba91e362dc948b0f1903ce297853501e51eee5d08d63075235ea1c7c38f1ae9115622a856c8f1b06542ba857717b11aa611791208cfb15e42bd8bbe8c3732fc670834f192d17966708cbf0692329a2a4c6790a92027435444858bca5594242867d048d1216ab287fb0909179636085e50d851216a598619090a113c30d467d83f207d433c86770f0619f22f2c695020e17922f9c7870be5082e0fc81f503ba082a27cc4f9037d1cbe651872f19291ce634e873919a103a600180e88f17176c02e879b037d10be1a88749199d01f603e842e8ef70d9c680476186ce33b2211c42319a1166e2a7859a8eb3000c07486c086431c7c432891106420be43a5468f8d1e1d6466e85331a291d66297853119c11d261a6835316411d1623687051b8a1f1439285490f611cbe1d48b7c8e171f1c3da46e38fce1f8468e469d87460e845cb469b8d361a7468a85271a111a7634e85231a191a6e682869b1a010aa615483be8dbb302c6678347195d0cf60fa833c8d3b14c434dc52b19f91a3e66b8d050a6a34021b3d59306cd1a369189329204506ce0d986e28c57139c5cf83a717510e661cc8b9e84eb15e43154271871a0e945ce4145870a051435d83808297052c0a4877e84df09c413a8fed04de3f6213ac275050e42ea221c2e9214d10d62218435203515ae33f8e531c9215ac5e9467f97b61e2a31fc5110e1518ae2c28b78811f306c60a8c1d184630240478c20821315f408441fb988207ec69e46158e5e18aa163c72f058d177662d8c328b6f0f240de4295984e0a52028c05102260fe22dad1c11f1e102c8e4436d967a0db413a8287217d169e2ef85eb0e1507ee0fd8da08ac3196c0df44f5a3e6402421f91e6852b16d459083530529082e10584c889cf0e7c1d583ad177d132633b8679013a0afa24fc7a31d5d11ae30d82e088cf07e40fa82191c161e52212c07b1131105e053855487b70dcc17385f11cdd0f5ea068126870f144c0df42c980f6098a13dc3870eee1852134c5710cfd026e01d809a82430c5431f405d8bb61d5202ac0db0d75007630583d90e250056288947080070054090827b0d7a0074001810707b5005613d81210d86041c00a80550592186435e80030d2e4c4c94d800f00ba139c1fa826880bb1a4c34b80030f8e041c30c84a707ae0174989929b002217741dc82610862244c34585b70b350cc60c0812680ab09ec0908107002a186435e87c70d260cc402a916487af1a4c2fc82e080ab090c124805504310cc6007801904c226a2164c27b00520486090801522c909ae02283f884cf4e5c10c4121820e09ec00a805d0242099cab7860d093e4a6c007801129020b243d1833109ce09ac2d984250a920fdc34b86a88663041c13d82c90cee099c306805d2ade127c3d1929b001e107435c81bf04fe005400886bf0162520400984190b664c741fc882508d50b2602e83b9077e0054133860d25360044a40800f2ade041c16482472a361a3410c868b06624aea164c05d07720054133860d25360044a4080132ade127c083951b0d061a342f8868b05d209f6195857084cf005413384e7049204841ab827c84cf0054124824314561062090c01500ba5394121824903f207d413387a302420f5c19e817b02e2142a133d4e5048607e40fa8249002a520c13d805d077e0ee40bd81710592105c27382671eda1eec9e494fd070e046c9a684670379105ea72824303f207d412484170946546c402832d0b4d105ea41934d0d161eec20b426d84da1aea212c4c91c160fd21edc46d0a8d0f5e964801500ba5394121824903f207d41df87a302421e521acc04507ed0b26007949d0c7506ee1eb81ba842318ec10842838bbe503213ec015048653f4141412182420172133c01529d21b7413394831ef509ee00a8e8684db0ccc195824682431e8c02a40f5867a142a02ac1f903ea0cbc1ac801d037d008ea7d81a92a4617a42854015802a008c13e80f500aa04bc00a931f1eda008c090826d25ea09ae7bd826b04f509b602a82c9263d048600a8055025e3db41364015824201541478015079a09f434c931f07b61ca49d186c10ae21fcc7f443db84fa4e8c02a827d275a06dc0d48121263e1a6410681ef051e005402e83db07720efc29e92bb207e3bec19f8e31064e) (ReplayFast.packedGroup 6 0x159e2b585670b022f920cac58503290fa620e83e9083123de3e287cd09f10fa61f484ae91e71c54174810d0245202638a80550245057e0af8b6c8873202421c48f1a20a0c44828487389ee4b4c33a465790e6195a404c80922460bd48d348e991d223be47782f91e4123be8d282f5223d23a6903917d05fa43aa473c7c50f9a1f4427c44338ca210ca2dbc5b705d1057e079815e89b3136491b48e58b66141a222d0ed209e05647e944418882111488b831120a910be2178ac891c705d43c848d79f62487c202925091970f348b248c79196231c1a783411b5523361228024905720ac66b48af915e3f2a465c8c71b2e0d146f948af915e40a23ddc7bb16b9126e24d8b211ada0d246ab47478fca30d43f28746918f2c846b383491aa9230e7cc80b7201122fe6d683411bf522b602281bd032e02a401548ab808a06f403b802a8937126c1a0834f1b5d229e0018426913332ac68283491989046608c88988feb378c3fa8d648b7701dc2dd48999642354c1a48d628fbb1f74724406f80de4b2a29fc0d70a7d03ae0758bc0904340847a1840d20491eee0438bd686df091c01240eb86de03aa3b4c769185d1ed60018ea28ed330a4623806718911d2639288aa8df7118c0de445388a653d236ec8ad16ee021c56846c39f5602dc8104695959a532456a415382a61eea2b0d4d70ac239ba2d1c5110f3616cc41f445388a630fc1cf8c248ab32e0c0448ae488a70eb41d38c1688a31eb49e244478e021c2428343e589ee145444c435180de0252140d1cb238e111c7fe41b58a72131a0aec6990bf504ae1a88c3118320d3c6274093964206d40ae40578f4e1a02012c33b089e0094083805729aa1d74ab093270eb61de430585110e4a1c9c32886772632049c9aa84ef0502024c2d14057804a0f942278003250e4c64093874303a204a435b8dff1dda04ac02b8bf3180a2fbc5fa834910d1113e13c833a88971b7462c424d897a144c12643e5804a0a5646f833a85274d3c229933a817302e4046808b157d02e65e6808716ad01d65678c3105a23132034c4a70d01009698c812701ce1d24a658069004a01d408380030526024c05c4293820e1d7430593272ac21e2c282865311d64cfc14940b996e630045f981cb0fd6041c9938661180e15f4225877917e2194c1c240758eba38643d48101020e01d2049c10100eb1d7440a8778804b1d240018c0517e63004563802516e6024c0018749158e00941f2838916e630145f98c0100d2049c073931917da0efc1db834f0ee61eb44438883104e2cbc5ff8559295e01d425e8bfd0a563e44a6480b91ffd00963a48003180a2fcc60094cb0e86049c98c9291104a040414a81bb17fa2fec5f68f910de202fc01243e580061d246028bf307ca2dca049cbfb0a6215dc0498bec87cb2fb41d0834f235d01a6034833a85272fcc5f78bed01e22fc209bc40d1f4501a603481368333076423941378e8622cc09b83e5033104dea59875b08a2532c3a18749024e4c6494881cd104a040409481bb052a17541498629026d0666a59875b08a21d0c3a48127292e17547b6941d033236e45638769205e02dc7d943e5a9661144a65874901aa0f9441083bf089e1af49d182610d2a006437d43e59a5211443a48127263220841f287b10f6a542c27788a687cb1b0c23a8749024e039c0018c01158e2dcc5f98bf7180e02241d483e4904352cc0838113105a2c34489882088a3049c3a18451116522e60898f311ebe085a45ac5290a5e317a459d3ad22c911460ef803b00e6535c28484508e9322cc09343518e9237541a88d62885f1d242178c949167525c02b415d82ba2c82456c08d01162aca44dc3f70032226a455c72707ed102e9178fab0816490a44ecf65080a442244dd50f07ed226627b84fb0a262c3237dc419083a128c1fc46f5837e16cc39a444d889a12ba2ebc6fb0bae1bd244bc49317ed1c363869006912b0c3c8d948239ea649c206fc0df070918f641190d887031954175436587020e0c12a836489c329546f2438b87160e8c6e442c3858618f46b34153912a375c1d78bb2806f054c270803690ef144443b489587460e845e4455b8ab60fda36acd5b16c635ea346d17b05f641fa222c30f11fd110636a90e8886b10d4490443d892a273221ac44124961114811436d886a10f4346431b86362f72145c28b06d921de3bf85d290eb0c3c3e4c2f5232d1d9e6b38d5f1b16361c5d284770ece15f43e4485da20a0be486344d589aa44123e7c7cf23e9135687e84d521f51f3e26a91ea8ceb134c33a47bf909e43ba2add30f0b6506be3cd82be834f06bc0d34147828e156a339c17b02e206f232ac0db0f9d0b1e163809c8bab0cec954916489cb1f1479244db8f7e175427284da885b000c57f424d849a10b22dbc0df01b616dc173442b8ce613dc2f8842b099d093632a824c890f121c42e443da03a10f49104487a5e22d6c2438e4490e70be418790ca90e303a42b2466d902a19b2391c5050e450ec61d883a51ae521be06b8b1690d70f2c394857090d34714433d1c9080246f215fc3cb057d055e81e8157213d218e9a4892e90bf04bc99d8f2c90bb2d6472184891cb5216e67783c319d909967bf8fe304c909a6305826890af177c7dc484f909e0c3417a906e909f460417d908482a3000c0a8484ba1ee43fc21e8fd48e73)) (q (ReplayFast.packedGroup 6 0x52e3c3951b0d72041c290811f08320d7c498823101fe03ec0a542318d72148423a84a709461064176835f066e525c19f8099077e08c422988ef04ea1cfc63143379262106408f87872a36041c37281030297052c491916482974e5c197854b005615c40df814b0d6d0bb6a8d8931066e1614176880522c914869e7869509f6546c35c84a3094e24ec0e68099077e08c4229852113ce250a34ad51b0946129c20c93d5127607342d283e5067217522eec4191276531c0e685dd0b49157e398855e88cb1dd42324231aa36106460792f7272e085473482308bbb0f9427d876709ed121e305863e846308c400184870f861d82243c7f3090e23fc57442318ae608c2243cf671f820bf47c44017836e005a13ac5dd0d2a1f742438274929b0cf410c494b8c521062476c3390485121ea648486915f0ce41b747f39f7e08bc11d80b71fb51f767dd80b720791d9e2d0854f0de913764578b20856b0ad463f42b395962c641598afa85f319d436892f7181e1372024c5a50ece065417c80488a43148459045738ae6361c6c7857f1b0115ce2b98d7d0aea360a2b9c5730af2362a185c43906161f72222c7f3088a056417d8ff68fe743b417d917e89930f2c26447838cee1e0a34fd0c306010b9e1738cbc87df1a7c1f743878c9e0e1a011c1b100451dae0f0876a8963077c25840cf8a5a033a3ccc1dd0fe50c861a283208f0707743c1478583c21e62310c03b0c411d160838744843b0cfc10e45978b2e091a332ccd10f0a346a244c66511da2bcc2448cf8875b0a9c28181b126950e4e1d5827107262eb2173c39f07260eb46df40df85d2037c173494992920eac1d08cca92932e441cf8bba86d30da4666493ba98e09aa448ccc11dae33ba43acb8317260b4455a487381122bb242ec65316564ff242dc5671fc6217a1e1c3c310b51f265798d1305a2332a0ddc33b0376251a03dc24303f207d407e8103023a047c0838419272e107433e859f095e01ec09741bb837655bc3ba832706ae1c54216c7c910ea2172193d56f049109ae98e8419274a09aa0ddc949085a25249e7830110e60d7c08890b7060219d419386d11276224460781ba9293215c3ba93d51292183431984809293251c93f88730cea4b4c406487390e6251a232c41d083212bc23283e70de921ce340891f0eea25249e7893b0cea13dc27d887310de163444884ce9293531c93f93d50d02247c42b877518ba21cc3068633053924ee257893a873309c46ac83991929251e0018b38928b021c64c489f8006326a425c08b1571205e2b9889f0b8d0f0e40b83c309262bd240bcaf3092a344a31ec2a509010fa65dc8715022215a21bec1a704250c2e3e4887510950a761be841d08320fa414e8734860b360c6b283911ab90c0631e8301060a0c2c8274305860a0c0c82e463d8c7a205c87183112099225629188be861322547708305061243a244acee1112a43724a1c195127d0c061838301061242224a0c419083a12841fc433789d60cda069c03f01a5195632a82e48da31b4451889b320ad24fe84190ed0626482213ec3cb04f91b4684086d121d524f610382429277067422049398b1e11ca17fcebb05fd24de9ea82a480cf35646b58d5100ce35a2499cd251f7913fe89a84ff226d03e607c835e92630f2ca62456b8ad64414300910086eb0cac1ba81be924f41f418991f4924b0f2417249238bf62ef4402407b80f622aa490c7a1057e0d7a48ec29729f9246e7d2840d2451246627886e5099d0a5e09782968987130c05580af07e50a5e14b8f6d0bbe4452482cfb105fa3e023e1c8ff0f863d0a47fc22f10951b9637284fa8d1b1a3418682f520cd1aa67d880b7205114862908c228543115c1504521983e2b2c61294890aea1482118c6a9047608c47b346a98d523eb217fc8ff251212542488b4e85f30bfc290908305f241b217fc52106220bfc8bf42c7858e13e2480c7a726a90a160e88284915f1cfc8f648318dde516239fd1f50e7e47c219bc539066d201697c82a68f9f08ec1188f608cff2ec405b88ae859f279c33a8d74859b1f3c8f6407580ea0b3c5a882cd1665159e0978f7f1e59137626e835e863719fc2b3831a8cfb28ac12144878cfa201207cc27f01f110f66b394c91b0d0b3e16782cb1ba50a5e0978f6d0a320a5c150419d890e067421e48138406090a352c6330b1f06c40d4818886fb0df420e44dd906206ea23bc4570549102e03c9552880f16cc1fc437d8d4a1062194c40b080e0ca42068fa68653101c91942f786520cac1be84dd03790bc617b9054849f0bc44098477049d0bc623b82f1102511ee47592d309e510f621e8b5f08f65492054c0a90b1d1a962b886a5037d23fe75d928f1c2503e607c835e8c2b14cc2928e7087df0fbc30a430f91ae0c3ca7446fb8aa21bea32bc1790245190e47484d510ea1f3a204c6570c85101e20484071f5905e60bc816f03791b7e186830f212d0e1e3d086df191d0cde708854f070e0cda47ecdef1a5e36d4a848de689bf23bc26f843891df23f48f747c9a1ca45e417e91f48dc3515c38a83818dc252121bec1bd06fa0e02304c2e70ce915ae304860324a10b1e3e382c689b3006caa443378a72132a179c33705e61364179924689bf23bc26f87c922090c6e33f831b0ad523f68f684df23e9161612992af06bd0cde92083372499) (q (ReplayFast.packedGroup 6 0x1a243aa84e92a71123e2478b868aff009c5c64495956a12545c3456d869e2df224ccb8509322ad22b1cb9109272e1c2498ab48aa72ad43c081d109ce2e0c5c884930ded132e920953124890a663768add1f8504960df832b0b6103769a484cb01ba0492131cb210a4a22fa0afc0030bf903ce0af8b6d01e61852027c299009d09860ef850904c6098422b85688a9711bc79684a30985150e29c84f9099d0dee39b86ef002a3e82136d3cf0c1a5554306929b002608f43298e3b0d320f342a1837b04da06fa2a1c23d0d3218341d686828a7f1ae42a44521897a1ae4a978099094a42bc96a81cf27624ef4780856d02e6546c49781971056185c0018cf51235144e00184c089c33ca470d44dda63a074402284a503a24e941f9438789ee0e1c24d81be870f13ec1c384f689833bc45b944bd81320a1e7bb84b28173275c41080b9050e1352132c4ab0cee19e435c810710ba099440e944c84cb12ac132885b2a450996255847310b609920b0c1c10112058224bc63b0f710bb61768bf68917122c200840d1f69122e92e84031f890e6632d8260865f06fc197879482b30e642458cd282af05647e7815682b3420480881592405124636f88f0891b249c872448b99be124466e43998732122c2468d12873333b424b8cee872b1fe466642fd872a0e8465842f184e20bc417e83988937144c31286db0e6911b60b6822088cb36246c586671af9024e24d88c7012614c444a4439a38a185c08c43378f8e1ec209dc3370ef604ec6764337866e1dea218c15326962d02203c5b307ed101623688f285830b0447443f98742326a1f2cced193232a45c3864919810eee77e913d19450d361a685770aea2e5a1d8cdcd1b460d2471143938a8646b489482fb21510d3668b858317210d0e1a68343194902462ef80908717130c2b3407b89ce01ea0f3c1e7170a0e8465f4367853e185a0f3c39f07562eca0eac1e70ffa075218dc6170566045a03dc07b0e5d0c2e42787ed0f7d0bf6658839517050bc61c98398858f52bc1dd42b385820aca161c6030c0217fc89442c185860bc420182c6856724cc15982c122350ace15982fd1f0e10148cc42f19ed23f12163d10b24ba0bf48cd42c3880210341598f8305fa3ed2160c2fd23450ad633a838307310ace44e840d08023d8a14fc0030c5d0a7634690cb05e243a2118c049046200a203ec88b00fa22c213ac2b50565099e1c584e0849f1f7c2e3424d97fe30042b18c06846352cc3aa41b38f9e0a7a0d7cfaf1f4a10fc7a14195800623e20a3c7a70295023e04c817d0f210206437805080f70ec43154049809202040a3860b00f609d43cd80490ea6052203dc081123e01ec1ab808e80f7051c04087050e021e6c024807b032a531c14e4195879a1c143cd804908c905260748481079a06fa0a3c14706ba023a0a3c0810092023c0a5814706ae4d540a4956f0296088c240894705e60f3496984df0f4611920a4c0810092052c0a3864d0445051e040891f009202040a584fb00f755bc03d808e81030124340406987721822024c08f06ba023c08380490cee19e435f841d08321ae40408069048655bc0a394c7058d051e121867925360044aa98013001e55bc1fc85eb0c4a12ec28181470e224d241798208828f317449a81b30b6501a620c8e8f00d10206047841d0d72106402486bf0cf219dc08387a100d2090cab7929b001e531c27c840680d3106419c94ff09f1014649286ba8093023c20e86b90946020402488ed06ae106404780490486014ca7f878728e2107403484752a360cfc0838267058201440a381bf0a26553c2a982f302921c540dc853d077e0c2c3084149a07e0efc18d82c3127e18420a3c78728e20cfc08387c5264618e42cd81470a7a4c6c1df93c3049e23bc26e81950871051e23a903f077e19d4326861080931064a8d808f0c1a08f4341929b001e0fe40d7860d2536004c341864f2a361e1c25893132ade51c420e80690cc20cfc174844304621774417868b125e0122040c78728e2023c20e84a30d7201a420c951b020e02040a4824311da53fc02981bf0e66144c16084f709e20404081814682931e1ca38951b0c1a55bc94d84f7001e0fe41f285151df502063c39471011e106420e84a32a36041c3e5864f0a0e183412188ed00a60d9c27884fb049a12f428a81b90efe0d5c133859f020613040a4825501010d9e04784192a36041c3c3864f0a0e183447687c5083a128c03480511df62c320a3c1470b410cde1b3857f1a2d0be6001951e858339a432894f9086108260018cd48373026401d88e2811f023c10481b908da1e6c3a9860b020e1064465857111c906e63c382090c161c4c04782090832041c17c81ab0faa06e4a7f82c102450be6a8d873885db2fcc60386f7180108260478e05011e0b841ad8419185a349c10491648583040c07e85fb22c90ab643884da84fb4eb416082a284eb1dd43884209855a0a9a0d7c27d0411023e20e808f0675052e3d681ba811f041c35c814b0cee19e404781af06bd023e0a586790cee1ae4083808f023a0d7c49884c904fe252ca5584bb0a7d023e20c8275029619e433b86b90946129c08394c709f64f549e7835f06f2132413f82bf05f2252c3fd84bb0ee2303c0474275829619e433b86b9020e24820a5c78728e2052a118c64f0832531c2b885130de9) (ReplayFast.packedGroup 6 0x178c2ef866127920d5c39a81bf0ebe01f40018d35192e2b9c6708ce3197e071c377861880fb185c1b38003094a17f403e8117877e01ec4eb409b86ba178c30682432a5e551c04c80490c16026c0c08f3b2b220fac08b83c700061a3a04dc0990c1a090c0fc81f50092182c04d92d50a4254149d8409b8bc61834121952f2a8e190402485df0956026c44d885b0c6d026e02484ab013254bc30682430bce059401d80a90135059681f8098813707e40fa809b1049045e2ef860b0092183412185e32a5e551c04c93b106ba19e40c083eb0ae640fc08b889b0636208a0abc249004905160c88157004d037e3d38486819f538412240c1823a069a03ed2d50955009e03e80df1716009c5c885851726237c5c28145172a4d5406781650182103c2928b8d0e4e094c0d582dc8183059455a85851726037c5c58027172205145ca8dff1712028c5c393550aba033c0e8807d111a223c44988a31212204422c845d08421ef43e08b8f27de2e0c5cb81c7059603045b9843f06ba1e3c373875c82cb16145c980df1716009c5c88145172a37fc5c488df170a0f7c1f0857e828b037c5c58027172216145c988df170a14cc03e8faa81e3546c11440df956a2e0c1278ab5170601f407482b916f60f340788b9701be2e545be807b077e0dec13c40df956a2e0c15c8b7b079a144c074896706ba08d435e86c10eba4c9c3bc83d914d2194c06f40f1956a2e0c15c8b7b079a144c48f80f11722033c074896702ca065c5c28b8d02264d840a240f1972a0d7424240cf88ea444c2b1407d80fa2e3406780f127aa4c741188b9103a21adc5bf8721123e2e5c55a8b83038e09c45ca8b7d0c8e14b41358b8484e303c41388126846303c4093807d05022e32078c07d171a03c41188b910503124c0cb8b9504e30d74289423181e2033c5be807d171a2ad448f8b9704e22e1402c8b7306ba08c45ca427181e2047c135c5d110e903c60678b7d0e864c640788b9103a2247c13586b7172e17445bf8b8701322e4c340866704e22e54377834523c613bc14040f1804a01f45c68ab501e2124c0cb8b950fa6091419c8545172503c65c284990a5203c2135cb85019e09ac5ca8271a6aa13bc3ae426b819e247c5cb8b7d00fa2e3455a82318a5a240c5c141978a5603c203ec197170a10645be811300fa048ca6381270b0a2e4c0cb8b85067e044c9b080e912ce2e1c2a98b97028b152413c407d832e2e142c28b93028a2e54089936101d2259c5be807d25d6532c5c18b87069e154c5cb8549105901f60678b7d032e2e141f38b89028a2e542c28b9311be2e443f28113170601f41e687d107960f245bd947316fe2e04138869123562e3a03ecb83023e0cfc0678b7d032e2e142c28b9311be2e442b1811326c212fc4b3806f170e01f441f8b970d3a1bda03ec11f02060fb41f3826b046213b4277932312261f142ab807c84d708c42778434828b033c0cb8b85028a2e5c0898fdf04a61c9c9b08e050eb613b419f8b8716fa531c2a9826a832f033c0898ab500b22dcc0cb8b9506ba00d4393825328e6484c3ab424f85a22e4a0cbc0cf156a2df45c181c7069e05940e8891f0b5e2e5c2738b8f0b9a1bbc3b2855d0bed05965c885630a6a03c2067c0cf10e904b6a708248819f2e2c0138b91156a237c5c2805916e62e0c0cb8b97049e2e3429282d7019e12145ca40cf97162ad40138b9111be2e1402c8b73032e2e5c12780cf16fe2e2c0138b9111be2ad45c2805916e62e0c0cb8b97049e07445c6852505ae4a32067cb8d004e2e4446f8b85170614940968b8d156a009c5c888df170a2e0c0e3816512d20ae40598b7b019e130c5c484a508e104b608583490fce16b455a81c70782009c0968b9085af16b455a81c70782009c5c8833f06ba0d5c5ca8b7f16fa1f9c085812d8de202cca488915117a068c2df80a1025a12d482d8b8e849f2ad45c28b8b004e2e44943835d01322e5429986c2832f2ad45c181c71716009c5c888df170a065c943835d06ae2e545bf8b7d0a661f5a0cbcb8b004e2e4446f8b8503a22e34292824f172a37fca6e835d033e4c6439281970c2d093e5c580271722237c5c28b8d0a4a2e0c55a890316f905960138b91156a12545c988df091e2e12013c5b90ac62ad40e485b901e214c4291852f172a2e345c2802702263f7c1ef8b89014605145cb834d0fbe214c2e287c111a6242470286e700f61e4a0a2c2530e4e03a44b385ef0a0a06fc5be92d316fe0f245c18b8104e20edc16c8edc81e32ad45aa8b8306b62ad40e480f1172e093c46e88850b0a2e4c1e68b97028a0b5c5ca41458a262e5c07489670d7a0d7433094dd0f8a2e1c2bc816517021de432983bf02890d6e55a80e917060eb45ca835b0e52144c15c943d16f50eb65c18ab5039203c45cb824f11ba221416bc01f16f903c6260858517262e0c23f88dd110a23544328ab5039203a44b382b916f603c45ca86bd0cee19e42b686630712166c473827f171a2dfca2594a505ae07e41d6459b879a06fc25d809d040e38ea2c2c6a710e915161688b8281e30f3435e86770cf21e2a06fcb7d16fe03a406f814501e22e0216ecab505ba2d520d5c7cb0ebe157455a81ab094a2e240518b8708ea1c9c07484b50a72153c5c784210a8a2324454845907be3d242748e04835703a439392a30b9632340d58539037e))))) (q (q (q (ReplayFast.packedGroup 6 0x3a404c85992a5e19e433b8107042e317422884f300c6150a10bc1010131065e083844704f5034e14d809929c206040c1817502d650342f1819f037254bc0db8101023a0fa435b81130eba034c0cb8cb5118e46ba069c0d306fd079608f8350834b54ac2fa40c381ce030c09193a5022206949a48063099d06960618d230b5248fa069c3c9034a06c40a080d283130734a5440f19cde0b240c440cf85ce033c078418d839a4c740c640f19ae6328c1c68d60819f1e047a7839b074e356203bc077024e073403b8f17019e10145b840cf849a073403b8f1704260794067810f06ba03c429b8217181d03c61268753032a0c5408387070dfe03c42fc424d9a4e0794067807706ba073478b814107920cd20f2c077042604349ea835d039a3c5c0a081e4819f01dc109810d27aa0d740e68f170282033c0f2c1e503e64c54a1585e32842349c17083b508860a9ca1440cf80ee4f540e683c9049a0b8404d824d0006033a126c077042604341ae833f039a3c5c1e486e70b522dc4229819500062fcc5638c07038e1f84486887f121209342e9869905722faa126cc070ebe1df43c9855d26aa09320cac35d0675033e5b8835d00ee0504693838307122fcc5f68f4b108a0f1c2068bf526f20d74563833f11be300444b82ec80ef03ec07f807706ba04742b4845722c901de03b81cd028203fc12992910eba4c9c990866e80ef07341e4814101fe094c0ca810100e601dc12a825b291a1adc01283b50eba033c29b850a84a7041c2e04195a5220652127c1410dc20dfa0cac0fb030a06540a0932707050656475832282cb14dc9ce409b8952026a0a6c92f09ee388a06ec4c726364e9205bc32b00a1012e1e686770cf2041c35c859b11ee130c097944d0716152c42f8207029a0a4c1da883f0f5a1b6c1634009856a444c05c87872a3612c42ae8661001202dc0018cd719c633842fe86ed0226093c5fa8107197e229c9d685190096029c10185e5082a009c2d58212816f444c15a80b90d0600243c386b9114e21ac05b835d2a6e1d72004d113056a1e1ca8d80b9033e0b5c35c8479000612c42e481950a320a5c004825317f6080c06e8727090e2264433823d25a605941608c9a8013444c2e482b50f0e546c35c80b9033e11e416b819509624eb414b85190a66012c00180b909621ae406e87271172121c68e8743047a3bf400440dd800617f416a875301b9065610491650a6606541ae872701b90b5e05c84b10d7254dc16a8e052a8a0a5c104853303290b5600185fd16261d741ae827d22c90ad688986b9020e19e43d386770f42164c02e819f09f2057a143c19f09f10a0648f862e847f0ccc11f427b84e21ecc34142718c9e1a82136c003114e065429a83bc84d70f3c1aa405f84da5202027c8190009002688292511f62000c753883910aa20f44008249006615ac10d835d009e19f4004828f20521aa49a285cf05a9013e7d888d72a2a487a004c2490012494c0248357048619f42618f6d123a044c057834b0ad20262004c249220a49447d880031d4e20dc3f882430ad6086c357826b0cfa09a488292510066086c147866106ae000c75388370fe220f44008835000e017c99880090bb20944027915c84df19f4124426ba4a2235c76a921e809f4414027826b2746251a135c491063e0f6c24642699f624944206924684cb13e420342538006202a127c0031e0902de2f4865304f9025e2248026810703a435e8003158e211c04c91651e56025c01d80830a06386c09782a5016e06c40d481b70ae2125c95d408384a6000c0748ac7108e459436086bd0132264c0a08083094a4ef405b951b0f0e1784329827d04f61e1428c40838d7a1b0404c814117ea3cac04b803b158e2fcc0e38bf70106198423a8c0109561fac09780af289a194c3cc824f104a2fec2a588b5083e205a129c0e904a61af205bc0e90d7a02dc129c049004902de07486c10d7a026425593bd016e1a0a127c099028254bc05788250856152a11ac00710f108ae19b86bc835702b42d541999cde10940c540e3a4264c6c3b687ae81c31f343ea82bd04d21c2a040c19f09661ec42558697020e19dc15f80810e8a1ecc2c684f904ca0e2c9ad80e127920e1c1b7956f0cfa0d7a070c7b30b1a13e415f87b101c21b3c00184730c5e1d3c219822b2389038627c82bf01021ecc2c684f70a86004c070929b056a0a7c8f640cd836e066205cc1ab079a033402480e3013202dc306860b0bc61a0425984ad03a2247c35180af27de173404d825d257e08d441080b9004e09143218c9901122b7a122c87319cd08d60758231085a227a118c5ed204106ae05b8480828b09bc0a2419789a24d2417940e3816e03340248286819b18340ab40b78c1a01f40ab409b85ee16da03ec0490cf21ae4306860b0bc601f405b809b181e000c0718bf505d20bac0cf837508a6275a05bc1b300062fd45f68ac7032e067c06680b7023a06e4410419797da24147b040e380062b1c06b80e310de54bc33f8bfa8137178c2ef84d92a8d01f602486790d72183430585e30bbe026c1ae807d048607e40fa811306ae05940cb89d700f6000c0e68f4f267a202432b80231469065e69a8003192e2b9c670883119c5059608981f903ea0efc1dc81cd207e05042b480ff01f6115c285407d86ba183412181f903ea012419f86790d72) (ReplayFast.packedGroup 6 0x67c0018cd30f6a513407482a301aa0a9c0d8809f19ca034c6548107275203bc9d184ab0f8a194c33c93bd0d9a13e43a0802719d633a41e28cf081df0a8c25d825f2745038e11e82b281b703141ae815081a705441ab80c582a2031412440cb8ca6032605c8682818f067c0e6813c818b067c0a880bf0f6a1a640838003048e07e41018207018a11d406382c7058233040d08ca919e233b40648cf3105a018c2a48ce90d365294a4d847e8193000c57480bf1982071c3da82c719da364405e8ce727e2009a063c1510f6a02fc1238207018e4e8c242860d0f0e1d0c31940c7818a11d40a887b5017e091c1018205020e000c0d08cf119a621a47b684c31bfe1a1c676853507c9031605f93a90f69030e0e88554817f000c44840bd8afa05a2059c661161502563d7877101c501ce004868080db067c0ee82bf00da06fa038c19f0f2101b62ed835e80c3018411d8225227501867d682271ee5016e8f284031f31013e0f38c971ac60e945d040439bb237d43338df080730ba4969801b022a120a019c699232900c658784b2805f15746208c43181a31146288c19185230bca84839d1892162c5ba400780c21ffc003402d817e2bd2006cdcd188a0b2c5a54007805e0802002c0031e0a2fd2000d229087e4094019802d001a48a402d80130076424c01c8003000e494401891f12486181c0f6883911ea19143028789107623ec41e881b09c6001425c80f71252175c0aa86c70d8a1cf47d68f191e2a181c0f181b30d560004059935c80633cec02d400780b6003400382891e7647c2003d229001a016c0198013005a00ec84980390c0e07b441e881b000e464c064803101dd001e019802d001a181c914805b002600ec849803903da20ec4368835000e3eb436c958f0b520d8418e92fb22b20dcc8f88043239208cc1354043a45200cc016800d0c0e016c009803b212600e40f68835063a21047d681e32a8e44ec10f804303fa0a3c12182748073181c189830d05f60c1c92891f123264724ac7837322b209cc0384033a452016c0068607009e4944001803300da424c01c830d05f60c1c8f89193239202f48ac80718db2061c0f1952b2b1e551c1b08c0f138101b60c181a48067000c027925100b601b401981a5212500ce036800d0c0e48a47d6803303da20e447a8835009e494421b923300b601cc92186071f5a00cc0f6883911ea20f440d883511121fbc003892d019648ec274807080e722243f7800724523eb40279251086e48cc02d800d0c0e134492184d7247601c60cf8645012a54ac032807100e6233c5b780c722b213f42a785c904a20d44147811b0a2a03d490d913b08060f4a036c00d0c0e3eb401981ed009e016c0c1817d030e424c9288fad107a206c16b814f045e490c26b81eb24761b5c061404f80b60034036909306263eb40628099029e061c8f8804f2599031e32285a50b3a1e0429d867108521a9c22640c589c6490a036d22900b600343228607033e060ca95927d09d648ec36484d103c6074c1ea8fad006606cc00181e9106a20ec003883311f6184c49491f1017a45640368251051e0a4489d92c90432085419681e5049102f603992c280b748a421d92488063053c04c400da45210ec9249229087e4404812800d01a6424a006d229087e409479d91f10cc2039c14d915904ee00348e483030062183c02d8781017a464c192923b0dae13a438940bd8c1e076c15581f50bb61d6a02dd1c9053645641e7805b06c20d8c8c9958f01b64aeca95405ba5f608d41d94031a45210fc8128f3b23e200348e4830324a24724921875d29a500367d6833f0536456403681d723e200f478c8f1507aa00c40ea88a1298644ec10d80430d5a0a44426884910020034421805b018a031c06481ff03fa02cc05e81a30c3a51da0ead1f10536456413b925105ba464c92181d5247618e4969913b063a010c11286ad052221640fe42dd8622032436582de83ab032c188890b0df1045608a954a800300040ea42d7829e001216ac19f0c410b26a93880e8373067c0dc40b78f9a02da066c7cd01990b1e34c81ee83bf077c455406f833e01ba160c35d0fa500de01b908e856b041c1b2426784ce0c1214bc58726a905863b285f6826b028c09a842102c2207c45188c508b61f0446d429386ba1d7213dc6dd004e4524563425b81725552126c51d0a3618941fa424180061e3210bc4d110c507d699395610cbd065e7158e0d0cce38ba0a2c34f193d020617086c080c703a403185990b261e843d687a7042e19e404086c080c707d403184512ade090a031c24100c6085c0fa80e90d82247c255804b0cf219dc0cb85eb07de096c1ab835d123211ec126885d0289096e0fa821701d21b0448f84ab0cf219dc0cb83ef04820d7402587710f66067c2d18367114d0936a708242828b24d4009929b053e05120fac0e903f207d412082170cee1b043cc824d04b620fa126c67703f207d43608799047a0cf431482070f46229c262830f05f1090633c8677020e093435c827b0f8a1e8c3cd87730b360a4c120820b0d3e0be2149c67904f6503462e427b8cee041c13d8447067a091a13dc27b2ade13ea13dc24d0d7219dc083824103f20cf40fa883f088e096e29c84f0849b19dc33c854d020e176ca2942178d7e0124083841d08320dbc2cb86b90c5253fc2a44063833e)) (q (ReplayFast.packedGroup 6 0x16a00ec00d0b2a4ef4194802f095a00d400e8278806b07342ca858b014a0284006892f008e010c9de8035030e09cc02d4035a63a4ef41dc9420805f00bc6ff821302224f54093800d014207342ca858b014a4ef40238329006a1c3c1088073125e3d5423286b5047a013201ad3a1042500be6ff8213021e162c9de803503d2159c11c400d823205341ae800d1bfe01d2006c11900ee05340e693bd051a02a4109835d222600342ca858b014a0624497833f08ea14dc40a81e70cd21a64030802e81534ef408c8077029a1b541ae812b22260a3400680a1039a16542c580a5020e03ec07f8183030a05bc08e80dd042a115c054888b037a062427f81fb055a0b320a6c12b02324ef403b80a1039a16542c580a5024e04a40c2810f0daa07a415d412ba77a046414680770086162c2ae8da51c4e370c09583411aed04ae71783910eca2d340e387e11c1a0f443498883032e21ec6ff8f5b1c29046600680a10086162c2ca855d277a07347a98119187604440958213042a053407d80ff08ae149c69f82b9169904667a98119029a149c7178b4d1aee389c0e383a302c105365908e3516a638fc1d181c70fc20f449fc8f36801b010c2c585950aba4ef47128e1d1696387c0e38765029a388c00683b11ea609d46ba400d987600320a6c0430b2a2d2c0e393bd1c4a01dc1468dc11b4652fc6ba40a1839a16542c580a50aba4ef405081d5024e084c19f8111029a01dc1ae838f0ed224bc29b866900c105360ea80a1039a16542c580a500864ef4387892f029a389470e8b4b120635d20eac0a1039a03ec07f818503aa047410a8457114d07562ca93bd2522075403b86d523d907567a9870f0232477a050c0a10c2e4f2406e836e82cb28bc00a40a1808e185a026c4ad289a2382023c213021e0ca4086931d0b1616549de81cd044a074c64981e90bbe17ac03b81d5042e088a021d3bd0b2a162c0268043207e049c19f82130222011c08781cd014a028403b81e90c2d028698e80a1125e37cc6fa92470dde359a050c5a703a6185a023cdcd1b9e375c6e88d930142011c39088b71b62243c03b861f1ba9010e9e881cd277a013407f816f0b2a0934144828b0252043c948804302ca10e2033c1192389010e0e693bd009a03fc0b78595049a0a2414592910086086421c4043839a4ef42c5804d01fe05bc2ca824d05120a2c05292910252061414891c5098a3d5402180670fea01dc1334067830a13140c1858b0aba28bc2308f7f00aa093c8c782ef00cd0a466e68dcf1bae37446e58dd3096e199c936428ba792074c2ef929b119909362c5828b049a0372145c0fb01fe073408e821508ae013430b88a681bb0734083811d01f603fc0b78179015202d602283f2814b188c9ea815080ff073412680dc809b162c026807f0226147caa2903f0e56384203fc07f067e162c2ca93bd039a02941488077051a0d7414581b702a208441b582ab016a14946fe8b3b1bee366461b8db70de601641cb82d90d0a135c7c240b59bea37b46f78db5016a365a145d11308ea01dc2c585950aba4ef40e681070426085407d80ff03060614aba8457111602a40c488fd05160ab600e80cf09e90a2e06782cc809b162c2ca93bd039a0a2c052807703d2043c02682148517162c126c113020e0734109821501f603fc0b7804d015207ac12685eb1c210376089851b0a3e1cac06e407f824e165414480a522264ef414680770b16073407f8183030a094c00c81e9280a06dc0b284ad04321d74ab0814f08e638cc03f828b198a331c2928cbe855735a42928d66852337646e585251bb50866336875c82cb06dc083836f02ca08649d693a30ca61de2147c01d00b90a260e692ea84ef19e433b81d684eb0e8c2fb427384e60e7c1d38d8a84e7341c1d18c9a84d7244c00a426586e6049212fc94d04850946074863c80a30afc0284235804e070c0e08ae4833f067c2dd4233833e099206fc19f01bd08be0cf853e844b067c26e4125833e049204dc19f013508860cf832e843f067c2364215833e195a108c19f0ca908060cf82ac811f067c04741ff833e0de20bcc19f02f107f60cf86fa836b067c0da41f5833e168a0f6c19f1051077e0cf81de83d7067c45641e9833e156a0f3c19f10ed07960cf867283c7067c39141dd833e11520d6c19f0359076e0cf8738803b067c00e41d7833e1e2a0eac19f0c7d074e0cf835881eb067c07a41bf833e174a0dec19f042106ce0cf8782834b067c3cc41a3833e18ea0d0c19f08f101160cf8044832b067c2d94169833e15c20aac19f0ac902160cf808482a3067c2a0414f833e144209ec19f0a1504860cf88b08237067c2544115833e088207bc19f037d038e0cf81bc81b7067c39640d3832a1d6a068c7d902ad03161658af8817f0adc00a409f8f8a048200ac0bf01b6067c0018ae91982071c0628151013e1ed410380d3195203a4678871f01a237fc16380292752334c7b68c9901c633cc00a86ef0916191a071c19f107e1e0c25480e281a3067c0018cf101ee33040a887b5013e081c074810719da326408a8cf32746018c2a48ce701a233a208ac003018a32640698ca90e3e03dc5748cc1038e0cfc05e892b02b6009c673959b19d103de3da84752751027e06287b5013e032e02493a2813f000c5748cc1038e027c3da80e905464ea406593a2813f) (q (ReplayFast.packedGroup 6 0xcc4018c031006a505c01e870b0d7a05ac07f80fb0202005cac281cd01a602441248357011e090c22b813c807b00c40c640358062005c01a94e1105d00d6018882f01d203ec07f8249023a005c080835d285a00cc23b8802806707340cf82608063005c3d580310066092401a816f01fe005c07d80310f5600cc3ce81cd06ae0304071845701ea090a01ac031002e1eac0284033839a538405440318b32005ca978173258e1e743d581cd277a00c41ab835d285a56142d48b7101e2000c12180f5274604bc1e184af083a0a7448e83fd192d00c600b95850491005e00b8031090203a401940318062049a019c06100620c9c35e4017806a00cc0188061020e00f47308053002e0a8a029c031006600d401e87b72676049c0c0826a806b00cc01a403d807a03a40188061020e140c00bc2a5040a005a01ec1cd006600c40308653069652342128327031500d63b98bc4806700cc9d4803300a611bc01a8031277a067402d803d00da215c3ba956f0c1a1a92036cc71002900f601e952f29ca0a6c22b83370549016e184894680a7164473b812f0a0100ce03080310066092401a80312ade539418b403380c200d49de80330062265c3d88053287a34a42578757025e39dc2b080030e9e02fa01ad3f500634ef4018805b00da0ed403980ad015e512401a87a5033a251c07481251d6100d601a8031105d02be01a8031105e02b4039806d00624ef42c8859902fe12bc12e880c815b1204039c06d076a00d4018806104f2018c3d686790cee01cc07481ac80e7041c3e688e7039a40ec0c58199036a06c49d684db041101b601a803106f901462c781a7039a085201ac051076a00d4030952f06ae0b9201ac06d006a016c01893bd000612044a380af091240c2036c051030e05ec1da803500b602b40188061277a07941ab81130422000c128894703324cec1e385f11966246434d405180a200d401887b71a5a16440be806d03da044c0a8880c80db06dc018821280a30144056803500b600c49de87ad037612f417f8441128d014601a803100a21fdc3d9877306960942028c03500b600c49de83b50f4603a40928049097a0bfc7588946806b016c0568031067e018408393bd00e619e433b80632a5e012403680c707121e8c07486c1050e014423a829f0c9a00d2063c07300c2018ca9782b10fee0af49c284cd0976158410093ad041101b603980610092190433b867900b6041c9de85910f424b8c07486c1050e0afc255854b04bd016e02d806d29ca01ce11595770d7901b6036805b00c200c413c93bd0092018c25580730f5a20ba036c05b015a153202dd3bd00b6018411e84af289a120202dc41d06520ffa029c7732a79013600e8419114d00c6018804d0f6e08ac07d80ff023a016a026c031030a398435e8053007e05dc07d804d043d014e0308031030a398435e816d02ee090c0d18107023a14f42404031806255bc1218060806301840188049020e04740368053040a000c00e8426815b0d74030406d81fe031a018d56f009206dc03093bd037201b43ac80310956012c05682430416088423387a1250501b6083806d081601e40d5406da77a012417f84b3036e06e4ab7806d030a1e844a381490812035c05b406d86da0052030c06100da041c8b280a70255025621780cd051a0d0c5f9834117dd01b6012806100da05ac0ba811480db0254012833b01d2175409b86790cee01b424f87a1039a523209bc8b3067504ae05585aa824305dc10f409580c204040308121030a090404a82f282431ec4694833a80c301841da81070676459407482790f4607fc0d68503058a189c270411995e60b2c60040dd82223bea066cc9517da10bc1a3828d192101860e68003019a4f3c19d916501d231ec18086750136046c2c787f7107e01843d0855f06bd03361be93152a5e000c3d8876d0ee60bac33a8c7a8153163c0d38214814b0cfc0018af30aee2b946158c8a8143000c013408f823a047c16a40818cee1de2030c06101021e5a030c061011e1d4c0b4860b020e1bf42a381d6811f01843a981690edd020635c80610c1602043a981bf02d21e6c341408393ae229a040c06106de06cc04092f50d72182c32086830c9e020a040d4e500c21ae41218249034a193c0df406181021ae4320875d1a4e0d740f18060810709240f1836e80c30184041408b8c82253203fc79b032603da03bc08b004d01d635c87e880e701cc33b8679020e1a5c07b84a3032603dc3d9938500ea01dca0681a680ef03dc03a810700ee118c2a88179284101dea13800f007e08cc49c4075a5c600f4066808e80e719e43d094e5281a064201ac3c7087900be1fb8469024100369aa8035005e03fc07d800d11be016e0bc804d88ae1202017c035001a043c089804d005e5032026c035023a055a01ac035052a0032023d3b9216d010e07480f6806b00341098113021e00d4121894b128100d600688df006a049c109823d207e4f540878483054e120201ac00d03e207cc81f800f005f177c4a0400d801a4ec200ec01d0c2d00362ca858b00fe1654050800d00ee057a00ec01d080610047d6401d826e486a006c00d01424ef400e8185006a03740174035806a165400680a10b164ef40e681292522043c0f488670eba231c2998262806b165400e816f030a003405093bd039a14dc0e9802f819e) (ReplayFast.packedGroup 6 0x2b63f387e31999028e65282d119590276001866481130eec7b8407781aa19740fe4073811201da035c06b0f5a1e9c3ae803100e603ac04c870d1ff633845e383a51ba901ce3d3875d00e6052a03ac0151096009a039c7a7020e02040358031013201cc07580030e1a3382039c107010201cc2a6809d0bd647140838081045e01d204ed1c50f4219dc08380810cf2151c143807580060014031869a80d70fec03585b50b9202e4434807502aa0764094406b8b6a02741fd810700d619e435c867702aa239c14f91c4813b1e9c3ae401b9c12539c04e801b07e1027e1ae800480bb0b941c082e880af015c02e80490eb901ce02488df00e61d7404f40738c16240403989010d01027e9aa805d828e1a02016c0030d6600b202cc19f08ed002e34c81072746023c00580590bd2194c435827d06ba0172005c09f0d32041c9d1800b0eba053c31681a9082d002e04f86990d824e8c083807d03b62c4c1ae800a813f041c9d18699011e546a04acc95193a1bdc651405d902a1d7202cc107011e1b043bc807d051d007e2bd8014800b001419d9165020e03a435e86770cf2007c264820f04fe03ba00fc01f06be009200fc0050676041c074808e80171af413e86530bf20172002c33b000a027c8b2810701d21af43c3951b017212c4283886b04f9001604f833b0006002c00f8ccf00b2332c253800d002a0264002855901450166001801f199e002c668853100b2009c0018c7b012a273a02cc003003e333c668800b15ca07242ba85310dda027c23a9165020e03a463d809508261c641738b01194a0e243358cc7041a16ac81f401f8016000c02c8c05180e000c56381c7015a007c08c40ad813e0cec253800d013209ec00280a38a66408200fc31911ba221400f8c7a80b302b4057800b013e0cec00180590232129c0068005004e14cc1d483bf23d901660568353015e002c00185311c6e31ea005c003012a028c02c8241013e11d419d8003017e3014603800b018a009a005c003180e002c0668bfc8017044400193a7255e002c5ff40bf8146044402c8241000602b405782cb017e2bbc9d392af15e2002e25a800b1df6009a05fc003018e1c7404f833b0006129c0068005004e08d431a852d0dd1028e00180590dc6027c23a833b0896030405180bf015a02bc1658aef01a60464253800d000a009c11a86350a5a1432069c1cb0ea102fe05180590182000c2258c05180e2ff408580bf004e033600680c78232056c63d40bf813e11d419d8003017a515408c8881094e129445d80050a1e2fe2051c00308960164120809f08ea0cec05f80270146301c062c0bd28aa046444184a5052e21ec00a8bf905b62ffa051c09f0676000c05782cb0146515408c8883094a0a5c43d801515d60b6c57840c180062fbc1658ae0817f04040e6835f0c95028e04f8475000602bc05e959b004d0166120809f08ea000c6678cd117e62b943ed8059001a040466581c90846171446a886501ba112c65280a3207e331a051c8a5044e529202cc00315ca2fcc6688241013e11d419d8027046a02fc66584a7094a0a5c00a800519863324044805901461d3416d40bf800608d40138ae517e633446678241013e11d419d929d11a2231405f823b046e01644528005198e128c00a8cc3004a0b6c66493a706bd02fe04f84750006009c6688235199e1f6c5728bf3067602fc002863508220f7c04a89c9114a1c5c7a340bf8006128c00a82e3198502be00180c519a102b60018c690596333a054c5310531027e19d93a922c9024604c80eb077e054c804408f84ee11aa045c133002901ce08384a70be6269a038c35d00db0b040ab4017802e0262030c1070772027c853405b83962b9201cc3f91989006e00d87ab08f600e4012801b0e12018436c81e1065600f448f85470b7a52d201cc01b0e1201b402d832b047d006e07486d900361c4430780610f3e00f420c815706560994475835f126e19f200dc0610f521e7c36c870300721414a738373003500e63d4870303c21b6411487cd01a5006e174801b25a6417c22f81e1083206542838039257a197a030c061051a01843cf88eb01d206fc09340618f561ea4030805300e1018603086d90f5601cc23d871080e70184a7386d905d2004c0fb83730f561ea4384805326aa36ec347406181d200f4195833300c2183c46640618f521eac36c871100c2014c001828100e3132c00a406da81a49fa030c73300b703a401e403781da00da029c031013101466638ccb199e2b943588ccc8087041c2a34019801e00641294031802e00c422740178062005c3d387a9039a010c0288053007604740384053a6a21fdc2b4834b026d014601880248087073400b87a90f4e00c4941818f267a04fc70d81368063005c01887a70f52010ca7094e50321010e028801700621e9c3d4860b03224a4c02186d3039a0404a6f87108087005c018879b0085014600b80310f521e9c0288357022206e49a940518492014400b803100a6090c3cd808a80a7506400b80310f521e9c0838053040a016c3fb93ad01c20a9202dc11d0a79014e81c8c85036e14f43fb4051802e00c4305948306962dc436c893d096100f63cf80f6806b332c3a38cce806303a40e68035006205c400b9585007a053c3cf80f700a2038c0c093d480a30d741ab81130e6a189c121403d806a)))) (q (q (ReplayFast.packedGroup 6 0x120401e8c8b012a0e8c0188d1a80974b7c0188094806b01cc0438cee806701d47cb804a805b001c109401b86ae001200cc127000f001407d810101fe003400c835d06ae047400d803302f2115c016805d000e536cab7804900061a3c47482f8805b03ec07f8019023a00cc0bc8457039a067c1cc802c800f040400c835d00621c3c07d80ff023a00cc0bc845702de49f400d835704360734083803507f6106402281df0b56093c001806500f2033c044901709ea001c7d04035820e01340f5828304dd00ce00d81cd003204740dc818f02864cf41ae8101001a000c01880cf0e1e022409d9208805b006c00c811d06ae03ec07f81cd006602142f8814111e60e0a00dc02d01f603fc00c812108ae0d5c00d8242805b041c07d80ff0032048422b816d039a00b403c85ab008a0132016c185030255bc1354019803204b4149401980320734975841900cd00660e692eb00324714006810100061a6a00cc101001a30ec04988c700ce22bc0338101039a006424181290e8630ec01a80310e1e03ec06d805505e649f402b81390c5200b2033c035020200340798c3b00cd00d60e6824707f64bac01a40a3a93208748e2409f81d2539435e409799a22b9465884230e7500ae01582050bf502561d0839f004d02361d582fc80b311f402c408b8236202202dc389086101662b7813480a3000c1de404b928a2c6a01fc03f0de23e5a01fc07315ee0234561403b80c61af201ad3c9003900b695e8164803753f4026400982060022007c02d0901002602c80030076003c0048af7199e2c8407f80270742230a007c035000a014407480ff007e090c00783bf06ae1af402487ad0d82119c0258658801300d4028803b00b6002417c80ff275211d400a800315be0be419f80e900e6208464b81ef003601ec04a405b800600ec57680ff004e00e446140098de203fc01a8005007e090c02c805101d2000c01d835700b61af402486770d820b240d288e909be0024347405b8e1e01ec2b582691f42405c9a290f2806b001401f805900a2000c01d80110902088c05d802d1026251c37880ff03a2009c01a853307fe012420e84a1167e005402d808b0e1e01ec8fa408b802a03a4001803f007600449f788c1059213d40d786eb07424d1417a8cff1ff1016e0e883bf27de4d544608041845a058a01ac00300b200fc0028481048607e411180bb102600d407f8235004e014401681d1128e1bc438f80ad067e1d2c48a890f122e209c4308885165a37ac6668ae500820e241df930d27de3322020c03f007601041f182f52af1016604f805080a71d3c8e24051800a00fc12440418082004470d80050486040c1ab835d0092251c1119457123a02ec1ff8533265a3a2a020c01100825204016825b22250106002801300820e141bf8777100d01060d88250806f00dc0018f75192e33846718ae7001a337469a8cbf0c3604c40ad957b19ae336466d84e51ae100de0018f75192e338c573802703820ebc65f83bf0c36243443f89090836336c0208cdd006e02cc0e24041852e0264075870f202d00de6718cdd017a32fa016c005005a0d7405d402d928e00b401b809c806b000c0518ae0805b007c19f8003006a00b41d188870396220c46c83190446566c01380bd007b11d40ac8dbd091100b600f800315ca0724666849d067e00d4377800506ae044c6528d910826088c29a83ff005a3bec3578096806f00144a38357000602b400f833f0062006c013823507fe056429a85c711aa237448888851bd63294666863107b900d639b801f00061bbc01a815b15de0b44685403595ca0724028402d800a006c39b8947013a1bbc19f8003005a52d4a26812f040e08f401a8efb004e08d405e805107ce106201ac00506ae251c074811d02260154185884506ee053c39a8148805b007c111833f0006027405d80a90392016a00dc0e900360a8ca2680cb006200140578049095e022a00fc0030f91006e0248005040608140fc8003006208d4013833f01d21af44a3835d017602b400d80e7023e047402c8223003e1f242bb85310b864df496f88d50336329443294a0803f009c1d08949194a15dc29885c30642235200dc01f0dce001407486bd06ba02ec02989470406000c0188235004e006c11180ed005a41f41d0836912923294572849d0a621c7c85086af006900b64a387ab006d006e002835d047a080c1038205000600c4013810701d21c24223804127aa4c74152801b04ae09641db82fd0056142483e80e509d2111200fc00501d21af44a3823d000600c4013833f007a02941c9884509a61abc016801f1a25029600280e90d7a0d7405d8053128e08140018031004e047c08e805904461bc420e84750d52029202cc1070206167c07e8058807b00f4002835d01d21af411e8203040a041c9699323017e035c08f94570182040c28b84570229030605d89470006088c34d86f1248d02fe07486bd128e00c400193d5054a560436884f70d3500f600280e90d7a080c3e28997007a099416493d504a100f69b2855d132e0e24002835d00a603a435e8947047a080c1028031067e041c016811f0046040c1118b3f07f6106424d823109aa4d144824023876e145c08a8023055100b60018f4b0726211401686af1a26322c6664037800600c401380e9007a106424d84f3006e088a057c8510485) (ReplayFast.packedGroup 5 0x4f41214013802200c43c3951b009e041c306956f013e4a6c13880430026007407b8191016e018200ec04f00921984008801b0062546c083860d04e21e1c021802d00aa11d40d0929b002602dc00e8dff00620cfc01780030d16014413680cf2992025a017c749009900760278055002200c43068049005a1e1ca8d802300864a6cab7801b01620fd425581cf14f24b5400e81dd125e20aa00dc01b00920114027401b825e194c00880310192001400d8049002200bc238402d8022043c0164023820e51c40ed95368037081ca264011800a013c024835d003600442a6401b8046013a008c4750036000c0278011000a018c1ae8049004e341466b8c9b0072331474a8d011bfe011200dc04f020e004433c8677000a018c02480990d7201fc1ae801b000600540138fcb01da2c8456f8c970a661c6a00dc0330036425c07680a0803700cc01f86f10f7633c2008c005003608f402783bf0c1a4a6c008805f263e012403d80828037006c0648054803700141218049003601ec1df8653123a131404840558eb2013e00791130172555402a8049009d0156aaa941f04a1013e256812f0901011e178877300f5011602283292752229a022c0230d7212ac00681d127aa4c7403e9355274a026c05a8045123e00740484045809a007400592a9054a016c02380df047a5574167402f839a11bc328928b008a00ba011c05700aa1ae403e811f000e041c00188a70012002c02c8005006e013c1ab8063040a06cc164810519ae008c06c82cc80b3057415180d70ca603e4a06824280af047c08e800700aa1ae40378821022e000c00e8107011e07d40028027002a09a4031803f04890156194800500aa55bc003835700c64ea497f8e7480ab001c048403d800200d635780030043008401e8d13120e0012010c00500420d7401a803d1a26333468c87e7277a009c0e18021067e327c04a8deb123e01944418d030b12209c9868d0e806b0194010855d1a360cfc01e8d13000a00341ae8af5046a009c1ca8d19199a327c1df86ef0bee1d9468785870e1e00d404c9016804332b46668057007a344c2408af500aa009c0108d03024e039c02e80650b1201ac6878cef0132016467d812f1efe0ada032c03d26aa344a02ec0e7004e333468d83950b0651544418827006a059a010c03d1a26333407481070186247c00880211a3611dca2a824b04aa21f4a3f8cba80ab00f40068d12807b0154666803d051a32b402bc341193d01566668d19028a00f601e805513a6009a02ac031190e346a025c06d000900f6025803d1a1614ac02a8d18807b00f464f405580e20012025cc9f25be012c8c1403d8b72)) (q (ReplayFast.packedGroup 4 0xd7405d848101d20a9c0db800f0156029c01282230de206c41518003001a009c0e8801102460024009943f00324d548898077002a01049a5808d09e90066004810501b201ec1df870f0599005e03d83bf23e1001e0258007002e09e2003c02d01d2001405d8019000e005c00f8247040a0074298812701a21d0c1118023055e0dc400d4007800e00c448f80328033001c05d8003005a0014015802f003100ce9cd8127021a0024082402f923e088c0e8802d0a66005c9aa911327de002c3d580150942140401e80a28057001c01883b7017600b40748005003e00742988223024e002407e847704aa00aa00ec003005a001400cc2470406014a003c947000e02ec00c800d005d0066003809d01761bbc00f803300320274001802709ce08d400e8108806714c411193f1005f034427382ae800f049c00383be805b03a400b880280030004939402b820e00aa012c1070509008e083859e803b00d48f84017803a0044124867b07ad002e1ff8005114e000c0838699001600c401d86bd002e009c66b80110102186c00a80eb00d61604800400b914e002c01b401d8022009200dc2f1196a34b4067401381ae1dac0cf82a08023004401880132aae183400d40138026006e008800506ae001c00d801100620be43c3951b0046001403481cd0282) (q (ReplayFast.packedGroup 3 0x44000835d00510006002800706ba004419f8003004212044a380bb001e00340e88013047a00041fd800b26aa4fbc48f80990ec6140411180150de200f4004822d20923f1c8949345058649e2004c007000a003c0e8833f0022000c010835d017600340098001001612043b193ef0a0200541ab80e901160264102801705e2011c9a582b500124c7200bc01109e9002e0018027128e01ec1df809d23e21bbc357801501324054169855880030014003800f001a0d7405d80030042002c3188017000a001c1ae80bb000600840058631001e0744240801127da4fbc48f812f1efe088c00a85330001004e0028007128e) (ReplayFast.packedGroup 0 0x5000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32144 : (runProg 6 (evenMask 217) (s32144,get4 s32144 0) p32144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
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
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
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
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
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
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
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
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h34 h68 h72 h76 h86 h88 h90 h96 h98 h102 h108 h116 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32144 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3357,Z6978,(R u1 Z3 1)⟩,⟨Z941,(R Z4436 u102 102),Z7717,Z941⟩,⟨Z1826,(R Z5204 u86 86),Z1826,Z1826⟩,⟨(R u49 Z2543 49),(R Z5747 u96 96),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z244,Z3616,(R Z7123 u108 108),Z244⟩,⟨(R u24 Z1090 24),Z4648,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2036,(R Z5319 u86 86),Z2036,Z2036⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z5964 u68 68),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u76 Z498 76),Z3829,(R (R (R Z7254 u34 34) u98 98) u116 116),(R u76 Z498 76)⟩,⟨Z1299,(R (R Z4802 u72 72) u96 96),Z1299,Z1299⟩,⟨Z2192,(R Z5399 u86 86),Z2192,Z2192⟩,⟨Z2997,(R (R Z6534 u34 34) u98 98),Z2997,Z2997⟩⟩,⟨⟨Z714,Z4162,(R Z7585 u116 116),Z714⟩,⟨Z1495,(R Z5076 u86 86),Z1495,Z1495⟩,⟨Z2366,(R (R Z5555 u90 90) u102 102),Z2366,Z2366⟩,⟨Z3177,(R (R (R Z6808 u34 34) u68 68) u98 98),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3452,(R (R (R Z6996 u34 34) u98 98) u108 108),(R u65 Z28 65)⟩,⟨Z974,Z4492,(R (R Z7741 u34 34) u98 98),Z974⟩,⟨Z1873,(R Z5230 u90 90),Z1873,Z1873⟩,⟨(R u113 Z2632 113),Z5770,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3675,(R Z7165 u108 108),(R u15 Z308 15)⟩,⟨(R Z1176 u88 88),Z4704,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2061,(R (R Z5338 u86 86) u90 90),Z2061,Z2061⟩,⟨(R u127 Z2850 127),Z6096,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z3875,(R Z7287 u116 116),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1363,(R (R Z4824 u72 72) u90 90),Z1363,Z1363⟩,⟨Z2241,(R Z5428 u90 90),Z2241,Z2241⟩,⟨(R u63 Z3037 63),(R (R Z6566 u34 34) u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4240,Z7622,(R u15 Z737 15)⟩,⟨Z1512,(R Z5105 u90 90),Z1512,Z1512⟩,⟨(R Z2398 u102 102),(R Z5608 u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3211,(R Z6838 u68 68),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3498,(R Z7030 u108 108),(R (R Z87 u68 68) u98 98)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z4544 u96 96),(R (R (R Z7759 u34 34) u98 98) u108 108),(R (R Z1018 u88 88) u116 116)⟩,⟨Z1938,(R Z5268 u102 102),Z1938,Z1938⟩,⟨Z2700,(R Z5791 u102 102),Z2700,Z2700⟩⟩,⟨⟨Z375,Z3726,Z7201,Z375⟩,⟨(R u24 Z1194 24),(R Z4765 u72 72),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2113,(R (R (R Z5364 u86 86) u96 96) u102 102),Z2113,Z2113⟩,⟨(R (R (R Z2910 u88 88) u116 116) u128 128),Z6184,(R (R (R Z2910 u88 88) u116 116) u128 128),(R (R (R Z2910 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z3996 u72 72) u90 90),(R Z7395 u116 116),(R u79 Z647 79)⟩,⟨Z1395,(R (R Z4856 u72 72) u96 96),Z1395,Z1395⟩,⟨Z2304,Z5469,Z2304,Z2304⟩,⟨Z3086,(R Z6720 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z760 15),(R Z4296 u86 86),(R (R Z7645 u34 34) u98 98),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5148 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2476,Z5665,Z2476,Z2476⟩,⟨(R u63 Z3238 63),(R Z6880 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3572,Z7096,(R Z166 u12 12)⟩,⟨(R Z1072 u86 86),(R Z4606 u102 102),Z7801,(R Z1072 u86 86)⟩,⟨Z2006,Z5294,Z2006,Z2006⟩,⟨Z2753,(R Z5815 u102 102),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z450 65),Z3767,Z7236,(R u65 Z450 65)⟩,⟨Z1273,(R (R Z4786 u72 72) u86 86),Z1273,Z1273⟩,⟨Z2149,(R Z5380 u86 86),Z2149,Z2149⟩,⟨(R u113 Z2956 113),(R (R Z6409 u34 34) u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z693,(R Z4044 u72 72),Z7466,Z693⟩,⟨Z1447,(R Z4880 u72 72),Z1447,Z1447⟩,⟨Z2350,(R Z5531 u90 90),Z2350,Z2350⟩,⟨(R u63 Z3125 63),(R (R (R Z6754 u34 34) u68 68) u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4344,(R Z7685 u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1770,Z5178,Z1770,Z1770⟩,⟨(R u113 Z2526 113),(R (R Z5722 u96 96) u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),Z6921,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3378,(R (R Z6982 u34 34) u98 98),(R u1 Z8 1)⟩,⟨Z951,Z4448,Z7729,Z951⟩,⟨Z1836,(R Z5208 u90 90),Z1836,Z1836⟩,⟨(R u49 Z2550 49),(R Z5752 u96 96),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z262,Z3642,Z7127,Z262⟩,⟨Z1094,Z4664,Z1094,Z1094⟩,⟨Z2040,(R Z5323 u86 86),Z2040,Z2040⟩,⟨(R u63 Z2814 63),(R (R (R Z5992 u34 34) u68 68) u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z524 15),Z3847,(R Z7260 u108 108),(R u15 Z524 15)⟩,⟨Z1303,(R Z4806 u72 72),Z1303,Z1303⟩,⟨Z2199,(R Z5404 u86 86),Z2199,Z2199⟩,⟨Z3008,(R (R Z6544 u34 34) u98 98),Z3008,Z3008⟩⟩,⟨⟨Z718,Z4172,(R (R Z7589 u34 34) u98 98),Z718⟩,⟨Z1500,(R Z5080 u86 86),Z1500,Z1500⟩,⟨Z2377,(R Z5569 u90 90),Z2377,Z2377⟩,⟨Z3195,(R Z6814 u68 68),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,(R (R Z7000 u34 34) u98 98),(R u65 Z32 65)⟩,⟨Z979,Z4512,(R (R (R Z7745 u34 34) u98 98) u116 116),Z979⟩,⟨Z1897,Z5237,Z1897,Z1897⟩,⟨(R u113 Z2636 113),Z5775,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3684,Z7172,(R u79 Z341 79)⟩,⟨Z1181,Z4716,Z1181,Z1181⟩,⟨(R Z2077 u102 102),(R (R Z5343 u86 86) u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2860,Z6120,Z2860,Z2860⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z3880,Z7292,(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1370,(R Z4831 u72 72),Z1370,Z1370⟩,⟨Z2247,(R Z5454 u96 96),Z2247,Z2247⟩,⟨(R u127 Z3051 127),Z6624,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4258 u86 86) u90 90),(R Z7630 u116 116),(R u79 Z744 79)⟩,⟨Z1516,(R Z5114 u90 90),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5621 u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3221,(R (R (R Z6842 u34 34) u68 68) u98 98),Z3221,Z3221⟩⟩⟩,⟨⟨⟨Z113,Z3519,Z7036,Z113⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),Z4560,(R (R (R Z7763 u34 34) u98 98) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨(R Z1945 u34 34),Z5272,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u49 Z2718 49),(R Z5798 u102 102),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3738,Z7218,(R u1 Z414 1)⟩,⟨(R u24 Z1198 24),(R Z4769 u72 72),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2131,(R (R Z5368 u86 86) u96 96),Z2131,Z2131⟩,⟨(R u49 Z2920 49),(R (R Z6196 u34 34) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4012 u72 72),Z7432,(R u79 Z658 79)⟩,⟨Z1401,(R Z4860 u72 72),Z1401,Z1401⟩,⟨Z2318,Z5499,Z2318,Z2318⟩,⟨Z3093,(R Z6729 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z767 15),(R Z4301 u86 86),(R (R (R Z7649 u34 34) u98 98) u116 116),(R u15 Z767 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5156,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2495,(R Z5679 u102 102),Z2495,Z2495⟩,⟨(R u127 Z3255 127),Z6889,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3578,Z7101,(R u1 Z201 1)⟩,⟨(R u24 Z1078 24),(R Z4617 u102 102),Z7817,(R u24 Z1078 24)⟩,⟨Z2016,Z5301,Z2016,Z2016⟩,⟨Z2768,Z5843,Z2768,Z2768⟩⟩,⟨⟨Z465,Z3793,Z7241,Z465⟩,⟨(R Z1285 u90 90),(R (R (R Z4790 u72 72) u86 86) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2168,(R (R Z5384 u86 86) u102 102),Z2168,Z2168⟩,⟨Z2969,Z6444,Z2969,Z2969⟩⟩,⟨⟨Z697,(R Z4127 u86 86),(R Z7486 u116 116),Z697⟩,⟨Z1465,(R Z4891 u72 72),Z1465,Z1465⟩,⟨Z2354,(R (R Z5536 u90 90) u96 96),Z2354,Z2354⟩,⟨(R u63 Z3136 63),(R (R Z6761 u68 68) u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z887,(R Z4376 u90 90),(R (R Z7690 u34 34) u98 98),Z887⟩,⟨Z1797,Z5186,Z1797,Z1797⟩,⟨(R u113 Z2530 113),(R Z5729 u96 96),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3272 63),Z6937,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3399,(R Z6987 u108 108),(R u65 Z20 65)⟩,⟨Z964,Z4464,(R (R Z7733 u34 34) u98 98),Z964⟩,⟨Z1843,Z5220,Z1843,Z1843⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z5757 u102 102),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩⟩,⟨⟨Z272,Z3656,(R (R Z7133 u34 34) u98 98),Z272⟩,⟨(R u24 Z1130 24),Z4680,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2044,(R (R Z5327 u86 86) u90 90),Z2044,Z2044⟩,⟨(R u63 Z2826 63),Z6036,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3860,Z7266,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1307,(R Z4810 u72 72),Z1307,Z1307⟩,⟨Z2215,(R Z5411 u86 86),Z2215,Z2215⟩,⟨(R Z3015 u90 90),(R (R (R Z6552 u34 34) u98 98) u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z722,Z4188,(R (R Z7593 u34 34) u98 98),Z722⟩,⟨Z1504,(R Z5084 u86 86),Z1504,Z1504⟩,⟨Z2384,(R Z5585 u90 90),Z2384,Z2384⟩,⟨Z3199,(R (R Z6824 u68 68) u108 108),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3465,Z7007,(R u1 Z37 1)⟩,⟨(R u24 Z983 24),(R Z4524 u96 96),(R (R Z7750 u34 34) u98 98),(R u24 Z983 24)⟩,⟨(R Z1920 u102 102),(R Z5258 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2664,Z5779,Z2664,Z2664⟩⟩,⟨⟨(R Z349 u72 72),Z3703,Z7187,(R Z349 u72 72)⟩,⟨(R u24 Z1186 24),Z4732,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R Z2081 u72 72),(R (R Z5352 u86 86) u96 96),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u24 Z2874 24),Z6136,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u15 Z620 15),Z3884,Z7341,(R u15 Z620 15)⟩,⟨Z1381,(R Z4842 u72 72),Z1381,Z1381⟩,⟨Z2254,(R Z5458 u96 96),Z2254,Z2254⟩,⟨(R u127 Z3062 127),(R Z6684 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4270 u86 86) u96 96),Z7634,(R u79 Z748 79)⟩,⟨Z1520,Z5137,Z1520,Z1520⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5653 u96 96),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3225 u128 128),(R (R (R Z6847 u34 34) u68 68) u98 98),(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3536,(R (R Z7043 u34 34) u98 98),(R u65 Z129 65)⟩,⟨Z1046,Z4576,(R (R (R Z7767 u34 34) u98 98) u116 116),Z1046⟩,⟨Z1984,Z5276,Z1984,Z1984⟩,⟨(R u113 Z2732 113),(R Z5803 u102 102),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3758,Z7223,(R u1 Z426 1)⟩,⟨(R u24 Z1202 24),(R (R Z4775 u72 72) u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2136,(R (R Z5372 u86 86) u96 96),Z2136,Z2136⟩,⟨Z2935,(R Z6216 u108 108),Z2935,Z2935⟩⟩,⟨⟨Z677,(R Z4022 u72 72),Z7442,Z677⟩,⟨Z1409,(R Z4865 u72 72),Z1409,Z1409⟩,⟨Z2330,(R (R Z5510 u90 90) u96 96),Z2330,Z2330⟩,⟨Z3097,(R (R (R Z6738 u34 34) u68 68) u98 98),Z3097,Z3097⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4310 u86 86),(R Z7655 u108 108),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1629,(R Z5160 u102 102),Z1629,Z1629⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z5712 u96 96),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨(R u127 Z3259 127),Z6902,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3591,Z7105,(R u65 Z225 65)⟩,⟨Z1082,Z4626,(R Z7845 u108 108),Z1082⟩,⟨Z2028,Z5310,Z2028,Z2028⟩,⟨Z2775,Z5858,Z2775,Z2775⟩⟩,⟨⟨(R Z481 u12 12),Z3800,Z7246,(R Z481 u12 12)⟩,⟨Z1290,(R (R Z4794 u72 72) u86 86),Z1290,Z1290⟩,⟨(R (R Z2183 u98 98) u108 108),(R (R Z5388 u86 86) u102 102),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z2981,(R (R Z6494 u34 34) u98 98),Z2981,Z2981⟩⟩,⟨⟨Z705,Z4140,Z7569,Z705⟩,⟨Z1471,(R Z4902 u72 72),Z1471,Z1471⟩,⟨Z2358,(R (R Z5540 u90 90) u96 96),Z2358,Z2358⟩,⟨(R u127 Z3153 127),(R Z6768 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z4392 u90 90),(R (R (R Z7694 u34 34) u98 98) u116 116),(R (R Z911 u86 86) u90 90)⟩,⟨Z1812,(R Z5196 u86 86),Z1812,Z1812⟩,⟨(R u113 Z2534 113),(R Z5735 u96 96),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,Z6944,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,(R (R Z6992 u34 34) u98 98),(R u65 Z24 65)⟩,⟨Z969,(R Z4480 u102 102),(R (R Z7737 u34 34) u98 98),Z969⟩,⟨(R (R (R (R Z1868 u68 68) u98 98) u108 108) u116 116),(R Z5225 u90 90),(R (R (R (R Z1868 u68 68) u98 98) u108 108) u116 116),(R (R (R (R Z1868 u68 68) u98 98) u108 108) u116 116)⟩,⟨(R u49 Z2597 49),Z5765,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3668,Z7137,(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1167,Z4692,Z1167,Z1167⟩,⟨Z2048,(R (R (R Z5331 u86 86) u90 90) u102 102),Z2048,Z2048⟩,⟨(R u127 Z2841 127),Z6065,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z556 79),Z3866,(R Z7283 u108 108),(R u79 Z556 79)⟩,⟨Z1311,(R (R (R Z4815 u72 72) u90 90) u96 96),Z1311,Z1311⟩,⟨(R Z2236 u108 108),(R Z5415 u86 86),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3019 63),(R (R (R Z6559 u34 34) u98 98) u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4216,(R Z7600 u108 108),(R u15 Z728 15)⟩,⟨Z1508,(R Z5091 u96 96),Z1508,Z1508⟩,⟨Z2393,(R Z5602 u96 96),Z2393,Z2393⟩,⟨Z3203,(R (R (R Z6829 u34 34) u68 68) u98 98),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3491,Z7015,(R u1 Z43 1)⟩,⟨(R u24 Z988 24),(R Z4538 u96 96),(R (R Z7755 u34 34) u98 98),(R u24 Z988 24)⟩,⟨Z1928,(R Z5264 u96 96),Z1928,Z1928⟩,⟨Z2670,Z5783,Z2670,Z2670⟩⟩,⟨⟨Z366,Z3718,Z7195,Z366⟩,⟨(R u24 Z1190 24),(R (R Z4754 u72 72) u90 90),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2093,(R Z5359 u86 86),Z2093,Z2093⟩,⟨Z2888,Z6156,Z2888,Z2888⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z3986 u72 72) u86 86),(R (R (R Z7357 u34 34) u98 98) u108 108),(R u15 Z632 15)⟩,⟨Z1390,(R (R Z4852 u72 72) u96 96),Z1390,Z1390⟩,⟨(R Z2266 u12 12),(R Z5462 u96 96),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3075,(R Z6701 u116 116),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z752 79),(R Z4276 u86 86),Z7641,(R u79 Z752 79)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z5143 u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨Z2454,(R Z5658 u96 96),Z2454,Z2454⟩,⟨(R u63 Z3232 63),(R Z6867 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z160,Z3557,(R Z7050 u116 116),Z160⟩,⟨Z1065,(R Z4592 u102 102),Z7774,Z1065⟩,⟨Z1999,(R Z5282 u102 102),Z1999,Z1999⟩,⟨(R u113 Z2743 113),(R Z5810 u102 102),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3762,Z7227,(R u65 Z441 65)⟩,⟨Z1236,(R Z4782 u72 72),Z1236,Z1236⟩,⟨Z2142,(R Z5376 u86 86),Z2142,Z2142⟩,⟨(R u113 Z2947 113),(R (R Z6310 u34 34) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z689,(R Z4034 u72 72),(R (R (R Z7450 u34 34) u98 98) u116 116),Z689⟩,⟨Z1429,(R (R Z4872 u72 72) u102 102),Z1429,Z1429⟩,⟨Z2345,(R (R Z5521 u90 90) u96 96),Z2345,Z2345⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z6749 u68 68),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4326 u96 96),Z7672,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5164 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2514 49),(R (R Z5718 u96 96) u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R (R u127 Z3263 127) u128 128),(R Z6912 u108 108),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3598,Z7116,(R u65 Z233 65)⟩,⟨Z1086,Z4636,(R Z7852 u116 116),Z1086⟩,⟨Z2032,(R Z5315 u86 86),Z2032,Z2032⟩,⟨Z2790,(R (R Z5914 u34 34) u98 98),Z2790,Z2790⟩⟩,⟨⟨(R Z485 u12 12),Z3817,(R (R Z7250 u34 34) u98 98),(R Z485 u12 12)⟩,⟨Z1295,(R (R Z4798 u72 72) u86 86),Z1295,Z1295⟩,⟨(R Z2187 u98 98),(R Z5393 u86 86),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2990,(R Z6516 u108 108),Z2990,Z2990⟩⟩,⟨⟨Z710,Z4152,(R (R Z7578 u34 34) u98 98),Z710⟩,⟨Z1482,Z5069,Z1482,Z1482⟩,⟨Z2362,(R Z5547 u90 90),Z2362,Z2362⟩,⟨(R u127 Z3164 127),(R Z6782 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z917,(R Z4408 u90 90),Z7699,Z917⟩,⟨Z1817,(R Z5200 u86 86),Z1817,Z1817⟩,⟨(R u113 Z2538 113),(R Z5740 u96 96),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3345,Z6963,Z3345,Z3345⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3359,(R Z6979 u116 116),(R u1 Z4 1)⟩,⟨Z948,Z4438,(R Z7723 u108 108),Z948⟩,⟨Z1827,(R Z5205 u86 86),Z1827,Z1827⟩,⟨(R u49 Z2545 49),(R Z5748 u96 96),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z247,Z3618,Z7124,Z247⟩,⟨(R u24 Z1091 24),Z4652,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2037,(R Z5320 u86 86),Z2037,Z2037⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z5980 u68 68),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u76 Z500 76),Z3830,(R (R Z7255 u34 34) u98 98),(R u76 Z500 76)⟩,⟨Z1300,(R Z4803 u72 72),Z1300,Z1300⟩,⟨Z2193,(R Z5400 u86 86),Z2193,Z2193⟩,⟨Z3002,(R (R Z6536 u34 34) u98 98),Z3002,Z3002⟩⟩,⟨⟨Z715,Z4164,Z7586,Z715⟩,⟨Z1496,(R (R Z5077 u86 86) u96 96),Z1496,Z1496⟩,⟨Z2367,(R (R Z5558 u90 90) u102 102),Z2367,Z2367⟩,⟨Z3184,(R Z6809 u68 68),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3454,(R (R Z6997 u34 34) u98 98),(R u65 Z29 65)⟩,⟨(R u24 Z975 24),Z4500,(R (R Z7742 u34 34) u98 98),(R u24 Z975 24)⟩,⟨Z1874,(R Z5231 u90 90),Z1874,Z1874⟩,⟨(R u113 Z2633 113),Z5772,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3680,(R Z7166 u108 108),(R u15 Z309 15)⟩,⟨(R Z1177 u88 88),Z4708,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2062,(R (R Z5339 u86 86) u90 90),Z2062,Z2062⟩,⟨(R u127 Z2852 127),Z6100,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z3876,Z7289,(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1364,(R (R Z4825 u72 72) u90 90),Z1364,Z1364⟩,⟨Z2243,(R Z5430 u90 90),Z2243,Z2243⟩,⟨(R u127 Z3045 127),(R (R Z6568 u34 34) u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4242,(R (R Z7624 u108 108) u116 116),(R u15 Z741 15)⟩,⟨Z1513,(R (R Z5106 u90 90) u102 102),Z1513,Z1513⟩,⟨(R Z2399 u102 102),Z5610,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3212,(R (R (R Z6839 u34 34) u68 68) u98 98),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3500,Z7033,(R u1 Z91 1)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),(R Z4548 u96 96),(R (R (R (R Z7760 u34 34) u98 98) u108 108) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨Z1939,Z5269,Z1939,Z1939⟩,⟨(R u49 Z2705 49),(R Z5792 u102 102),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z406,Z3732,Z7215,Z406⟩,⟨(R u24 Z1195 24),(R Z4766 u72 72),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2115,(R (R Z5365 u86 86) u96 96),Z2115,Z2115⟩,⟨(R (R (R Z2911 u88 88) u116 116) u128 128),Z6188,(R (R (R Z2911 u88 88) u116 116) u128 128),(R (R (R Z2911 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4000 u72 72),Z7397,(R u79 Z648 79)⟩,⟨Z1396,(R (R Z4857 u72 72) u96 96),Z1396,Z1396⟩,⟨Z2315,Z5472,Z2315,Z2315⟩,⟨Z3087,(R (R (R Z6721 u34 34) u68 68) u98 98),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z761 15),(R Z4298 u86 86),(R (R Z7646 u34 34) u98 98),(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5151,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2477,Z5666,Z2477,Z2477⟩,⟨(R u63 Z3247 63),(R (R Z6881 u68 68) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3574,(R (R Z7097 u34 34) u98 98),(R Z167 u12 12)⟩,⟨(R Z1074 u86 86),(R Z4608 u102 102),Z7806,(R Z1074 u86 86)⟩,⟨Z2007,Z5296,Z2007,Z2007⟩,⟨Z2756,Z5832,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z452 65),Z3769,Z7237,(R u65 Z452 65)⟩,⟨Z1274,(R (R Z4787 u72 72) u86 86),Z1274,Z1274⟩,⟨Z2152,(R Z5381 u86 86),Z2152,Z2152⟩,⟨(R u113 Z2958 113),(R (R Z6410 u34 34) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z694,(R Z4048 u72 72),(R Z7471 u116 116),Z694⟩,⟨Z1452,(R Z4886 u72 72),Z1452,Z1452⟩,⟨Z2351,(R (R Z5532 u90 90) u96 96),Z2351,Z2351⟩,⟨(R u63 Z3126 63),(R Z6755 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z864,Z4348,Z7687,Z864⟩,⟨Z1771,Z5179,Z1771,Z1771⟩,⟨(R u113 Z2527 113),(R (R Z5723 u96 96) u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),Z6934,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3392,Z6983,(R u1 Z9 1)⟩,⟨Z952,Z4452,(R Z7730 u116 116),Z952⟩,⟨Z1837,(R Z5211 u96 96),Z1837,Z1837⟩,⟨(R u113 Z2572 113),(R Z5753 u102 102),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z263,Z3649,(R (R Z7128 u34 34) u98 98),Z263⟩,⟨Z1095,Z4668,Z1095,Z1095⟩,⟨Z2041,(R Z5324 u86 86),Z2041,Z2041⟩,⟨(R u63 Z2815 63),(R Z6000 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z531 15),Z3848,(R Z7262 u116 116),(R u15 Z531 15)⟩,⟨Z1304,(R Z4807 u72 72),Z1304,Z1304⟩,⟨Z2204,(R Z5405 u86 86),Z2204,Z2204⟩,⟨Z3012,(R (R Z6545 u34 34) u98 98),Z3012,Z3012⟩⟩,⟨⟨Z719,Z4176,(R (R Z7590 u34 34) u98 98),Z719⟩,⟨Z1501,(R Z5081 u86 86),Z1501,Z1501⟩,⟨Z2378,(R Z5571 u90 90),Z2378,Z2378⟩,⟨Z3196,(R (R Z6815 u68 68) u116 116),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,Z7001,(R u65 Z34 65)⟩,⟨Z980,(R Z4515 u96 96),(R (R Z7746 u34 34) u98 98),Z980⟩,⟨Z1911,Z5244,Z1911,Z1911⟩,⟨(R Z2645 u116 116),Z5776,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u79 Z343 79),Z3686,Z7177,(R u79 Z343 79)⟩,⟨(R u24 Z1183 24),Z4720,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z5345 u86 86),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u24 Z2863 24),Z6128,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),Z3881,Z7296,(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1371,(R Z4835 u72 72),Z1371,Z1371⟩,⟨Z2248,(R (R Z5455 u96 96) u102 102),Z2248,Z2248⟩,⟨(R u127 Z3056 127),(R Z6636 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4260 u86 86) u90 90),(R Z7631 u116 116),(R u79 Z745 79)⟩,⟨Z1517,(R Z5118 u102 102),Z1517,Z1517⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5636,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3222,(R (R (R (R Z6843 u34 34) u68 68) u98 98) u108 108),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3521,Z7040,(R u65 Z126 65)⟩,⟨Z1023,Z4564,(R (R Z7764 u34 34) u98 98),Z1023⟩,⟨Z1948,Z5273,Z1948,Z1948⟩,⟨(R u49 Z2719 49),(R Z5799 u102 102),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3739,Z7220,(R u1 Z415 1)⟩,⟨(R u24 Z1199 24),(R (R Z4770 u72 72) u90 90),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2133,(R (R Z5369 u86 86) u96 96),Z2133,Z2133⟩,⟨(R u49 Z2921 49),Z6200,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4016 u72 72) u102 102),(R (R Z7434 u34 34) u98 98),(R u79 Z659 79)⟩,⟨Z1403,(R Z4861 u72 72),Z1403,Z1403⟩,⟨Z2319,Z5502,Z2319,Z2319⟩,⟨Z3094,(R Z6731 u68 68),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z768 15),(R Z4302 u86 86),(R (R Z7650 u34 34) u98 98),(R u15 Z768 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5157 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2501 u108 108) u128 128),(R (R Z5708 u96 96) u102 102),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨(R u127 Z3256 127),(R (R Z6891 u34 34) u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3579,(R Z7102 u108 108),(R u1 Z211 1)⟩,⟨(R u24 Z1079 24),(R Z4620 u102 102),(R Z7830 u116 116),(R u24 Z1079 24)⟩,⟨Z2024,Z5303,Z2024,Z2024⟩,⟨Z2769,Z5848,Z2769,Z2769⟩⟩,⟨⟨Z476,Z3794,(R Z7243 u108 108),Z476⟩,⟨(R Z1286 u90 90),(R (R Z4791 u72 72) u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2169,(R (R Z5385 u86 86) u102 102),Z2169,Z2169⟩,⟨Z2972,Z6448,Z2972,Z2972⟩⟩,⟨⟨Z702,(R Z4128 u86 86),Z7488,Z702⟩,⟨Z1468,(R Z4895 u72 72),Z1468,Z1468⟩,⟨Z2355,(R (R Z5537 u90 90) u96 96),Z2355,Z2355⟩,⟨(R u63 Z3140 63),(R Z6762 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z888,(R (R Z4380 u90 90) u96 96),(R (R Z7691 u34 34) u98 98),Z888⟩,⟨Z1799,(R Z5193 u86 86),Z1799,Z1799⟩,⟨(R u113 Z2531 113),(R Z5730 u96 96),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3274 63),Z6939,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,(R Z6989 u116 116),(R u65 Z21 65)⟩,⟨Z965,Z4468,(R (R Z7734 u34 34) u98 98),Z965⟩,⟨(R (R (R Z1865 u98 98) u108 108) u116 116),(R Z5222 u90 90),(R (R (R Z1865 u98 98) u108 108) u116 116),(R (R (R Z1865 u98 98) u108 108) u116 116)⟩,⟨Z2594,(R Z5758 u102 102),Z2594,Z2594⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3660,(R (R (R Z7134 u34 34) u98 98) u116 116),(R (R Z294 u72 72) u86 86)⟩,⟨Z1141,Z4682,Z1141,Z1141⟩,⟨Z2045,(R (R Z5328 u86 86) u90 90),Z2045,Z2045⟩,⟨(R u127 Z2834 127),Z6060,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3861,(R Z7275 u116 116),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1308,(R Z4811 u72 72),Z1308,Z1308⟩,⟨Z2229,(R Z5412 u86 86),Z2229,Z2229⟩,⟨(R Z3016 u90 90),(R (R Z6556 u34 34) u98 98),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z723,(R Z4190 u86 86),(R (R (R Z7594 u34 34) u98 98) u116 116),Z723⟩,⟨Z1505,(R Z5085 u86 86),Z1505,Z1505⟩,⟨Z2386,(R Z5598 u96 96),Z2386,Z2386⟩,⟨Z3200,(R (R Z6826 u68 68) u116 116),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3467,Z7010,(R u1 Z38 1)⟩,⟨Z984,(R Z4528 u96 96),(R (R (R Z7751 u34 34) u98 98) u116 116),Z984⟩,⟨(R Z1922 u102 102),(R (R Z5259 u96 96) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2665,Z5780,Z2665,Z2665⟩⟩,⟨⟨(R u24 Z359 24),Z3704,Z7191,(R u24 Z359 24)⟩,⟨(R u24 Z1187 24),(R Z4751 u72 72),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R (R Z2082 u72 72) u102 102),(R Z5353 u86 86),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u24 Z2875 24),Z6140,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u15 Z621 15),Z3885,(R (R Z7343 u34 34) u98 98),(R u15 Z621 15)⟩,⟨Z1382,(R (R Z4849 u72 72) u96 96),Z1382,Z1382⟩,⟨Z2256,(R Z5459 u96 96),Z2256,Z2256⟩,⟨(R u127 Z3063 127),(R Z6688 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4271 u86 86) u96 96),Z7636,(R u79 Z749 79)⟩,⟨Z1522,(R Z5138 u96 96),Z1522,Z1522⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5654 u96 96) u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3226 u128 128),(R (R Z6851 u68 68) u108 108),(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3538,Z7044,(R u65 Z130 65)⟩,⟨Z1048,Z4580,(R (R Z7768 u34 34) u98 98),Z1048⟩,⟨Z1989,(R Z5278 u102 102),Z1989,Z1989⟩,⟨(R u113 Z2733 113),(R Z5807 u102 102),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3759,(R Z7224 u116 116),(R u65 Z434 65)⟩,⟨(R u24 Z1204 24),(R Z4778 u72 72),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2137,(R (R Z5373 u86 86) u102 102),Z2137,Z2137⟩,⟨(R u113 Z2940 113),Z6232,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z679,(R Z4024 u72 72),Z7443,Z679⟩,⟨Z1412,(R Z4866 u72 72),Z1412,Z1412⟩,⟨Z2342,(R Z5511 u90 90),Z2342,Z2342⟩,⟨Z3101,(R Z6746 u68 68),Z3101,Z3101⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4312 u86 86),Z7659,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5161 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2509 49),(R Z5714 u96 96),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),Z6906,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3593,Z7106,(R u65 Z226 65)⟩,⟨Z1083,Z4628,(R (R Z7846 u108 108) u116 116),Z1083⟩,⟨Z2029,Z5311,Z2029,Z2029⟩,⟨Z2776,Z5867,Z2776,Z2776⟩⟩,⟨⟨(R Z482 u12 12),Z3810,Z7247,(R Z482 u12 12)⟩,⟨Z1292,(R (R Z4795 u72 72) u86 86),Z1292,Z1292⟩,⟨(R (R Z2184 u98 98) u108 108),(R (R Z5389 u86 86) u102 102),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z2984,(R (R Z6496 u34 34) u98 98),Z2984,Z2984⟩⟩,⟨⟨Z706,Z4144,Z7572,Z706⟩,⟨Z1478,(R Z5057 u86 86),Z1478,Z1478⟩,⟨Z2359,(R (R Z5541 u90 90) u96 96),Z2359,Z2359⟩,⟨(R u127 Z3154 127),(R (R (R Z6769 u34 34) u68 68) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R Z4396 u90 90),(R (R Z7695 u34 34) u98 98),(R (R Z912 u86 86) u90 90)⟩,⟨Z1813,(R (R Z5197 u86 86) u96 96),Z1813,Z1813⟩,⟨(R u113 Z2535 113),(R Z5736 u96 96),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,Z6945,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3418,(R (R Z6993 u34 34) u98 98),(R u65 Z25 65)⟩,⟨Z970,Z4482,(R (R (R Z7738 u34 34) u98 98) u116 116),Z970⟩,⟨(R (R (R Z1869 u68 68) u108 108) u116 116),(R (R Z5226 u90 90) u102 102),(R (R (R Z1869 u68 68) u108 108) u116 116),(R (R (R Z1869 u68 68) u108 108) u116 116)⟩,⟨(R u49 Z2598 49),Z5766,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3670,Z7144,(R (R Z298 u86 86) u102 102)⟩,⟨Z1168,Z4696,Z1168,Z1168⟩,⟨Z2049,(R (R Z5333 u86 86) u90 90),Z2049,Z2049⟩,⟨(R u127 Z2846 127),Z6069,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z557 79),Z3868,(R (R Z7284 u108 108) u116 116),(R u79 Z557 79)⟩,⟨Z1314,(R (R (R Z4817 u72 72) u90 90) u102 102),Z1314,Z1314⟩,⟨(R Z2237 u108 108),(R Z5416 u86 86),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3023 63),(R (R (R Z6560 u34 34) u98 98) u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4218 u102 102),(R Z7602 u116 116),(R u15 Z731 15)⟩,⟨Z1509,(R Z5093 u102 102),Z1509,Z1509⟩,⟨(R Z2395 u102 102),(R Z5604 u96 96),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3208,(R (R Z6834 u68 68) u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3493,(R Z7019 u116 116),(R u65 Z66 65)⟩,⟨(R u24 Z989 24),(R Z4540 u96 96),(R (R (R Z7756 u34 34) u98 98) u116 116),(R u24 Z989 24)⟩,⟨Z1932,(R Z5265 u96 96),Z1932,Z1932⟩,⟨Z2671,Z5784,Z2671,Z2671⟩⟩,⟨⟨(R u24 Z369 24),Z3719,(R Z7197 u108 108),(R u24 Z369 24)⟩,⟨(R u24 Z1191 24),(R (R Z4757 u72 72) u96 96),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2108,(R Z5360 u86 86),Z2108,Z2108⟩,⟨(R (R Z2906 u116 116) u128 128),Z6164,(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z3988 u72 72) u86 86),(R (R (R Z7359 u34 34) u98 98) u116 116),(R u15 Z634 15)⟩,⟨Z1392,(R (R Z4853 u72 72) u96 96),Z1392,Z1392⟩,⟨Z2295,(R Z5463 u96 96),Z2295,Z2295⟩,⟨Z3082,(R Z6703 u116 116),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4280 u86 86) u102 102),Z7642,(R u79 Z753 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5144 u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2466,(R Z5659 u96 96),Z2466,Z2466⟩,⟨(R u63 Z3233 63),(R (R Z6874 u68 68) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3561,Z7051,(R Z162 u12 12)⟩,⟨Z1069,(R Z4596 u102 102),(R Z7790 u108 108),Z1069⟩,⟨Z2001,(R Z5284 u102 102),Z2001,Z2001⟩,⟨(R u113 Z2744 113),(R Z5811 u102 102),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3763,(R (R Z7228 u34 34) u98 98),(R u65 Z446 65)⟩,⟨Z1248,(R Z4783 u72 72),Z1248,Z1248⟩,⟨Z2143,(R Z5377 u86 86),Z2143,Z2143⟩,⟨(R u113 Z2952 113),(R (R Z6312 u34 34) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z690,(R Z4036 u72 72),(R (R Z7451 u34 34) u98 98),Z690⟩,⟨(R u76 Z1430 76),(R (R Z4873 u72 72) u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2347,(R Z5522 u90 90),Z2347,Z2347⟩,⟨(R (R (R Z3122 u108 108) u116 116) u128 128),(R Z6751 u68 68),(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R (R Z3122 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4327 u96 96),(R (R Z7679 u108 108) u116 116),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5173,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2518 49),(R (R Z5719 u96 96) u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),(R Z6914 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3613,Z7117,(R u65 Z237 65)⟩,⟨(R u24 Z1087 24),Z4638,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2033,(R (R Z5316 u86 86) u96 96),Z2033,Z2033⟩,⟨(R Z2800 u102 102),(R Z5934 u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u76 Z486 76),Z3823,(R (R Z7251 u34 34) u98 98),(R u76 Z486 76)⟩,⟨Z1296,(R (R Z4799 u72 72) u90 90),Z1296,Z1296⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z5394 u86 86),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z2991,Z6520,Z2991,Z2991⟩⟩,⟨⟨Z711,(R Z4156 u102 102),Z7581,Z711⟩,⟨Z1491,(R Z5073 u86 86),Z1491,Z1491⟩,⟨Z2363,(R Z5550 u90 90),Z2363,Z2363⟩,⟨(R u127 Z3165 127),(R (R (R Z6783 u34 34) u68 68) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z922,(R Z4420 u90 90),(R Z7700 u108 108),Z922⟩,⟨Z1818,(R Z5201 u86 86),Z1818,Z1818⟩,⟨(R u113 Z2540 113),(R Z5741 u96 96),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3351,Z6971,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3373,Z6980,(R u1 Z5 1)⟩,⟨Z949,Z4442,(R (R Z7724 u108 108) u116 116),Z949⟩,⟨Z1828,(R Z5206 u86 86),Z1828,Z1828⟩,⟨(R u49 Z2546 49),(R Z5750 u96 96),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z256,Z3619,(R Z7125 u116 116),Z256⟩,⟨(R u24 Z1092 24),Z4656,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2038,(R Z5321 u86 86),Z2038,Z2038⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z5988 u68 68),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R Z510 u90 90),Z3837,(R (R Z7256 u34 34) u98 98),(R Z510 u90 90)⟩,⟨Z1301,(R (R Z4804 u72 72) u102 102),Z1301,Z1301⟩,⟨Z2197,(R Z5401 u86 86),Z2197,Z2197⟩,⟨Z3003,(R (R Z6538 u34 34) u98 98),Z3003,Z3003⟩⟩,⟨⟨Z716,Z4166,Z7587,Z716⟩,⟨Z1497,(R Z5078 u86 86),Z1497,Z1497⟩,⟨Z2368,(R Z5566 u90 90),Z2368,Z2368⟩,⟨Z3190,(R Z6812 u68 68),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3455,(R (R (R Z6998 u34 34) u98 98) u116 116),(R u65 Z30 65)⟩,⟨(R u24 Z976 24),Z4502,(R (R (R Z7743 u34 34) u98 98) u108 108),(R u24 Z976 24)⟩,⟨Z1879,(R Z5234 u90 90),Z1879,Z1879⟩,⟨(R u113 Z2634 113),Z5773,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3682,(R Z7170 u116 116),(R u15 Z320 15)⟩,⟨(R Z1179 u88 88),Z4710,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2064,(R (R Z5341 u86 86) u96 96),Z2064,Z2064⟩,⟨Z2855,Z6104,Z2855,Z2855⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3878,(R Z7290 u116 116),(R (R u76 Z614 76) u108 108)⟩,⟨Z1366,(R (R Z4827 u72 72) u96 96),Z1366,Z1366⟩,⟨Z2244,(R Z5432 u96 96),Z2244,Z2244⟩,⟨(R u127 Z3049 127),Z6608,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4254 u86 86),(R Z7626 u108 108),(R u79 Z742 79)⟩,⟨Z1514,(R Z5108 u90 90),Z1514,Z1514⟩,⟨(R Z2400 u102 102),Z5611,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3213,(R (R (R Z6840 u34 34) u68 68) u98 98),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3505,(R Z7034 u116 116),(R u1 Z92 1)⟩,⟨(R (R Z1020 u68 68) u116 116),(R Z4552 u96 96),(R (R (R Z7761 u34 34) u98 98) u108 108),(R (R Z1020 u68 68) u116 116)⟩,⟨Z1940,Z5270,Z1940,Z1940⟩,⟨(R u49 Z2706 49),(R Z5793 u102 102),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3733,Z7216,(R u1 Z408 1)⟩,⟨(R u24 Z1196 24),(R Z4767 u72 72),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2121,(R (R Z5366 u86 86) u96 96),Z2121,Z2121⟩,⟨(R u49 Z2914 49),Z6192,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4006 u72 72) u96 96),(R (R Z7413 u34 34) u98 98),(R u79 Z656 79)⟩,⟨Z1398,(R (R Z4858 u72 72) u96 96),Z1398,Z1398⟩,⟨Z2316,(R Z5477 u102 102),Z2316,Z2316⟩,⟨Z3091,(R Z6722 u68 68),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z762 15),(R Z4299 u86 86),(R (R (R Z7647 u34 34) u98 98) u108 108),(R u15 Z762 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5154,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2478,Z5671,Z2478,Z2478⟩,⟨(R u127 Z3253 127),(R (R Z6882 u68 68) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z194,Z3575,Z7098,Z194⟩,⟨Z1075,(R Z4612 u102 102),(R Z7815 u116 116),Z1075⟩,⟨Z2009,Z5298,Z2009,Z2009⟩,⟨Z2761,Z5839,Z2761,Z2761⟩⟩,⟨⟨Z455,Z3773,(R (R Z7238 u34 34) u98 98),Z455⟩,⟨(R Z1282 u90 90),(R (R (R Z4788 u72 72) u86 86) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2155,(R (R Z5382 u86 86) u102 102),Z2155,Z2155⟩,⟨Z2961,(R (R Z6412 u34 34) u98 98),Z2961,Z2961⟩⟩,⟨⟨Z695,Z4124,Z7472,Z695⟩,⟨Z1453,(R Z4887 u72 72),Z1453,Z1453⟩,⟨Z2352,(R (R (R Z5533 u90 90) u96 96) u102 102),Z2352,Z2352⟩,⟨(R u63 Z3127 63),(R (R Z6759 u68 68) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z875,Z4360,(R (R Z7688 u34 34) u98 98),Z875⟩,⟨Z1789,Z5183,Z1789,Z1789⟩,⟨(R u113 Z2528 113),(R (R Z5724 u96 96) u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3270 63),Z6935,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3395,Z6984,(R u1 Z18 1)⟩,⟨Z960,Z4456,(R Z7731 u116 116),Z960⟩,⟨Z1838,Z5212,Z1838,Z1838⟩,⟨(R u113 Z2574 113),(R Z5755 u102 102),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z267,Z3652,(R (R Z7131 u34 34) u98 98),Z267⟩,⟨Z1096,Z4672,Z1096,Z1096⟩,⟨Z2042,(R Z5325 u86 86),Z2042,Z2042⟩,⟨(R u63 Z2820 63),(R Z6028 u68 68),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3854,Z7263,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1305,(R Z4808 u72 72),Z1305,Z1305⟩,⟨Z2212,(R Z5406 u86 86),Z2212,Z2212⟩,⟨(R Z3013 u90 90),(R (R Z6546 u34 34) u98 98),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z720,Z4180,(R (R Z7591 u34 34) u98 98),Z720⟩,⟨Z1502,(R Z5082 u86 86),Z1502,Z1502⟩,⟨Z2380,(R Z5573 u90 90),Z2380,Z2380⟩,⟨Z3197,(R Z6817 u68 68),Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z35,Z3462,Z7003,Z35⟩,⟨(R u24 Z981 24),(R Z4516 u96 96),(R (R Z7747 u34 34) u98 98),(R u24 Z981 24)⟩,⟨(R Z1918 u102 102),Z5245,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2652,Z5777,Z2652,Z2652⟩⟩,⟨⟨(R u79 Z344 79),Z3688,(R (R Z7178 u34 34) u98 98),(R u79 Z344 79)⟩,⟨(R u24 Z1184 24),Z4721,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z5349 u86 86),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨Z2871,(R (R Z6130 u34 34) u98 98),Z2871,Z2871⟩⟩,⟨⟨Z618,Z3882,(R (R Z7322 u34 34) u98 98),Z618⟩,⟨Z1375,(R Z4836 u72 72),Z1375,Z1375⟩,⟨Z2250,(R Z5456 u96 96),Z2250,Z2250⟩,⟨(R u127 Z3057 127),Z6668,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4268 u86 86),Z7632,(R u79 Z746 79)⟩,⟨Z1518,(R Z5127 u96 96),Z1518,Z1518⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5641,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3223,(R (R (R (R Z6845 u34 34) u68 68) u98 98) u116 116),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3524,Z7041,(R u65 Z127 65)⟩,⟨Z1025,Z4568,(R (R Z7765 u34 34) u98 98),Z1025⟩,⟨Z1977,Z5274,Z1977,Z1977⟩,⟨(R u113 Z2727 113),(R Z5801 u102 102),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3741,Z7221,(R u1 Z421 1)⟩,⟨(R u24 Z1200 24),(R (R Z4773 u72 72) u96 96),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2134,(R (R Z5370 u86 86) u96 96),Z2134,Z2134⟩,⟨(R u49 Z2930 49),Z6204,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4018 u72 72),(R Z7439 u108 108),(R u79 Z660 79)⟩,⟨Z1405,(R Z4862 u72 72),Z1405,Z1405⟩,⟨Z2326,Z5506,Z2326,Z2326⟩,⟨Z3095,(R Z6735 u68 68),Z3095,Z3095⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4303 u86 86),(R (R Z7651 u34 34) u98 98),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5158 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z5710 u96 96),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨(R u127 Z3257 127),Z6893,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3585,Z7103,(R u1 Z213 1)⟩,⟨(R u24 Z1080 24),Z4622,(R Z7835 u108 108),(R u24 Z1080 24)⟩,⟨Z2025,Z5308,Z2025,Z2025⟩,⟨Z2773,Z5849,Z2773,Z2773⟩⟩,⟨⟨Z478,Z3795,Z7244,Z478⟩,⟨Z1287,(R (R Z4792 u72 72) u86 86),Z1287,Z1287⟩,⟨Z2172,(R (R Z5386 u86 86) u102 102),Z2172,Z2172⟩,⟨Z2977,Z6480,Z2977,Z2977⟩⟩,⟨⟨Z703,Z4132,Z7567,Z703⟩,⟨Z1469,(R Z4898 u72 72),Z1469,Z1469⟩,⟨Z2356,(R (R Z5538 u90 90) u96 96),Z2356,Z2356⟩,⟨(R u127 Z3151 127),(R Z6763 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z889,(R Z4384 u90 90),(R (R (R Z7692 u34 34) u98 98) u108 108),Z889⟩,⟨Z1800,(R (R Z5194 u86 86) u90 90),Z1800,Z1800⟩,⟨(R u113 Z2532 113),(R Z5732 u96 96),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,(R Z6941 u108 108),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,Z6990,(R u65 Z22 65)⟩,⟨Z966,(R Z4472 u96 96),(R (R Z7735 u34 34) u98 98),Z966⟩,⟨(R (R (R Z1866 u68 68) u98 98) u108 108),(R Z5223 u90 90),(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R (R Z1866 u68 68) u98 98) u108 108)⟩,⟨(R u49 Z2595 49),Z5762,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3661,(R (R Z7135 u34 34) u98 98),(R (R Z295 u72 72) u102 102)⟩,⟨Z1142,Z4684,Z1142,Z1142⟩,⟨Z2046,(R (R (R Z5329 u86 86) u90 90) u96 96),Z2046,Z2046⟩,⟨(R u127 Z2837 127),(R (R Z6062 u34 34) u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z551 79),Z3863,Z7276,(R u79 Z551 79)⟩,⟨Z1309,(R Z4812 u72 72),Z1309,Z1309⟩,⟨Z2230,(R Z5413 u86 86),Z2230,Z2230⟩,⟨(R Z3017 u90 90),(R (R (R Z6557 u34 34) u98 98) u116 116),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z726 15),Z4204,(R (R Z7595 u34 34) u98 98),(R u15 Z726 15)⟩,⟨Z1506,(R Z5086 u86 86),Z1506,Z1506⟩,⟨Z2387,(R (R Z5599 u96 96) u102 102),Z2387,Z2387⟩,⟨Z3201,(R Z6827 u68 68),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,(R Z7011 u108 108),(R u1 Z40 1)⟩,⟨Z986,(R Z4532 u96 96),(R (R Z7752 u34 34) u98 98),Z986⟩,⟨Z1926,(R Z5260 u96 96),Z1926,Z1926⟩,⟨Z2667,Z5781,Z2667,Z2667⟩⟩,⟨⟨Z364,Z3713,(R (R Z7192 u34 34) u98 98),Z364⟩,⟨(R u24 Z1188 24),(R (R Z4752 u72 72) u86 86),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2083,(R Z5356 u86 86),Z2083,Z2083⟩,⟨(R u24 Z2878 24),Z6148,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u15 Z622 15),Z3886,Z7344,(R u15 Z622 15)⟩,⟨Z1388,(R (R (R Z4850 u72 72) u96 96) u102 102),Z1388,Z1388⟩,⟨Z2259,(R Z5460 u96 96),Z2259,Z2259⟩,⟨Z3068,Z6696,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4272 u86 86) u96 96),(R Z7638 u108 108),(R u79 Z750 79)⟩,⟨Z1536,(R (R Z5139 u96 96) u102 102),Z1536,Z1536⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5656 u96 96),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3227 u128 128),(R Z6855 u68 68),(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3547,Z7046,(R Z139 u68 68)⟩,⟨Z1063,Z4584,Z7770,Z1063⟩,⟨Z1990,(R Z5280 u102 102),Z1990,Z1990⟩,⟨(R u113 Z2738 113),(R Z5808 u102 102),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3760,Z7225,(R u65 Z437 65)⟩,⟨(R u24 Z1205 24),(R Z4780 u72 72),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2139,(R Z5374 u86 86),Z2139,Z2139⟩,⟨(R u113 Z2943 113),(R (R Z6254 u34 34) u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z683,(R Z4028 u72 72),(R (R Z7444 u34 34) u98 98),Z683⟩,⟨(R Z1415 u12 12),(R (R Z4868 u72 72) u102 102),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2343,(R Z5514 u90 90),Z2343,Z2343⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z6747 u68 68),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4316 u90 90),Z7666,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5162 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2510 49),(R Z5715 u96 96),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3261 127),(R (R Z6907 u34 34) u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3595,Z7107,(R u65 Z227 65)⟩,⟨Z1084,Z4632,(R (R Z7847 u108 108) u116 116),Z1084⟩,⟨Z2030,(R (R Z5313 u86 86) u90 90),Z2030,Z2030⟩,⟨Z2778,Z5870,Z2778,Z2778⟩⟩,⟨⟨(R Z483 u12 12),Z3813,(R (R Z7248 u34 34) u98 98),(R Z483 u12 12)⟩,⟨Z1293,(R (R Z4796 u72 72) u86 86),Z1293,Z1293⟩,⟨(R Z2185 u108 108),(R Z5390 u86 86),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2988,Z6504,Z2988,Z2988⟩⟩,⟨⟨Z708,(R Z4147 u96 96),Z7576,Z708⟩,⟨Z1480,Z5063,Z1480,Z1480⟩,⟨Z2360,(R Z5544 u90 90),Z2360,Z2360⟩,⟨(R u127 Z3162 127),(R (R Z6776 u68 68) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z914 u90 90),(R Z4400 u90 90),(R (R Z7696 u34 34) u98 98),(R Z914 u90 90)⟩,⟨Z1814,(R Z5198 u86 86),Z1814,Z1814⟩,⟨(R u113 Z2536 113),(R Z5737 u96 96),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3325,Z6959,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3420,(R (R Z6994 u34 34) u98 98),(R u65 Z26 65)⟩,⟨(R u24 Z971 24),Z4488,(R (R Z7739 u34 34) u98 98),(R u24 Z971 24)⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u108 108) u116 116),(R Z5227 u90 90),(R (R (R (R Z1870 u68 68) u98 98) u108 108) u116 116),(R (R (R (R Z1870 u68 68) u98 98) u108 108) u116 116)⟩,⟨(R u49 Z2609 49),Z5768,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z3671,Z7157,(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1171,Z4698,Z1171,Z1171⟩,⟨Z2050,(R (R Z5336 u86 86) u90 90),Z2050,Z2050⟩,⟨(R u127 Z2847 127),(R Z6084 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u76 Z594 76),Z3873,(R Z7285 u108 108),(R u76 Z594 76)⟩,⟨Z1341,(R (R Z4819 u72 72) u90 90),Z1341,Z1341⟩,⟨(R Z2238 u108 108),(R Z5417 u86 86),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3024 63),(R (R Z6562 u34 34) u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4228,Z7604,(R u15 Z732 15)⟩,⟨Z1510,(R Z5103 u90 90),Z1510,Z1510⟩,⟨(R Z2396 u102 102),(R Z5605 u96 96),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3209,(R (R Z6836 u68 68) u116 116),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3495,(R Z7027 u108 108),(R u65 Z67 65)⟩,⟨Z998,(R Z4542 u96 96),(R (R Z7757 u34 34) u98 98),Z998⟩,⟨Z1933,(R Z5266 u96 96),Z1933,Z1933⟩,⟨Z2672,Z5786,Z2672,Z2672⟩⟩,⟨⟨(R u24 Z370 24),Z3722,(R Z7199 u116 116),(R u24 Z370 24)⟩,⟨(R u24 Z1192 24),(R Z4758 u72 72),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2110,(R Z5362 u86 86),Z2110,Z2110⟩,⟨(R (R (R Z2907 u88 88) u116 116) u128 128),Z6168,(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z645 79),(R Z3990 u72 72),(R (R Z7361 u34 34) u98 98),(R u79 Z645 79)⟩,⟨Z1393,(R (R Z4854 u72 72) u96 96),Z1393,Z1393⟩,⟨Z2300,(R Z5464 u102 102),Z2300,Z2300⟩,⟨Z3083,Z6712,Z3083,Z3083⟩⟩,⟨⟨(R u79 Z755 79),(R Z4292 u86 86),(R (R Z7643 u34 34) u98 98),(R u79 Z755 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5145 u96 96),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2467,(R Z5660 u96 96),Z2467,Z2467⟩,⟨(R u63 Z3234 63),(R (R Z6877 u68 68) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z164,Z3563,Z7052,Z164⟩,⟨(R Z1070 u86 86),(R Z4600 u102 102),(R Z7795 u116 116),(R Z1070 u86 86)⟩,⟨Z2002,Z5285,Z2002,Z2002⟩,⟨(R u113 Z2745 113),(R Z5812 u102 102),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3764,Z7231,(R u65 Z447 65)⟩,⟨Z1259,(R (R Z4784 u72 72) u86 86),Z1259,Z1259⟩,⟨Z2146,(R Z5378 u86 86),Z2146,Z2146⟩,⟨(R u113 Z2953 113),Z6406,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z691,(R Z4038 u72 72),(R (R Z7452 u34 34) u98 98),Z691⟩,⟨(R u76 Z1440 76),(R (R Z4874 u72 72) u102 102),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2348,(R (R Z5523 u90 90) u102 102),Z2348,Z2348⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z6752 u68 68),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4328 u96 96),(R Z7680 u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5174,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z5720 u96 96) u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3266 63),Z6915,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3614,(R (R Z7118 u34 34) u98 98),(R u65 Z238 65)⟩,⟨(R u24 Z1088 24),Z4640,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2034,(R Z5317 u86 86),Z2034,Z2034⟩,⟨(R Z2801 u86 86),(R Z5956 u68 68),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u76 Z489 76),Z3826,(R (R (R Z7252 u34 34) u98 98) u108 108),(R u76 Z489 76)⟩,⟨Z1297,(R Z4800 u72 72),Z1297,Z1297⟩,⟨Z2189,(R Z5397 u86 86),Z2189,Z2189⟩,⟨Z2992,Z6528,Z2992,Z2992⟩⟩,⟨⟨Z712,Z4158,(R Z7583 u108 108),Z712⟩,⟨Z1492,(R (R Z5074 u86 86) u90 90),Z1492,Z1492⟩,⟨Z2364,(R (R Z5552 u90 90) u102 102),Z2364,Z2364⟩,⟨(R u127 Z3166 127),(R Z6791 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z938,(R Z4428 u96 96),Z7706,Z938⟩,⟨Z1824,(R Z5202 u86 86),Z1824,Z1824⟩,⟨Z2541,(R Z5742 u96 96),Z2541,Z2541⟩,⟨Z3352,(R (R Z6972 u34 34) u98 98),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3375,Z6981,(R u1 Z6 1)⟩,⟨Z950,Z4444,(R Z7726 u108 108),Z950⟩,⟨Z1835,(R Z5207 u86 86),Z1835,Z1835⟩,⟨(R u49 Z2548 49),(R Z5751 u96 96),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z261,Z3620,Z7126,Z261⟩,⟨Z1093,Z4660,Z1093,Z1093⟩,⟨Z2039,(R Z5322 u86 86),Z2039,Z2039⟩,⟨Z2806,(R (R (R Z5990 u34 34) u68 68) u98 98),Z2806,Z2806⟩⟩,⟨⟨Z512,Z3841,Z7257,Z512⟩,⟨Z1302,(R Z4805 u72 72),Z1302,Z1302⟩,⟨Z2198,(R Z5402 u86 86),Z2198,Z2198⟩,⟨Z3005,(R (R Z6540 u34 34) u98 98),Z3005,Z3005⟩⟩,⟨⟨Z717,Z4168,(R (R Z7588 u34 34) u98 98),Z717⟩,⟨Z1499,(R (R Z5079 u86 86) u102 102),Z1499,Z1499⟩,⟨Z2375,(R Z5568 u90 90),Z2375,Z2375⟩,⟨Z3194,(R (R Z6813 u68 68) u108 108),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3456,(R (R Z6999 u34 34) u98 98),(R u65 Z31 65)⟩,⟨(R u24 Z977 24),Z4508,(R (R Z7744 u34 34) u98 98),(R u24 Z977 24)⟩,⟨Z1896,(R Z5236 u96 96),Z1896,Z1896⟩,⟨(R u113 Z2635 113),Z5774,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3683,(R Z7171 u116 116),(R u79 Z340 79)⟩,⟨(R Z1180 u88 88),Z4712,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2073,(R Z5342 u86 86),Z2073,Z2073⟩,⟨Z2859,Z6108,Z2859,Z2859⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z3879,(R Z7291 u116 116),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1369,(R Z4828 u72 72),Z1369,Z1369⟩,⟨Z2245,(R Z5443 u96 96),Z2245,Z2245⟩,⟨(R u127 Z3050 127),(R Z6612 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4256 u86 86),Z7629,(R u79 Z743 79)⟩,⟨Z1515,(R Z5110 u90 90),Z1515,Z1515⟩,⟨Z2401,Z5615,Z2401,Z2401⟩,⟨Z3220,(R (R (R Z6841 u34 34) u68 68) u98 98),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3517,(R Z7035 u116 116),(R u1 Z104 1)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z4556 u102 102),(R (R (R Z7762 u34 34) u98 98) u108 108),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z1944,Z5271,Z1944,Z1944⟩,⟨(R u49 Z2707 49),(R Z5797 u102 102),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3735,(R (R Z7217 u34 34) u98 98),(R u1 Z411 1)⟩,⟨(R u24 Z1197 24),(R (R Z4768 u72 72) u86 86),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2130,(R (R Z5367 u86 86) u96 96),Z2130,Z2130⟩,⟨(R u49 Z2917 49),(R (R Z6194 u34 34) u98 98),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4008 u72 72) u96 96),Z7423,(R u79 Z657 79)⟩,⟨Z1399,(R (R Z4859 u72 72) u102 102),Z1399,Z1399⟩,⟨Z2317,Z5491,Z2317,Z2317⟩,⟨Z3092,(R (R Z6728 u68 68) u116 116),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z766 15),(R Z4300 u86 86),(R (R Z7648 u34 34) u98 98),(R u15 Z766 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5155,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2479,(R Z5676 u102 102),Z2479,Z2479⟩,⟨(R u127 Z3254 127),(R Z6883 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3577,Z7100,(R u1 Z200 1)⟩,⟨(R u24 Z1077 24),(R Z4616 u102 102),(R Z7816 u116 116),(R u24 Z1077 24)⟩,⟨Z2010,Z5299,Z2010,Z2010⟩,⟨Z2767,Z5841,Z2767,Z2767⟩⟩,⟨⟨Z459,Z3774,Z7240,Z459⟩,⟨(R Z1283 u90 90),(R (R Z4789 u72 72) u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2162 u34 34),(R (R Z5383 u86 86) u102 102),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2965,(R Z6432 u108 108),Z2965,Z2965⟩⟩,⟨⟨Z696,(R Z4126 u86 86),(R Z7481 u108 108),Z696⟩,⟨Z1454,(R Z4888 u72 72),Z1454,Z1454⟩,⟨Z2353,(R (R Z5535 u90 90) u96 96),Z2353,Z2353⟩,⟨(R u63 Z3128 63),(R Z6760 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z886,Z4364,(R (R Z7689 u34 34) u98 98),Z886⟩,⟨Z1796,Z5185,Z1796,Z1796⟩,⟨(R u113 Z2529 113),(R Z5725 u96 96),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3271 63),(R (R Z6936 u34 34) u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3397,Z6986,(R u65 Z19 65)⟩,⟨Z961,Z4458,Z7732,Z961⟩,⟨(R Z1840 u34 34),Z5219,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u113 Z2576 113),(R Z5756 u102 102),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z270,Z3653,(R (R (R Z7132 u34 34) u98 98) u108 108),Z270⟩,⟨Z1129,Z4676,Z1129,Z1129⟩,⟨Z2043,(R Z5326 u86 86),Z2043,Z2043⟩,⟨(R u63 Z2823 63),Z6032,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3858,Z7264,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1306,(R Z4809 u72 72),Z1306,Z1306⟩,⟨Z2214,(R Z5409 u86 86),Z2214,Z2214⟩,⟨(R Z3014 u90 90),(R (R Z6548 u34 34) u98 98),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z721,Z4184,(R (R (R Z7592 u34 34) u98 98) u108 108),Z721⟩,⟨Z1503,(R Z5083 u86 86),Z1503,Z1503⟩,⟨Z2381,(R Z5583 u90 90),Z2381,Z2381⟩,⟨Z3198,(R (R (R Z6819 u34 34) u68 68) u98 98),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,(R Z7004 u108 108),(R u1 Z36 1)⟩,⟨(R u24 Z982 24),(R (R Z4520 u96 96) u102 102),(R (R (R Z7749 u34 34) u98 98) u108 108),(R u24 Z982 24)⟩,⟨(R Z1919 u102 102),Z5248,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2661,Z5778,Z2661,Z2661⟩⟩,⟨⟨(R u79 Z346 79),Z3690,(R Z7185 u116 116),(R u79 Z346 79)⟩,⟨(R u24 Z1185 24),Z4724,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z5350 u86 86),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u24 Z2872 24),(R (R Z6132 u34 34) u98 98),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u15 Z619 15),Z3883,Z7332,(R u15 Z619 15)⟩,⟨Z1376,(R (R Z4838 u72 72) u96 96),Z1376,Z1376⟩,⟨Z2253,(R Z5457 u96 96),Z2253,Z2253⟩,⟨(R u127 Z3061 127),Z6672,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4269 u86 86) u96 96),(R (R Z7633 u34 34) u98 98),(R u79 Z747 79)⟩,⟨Z1519,Z5128,Z1519,Z1519⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5648,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3224 u128 128),(R (R (R Z6846 u34 34) u68 68) u98 98),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3525,Z7042,(R u65 Z128 65)⟩,⟨Z1045,Z4572,(R (R (R Z7766 u34 34) u98 98) u116 116),Z1045⟩,⟨Z1983,Z5275,Z1983,Z1983⟩,⟨(R u113 Z2731 113),(R Z5802 u102 102),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3756,(R Z7222 u108 108),(R u1 Z423 1)⟩,⟨(R u24 Z1201 24),(R Z4774 u72 72),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2135,(R (R Z5371 u86 86) u96 96),Z2135,Z2135⟩,⟨(R u49 Z2932 49),Z6212,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z671,(R Z4020 u72 72),(R Z7441 u116 116),Z671⟩,⟨Z1407,(R Z4864 u72 72),Z1407,Z1407⟩,⟨Z2327,Z5507,Z2327,Z2327⟩,⟨Z3096,(R Z6737 u68 68),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z788 79),(R Z4304 u86 86),Z7653,(R u79 Z788 79)⟩,⟨(R u24 Z1617 24),(R Z5159 u102 102),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2504 u128 128),(R Z5711 u96 96),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R u127 Z3258 127),(R Z6896 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3589,(R Z7104 u116 116),(R u65 Z221 65)⟩,⟨Z1081,Z4624,(R Z7841 u116 116),Z1081⟩,⟨Z2027,Z5309,Z2027,Z2027⟩,⟨Z2774,Z5854,Z2774,Z2774⟩⟩,⟨⟨(R Z480 u12 12),Z3799,(R Z7245 u116 116),(R Z480 u12 12)⟩,⟨Z1289,(R (R Z4793 u72 72) u86 86),Z1289,Z1289⟩,⟨Z2181,(R (R Z5387 u86 86) u102 102),Z2181,Z2181⟩,⟨Z2978,Z6488,Z2978,Z2978⟩⟩,⟨⟨Z704,(R Z4136 u90 90),(R (R Z7568 u34 34) u98 98),Z704⟩,⟨Z1470,(R Z4901 u72 72),Z1470,Z1470⟩,⟨Z2357,(R (R Z5539 u90 90) u96 96),Z2357,Z2357⟩,⟨(R u127 Z3152 127),(R Z6766 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z906,(R (R Z4388 u90 90) u102 102),(R (R Z7693 u34 34) u98 98),Z906⟩,⟨Z1808,(R Z5195 u86 86),Z1808,Z1808⟩,⟨(R u113 Z2533 113),(R Z5733 u96 96),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,(R Z6943 u116 116),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3415,Z6991,(R u65 Z23 65)⟩,⟨Z967,Z4476,(R (R (R Z7736 u34 34) u98 98) u108 108),Z967⟩,⟨(R (R (R Z1867 u68 68) u98 98) u116 116),(R (R Z5224 u90 90) u96 96),(R (R (R Z1867 u68 68) u98 98) u116 116),(R (R (R Z1867 u68 68) u98 98) u116 116)⟩,⟨(R u49 Z2596 49),Z5764,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3666,(R (R Z7136 u34 34) u98 98),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1155,Z4688,Z1155,Z1155⟩,⟨Z2047,(R (R Z5330 u86 86) u90 90),Z2047,Z2047⟩,⟨(R u127 Z2840 127),(R (R Z6064 u34 34) u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z555 79),Z3864,Z7277,(R u79 Z555 79)⟩,⟨Z1310,(R (R Z4813 u72 72) u90 90),Z1310,Z1310⟩,⟨Z2235,(R Z5414 u86 86),Z2235,Z2235⟩,⟨Z3018,(R (R (R Z6558 u34 34) u98 98) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z727 15),(R Z4212 u96 96),(R (R Z7596 u34 34) u98 98),(R u15 Z727 15)⟩,⟨Z1507,(R Z5087 u86 86),Z1507,Z1507⟩,⟨Z2390,(R Z5601 u96 96),Z2390,Z2390⟩,⟨Z3202,(R Z6828 u68 68),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,Z7012,(R u1 Z41 1)⟩,⟨(R u24 Z987 24),(R Z4536 u96 96),(R (R (R Z7754 u34 34) u98 98) u108 108),(R u24 Z987 24)⟩,⟨Z1927,(R Z5262 u96 96),Z1927,Z1927⟩,⟨Z2669,Z5782,Z2669,Z2669⟩⟩,⟨⟨(R u24 Z365 24),Z3716,Z7193,(R u24 Z365 24)⟩,⟨(R u24 Z1189 24),(R Z4753 u72 72),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2084,(R Z5358 u86 86),Z2084,Z2084⟩,⟨Z2880,(R Z6152 u108 108),Z2880,Z2880⟩⟩,⟨⟨(R u15 Z630 15),(R Z3980 u72 72),Z7347,(R u15 Z630 15)⟩,⟨Z1389,(R (R Z4851 u72 72) u96 96),Z1389,Z1389⟩,⟨(R Z2264 u12 12),(R Z5461 u96 96),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3071,Z6700,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z751 79),(R Z4274 u86 86),(R Z7640 u116 116),(R u79 Z751 79)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R Z5141 u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5657 u96 96),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3229 u128 128),(R (R Z6866 u68 68) u116 116),(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩⟩,⟨⟨⟨Z148,Z3553,(R Z7048 u108 108),Z148⟩,⟨Z1064,Z4588,(R Z7771 u108 108),Z1064⟩,⟨Z1998,(R Z5281 u102 102),Z1998,Z1998⟩,⟨(R u113 Z2739 113),(R Z5809 u102 102),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3761,Z7226,(R u65 Z440 65)⟩,⟨Z1235,(R Z4781 u72 72),Z1235,Z1235⟩,⟨Z2140,(R Z5375 u86 86),Z2140,Z2140⟩,⟨(R u113 Z2946 113),(R (R Z6256 u34 34) u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z688,(R Z4032 u72 72),(R (R Z7446 u34 34) u98 98),Z688⟩,⟨(R u76 Z1428 76),(R (R Z4869 u72 72) u102 102),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2344,(R Z5517 u90 90),Z2344,Z2344⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6748 u68 68),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4325 u96 96),Z7667,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5163 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2511 49),(R Z5716 u96 96),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3262 127),Z6910,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3596,(R (R Z7108 u34 34) u98 98),(R u65 Z232 65)⟩,⟨Z1085,Z4634,(R Z7848 u108 108),Z1085⟩,⟨Z2031,(R Z5314 u86 86),Z2031,Z2031⟩,⟨Z2781,Z5872,Z2781,Z2781⟩⟩,⟨⟨Z484,Z3816,(R (R Z7249 u34 34) u98 98),Z484⟩,⟨Z1294,(R (R Z4797 u72 72) u86 86),Z1294,Z1294⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z5392 u86 86),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z2989,Z6512,Z2989,Z2989⟩⟩,⟨⟨Z709,(R Z4148 u96 96),Z7577,Z709⟩,⟨Z1481,(R Z5064 u102 102),Z1481,Z1481⟩,⟨Z2361,(R Z5545 u90 90),Z2361,Z2361⟩,⟨(R u127 Z3163 127),(R Z6777 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4404 u90 90),Z7697,(R (R Z915 u86 86) u90 90)⟩,⟨Z1815,(R (R Z5199 u86 86) u102 102),Z1815,Z1815⟩,⟨(R u113 Z2537 113),(R Z5738 u96 96),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3326,Z6960,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3451,(R (R Z6995 u34 34) u98 98),(R u65 Z27 65)⟩,⟨Z973,Z4490,(R (R Z7740 u34 34) u98 98),Z973⟩,⟨Z1871,(R Z5228 u90 90),Z1871,Z1871⟩,⟨(R u49 Z2610 49),Z5769,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z300,Z3672,(R Z7163 u108 108),Z300⟩,⟨Z1174,Z4700,Z1174,Z1174⟩,⟨Z2053,(R (R Z5337 u86 86) u90 90),Z2053,Z2053⟩,⟨(R u127 Z2849 127),Z6088,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u76 Z603 76),Z3874,(R Z7286 u108 108),(R u76 Z603 76)⟩,⟨Z1343,(R (R Z4823 u72 72) u90 90),Z1343,Z1343⟩,⟨(R Z2240 u108 108),(R (R Z5420 u90 90) u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3025 63),(R (R Z6564 u34 34) u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4232,Z7617,(R u15 Z734 15)⟩,⟨Z1511,(R (R Z5104 u90 90) u96 96),Z1511,Z1511⟩,⟨Z2397,(R Z5606 u96 96),Z2397,Z2397⟩,⟨Z3210,(R Z6837 u68 68),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3496,(R Z7029 u108 108),(R u65 Z69 65)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z4543 u96 96),(R (R Z7758 u34 34) u98 98),(R (R Z1017 u68 68) u88 88)⟩,⟨Z1934,(R Z5267 u96 96),Z1934,Z1934⟩,⟨Z2673,Z5788,Z2673,Z2673⟩⟩,⟨⟨(R u24 Z372 24),Z3724,Z7200,(R u24 Z372 24)⟩,⟨(R u24 Z1193 24),(R Z4761 u72 72),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2112,(R (R Z5363 u86 86) u96 96),Z2112,Z2112⟩,⟨(R (R Z2909 u88 88) u128 128),Z6172,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z646 79),(R Z3992 u72 72),Z7371,(R u79 Z646 79)⟩,⟨Z1394,(R (R Z4855 u72 72) u96 96),Z1394,Z1394⟩,⟨Z2303,Z5467,Z2303,Z2303⟩,⟨Z3085,(R Z6716 u68 68),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z757 79),(R Z4294 u86 86),(R (R Z7644 u34 34) u98 98),(R u79 Z757 79)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z5147 u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨Z2475,(R Z5662 u96 96),Z2475,Z2475⟩,⟨(R u63 Z3237 63),(R (R Z6878 u68 68) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3566,Z7066,(R Z165 u12 12)⟩,⟨(R Z1071 u86 86),(R Z4604 u102 102),(R Z7800 u116 116),(R Z1071 u86 86)⟩,⟨Z2004,Z5292,Z2004,Z2004⟩,⟨Z2750,(R Z5813 u102 102),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z449 65),Z3765,(R Z7235 u116 116),(R u65 Z449 65)⟩,⟨Z1260,(R (R (R Z4785 u72 72) u86 86) u90 90),Z1260,Z1260⟩,⟨Z2148,(R Z5379 u86 86),Z2148,Z2148⟩,⟨(R u113 Z2955 113),Z6408,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z692,(R Z4040 u72 72),Z7462,Z692⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z4879 u72 72),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2349,(R Z5525 u90 90),Z2349,Z2349⟩,⟨Z3124,(R Z6753 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4336 u102 102),(R Z7681 u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1765,Z5177,Z1765,Z1765⟩,⟨(R u113 Z2525 113),(R (R Z5721 u96 96) u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),Z6916,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3615,Z7121,(R u65 Z239 65)⟩,⟨(R u24 Z1089 24),Z4644,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2035,(R (R Z5318 u86 86) u102 102),Z2035,Z2035⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z5960 u68 68),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u76 Z496 76),Z3828,(R (R Z7253 u34 34) u98 98),(R u76 Z496 76)⟩,⟨Z1298,(R Z4801 u72 72),Z1298,Z1298⟩,⟨Z2191,(R Z5398 u86 86),Z2191,Z2191⟩,⟨Z2994,Z6532,Z2994,Z2994⟩⟩,⟨⟨Z713,Z4160,Z7584,Z713⟩,⟨Z1494,(R Z5075 u86 86),Z1494,Z1494⟩,⟨Z2365,(R (R Z5554 u90 90) u102 102),Z2365,Z2365⟩,⟨Z3175,(R Z6807 u68 68),Z3175,Z3175⟩⟩,⟨⟨Z940,Z4432,Z7711,Z940⟩,⟨Z1825,(R Z5203 u86 86),Z1825,Z1825⟩,⟨(R u49 Z2542 49),(R Z5744 u96 96),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3353,(R Z6977 u108 108),Z3353,Z3353⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32144 ok32144)
