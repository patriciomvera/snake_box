import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s34974 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375377) (lf 765693303735009300) (lf 57349)) (node (lf 6936696433977169445004) (lf 8264979093723850162192) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723839311917) (lf 14227767340) (lf 68723839311917) (lf 68723839311917)) (node (lf 106390194929471084095471648) (lf 882810540257738772) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 9731907719) (lf 3342661) (lf 91267250126886) (lf 9731907719)) (node (lf 1035927981531660455) (lf 963865983540641816) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 127008023109831) (lf 9150666020136072118318) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726091) (lf 860290895269298232) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361898505) (lf 3441009) (lf 97864319909936) (lf 44531361898505)) (node (lf 35737416622121) (lf 954848888547016732) (lf 35737416622121) (lf 35737416622121)) (node (lf 102157552558725185994768402) (lf 116561118134336) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7718199347) (lf 6789032397843495747592) (lf 7718199347) (lf 7718199347))) (node (node (lf 3691175943) (lf 954842291477086224) (lf 8707746009480191049784) (lf 3691175943)) (node (lf 1515577) (lf 1080956277062271016) (lf 1515577) (lf 1515577)) (node (lf 6510256153) (lf 9298239993616737894484) (lf 6510256153) (lf 6510256153)) (node (lf 68727732019293) (lf 666609718449569804) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 873778601320824964) (lf 3408159) (lf 6789203541226405904404) (lf 873778601320824964)) (node (lf 1319055) (lf 136349106503696) (lf 1319055) (lf 1319055)) (node (lf 532543) (lf 1135023662652096556) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 860288695038050342) (lf 1876163) (lf 1876163))) (node (node (lf 10403029131) (lf 3539279) (lf 8707745999584586399782) (lf 10403029131)) (node (lf 12416524455) (lf 864793387331960856) (lf 12416524455) (lf 12416524455)) (node (lf 12175328519691862294538) (lf 1116998268757737524) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788191944845590572) (lf 1062952873400983612) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 720655664502898824) (lf 3416479) (lf 103361072824368) (lf 720655664502898824)) (node (lf 91882494649641645491191848) (lf 954848888547082268) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1744981) (lf 9150593972437638709312) (lf 1744981) (lf 1744981)) (node (lf 112434676543674628493180980) (lf 6936723444023752441864) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3825410057) (lf 9150287701274697891856) (lf 882808888037507132) (lf 3825410057)) (node (lf 35737953443865) (lf 7896161319033439420456) (lf 35737953443865) (lf 35737953443865)) (node (lf 138003407855819) (lf 74771018940424) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105000063196) (lf 828739301008605196) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 13221666949) (lf 3440943) (lf 7748515297854340235284) (lf 13221666949)) (node (lf 6509830169) (lf 9150666003643397701648) (lf 6509830169) (lf 6509830169)) (node (lf 869299194305118368) (lf 864786790262145070) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892455) (lf 909820589593149482) (lf 1892455) (lf 1892455))) (node (node (lf 9887652990688889487364) (lf 3342681) (lf 990885382684278826) (lf 9887652990688889487364)) (node (lf 128655344099466) (lf 16107044888) (lf 128655344099466) (lf 128655344099466)) (node (lf 131405666967751) (lf 1135039055815114804) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194347) (lf 990900776048754758) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013723795) (lf 13086588952) (lf 114356994572336) (lf 12013723795)) (node (lf 1089973376620322962) (lf 116558702215196) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 7852433429) (lf 138552693194836) (lf 7852433429) (lf 7852433429)) (node (lf 9150697582724241866934) (lf 945830694041813000) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698373275) (lf 864770297587662864) (lf 8117513256112264724548) (lf 14698373275)) (node (lf 67623924949035) (lf 981880382318559276) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057693) (lf 105012488208392) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023615) (lf 7305739392490930634764) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13355901063) (lf 3391803) (lf 81371645935636) (lf 13355901063)) (node (lf 1867944) (lf 1080956277062172696) (lf 1867944) (lf 1867944)) (node (lf 1459221259480481796) (lf 113261375242286) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528037642341) (lf 120959097602096) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3154239499) (lf 3162467) (lf 7453367404769078444074) (lf 3154239499)) (node (lf 26941189349415) (lf 1117010363385823256) (lf 26941189349415) (lf 26941189349415)) (node (lf 1513262256791076880) (lf 7822284280641524072506) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 62129722499121) (lf 115461539561554) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 83418980840614172431630340) (lf 14228676692) (lf 8707709977384637136946) (lf 83418980840614172431630340)) (node (lf 65424767508519) (lf 837761893560320040) (lf 65424767508519) (lf 65424767508519)) (node (lf 7986667603) (lf 8043735292514105196622) (lf 7986667603) (lf 7986667603)) (node (lf 8389615707) (lf 882780300735184904) (lf 8389615707) (lf 8389615707))) (node (node (lf 86322065875085) (lf 8264925050528321617936) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227823600260169882) (lf 1080963973643681836) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232520860) (lf 909804096918732812) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3195139) (lf 882782500563746828) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548869) (lf 3490065) (lf 765693308298412052) (lf 548869)) (node (lf 8117414155484147122316) (lf 105562780467216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570810909) (lf 16107044908) (lf 68723570810909) (lf 68723570810909)) (node (lf 1013431976714698912) (lf 909808494965243924) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 11342520453) (lf 3260743) (lf 828753597881057318) (lf 11342520453)) (node (lf 1384489) (lf 100059182432280) (lf 1384489) (lf 1384489)) (node (lf 14027382921) (lf 954863182198259764) (lf 14027382921) (lf 14027382921)) (node (lf 16846250187) (lf 936849883938816056) (lf 16846250187) (lf 16846250187))) (node (node (lf 44533509398541) (lf 3539313) (lf 909828284765110320) (lf 44533509398541)) (node (lf 62126769446959) (lf 1134992876326191132) (lf 62126769446959) (lf 62126769446959)) (node (lf 120410953392339) (lf 131954281152576) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315699) (lf 630578722407284744) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429642899) (lf 1080943082922508304) (lf 8117504242315940200504) (lf 14429642899)) (node (lf 66524279136309) (lf 7822284270745919422504) (lf 66524279136309) (lf 66524279136309)) (node (lf 1549291054145634328) (lf 9298167937122211463254) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 68727329235005) (lf 6936723446222775697420) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4630585349) (lf 3522847) (lf 7231952420594004721684) (lf 4630585349)) (node (lf 1564827) (lf 9150512881256066826256) (lf 1564827) (lf 1564827)) (node (lf 1581247) (lf 1135024762163740716) (lf 1581247) (lf 1581247)) (node (lf 1990851) (lf 91266445205542) (lf 1990851) (lf 1990851))) (node (node (lf 13624270987) (lf 3260753) (lf 8707800042780114944038) (lf 13624270987)) (node (lf 101166412513416) (lf 954868679756480536) (lf 101166412513416) (lf 101166412513416)) (node (lf 1053962173398212802) (lf 14630469684) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1135039063399416036) (lf 936856481008582724) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 936836693155233928) (lf 3359103) (lf 936856480001851440) (lf 936836693155233928)) (node (lf 32439284441139) (lf 1134992876326256668) (lf 32439284441139) (lf 32439284441139)) (node (lf 5704933397) (lf 116562057658446) (lf 5704933397) (lf 5704933397)) (node (lf 8121147447) (lf 8707610875103090622472) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959660571) (lf 7084306408210998558736) (lf 8117504244514963456060) (lf 3959660571)) (node (lf 106115288719529) (lf 8265105207707556298792) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956933029675162) (lf 860288693024784392) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104060407996) (lf 936825693676109836) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 1543577607) (lf 3326257) (lf 882786898610257940) (lf 1543577607)) (node (lf 10805813393) (lf 864776894657298456) (lf 10805813393) (lf 10805813393)) (node (lf 106115624272032) (lf 8855256906177794457646) (lf 106115624272032) (lf 106115624272032)) (node (lf 7047274535) (lf 1062954526829281322) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321394720907) (lf 3539291) (lf 6936777505910978658346) (lf 86321394720907)) (node (lf 59926672416811) (lf 981897974504865816) (lf 59926672416811) (lf 59926672416811)) (node (lf 131405532717199) (lf 8855301946572114755638) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 108859436556358) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161436819) (lf 10469531676) (lf 115456506216496) (lf 14161436819)) (node (lf 33538661834773) (lf 131951865233436) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135043605) (lf 136353804124246) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926621122665) (lf 74774575710216) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 33537051025429) (lf 981863889644126224) (lf 107759925002308) (lf 33537051025429)) (node (lf 94905178124558541550665754) (lf 1135002771930857516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890978005) (lf 860278797688422412) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658067577) (lf 8707691942095406694412) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13745036271623) (lf 3375425) (lf 7231889380094826070054) (lf 13745036271623)) (node (lf 30239724216359) (lf 100059182366744) (lf 30239724216359) (lf 30239724216359)) (node (lf 14295801989) (lf 136351119769646) (lf 14295801989) (lf 14295801989)) (node (lf 13282160193960349040680) (lf 6980100144) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11745239183) (lf 3211625) (lf 936842187961401386) (lf 11745239183)) (node (lf 131403384971431) (lf 1117015860944044056) (lf 131403384971431) (lf 131403384971431)) (node (lf 15101206735) (lf 117660227125306) (lf 15101206735) (lf 15101206735)) (node (lf 111225898279995991998988336) (lf 120959097700444) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 117108525670533) (lf 16643981379) (lf 909824989048946738) (lf 117108525670533)) (node (lf 101717107957927) (lf 1080956277062205480) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553951430) (lf 9298113889528636407886) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599027) (lf 1062924286098735112) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506572230797) (lf 819734300642934800) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222026781) (lf 954865381221548076) (lf 35738222026781) (lf 35738222026781)) (node (lf 794719) (lf 990868890211549196) (lf 794719) (lf 794719)) (node (lf 3293443) (lf 936825695286984716) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326229) (lf 882786895388868628) (lf 77978150488493595035746308)) (node (lf 778273) (lf 8855301925681393827856) (lf 778273) (lf 778273)) (node (lf 139100906021021) (lf 963883575726948396) (lf 139100906021021) (lf 139100906021021)) (node (lf 942181) (lf 990873288258060308) (lf 942181) (lf 942181))) (node (node (lf 1006739467) (lf 3244363) (lf 7674692302657953431590) (lf 1006739467)) (node (lf 31338833174537) (lf 123151745187864) (lf 31338833174537) (lf 31338833174537)) (node (lf 114362498449544) (lf 864793387331960884) (lf 114362498449544) (lf 114362498449544)) (node (lf 68727060930667) (lf 1062954527768805432) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 82209907429036952849072136) (lf 3309941) (lf 101162049536048) (lf 82209907429036952849072136)) (node (lf 62125695672361) (lf 95667980976156) (lf 62125695672361) (lf 62125695672361)) (node (lf 120410819158163) (lf 8265096213702441074752) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727329415221) (lf 6936642379230459625480) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 963870385950048390) (lf 702640709660016656) (lf 945857083797553208) (lf 963870385950048390)) (node (lf 31339772715033) (lf 9298023796645367906344) (lf 31339772715033) (lf 31339772715033)) (node (lf 67626206978075) (lf 9298240000213807661152) (lf 67626206978075) (lf 67626206978075)) (node (lf 114852675792889672658288700) (lf 747674511742386188) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 9463472261) (lf 3162411) (lf 8707691946493453205524) (lf 9463472261)) (node (lf 8191210140627507527822) (lf 9298113855443775946768) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1581121) (lf 1080987063388209196) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 105014769352746) (lf 7852597349) (lf 7852597349))) (node (node (lf 7453250302387237781643) (lf 3195219) (lf 8707854085975643488294) (lf 7453250302387237781643)) (node (lf 90068884478223274941366282) (lf 1080969471201902616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 16912449588) (lf 1695823) (lf 1695823)) (node (lf 138554371817700) (lf 107764958167108) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 3422724115) (lf 3506559) (lf 1062957271447273520) (lf 3422724115)) (node (lf 92487031301390908245950482) (lf 8855274910680699322396) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135158341) (lf 131955220676686) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130791) (lf 765686710423339016) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361555) (lf 8043537100045640073232) (lf 990895279094595644) (lf 10537361555)) (node (lf 105565532897448) (lf 9150666016837537234984) (lf 105565532897448) (lf 105565532897448)) (node (lf 53332555817045) (lf 936823495659749384) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007727) (lf 1062926485121531916) (lf 1007727) (lf 1007727)))) (node (node (node (lf 79187223900077411688054791) (lf 3391797) (lf 8117504222524730900500) (lf 79187223900077411688054791)) (node (lf 15100813457) (lf 92361929850904) (lf 15100813457) (lf 15100813457)) (node (lf 680003) (lf 9150422825756193669166) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 105015708942384) (lf 16040911047) (lf 16040911047))) (node (node (lf 79174300680324) (lf 3318163) (lf 828755796904312874) (lf 79174300680324)) (node (lf 33538393350157) (lf 963886874261880856) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781650092566125265038) (lf 123157516910646) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040714415) (lf 1062960569982378058) (lf 16040714415) (lf 16040714415))) (node (node (lf 29138736029715) (lf 131954482479148) (lf 129749620686896) (lf 29138736029715)) (node (lf 64325524332597) (lf 8855392004271011168284) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510330671253) (lf 136354072559706) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121032761) (lf 6936804508817045258248) (lf 8121032761) (lf 8121032761))) (node (node (lf 51131384569877) (lf 1134986279256424464) (lf 1062963868517335120) (lf 51131384569877)) (node (lf 138001394393267) (lf 426028) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733455517) (lf 76972189679628) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658034801) (lf 8117414146134136815628) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 22541129293829) (lf 3506497) (lf 828753594659766310) (lf 22541129293829)) (node (lf 88859811120682653817520134) (lf 117653515894808) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027664488512300269574) (lf 8265096203806836424750) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925227) (lf 12818743344) (lf 1925227) (lf 1925227))) (node (node (lf 11745222791) (lf 3342697) (lf 1062942978333311018) (lf 11745222791)) (node (lf 1071961176664260774) (lf 7084306414808068325404) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123709085573265) (lf 8855392020763685584954) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507124990160) (lf 129749620686943) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 116558232961156) (lf 79167790186512) (lf 1062947376379822130) (lf 116558232961156)) (node (lf 135802102669479) (lf 95668786282536) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 8855446074954330406990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 6272559594774731063308) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506840682645) (lf 1008885487811067920) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570860085) (lf 1135009369000722476) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843423) (lf 1062926485121916940) (lf 1843423) (lf 1843423)) (node (lf 3211529) (lf 1062926485121990668) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 990873288056373268) (lf 1597573)) (node (lf 778267) (lf 116557896908816) (lf 778267) (lf 778267)) (node (lf 1135012671898730652) (lf 1117005965339246636) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 106994141370981130044981282) (lf 81371645861908) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 2885902347) (lf 3408207) (lf 846767997195878438) (lf 2885902347)) (node (lf 57728186064937) (lf 12214255640) (lf 57728186064937) (lf 57728186064937)) (node (lf 1663051) (lf 12885426228) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 909830485197799484) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114908697059465) (lf 3187075) (lf 909830483788398640) (lf 114908697059465)) (node (lf 35737416572945) (lf 837755296490618908) (lf 35737416572945) (lf 35737416572945)) (node (lf 8043744303020015894674) (lf 8265105220901695832128) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727329169461) (lf 6272640657369000624136) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 31337759285257) (lf 7084252365015470014480) (lf 101162855235640) (lf 31337759285257)) (node (lf 66524816023605) (lf 123156577386536) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733439179) (lf 860268901815189512) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180253) (lf 7231889365801174908940) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 10000375941) (lf 3375405) (lf 7674692292762348781588) (lf 10000375941)) (node (lf 4362346525) (lf 9150566924451595370512) (lf 4362346525) (lf 4362346525)) (node (lf 96718788228421268288241696) (lf 1135039055815114796) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564549) (lf 882798990016897066) (lf 7852564549) (lf 7852564549))) (node (node (lf 15944059559941) (lf 3211609) (lf 1062940779310055462) (lf 15944059559941)) (node (lf 129205167055019) (lf 14227767320) (lf 129205167055019) (lf 129205167055019)) (node (lf 100949364644899552838074382) (lf 1080980466318344244) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584211047) (lf 107764958265412) (lf 7584211047) (lf 7584211047))) (node (node (lf 10134659219) (lf 878307490117713936) (lf 111057654333488) (lf 10134659219)) (node (lf 102266796662930) (lf 8855301932278463594524) (lf 102266796662930) (lf 102266796662930)) (node (lf 7852499029) (lf 119860995244116) (lf 7852499029) (lf 7852499029)) (node (lf 16577880247) (lf 846751500763267080) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627475) (lf 9297915697060171284496) (lf 7674755369545411149892) (lf 12550627475)) (node (lf 1116998273120780456) (lf 837765192095219756) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 51133398294557) (lf 105012488110088) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056431) (lf 801717706465624076) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13355786375) (lf 3424567) (lf 8117513229723985657876) (lf 13355786375)) (node (lf 352291) (lf 11274616856) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 8265006131814288850990) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 111057050353712) (lf 15503777959) (lf 15503777959))) (node (node (lf 1140973579) (lf 3473761) (lf 7674692304856976687146) (lf 1140973579)) (node (lf 11068532865974057410602) (lf 1117009263874179096) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 53331750412305) (lf 9150539923744552026166) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856913489) (lf 990906273606893648) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46732801155093) (lf 1008913531800387648) (lf 7674674294856513683506) (lf 46732801155093)) (node (lf 11363716799950966136882) (lf 9150666010240467468316) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 990909030104334484) (lf 138553498501216) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712122552) (lf 7674692286165279014920) (lf 16712122552) (lf 16712122552))) (node (node (lf 85837127663781805736280084) (lf 7084333429808762830864) (lf 129750157590632) (lf 85837127663781805736280084)) (node (lf 7010609527555859234970) (lf 138546787024940) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103322218653) (lf 846753702135431180) (lf 139103322218653) (lf 139103322218653)) (node (lf 8657969217) (lf 7453367388276404027404) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9740061028098481635332) (lf 3195205) (lf 945847186716229670) (lf 9740061028098481635332)) (node (lf 127005338443943) (lf 138546786959384) (lf 127005338443943) (lf 127005338443943)) (node (lf 15503843527) (lf 8855401021365870575662) (lf 15503843527) (lf 15503843527)) (node (lf 7315742763) (lf 891810589130145842) (lf 7315742763) (lf 7315742763))) (node (node (lf 1187857) (lf 3342701) (lf 936846584397054000) (lf 1187857)) (node (lf 26941189365801) (lf 85765396987932) (lf 26941189365801) (lf 26941189365801)) (node (lf 132506252353681) (lf 9298167921729048674362) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175169744) (lf 5460866824533992112136) (lf 16175169744) (lf 16175169744))) (node (node (lf 1677910035) (lf 837748699420622864) (lf 846777892800528440) (lf 1677910035)) (node (lf 9076653869361651925158) (lf 9150368779262130241576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967255) (lf 9150548947436481200212) (lf 8120967255) (lf 8120967255)) (node (lf 16846119099) (lf 7231790286609372577804) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386137229) (lf 100065222246416) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738221977645) (lf 1080969471201902636) (lf 35738221977645) (lf 35738221977645)) (node (lf 1843297) (lf 765693306889125908) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 6936723450620822208532) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 90117) (lf 3408145) (lf 6789167512429386874900) (lf 90117)) (node (lf 8117288054694580748428) (lf 8855274904083629555728) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723839311901) (lf 14362001452) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890896033) (lf 882786897200971796) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 11342520455) (lf 3162439) (lf 801732000116785190) (lf 11342520455)) (node (lf 1035923583082487942) (lf 1008901980485435416) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486466157489704943750) (lf 9298239972726016966702) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 882806688410271800) (lf 15906726059) (lf 15906726059))) (node (node (lf 18143082815497) (lf 3457393) (lf 846777889042399280) (lf 18143082815497)) (node (lf 26941189333009) (lf 1008892084880769052) (lf 26941189333009) (lf 26941189333009)) (node (lf 102158438002440724053245970) (lf 117660629778496) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880275) (lf 6936606350433440595976) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838659591) (lf 963849490866044944) (lf 882806689819557944) (lf 5838659591)) (node (lf 35737953558581) (lf 100066832859176) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120868889) (lf 8265123247394833252438) (lf 8120868889) (lf 8120868889)) (node (lf 70926889558125) (lf 6272640659568023879692) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1089541) (lf 3440927) (lf 6936777493816350752788) (lf 1089541)) (node (lf 1564833) (lf 138548129792016) (lf 1564833) (lf 1564833)) (node (lf 516155) (lf 1008923970718318636) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 860290894061338662) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 3178833) (lf 882796794214907942) (lf 11476770955)) (node (lf 11342766217) (lf 12482723864) (lf 11342766217) (lf 11342766217)) (node (lf 99740291233317385788735498) (lf 1135012667535654964) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788193594314358828) (lf 891820484734795844) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 7674566190327676371080) (lf 3473789) (lf 1062952873400696880) (lf 7674566190327676371080)) (node (lf 91882494582086001678942224) (lf 963856087936040988) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6241820755) (lf 9298167925027583557696) (lf 6241820755) (lf 6241820755)) (node (lf 112434676557187076642734132) (lf 7231871349203642138632) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 84626873552489231146975240) (lf 756683905188560912) (lf 8707746011679214305340) (lf 84626873552489231146975240)) (node (lf 66524816023593) (lf 8265096200508301541416) (lf 66524816023593) (lf 66524816023593)) (node (lf 120410684874907) (lf 105012487651336) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105000063164) (lf 846753699786522636) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 1613957) (lf 3457327) (lf 8117450179329202356244) (lf 1613957)) (node (lf 4362346513) (lf 9298239956233342550032) (lf 4362346513) (lf 4362346513)) (node (lf 106115624304824) (lf 954858784151732270) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449944167) (lf 936842187357421610) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887652997286160605194) (lf 3359067) (lf 93465468076074) (lf 9887652997286160605194)) (node (lf 1053944579064422538) (lf 16643981336) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 114912858267791) (lf 105565330604086) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194343) (lf 108864469794886) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 286744) (lf 990907372917112880) (lf 14161207443)) (node (lf 33538930286643) (lf 117658213859356) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327672045637) (lf 119861129461846) (lf 64327672045637) (lf 64327672045637)) (node (lf 2039929) (lf 990866690986606600) (lf 2039929) (lf 2039929))) (node (node (lf 8043618171440365453450) (lf 9664036880) (lf 945863681672626244) (lf 8043618171440365453450)) (node (lf 67623924949019) (lf 1008901980485435436) (lf 67623924949019) (lf 67623924949019)) (node (lf 68725718556701) (lf 74774576095240) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958111) (lf 7674674273965792755724) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13356032135) (lf 3506491) (lf 1062930883705405460) (lf 13356032135)) (node (lf 15302197380) (lf 1116985074618007576) (lf 15302197380) (lf 15302197380)) (node (lf 11953940565910645915652) (lf 116559910174766) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642281) (lf 120952655151152) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5301985295) (lf 3195235) (lf 7674728333653995716650) (lf 5301985295)) (node (lf 91277957943850287122169870) (lf 1008926169741606936) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513271052884099088) (lf 8265006138411358617658) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 70926084153393) (lf 115455701016658) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 83418980840616371454885892) (lf 16107044899) (lf 846774594265645106) (lf 83418980840616371454885892)) (node (lf 93694038668630720082395158) (lf 864783491727196200) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164807) (lf 8265096221399022469198) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615675) (lf 909801898499457032) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186389) (lf 8855220860888101011472) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548349) (lf 1116992771199516716) (lf 1548349) (lf 1548349)) (node (lf 1135028616763703452) (lf 936825694683004940) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3219847) (lf 909804097522712588) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 90119) (lf 3522833) (lf 801722100888240148) (lf 90119)) (node (lf 8117414157133615890572) (lf 7822284257551779889168) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723570745373) (lf 16643981356) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709957996704) (lf 936830092729516052) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 11342585993) (lf 3293511) (lf 8707691956389057855526) (lf 11342585993)) (node (lf 31339370061863) (lf 105557411659800) (lf 31339370061863) (lf 31339370061863)) (node (lf 14027366537) (lf 1008906378532012084) (lf 14027366537) (lf 14027366537)) (node (lf 16846250155) (lf 945860937456959544) (lf 16846250155) (lf 16846250155))) (node (node (lf 44533509398537) (lf 3178869) (lf 936849882931986480) (lf 44533509398537)) (node (lf 62125695688721) (lf 783712100559470620) (lf 62125695688721) (lf 62125695688721)) (node (lf 133605092925651) (lf 136352327729216) (lf 133605092925651) (lf 133605092925651)) (node (lf 16309182643) (lf 6124985639985762959368) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159239) (lf 1116971880478343184) (lf 936849884542795832) (lf 12282159239)) (node (lf 35737953558569) (lf 8265006128515753967656) (lf 35737953558569) (lf 35737953558569)) (node (lf 1549304248285167640) (lf 9150666042126304673878) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 68726792364093) (lf 7231871351402665394188) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1409392645) (lf 3162407) (lf 7674674278363839266836) (lf 1409392645)) (node (lf 1237135) (lf 8265096187314162008080) (lf 1237135) (lf 1237135)) (node (lf 1564859) (lf 1008926169741606956) (lf 1564859) (lf 1564859)) (node (lf 1089999768121016514) (lf 1062954526560845862) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 11476885643) (lf 3293521) (lf 936839989743452198) (lf 11476885643)) (node (lf 1400875) (lf 963875879145439256) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 15033172020) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1135039063399416036) (lf 945863686705791044) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 936836693155217544) (lf 3383707) (lf 945863679390810160) (lf 936836693155217544)) (node (lf 30240126951443) (lf 100066027552796) (lf 30240126951443) (lf 30240126951443)) (node (lf 51132995625029) (lf 117661569302606) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986896951) (lf 747672312719130632) (lf 7986896951) (lf 7986896951))) (node (node (lf 6107144219) (lf 92368640737296) (lf 936852083566051388) (lf 6107144219)) (node (lf 136902151184567) (lf 9150548923247225389096) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029609626) (lf 860290892048072712) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056891) (lf 945832893065068556) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2617319431) (lf 3162419) (lf 891794097865015316) (lf 2617319431)) (node (lf 12953329821) (lf 10469212184) (lf 12953329821) (lf 12953329821)) (node (lf 565315) (lf 9150404811357684154414) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 1062942977796333610) (lf 7449927719) (lf 7449927719))) (node (node (lf 86321394720901) (lf 3178845) (lf 801734199945347114) (lf 86321394720901)) (node (lf 33538124898317) (lf 1008919572671741976) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092566125297862) (lf 9150449851752004452406) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943791) (lf 936859779543466058) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 1116999921246863400) (lf 120953259130928) (lf 7748434236364146507923)) (node (lf 64325524299827) (lf 136349911810076) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510330785989) (lf 138552827412566) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121131113) (lf 801715507442368520) (lf 8121131113) (lf 8121131113))) (node (node (lf 18143888187405) (lf 1008885487811002384) (lf 1062957271984472132) (lf 18143888187405)) (node (lf 94905178124558541550600218) (lf 100059182432300) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218715) (lf 860280996711710732) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067569) (lf 828739305035202572) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 22541129293831) (lf 3408193) (lf 765703203097755686) (lf 22541129293831)) (node (lf 88858040197222780681601030) (lf 105557411594264) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026937276495052932) (lf 8265069182209072152622) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282196222757368004648) (lf 129749620351024) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13892722831) (lf 3228009) (lf 8707800044979138199594) (lf 13892722831)) (node (lf 131403384971407) (lf 1117024657037197336) (lf 131403384971407) (lf 131403384971407)) (node (lf 16174948559) (lf 123157785346106) (lf 16174948559) (lf 16174948559)) (node (lf 111225898279995991730552880) (lf 120953259155548) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 85771907383428) (lf 1117024662070427760) (lf 8707800049377184710706) (lf 85771907383428)) (node (lf 101717107957911) (lf 1116985074618040360) (lf 101717107957911) (lf 101717107957911)) (node (lf 999917328870719638) (lf 8265105228598277226574) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599019) (lf 74774576168968) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719730843) (lf 864770297587728400) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311931) (lf 1008908577555300396) (lf 68723839311931) (lf 68723839311931)) (node (lf 778331) (lf 105012756545548) (lf 778331) (lf 778331)) (node (lf 3318163) (lf 8707800028486463782924) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 909808493555744788) (lf 1106053)) (node (lf 221207) (lf 9150449830861283524624) (lf 221207) (lf 221207)) (node (lf 139101174472861) (lf 981897974504865836) (lf 139101174472861) (lf 139101174472861)) (node (lf 876647) (lf 81370840555540) (lf 876647) (lf 876647))) (node (node (lf 1812045835) (lf 3260747) (lf 8117414160427787976742) (lf 1812045835)) (node (lf 57728185999399) (lf 131948911951896) (lf 57728185999399) (lf 57728185999399)) (node (lf 13289160840) (lf 954865381221548084) (lf 13289160840) (lf 13289160840)) (node (lf 62129722712109) (lf 101162855161912) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 82209907429036952849055752) (lf 3252619) (lf 1062950674377408560) (lf 82209907429036952849055752)) (node (lf 35737416605713) (lf 7822203199355556839452) (lf 35737416605713) (lf 35737416605713)) (node (lf 133605361377491) (lf 8855392024062220468288) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867093) (lf 666607518621007880) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13745439023113) (lf 6420169578360718196752) (lf 8707809059874974351416) (lf 13745439023113)) (node (lf 66524279136281) (lf 113260972589096) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357961290) (lf 9298276037806919712880) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672121417788) (lf 765688905688498188) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 10000343173) (lf 3195179) (lf 828743703081713684) (lf 10000343173)) (node (lf 1318945) (lf 8265105194513416765456) (lf 1318945) (lf 1318945)) (node (lf 35738222010417) (lf 1117015860944044076) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047258181) (lf 860285396771553322) (lf 7047258181) (lf 7047258181))) (node (node (lf 1155085) (lf 3227987) (lf 990883185271996454) (lf 1155085)) (node (lf 90068884532266470469812234) (lf 1116998268757737496) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644900102929465414) (lf 1080977167783411764) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 138554573168868) (lf 107759119622212) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 5570207763) (lf 3539327) (lf 107759924707376) (lf 5570207763)) (node (lf 92487031319405306755432466) (lf 105563585773596) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 46734814781461) (lf 136353267253326) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 8707628889501600137224) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537361547) (lf 8264898028930557345808) (lf 1062952873401057340) (lf 10537361547)) (node (lf 1116998273120780456) (lf 9298239969427482083368) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 68725987057755) (lf 945830694914506760) (lf 68725987057755) (lf 68725987057755)) (node (lf 974959) (lf 76973598965772) (lf 974959) (lf 974959)))) (node (node (node (lf 9597689991) (lf 3424565) (lf 936830093333495828) (lf 9597689991)) (node (lf 15101075617) (lf 92362466721816) (lf 15101075617) (lf 15101075617)) (node (lf 1614019) (lf 9297996778346138517550) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 105015977410608) (lf 16040911015) (lf 16040911015))) (node (node (lf 85771571798154) (lf 3375457) (lf 8707691958588081111082) (lf 85771571798154)) (node (lf 59927477755949) (lf 981901273039798296) (lf 59927477755949) (lf 59927477755949)) (node (lf 8781650092016033906830) (lf 131953610063926) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 111058459811914) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 29139004465171) (lf 136352529055788) (lf 7785480240) (lf 29139004465171)) (node (lf 64325255864341) (lf 9298113862040845713436) (lf 64325255864341) (lf 64325255864341)) (node (lf 120960574963908) (lf 138553095848026) (lf 120960574963908) (lf 120960574963908)) (node (lf 113643749955258445950943288) (lf 7231952413996934955016) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51131384569869) (lf 783705503489703952) (lf 114356994768976) (lf 51131384569869)) (node (lf 103916399583387) (lf 116553870114860) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766813) (lf 860288693293219852) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034785) (lf 846753702739410956) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 22541666230281) (lf 3522881) (lf 846767993437683750) (lf 22541666230281)) (node (lf 88859811120685952352403462) (lf 123151745122328) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736546106338197510) (lf 9150539919346505515054) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449976939) (lf 7785406512) (lf 7449976939) (lf 7449976939))) (node (node (lf 13892706439) (lf 3178861) (lf 828760191729549360) (lf 13892706439)) (node (lf 1071961176664260750) (lf 92369446043676) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16175079633) (lf 8265105217603160948794) (lf 16175079633) (lf 16175079633)) (node (lf 16175186156) (lf 7785480287) (lf 16175186156) (lf 16175186156))) (node (node (lf 954848892909928580) (lf 783705503086870544) (lf 7231970454783723536440) (lf 954848892909928580)) (node (lf 135802102669463) (lf 7822203205952626606120) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510272597) (lf 9150593980134220103758) (lf 6510272597) (lf 6510272597)) (node (lf 16846315707) (lf 666609713886167052) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914654638221) (lf 1080943082922737680) (lf 103914654638221) (lf 103914654638221)) (node (lf 33539064438813) (lf 12885426220) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827035) (lf 105012756643852) (lf 1827035) (lf 1827035)) (node (lf 3293449) (lf 76973599424524) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 81370840170516) (lf 1138823)) (node (lf 86441664369572614215221262) (lf 119856431841296) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1135012671898730652) (lf 1008922871206674476) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1892581) (lf 860280998456541222) (lf 1892581) (lf 1892581))) (node (node (lf 5033385995) (lf 3440975) (lf 7453367402570055188518) (lf 5033385995)) (node (lf 57727649128457) (lf 1008906378532012056) (lf 57727649128457) (lf 57727649128457)) (node (lf 12175328519692063694914) (lf 954868679756480564) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314408036) (lf 936852082962071612) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 88520417976457) (lf 3219847) (lf 936852081955274800) (lf 88520417976457)) (node (lf 62126769446953) (lf 864776894657495068) (lf 62126769446953) (lf 62126769446953)) (node (lf 8929188018558074372242) (lf 8855401031261475225664) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434676557187077582389332) (lf 747672308155727880) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1677893641) (lf 85771570872336) (lf 1062950674914705464) (lf 1677893641)) (node (lf 31339638497305) (lf 131952670539816) (lf 31339638497305) (lf 31339638497305)) (node (lf 138003542139091) (lf 666607518017028104) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067180221) (lf 765688909446594572) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1155205) (lf 3391789) (lf 846758100785922068) (lf 1155205)) (node (lf 6509830173) (lf 8855446040869469945872) (lf 6509830173) (lf 6509830173)) (node (lf 96718788228421268288176160) (lf 1135043453861691436) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15906676933) (lf 882810541734133802) (lf 15906676933) (lf 15906676933))) (node (node (lf 24740957921293) (lf 3227993) (lf 828755793683021866) (lf 24740957921293)) (node (lf 102266259726474) (lf 14362001432) (lf 102266259726474) (lf 102266259726474)) (node (lf 114912858300615) (lf 1008923970718318644) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211023) (lf 107759924928580) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403094675) (lf 1080971122617221136) (lf 111058459639856) (lf 10403094675)) (node (lf 133053390700723) (lf 9150449837458353291292) (lf 133053390700723) (lf 133053390700723)) (node (lf 6241820693) (lf 123159530176596) (lf 6241820693) (lf 6241820693)) (node (lf 16577781975) (lf 882780298319101960) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111123) (lf 783705503087034384) (lf 8707773037675025088580) (lf 14698111123)) (node (lf 136352328261800) (lf 864786790262095916) (lf 136352328261800) (lf 136352328261800)) (node (lf 68725718605853) (lf 74773770788872) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 801717707270930444) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11208351879) (lf 3506487) (lf 945837293393559572) (lf 11208351879)) (node (lf 417827) (lf 954855485616750616) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 8855301942174068244526) (lf 1613893) (lf 1613893)) (node (lf 1108016365720617126) (lf 114355585286192) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1140973575) (lf 3490145) (lf 8117414162626811232298) (lf 1140973575)) (node (lf 90673421238059478307651596) (lf 1135023662652096536) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62127843434513) (lf 8855446061760190873654) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695761) (lf 114356189388880) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46732801187861) (lf 1080971125838446656) (lf 828760194950823986) (lf 46732801187861)) (node (lf 11363716799950966136852) (lf 9298239962830412316700) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 120960574849172) (lf 136355548954736) (lf 120960574849172) (lf 120960574849172)) (node (lf 16712122552) (lf 8117414143935113560072) (lf 16712122552) (lf 16712122552))) (node (node (lf 85837127663781805736280076) (lf 95667175669776) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227824150620029098) (lf 864791188308672556) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103053717661) (lf 882810539720867852) (lf 139103053717661) (lf 139103053717661)) (node (lf 8657838145) (lf 7674728317161321299980) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9740061028098951421958) (lf 3227973) (lf 990883183661023270) (lf 9740061028098951421958)) (node (lf 100616656707719) (lf 864786790262095896) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893165191) (lf 9150548926545760272430) (lf 13893165191) (lf 13893165191)) (node (lf 7181262891) (lf 105015306682418) (lf 7181262891) (lf 7181262891))) (node (node (lf 9346855575561) (lf 3285391) (lf 990889780730806320) (lf 9346855575561)) (node (lf 35737416622125) (lf 837755296490553372) (lf 35737416622125) (lf 35737416622125)) (node (lf 1080987069898670224) (lf 9150666026733141884986) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1990771) (lf 6124949611188743929864) (lf 1990771) (lf 1990771))) (node (node (lf 3691192343) (lf 864770297587499024) (lf 7674728341350577111096) (lf 3691192343)) (node (lf 9076653869361651925142) (lf 864783491727261736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510272537) (lf 8855446078252865290324) (lf 6510272537) (lf 6510272537)) (node (lf 9298289549712696230074) (lf 7674512144379207122956) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506572181645) (lf 8264961079325340647440) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738221977629) (lf 1116998268757737516) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510321745) (lf 105013292957716) (lf 6510321745) (lf 6510321745)) (node (lf 3244301) (lf 747678908983590932) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155653) (lf 3440913) (lf 6936741465019331723284) (lf 155653)) (node (lf 8117414157133615939732) (lf 9150422809263519252496) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 33538661785629) (lf 14630469676) (lf 33538661785629) (lf 33538661785629)) (node (lf 123709958095056) (lf 891817739512496148) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 92918464454789) (lf 3211591) (lf 801732000922091558) (lf 92918464454789)) (node (lf 1035927981128999046) (lf 1080959575597105176) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14027382981) (lf 864791188308672564) (lf 14027382981) (lf 14027382981)) (node (lf 16040943819) (lf 891817741928415288) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175837705) (lf 3482023) (lf 882806686598234160) (lf 26939175837705)) (node (lf 62125695688745) (lf 1080949679992438812) (lf 62125695688745) (lf 62125695688745)) (node (lf 102158438020455122562727954) (lf 119859653066816) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880243) (lf 630578721601978376) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838921751) (lf 981863889643962384) (lf 8707755016679445807160) (lf 5838921751)) (node (lf 31339772813353) (lf 9150404808059149271080) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120967193) (lf 8855446079352376918102) (lf 8120967193) (lf 8120967193)) (node (lf 68727329366109) (lf 747674507178983436) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 872488965) (lf 3473695) (lf 801722105317441556) (lf 872488965)) (node (lf 1269911) (lf 7822347307946563190800) (lf 1269911) (lf 1269911)) (node (lf 516151) (lf 1080981565829988396) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 882810541465698342) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3211601) (lf 909818391173873702) (lf 13624254603)) (node (lf 101716168335497) (lf 1080966172666970136) (lf 101716168335497) (lf 101716168335497)) (node (lf 129207314800843) (lf 14227767348) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091627) (lf 909834889686761540) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 936828446616682632) (lf 3506557) (lf 103361878130736) (lf 936828446616682632)) (node (lf 91882494649641645356941328) (lf 1008892084880834588) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 5704933445) (lf 9150666030031676768320) (lf 5704933445) (lf 5704933445)) (node (lf 2023543) (lf 7453232278088559411208) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 6420223621556246741008) (lf 882808888842813500) (lf 1269787)) (node (lf 66524816023577) (lf 8855392010868080934952) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029675210) (lf 74773166424072) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104999932092) (lf 882782497342357516) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 1105927) (lf 3506479) (lf 882786897804951572) (lf 1105927)) (node (lf 6509830161) (lf 9298275985030361579536) (lf 6509830161) (lf 6509830161)) (node (lf 869299194305118368) (lf 1080959575597154350) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7986815079) (lf 990896932791222314) (lf 7986815079) (lf 7986815079))) (node (node (lf 9887652997285959254020) (lf 3391835) (lf 1062942977795948586) (lf 9887652997285959254020)) (node (lf 33538393350187) (lf 16912449560) (lf 33538393350187) (lf 33538393350187)) (node (lf 131405666967695) (lf 7822284278442500816950) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194319) (lf 108858631249990) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013756563) (lf 131954482479128) (lf 115455700910128) (lf 12013756563)) (node (lf 31339638579221) (lf 119857237147676) (lf 31339638579221) (lf 31339638579221)) (node (lf 51132995510293) (lf 123159664394326) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528440393833) (lf 74773770403848) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1286173) (lf 954842291477250064) (lf 990899677946413124) (lf 1286173)) (node (lf 94902964506261946789871642) (lf 1080959575597105196) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12839492374438441861204) (lf 860268902083624972) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1958079) (lf 8117396131735627300876) (lf 1958079) (lf 1958079)))) (node (node (node (lf 7305658333200028598407) (lf 3522875) (lf 765703199339659302) (lf 7305658333200028598407)) (node (lf 1867908) (lf 95660598984728) (lf 1867908) (lf 1867908)) (node (lf 11953940565910645915652) (lf 123156980039726) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196226605860044900) (lf 6979838000) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9731956875) (lf 3309923) (lf 8707746001783609655338) (lf 9731956875)) (node (lf 91277957943850287122137102) (lf 1080983764853276696) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12396716473473078771728) (lf 8855301948771138011194) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129454063665) (lf 1062964968028889170) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83418980840616371656237060) (lf 16107044931) (lf 8707746006181656166450) (lf 83418980840616371656237060)) (node (lf 93696104730989123407855638) (lf 11274649640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 8855392031758801862734) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255332443) (lf 936823496263729160) (lf 8255332443) (lf 8255332443))) (node (node (lf 121506572230805) (lf 9150368766067990708240) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738222026805) (lf 864793387331960876) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135030266232471708) (lf 945860934504169484) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3227907) (lf 8707773006888699510796) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 155655) (lf 3277077) (lf 828743699055116308) (lf 155655)) (node (lf 270363) (lf 7896071233846752313360) (lf 270363) (lf 270363)) (node (lf 106115557187741) (lf 16912449580) (lf 106115557187741) (lf 106115557187741)) (node (lf 843877) (lf 945860935041040404) (lf 843877) (lf 843877))) (node (node (lf 756683911430455428) (lf 3162443) (lf 828753598686363686) (lf 756683911430455428)) (node (lf 26940786663433) (lf 426008) (lf 26940786663433) (lf 26940786663433)) (node (lf 13960265924) (lf 1080963973643681844) (lf 13960265924) (lf 13960265924)) (node (lf 15772246187) (lf 990896933730746424) (lf 15772246187) (lf 15772246187))) (node (node (lf 82208726765350394861289480) (lf 3195253) (lf 945857082320945200) (lf 82208726765350394861289480)) (node (lf 35737416605737) (lf 6862972507520915324956) (lf 35737416605737) (lf 35737416605737)) (node (lf 118211795902611) (lf 138551351017536) (lf 118211795902611) (lf 118211795902611)) (node (lf 1126035163082014898) (lf 666607514862911496) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 14429642887) (lf 1134986279256260624) (lf 8707800052675719594040) (lf 14429642887)) (node (lf 35737953558553) (lf 8855301938875533361192) (lf 35737953558553) (lf 35737953558553)) (node (lf 1549304248956256280) (lf 9150666044325327929434) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 114852675792889672658419804) (lf 747674510937079820) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4630618117) (lf 3309863) (lf 7748461254658811691028) (lf 4630618117)) (node (lf 1564823) (lf 8855391997673941401616) (lf 1564823) (lf 1564823)) (node (lf 1564855) (lf 1080983764853276716) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 105014501474342) (lf 1876069) (lf 1876069))) (node (node (lf 13624369291) (lf 3342673) (lf 8707809049979369701414) (lf 13624369291)) (node (lf 32438747504683) (lf 981890277923356696) (lf 32438747504683) (lf 32438747504683)) (node (lf 1053955576127045770) (lf 16107044916) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 131957302051044) (lf 945863680263340100) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1204243) (lf 3408255) (lf 990899676335603760) (lf 1204243)) (node (lf 63225878470707) (lf 102265050841116) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327672045651) (lf 119860592590926) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986667575) (lf 765686706665242632) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107127827) (lf 7822176171160722800656) (lf 8707800054874742849596) (lf 6107127827)) (node (lf 136901614297257) (lf 8855446054063609479208) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956382669815962) (lf 882810539452432392) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 990868890009862156) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4764803079) (lf 3309875) (lf 909808495569223700) (lf 4764803079)) (node (lf 15100813469) (lf 1080949679992307736) (lf 15100813469) (lf 15100813469)) (node (lf 581699) (lf 7084387489496965791790) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 105014769909802) (lf 7986798631) (lf 7986798631))) (node (node (lf 702640716170477700) (lf 3244381) (lf 6936804527508742930474) (lf 702640716170477700)) (node (lf 59927477723179) (lf 1080977167783411736) (lf 59927477723179) (lf 59927477723179)) (node (lf 8191291231262545068174) (lf 116560447045686) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911055) (lf 990902975072010314) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 117660831105068) (lf 1062970465587003440) (lf 1220629)) (node (lf 64324987412501) (lf 138548935098396) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510330785941) (lf 123159932829786) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528306077753) (lf 8707664918298619166728) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 33537050976269) (lf 1080943082922672144) (lf 1062960570519355466) (lf 33537050976269)) (node (lf 103916399648939) (lf 102258474123308) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890977949) (lf 765688908842614796) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067553) (lf 7231970430594467725324) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 22541666164743) (lf 3440961) (lf 8707628905994274553894) (lf 22541666164743)) (node (lf 88859811120685952419553314) (lf 360472) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630279) (lf 8855364992568851546158) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044840) (lf 129755190755376) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 11745222795) (lf 3260777) (lf 936842188766707754) (lf 11745222795)) (node (lf 131403384938639) (lf 1135043453861691416) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448465) (lf 136351925076026) (lf 14027448465) (lf 14027448465)) (node (lf 111225898279994892218925104) (lf 1062970465587028060) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 954848892909928580) (lf 702640708586242064) (lf 1062947375842918450) (lf 954848892909928580)) (node (lf 135802102669491) (lf 1134999473395957800) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553951382) (lf 8265123242996786741326) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599003) (lf 1062924286635638792) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521223348365) (lf 9664102416) (lf 88521223348365) (lf 88521223348365)) (node (lf 33539064504365) (lf 1080966172666970156) (lf 33539064504365) (lf 33539064504365)) (node (lf 778327) (lf 76972794044428) (lf 778327) (lf 778327)) (node (lf 3424519) (lf 936825696092291084) (lf 3424519) (lf 3424519))))) (node (node (node (node (lf 1138821) (lf 3375389) (lf 936830091722620948) (lf 1138821)) (node (lf 221199) (lf 9298023783451228373008) (lf 221199) (lf 221199)) (node (lf 105565801365660) (lf 1008919572671741996) (lf 105565801365660) (lf 105565801365660)) (node (lf 942183) (lf 1062930883168428052) (lf 942183) (lf 942183))) (node (node (lf 2885787659) (lf 3293515) (lf 846767996390572070) (lf 2885787659)) (node (lf 57727112241161) (lf 136347495333912) (lf 57727112241161) (lf 57727112241161)) (node (lf 13960265864) (lf 1080966172666970164) (lf 13960265864) (lf 13960265864)) (node (lf 68726792478765) (lf 882810542942093372) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 79724190736521) (lf 3424633) (lf 101162854842416) (lf 79724190736521)) (node (lf 62126769446957) (lf 8855220867485170778140) (lf 62126769446957) (lf 62126769446957)) (node (lf 120410953375891) (lf 9150539929242110165056) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867061) (lf 8707529810309797806088) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1677910037) (lf 702640710196887568) (lf 945857084602859576) (lf 1677910037)) (node (lf 35737953542185) (lf 116559507521576) (lf 35737953542185) (lf 35737953542185)) (node (lf 104576584825608357357961242) (lf 860264503768612872) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852565098911132447113276) (lf 6789167508031340363788) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1122437) (lf 3244331) (lf 7231970434992514236436) (lf 1122437)) (node (lf 2214830105) (lf 8855401004873196158992) (lf 2214830105) (lf 2214830105)) (node (lf 96716463925156082222497824) (lf 1135030259721961516) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7852630117) (lf 860288695306485802) (lf 7852630117) (lf 7852630117))) (node (node (lf 15944059559947) (lf 3277139) (lf 1062940778773151782) (lf 15944059559947)) (node (lf 90068884532267569981440010) (lf 1135012667535654936) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100949364644900102929465358) (lf 963886874261880884) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 1062957277017636932) (lf 1957999) (lf 1957999))) (node (node (lf 3422773267) (lf 107212047581200) (lf 1062958370958917680) (lf 3422773267)) (node (lf 102816619585683) (lf 7822284264148849655836) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135158293) (lf 138552290541646) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130743) (lf 801715503818473480) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550643867) (lf 8855193839290336739344) (lf 103361878491196) (lf 12550643867)) (node (lf 136352328261814) (lf 95661001654316) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555816989) (lf 990896930509520904) (lf 53332555816989) (lf 53332555816989)) (node (lf 115457138689183988937637950) (lf 6936777489418304241676) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 10134560903) (lf 3359031) (lf 8707800032884510294036) (lf 10134560903)) (node (lf 1008911880453062800) (lf 819747494782369816) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1630403) (lf 105564793733166) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 107764957872176) (lf 16577781959) (lf 16577781959))) (node (node (lf 85771370446980) (lf 3408225) (lf 828755797709619242) (lf 85771370446980)) (node (lf 59926672416781) (lf 1008922871206674456) (lf 59926672416781) (lf 59926672416781)) (node (lf 1712209) (lf 136351656640566) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 945870277333106768) (lf 1974385) (lf 1974385))) (node (node (lf 29139004497941) (lf 12885426211) (lf 129750157590576) (lf 29139004497941)) (node (lf 64325524299797) (lf 8265105201110486532124) (lf 64325524299797) (lf 64325524299797)) (node (lf 120960574963860) (lf 131956428636256) (lf 120960574963860) (lf 120960574963860)) (node (lf 2040054) (lf 828737105206640648) (lf 2040054) (lf 2040054))) (node (node (lf 85835946946058649289785356) (lf 6715398548333900709904) (lf 1062963869054238800) (lf 85835946946058649289785356)) (node (lf 138001394393259) (lf 123151745187884) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218709) (lf 828739303625916428) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658034753) (lf 8707709956493916209164) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9739988966106397196292) (lf 3547567) (lf 882796790993518630) (lf 9739988966106397196292)) (node (lf 100617059377319) (lf 131948911886360) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027736550504384708614) (lf 9298113871936450363438) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255283307) (lf 860288695843356722) (lf 8255283307) (lf 8255283307))) (node (node (lf 13892968591) (lf 3195245) (lf 846774590507466800) (lf 13892968591)) (node (lf 1071961176664227982) (lf 8855193845887406506012) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101206673) (lf 9150566947541339553850) (lf 15101206673) (lf 15101206673)) (node (lf 132507124990160) (lf 129755190820972) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 116558702747780) (lf 79168327057424) (lf 846777891995222072) (lf 116558702747780)) (node (lf 135801968418983) (lf 8264925063722461151272) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120885333) (lf 9150666037728258162766) (lf 8120885333) (lf 8120885333)) (node (lf 16846250203) (lf 6789068428839538032652) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506840682637) (lf 1134986279256490000) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570860077) (lf 954868679756480556) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827031) (lf 76973599350796) (lf 1827031) (lf 1827031)) (node (lf 3326217) (lf 1062926485658894348) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 1062930883168043028) (lf 1204359)) (node (lf 1319067) (lf 123154966773776) (lf 1319067) (lf 1319067)) (node (lf 138551150198940) (lf 1080980466318344236) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925349) (lf 105014500917286) (lf 1925349) (lf 1925349))) (node (node (lf 5033517067) (lf 3457359) (lf 7674728331454972461094) (lf 5033517067)) (node (lf 57728185999369) (lf 1080963973643681816) (lf 57728185999369) (lf 57728185999369)) (node (lf 12175256455500754599946) (lf 1008911876090232884) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429734148749317144620) (lf 105015977771068) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 114908697043081) (lf 3375485) (lf 945859281344233520) (lf 114908697043081)) (node (lf 62125695639569) (lf 10469408796) (lf 62125695639569) (lf 62125695639569)) (node (lf 8929206032956583854226) (lf 9150548936441364922432) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 112434676557187077582258228) (lf 6567788562548890320904) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 3825410069) (lf 7822122127965194256400) (lf 7674728343549600366652) (lf 3825410069)) (node (lf 66524279119913) (lf 136350717116456) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510733439131) (lf 860278797419986952) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067049149) (lf 8707628891700623392780) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 13221601413) (lf 3457325) (lf 8707709960891962720276) (lf 13221601413)) (node (lf 2214797329) (lf 9150593946049359642640) (lf 2214797329) (lf 2214797329)) (node (lf 96718788228421268019740704) (lf 819750793317351470) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1941733) (lf 882798991828877354) (lf 1941733) (lf 1941733))) (node (node (lf 80999653353768227677749252) (lf 3277145) (lf 846770192460939306) (lf 80999653353768227677749252)) (node (lf 128655344124075) (lf 14630469656) (lf 128655344124075) (lf 128655344124075)) (node (lf 131405666967755) (lf 1080983764853276724) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584210991) (lf 909835982755938374) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013707411) (lf 1116999919636250640) (lf 114356189265968) (lf 12013707411)) (node (lf 133053122240658) (lf 9298023790048298139676) (lf 133053122240658) (lf 133053122240658)) (node (lf 7852433477) (lf 131955623329876) (lf 7852433477) (lf 7852433477)) (node (lf 16577781943) (lf 909801896485978120) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627467) (lf 79168327221264) (lf 909834884653596740) (lf 12550627467)) (node (lf 1531963) (lf 11677319212) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 1062954524547579912) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023663) (lf 6936804511016068513804) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355835527) (lf 3522871) (lf 990873289667346452) (lf 13355835527)) (node (lf 15369314437) (lf 963862685005709336) (lf 15369314437) (lf 15369314437)) (node (lf 1459221260487139394) (lf 9150449847353957941294) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 66528037642343) (lf 115461539381296) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3154255887) (lf 3514795) (lf 846770195413827626) (lf 3154255887)) (node (lf 11068532865974057410572) (lf 1008923970718318616) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 62128917192721) (lf 9150666024534118629430) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695729) (lf 1062963868517261392) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 83418980732527781374738436) (lf 14227767331) (lf 8707691962986127622194) (lf 83418980732527781374738436)) (node (lf 1499191) (lf 783718697226567720) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 138554572243056) (lf 1761367) (lf 1761367)) (node (lf 2039992) (lf 846751503716155400) (lf 2039992) (lf 2039992))) (node (node (lf 85837127663780156267462668) (lf 7822203192758487072784) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150620029082) (lf 12214255660) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135030266232520916) (lf 882782499154460684) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3162371) (lf 882782499758440460) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740061028098951421956) (lf 3260741) (lf 91266444820518) (lf 9740061028098951421956)) (node (lf 127005875314855) (lf 11677319192) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503909063) (lf 8855446057362144362542) (lf 15503909063) (lf 15503909063)) (node (lf 16040960235) (lf 105015306780722) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854093) (lf 3375473) (lf 97863514603568) (lf 26939175854093)) (node (lf 26941189365777) (lf 864776894657429532) (lf 26941189365777) (lf 26941189365777)) (node (lf 1728595) (lf 9298239979323086733370) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 6272523563778688778248) (lf 7852679251) (lf 7852679251))) (node (node (lf 5838675991) (lf 9663873040) (lf 7748515317645549535288) (lf 5838675991)) (node (lf 9076653869361651826838) (lf 11274715176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120885273) (lf 9150593983432754987092) (lf 8120885273) (lf 8120885273)) (node (lf 2072701) (lf 666609717644263436) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730837) (lf 8855256889685120040976) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723839311925) (lf 1135012667535654956) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510321697) (lf 860285395295158292) (lf 6510321697) (lf 6510321697)) (node (lf 3293453) (lf 8707610881700160389140) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 286725) (lf 3457297) (lf 8707628896098669903892) (lf 286725)) (node (lf 8117414157133615939724) (lf 9297996761853464100880) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570810925) (lf 15033172012) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709958095008) (lf 891794096455729172) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 9731907717) (lf 3227975) (lf 6936804525309719674918) (lf 9731907717)) (node (lf 1035927981531652230) (lf 1116988373152940056) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13356277897) (lf 12214255668) (lf 13356277897) (lf 13356277897)) (node (lf 16040943787) (lf 936853738202202168) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361882121) (lf 3506545) (lf 891813885987192880) (lf 44531361882121)) (node (lf 35737416622097) (lf 1116978477548273692) (lf 35737416622097) (lf 35737416622097)) (node (lf 102158438020456222074355730) (lf 123158187999296) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315731) (lf 8707493781512778776584) (lf 16846315731) (lf 16846315731))) (node (node (lf 12282159251) (lf 1008885487810838544) (lf 909828286778523704) (lf 12282159251)) (node (lf 31339772813337) (lf 105564391079976) (lf 31339772813337) (lf 31339772813337)) (node (lf 1549304248956272724) (lf 9150593984532266614870) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 68727329366077) (lf 6789149493632830849036) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1409359877) (lf 3490079) (lf 6936804515414115024916) (lf 1409359877)) (node (lf 1269903) (lf 8265069165716397735952) (lf 1269903) (lf 1269903)) (node (lf 516143) (lf 1117010363385823276) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 105014501376038) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 3244369) (lf 936839988938145830) (lf 11476787339)) (node (lf 12416524425) (lf 12885426200) (lf 12416524425) (lf 12416524425)) (node (lf 120410416439435) (lf 14362001460) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104396091621) (lf 909834883244310596) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 936836693155233932) (lf 3539325) (lf 909834881834975280) (lf 936836693155233932)) (node (lf 1466419) (lf 1080949679992504348) (lf 1466419) (lf 1466419)) (node (lf 7852433491) (lf 9298239982621621616704) (lf 7852433491) (lf 7852433491)) (node (lf 8121147479) (lf 747672311913824264) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946378259) (lf 756683905725431824) (lf 8707755018878469062716) (lf 1946378259)) (node (lf 66524279021593) (lf 9150539916047970631720) (lf 66524279021593) (lf 66524279021593)) (node (lf 8191345281055680184474) (lf 860285394489851912) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1139548160517701820) (lf 891789696731316236) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1006706695) (lf 3211569) (lf 8707745989688981749780) (lf 1006706695)) (node (lf 6510092321) (lf 85764859985944) (lf 6510092321) (lf 6510092321)) (node (lf 106115624304800) (lf 1135002771930906670) (lf 106115624304800) (lf 106115624304800)) (node (lf 7047274567) (lf 93465468461098) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887652997286160605188) (lf 3490139) (lf 93466273382442) (lf 9887652997286160605188)) (node (lf 26941055131661) (lf 954876376337989656) (lf 26941055131661) (lf 26941055131661)) (node (lf 113813078204559) (lf 8265006136212335362102) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194287) (lf 1062958370959122502) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161240211) (lf 10469269532) (lf 1062964968028782640) (lf 14161240211)) (node (lf 64325255864371) (lf 123155772080156) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045589) (lf 131955757547606) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147497) (lf 1062924286098276360) (lf 8121147497) (lf 8121147497))) (node (node (lf 15944730714125) (lf 963849490866208784) (lf 1062957271447568452) (lf 15944730714125)) (node (lf 94905178124558541550665770) (lf 1116988373152940076) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 105181121531399715726983196) (lf 666609717040283660) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1126035162746568894) (lf 828739304229896204) (lf 1126035162746568894) (lf 1126035162746568894)))) (node (node (node (lf 1122313) (lf 3350935) (lf 6936741474914936373286) (lf 1122313)) (node (lf 1368103) (lf 3490021400) (lf 1368103) (lf 1368103)) (node (lf 15369674949) (lf 131953073193006) (lf 15369674949) (lf 15369674949)) (node (lf 108807751488355205487820840) (lf 12818645040) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9731956871) (lf 3178857) (lf 882798993238163498) (lf 9731956871)) (node (lf 96218744414351) (lf 1080987063388209176) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513271053890756624) (lf 116560715481146) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 111225344864161882050265136) (lf 115456506323026) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 117108525670547) (lf 16643981347) (lf 882803391284674610) (lf 117108525670547)) (node (lf 93696104730989123407757334) (lf 1008898681950535720) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116066455) (lf 9150539936938691559502) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255135803) (lf 8707800026287440527368) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914386186381) (lf 9297942718657935556624) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026797) (lf 12482723884) (lf 35738222026797) (lf 35738222026797)) (node (lf 1826911) (lf 945832893937762316) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 8117504218126684389388) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3293461) (lf 846758097833033748) (lf 155659)) (node (lf 270351) (lf 8265006115321614434320) (lf 270351) (lf 270351)) (node (lf 139101174472891) (lf 954876376337989676) (lf 139101174472891) (lf 139101174472891)) (node (lf 876645) (lf 945837291984273428) (lf 876645) (lf 876645))) (node (node (lf 1138699) (lf 3195211) (lf 7231970444888118886438) (lf 1138699)) (node (lf 57727649128487) (lf 116553870114840) (lf 57727649128487) (lf 57727649128487)) (node (lf 114362498449544) (lf 1116992771199516724) (lf 114362498449544) (lf 114362498449544)) (node (lf 1941613) (lf 101162049855544) (lf 1941613) (lf 1941613))) (node (node (lf 82209907429036952849072140) (lf 3277173) (lf 990893079265738800) (lf 82209907429036952849072140)) (node (lf 26941055115281) (lf 7084333436405832597532) (lf 26941055115281) (lf 26941055115281)) (node (lf 133605361361107) (lf 8855365002464456196160) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528306159669) (lf 6789068426640514777096) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14429905047) (lf 6198808649475800924176) (lf 936849885348102200) (lf 14429905047)) (node (lf 66524816023607) (lf 9150449844055423057960) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398278219) (lf 9150666047623862812768) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419772) (lf 8707610877302113878028) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4630683653) (lf 3424553) (lf 828743702276407316) (lf 4630683653)) (node (lf 1564815) (lf 9150539902853831098384) (lf 1564815) (lf 1564815)) (node (lf 1564847) (lf 1117012562409111596) (lf 1564847) (lf 1564847)) (node (lf 7315726437) (lf 91267250511910) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624500363) (lf 3162451) (lf 945847188998209574) (lf 13624500363)) (node (lf 90067113590792198824411146) (lf 1008911876090232856) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053962173196812426) (lf 16643981364) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 138554573168874) (lf 990899676537126980) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1543675923) (lf 3473791) (lf 107759119401008) (lf 1543675923)) (node (lf 63225610002451) (lf 8264979100320919928860) (lf 63225610002451) (lf 63225610002451)) (node (lf 51132995624981) (lf 123159127523406) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130803) (lf 6936741458422261956616) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107389979) (lf 7895963147455695224848) (lf 936852084371357756) (lf 6107389979)) (node (lf 136902151184553) (lf 9150593959243499175976) (lf 136902151184553) (lf 136902151184553)) (node (lf 1810525) (lf 882780300131205128) (lf 1810525) (lf 1810525)) (node (lf 1007735) (lf 76972793659404) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4765048839) (lf 3375413) (lf 909808496374530068) (lf 4765048839)) (node (lf 12953329809) (lf 1116978477548142616) (lf 12953329809) (lf 12953329809)) (node (lf 614467) (lf 8855274920576303972398) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 105015306240048) (lf 6912794663) (lf 6912794663))) (node (node (lf 702640716170477700) (lf 3277149) (lf 7231952432688632627242) (lf 702640716170477700)) (node (lf 59926403964941) (lf 1117005965339246616) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125297806) (lf 117659958689846) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911023) (lf 111057654505546) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944596496403) (lf 123158389325868) (lf 120954064437296) (lf 15944596496403)) (node (lf 33538930286613) (lf 7822347314543632957468) (lf 33538930286613) (lf 33538930286613)) (node (lf 117112149942421) (lf 131956025983066) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121131065) (lf 801715508247674888) (lf 8121131065) (lf 8121131065))) (node (node (lf 51129237020685) (lf 1116971880478507024) (lf 990906275016179792) (lf 51129237020685)) (node (lf 103916399648923) (lf 105557411659820) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766869) (lf 105012756086796) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067521) (lf 7674692288364302270476) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13745036271621) (lf 3473729) (lf 801731996492890150) (lf 13745036271621)) (node (lf 88859811084653856798556166) (lf 116553870049304) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736550504854511682) (lf 9150512897748741242926) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860028456) (lf 129749620613168) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 13892706443) (lf 3309929) (lf 1062942977796407338) (lf 13892706443)) (node (lf 855780147877691534) (lf 756690502258327580) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 132506252353743) (lf 138550948364346) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107217) (lf 120954064461916) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 116558702747794) (lf 756683904919994384) (lf 97864320352306) (lf 116558702747794)) (node (lf 101717107859607) (lf 7084333443002902364200) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553853078) (lf 9150566958536455831630) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980598971) (lf 6124985642184786214924) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914654638229) (lf 954842291477315600) (lf 103914654638229) (lf 103914654638229)) (node (lf 33539064504349) (lf 1116994970222805036) (lf 33539064504349) (lf 33539064504349)) (node (lf 778319) (lf 1062954524816015372) (lf 778319) (lf 778319)) (node (lf 3178761) (lf 945832894541742092) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 945837291111579668) (lf 1204357)) (node (lf 516123) (lf 113259361976336) (lf 516123) (lf 516123)) (node (lf 138551351550138) (lf 1080977167783411756) (lf 138551351550138) (lf 138551351550138)) (node (lf 942187) (lf 105013293514772) (lf 942187) (lf 942187))) (node (node (lf 5033271307) (lf 3359055) (lf 8707709970787567370278) (lf 5033271307)) (node (lf 31339370061833) (lf 864791188308672536) (lf 31339370061833) (lf 31339370061833)) (node (lf 13960249480) (lf 1135009369000722484) (lf 13960249480) (lf 13960249480)) (node (lf 68727060930661) (lf 882808887433527356) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 114908697059469) (lf 3449251) (lf 882808885621522480) (lf 114908697059469)) (node (lf 62125695672337) (lf 9150368772665060474908) (lf 62125695672337) (lf 62125695672337)) (node (lf 8929206034056162730178) (lf 9298113881832055013440) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528305913909) (lf 666607519426314248) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 18143619751945) (lf 6862891436130552741904) (lf 1062950674377801784) (lf 18143619751945)) (node (lf 35737953542169) (lf 117659019165736) (lf 35737953542169) (lf 35737953542169)) (node (lf 104576584825608357357895706) (lf 630578720997998600) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792886373586534460) (lf 6936741460621285212172) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13221568645) (lf 3309867) (lf 7305757411287486660628) (lf 13221568645)) (node (lf 2214830097) (lf 9150548910053085855760) (lf 2214830097) (lf 2214830097)) (node (lf 96718788228421268288241712) (lf 1117024657037197356) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315693637) (lf 860290894329774122) (lf 7315693637) (lf 7315693637))) (node (node (lf 24740152582155) (lf 3178841) (lf 91267250585638) (lf 24740152582155)) (node (lf 102816082649227) (lf 13825064984) (lf 102816082649227) (lf 102816082649227)) (node (lf 100949364644900102929432590) (lf 1008922871206674484) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211051) (lf 1062957271447494724) (lf 7584211051) (lf 7584211051))) (node (node (lf 5570453523) (lf 878294295977984016) (lf 936859778536783920) (lf 5570453523)) (node (lf 133603213631667) (lf 8265006121918684200988) (lf 133603213631667) (lf 133603213631667)) (node (lf 6241820741) (lf 117661971955796) (lf 6241820741) (lf 6241820741)) (node (lf 16577880279) (lf 828737101985349640) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698127515) (lf 9150341744470226436112) (lf 1062952873937961020) (lf 14698127515)) (node (lf 136351858475176) (lf 819750793317302316) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718605909) (lf 990866691188293640) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056439) (lf 7231925394598193938444) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11208302727) (lf 3408183) (lf 936830094138802196) (lf 11208302727)) (node (lf 319523) (lf 864783491727163416) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 7896071250339426730030) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 107758515421232) (lf 16577781927) (lf 16577781927))) (node (node (lf 85771571798148) (lf 3440993) (lf 7231970447087142141994) (lf 85771571798148)) (node (lf 59927477723149) (lf 1080980466318344216) (lf 59927477723149) (lf 59927477723149)) (node (lf 62128917192783) (lf 8855392018564662329398) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946281) (lf 990906280049344592) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46731190542357) (lf 12885450816) (lf 6936804531906789441586) (lf 46731190542357)) (node (lf 11363464596172608782356) (lf 8855446047466539712540) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 117112082825364) (lf 136354475212896) (lf 117112082825364) (lf 117112082825364)) (node (lf 16712122552) (lf 8707691939896383438856) (lf 16712122552) (lf 16712122552))) (node (node (lf 85837127537679366701088780) (lf 6862972500923845558288) (lf 990907374527807570) (lf 85837127537679366701088780)) (node (lf 102816351084699) (lf 131948911951916) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890928797) (lf 860290892316508172) (lf 123709890928797) (lf 123709890928797)) (node (lf 8657969249) (lf 846753703544717324) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 9740061023700435124228) (lf 3178821) (lf 936839987327270950) (lf 9740061023700435124228)) (node (lf 96218610196615) (lf 136347495268376) (lf 96218610196615) (lf 96218610196615)) (node (lf 14430101703) (lf 8265105211006091182126) (lf 14430101703) (lf 14430101703)) (node (lf 7315742795) (lf 882810542271004722) (lf 7315742795) (lf 7315742795))) (node (node (lf 7600842263877932630150) (lf 3244397) (lf 882803388063301680) (lf 7600842263877932630150)) (node (lf 8781505959233624260750) (lf 783712100156801052) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948497) (lf 8855446063959214129210) (lf 16174948497) (lf 16174948497)) (node (lf 16175186128) (lf 129750157590623) (lf 16175186128) (lf 16175186128))) (node (node (lf 1237015) (lf 819734300642705424) (lf 8707709980683172020280) (lf 1237015)) (node (lf 7010591510958326464662) (lf 8855220874082240544808) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839167513) (lf 8265105231896812109908) (lf 5839167513) (lf 5839167513)) (node (lf 16846250171) (lf 6936642381429482881036) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719763613) (lf 7084369458605781860368) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860061) (lf 1008911876090232876) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827023) (lf 860278798225293332) (lf 1827023) (lf 1827023)) (node (lf 3178765) (lf 747678905225494548) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204363) (lf 3359007) (lf 81371645476884) (lf 1204363)) (node (lf 1319063) (lf 131951059927056) (lf 1319063) (lf 1319063)) (node (lf 138551351550108) (lf 1117009263874179116) (lf 138551351550108) (lf 138551351550108)) (node (lf 1990885) (lf 860285396503117862) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3490127) (lf 882796793409601574) (lf 9597722763)) (node (lf 89464347826477860678582280) (lf 1116992771199516696) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12175328513094792527882) (lf 1080969471201902644) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788193594314407980) (lf 1062952873400721468) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 114909770817677) (lf 3391869) (lf 990895278289027120) (lf 114909770817677)) (node (lf 62126769446929) (lf 927827290380206108) (lf 62126769446929) (lf 62126769446929)) (node (lf 8929206034056095482002) (lf 8855446067257749012544) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434528969722038816768052) (lf 6789149491433807593480) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 2214797321) (lf 8855139796094808195088) (lf 8117450201319434911804) (lf 2214797321)) (node (lf 66524279119897) (lf 138549740404776) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003542139083) (lf 860280996443275272) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104127525053) (lf 801717702841729036) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1220741) (lf 3359023) (lf 846758101591228436) (lf 1220741)) (node (lf 4362346521) (lf 9298167898639304491024) (lf 4362346521) (lf 4362346521)) (node (lf 106115557171361) (lf 837765192095268910) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876165) (lf 891806191083634730) (lf 1876165) (lf 1876165))) (node (node (lf 9887580933094851559428) (lf 3293529) (lf 882798990016774186) (lf 9887580933094851559428)) (node (lf 128654538793098) (lf 15033171992) (lf 128654538793098) (lf 128654538793098)) (node (lf 114912858300559) (lf 1080987063388209204) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449731119) (lf 945864779774967878) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161191059) (lf 107213658325016) (lf 1062963868517138480) (lf 14161191059)) (node (lf 133053390676114) (lf 113260167282716) (lf 133053390676114) (lf 133053390676114)) (node (lf 5704818709) (lf 136353669906516) (lf 5704818709) (lf 5704818709)) (node (lf 16577650871) (lf 936823494652854280) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111115) (lf 837748699420786704) (lf 8707800059272789360708) (lf 14698111115)) (node (lf 33539064487979) (lf 954858784151683116) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555767837) (lf 1062924286098661384) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023647) (lf 7231952416195958210572) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11208417415) (lf 3359035) (lf 1062930883168501780) (lf 11208417415)) (node (lf 1376388) (lf 1008898681950502936) (lf 1376388) (lf 1376388)) (node (lf 1459212463387459588) (lf 9298023799943902789678) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 62129454243881) (lf 115455096930352) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5301739535) (lf 3539297) (lf 8707709972986590625834) (lf 5301739535)) (node (lf 1433647) (lf 1080981565829988376) (lf 1433647) (lf 1433647)) (node (lf 1513271053890756686) (lf 105565599039546) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084186161) (lf 990907373118521426) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 83418980840616371656237074) (lf 14227767363) (lf 828760195756130354) (lf 83418980840616371656237074)) (node (lf 31339772796967) (lf 92362466754600) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839151175) (lf 138555109113976) (lf 5839151175) (lf 5839151175)) (node (lf 2056315) (lf 8707709954294892953608) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736230924) (lf 7895990169053459496976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224227824150619963546) (lf 1008906378532012076) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1008927827197329564) (lf 891789698409218060) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3187075) (lf 8707745985290935238668) (lf 3187075) (lf 3187075)))) (node (node (node (lf 92918464454791) (lf 3293509) (lf 1062940778772693030) (lf 92918464454791)) (node (lf 819750800968704134) (lf 954858784151683096) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14430036103) (lf 9150593962542034059310) (lf 14430036103) (lf 14430036103)) (node (lf 16846266603) (lf 97864320278578) (lf 16846266603) (lf 16846266603))) (node (node (lf 26939175854089) (lf 3408241) (lf 1062947375842476080) (lf 26939175854089)) (node (lf 62125695688749) (lf 10469343260) (lf 62125695688749) (lf 62125695688749)) (node (lf 102158438020456222141603906) (lf 113262583201856) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679219) (lf 630578717843881992) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691175955) (lf 927820693310210064) (lf 882806689014251576) (lf 3691175955)) (node (lf 9076653868811560468630) (lf 1008898681950601256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967253) (lf 9150666041026793046100) (lf 8120967253) (lf 8120967253)) (node (lf 68727732084845) (lf 8707529812508821061644) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121508719730829) (lf 9150404794865009737744) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738221912093) (lf 13825065004) (lf 35738221912093) (lf 35738221912093)) (node (lf 8657838161) (lf 860288693830090772) (lf 8657838161) (lf 8657838161)) (node (lf 3326221) (lf 747678909788897300) (lf 3326221) (lf 3326221)))))))
set_option maxRecDepth 524288 in
private def p34974 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c019808ca57b18fc95e530fa09214a48e1530da0ba471429991d6a6171edc3d05309889600bc0b092bf08c54c1e2fa873b08fa15ba982d133203e14cc8a453038926125c25d8482a603115c346862a87bb10ac1ee52ff808611aa97ec13f0a394bee019816d003a023297cc05705094bde32b86530f8d0cc612d8330a5eb0c2c62e451b88b204fc28d52f38ede0f72978cd0b16960fa467652ef88b2146a3f9c8ef11a21fca976d0a3005a3e42441c6eb107f220c41f52eb81ba0b921efc42b07bd4ba6215876f07bd4b9e0da82069fab1a3405782c08f231f2438a879085eb10bc17a4f978852092c22047f78fee4b727c9cf9325ca3e5c1648fd4a5cb47741628f9c9f273e4c7d182cd1f6147ce16891f2a5c718cc33542af84b2025415752e185e24b7e36786cb0c55117e225845ea5bb096404a82b28c1713cc30552db892e124c260848290630b3c4184a4f949e262c05d8a76a5b306840cd8f74a5af0e1c96ac389158532863198462991f0a841bd82868fef22543fb4a97a01a066c79b4a89952e2a2454a8c85074a323a54ac38d07263282544ca97152a2a241c78a8aa5a700fc0b552d185360a347c652cf9e523d1c1478f68a59b1f2c3c852cba0ea0a5489752c9805a1192963c259013a0aca232c63708c920c631b86790896096404a802d056620c4232487f91a221fa407c8d1101d4b1601d825ea58700ec13252c18896073c91a925d257f2204408c86710214af602182628ef7187430f877aa3ef19648fb52bb82b60762222c42904a6111295cc253088d4ade35e84270616037417152b581d2049a959c413088d4ac635e86990dd14abe3e78438a55b17a43eb84dd0c014aae1278446a553112c31b8460a54f18d43c386a0a54b4a0c3e340d784a2035a951c09d0561212e48c884a8257301c34c8d58824b04ac1108124a543066c808529f807e098a94ec5f104a6182a94dc1490a3d0d962128364a5331fc443c52978ae615ec55c5269884249a294ac02908c14a4e22a805d01ea120a948c36923ed4a3e01d8262a51b17d43598021036208c250bc4dd09ae285a945c92b107d075e2f4860103ae4a2646a88179242205a943c6eb250b220c44b52838ed61da431552818b6a301293fc24f01af03a409440d381a6005406b527d814a12b293dc4290756112293cc429089149de0d58596a4eb1af413482e4899f17dc07a84cea4e7029425752718ee2143c2d4526f8bd2091c934860124db21c446dc8dd11b549ae1278128a4d3091c21e52678ece06bc1e452658d821f1a931c5f10bae181a930c03f0ab5497e38581490679082e074824f02410826104821d041549761a685490262058a92dc3a10722330a92cc64f009e11d23f8c91b0fe1495e36386f4a4ab00e40b5525384a2494627a9222a49f00e4926c1f902d5492e3b787c6a4931f7c43b52478f3e1aba922c6770d39490e3c3869ea4830474068523f88c21a8491ec87b11ef244c47b52378f0e1c82418d23710611f9e3f3890f0e4148ee39f818f06f548e630f83cd067d22364469237923221da91ac639005e152423252338e7e063c2b6480d91f62032918c88d12321fda917c6c50de948b6110821f05ea1ef41be522b8d8e0bd20bac76d0b5105be0ba801702dd48a605180cca44717c430546a388ae488a34fc6a30c1e1a7a913d22102d5489633b86a0a4471a3405784aca1cf45dc15090968eef1ddc1ed50cfa19e1d348735221827604e411848e98542097a004c0ff001223a290fc5670e8123a64748029004644c490ec63d04c946f64258919121520ae33587eba37a20aa004c0ff01ba037c07c87eb0011133e36884cea43710bc36882f4a43310bc17952158bee1b44269488b80c200823f5c88b11d200a401390110c5e00a401180d701a207e405180a5222e485c3f590bea41717dc267488b91d200a4897410191a2222a004c0ff0202037c00452098f6a1bac4948883925623f2038c919111900260128fb300e2008c90584530c7e11ac90492190a4218d40128009000215447d4874b1f5a12143c28fa7242a191c23987df8fbe220a003c007000219241375219804a009c7b951bd9232239a44ac91910611fae004800700060b341588831106e1f7c3f588f3112a1a8424f87872379485e33c867721c14856473890b242122d63f388b4a4270024000864708e523a631f802304c91f8e3f188e8a42319ac30a871a910b1f8c442520f8e963eca906c63f04c9482e01480251f4948260128faea40f18fc31e91c685df10bc1775205923220aa41ac9131069480e324866aa40318fc7ee51ff91b2201e48288068d6706240c680208d5f1acc30e86aea3fb062c0c38020a3f717cc07580e7004214442d485a70d1212b2223c429088d47e606e8307022147de0318284a3eb103412584469997217c495891c8877108421d4085827a0cf203fc07f010a008254bd1f519960e7c1c48a96999747d46658387156547d61cc8383072e2a7a8f9c2d5058e437a570c5810afe15cc5704ce187da33828f8c6e50dc2465a8f7c21f044a081a8f6cac31aae15ec6a451eb836606dc25751e98442089c10351e78ea206845614629827a0084314833ea3cb479437086db2241479689186e52365478e02d805f04614786184831f13c9477e225853f08bd477616b82d3059a3e4a8edc2470871) (ReplayFast.packedGroup 6 0x249a9cbc08b02494e560758128a7270cd41bb539180ae0a0a9c7d32108dd4e36279935ea7174dd421d5389849a17643045387849a488a9c2c63d04c14e0e0db85aaa7031aec25a537f8ec2165a9b5c23b26d54d6e3b18a950d7a0ab447e928b10be4d6c171537d83821de42d5537b88ee13323d6c15703b11bb63de856e8dcf1bb43d686e6a6f308e49bbc7d908754dd64048870a6e703a490c53718bb24d7216ec43b05ba20f4437536f8fb610ea9b6c03504c54dae956928903b54da60749354a6cf1f6c21d926da4da11ba9b2c0df09694d8e48186eaa6c3029406a490990e624229afc25124454d761268606a6b708541e5535988de236c4835357912e20029aac6c724314d4e3689218a6a31afc1725305a6364c129a7cf3b0a7a3d229a6c1111017202c375533d916a21f2993c7610b294c863c9931d921e2352987c4290891209643f882480ab444c85d910510623e82029c05300aa08c2008c01110494c0e10d88e0a5d7043c374880b90162422972c63926794b8623b856e920b1d8448252c181be0442958c6c50ded4abe77f8f47059e3cb2951cfaf22a20b3c86152958d3202ec7d85277a452033407682eea4eb00d412f526f89ee1be2932c9030dd1497636382f0a47f0524385833ea3f703948fd522d885e4c9a22bc4572605323e6478282a423112c91f51f98c6248428efc42f25c1075e11d81d6a3b74c6c9874ca185a24b9254ac7cb256124ce182927492631084937492f8be24c82496c30d263924ae0148ca092531dac9324921884e4baa48fc3871529246e21092ae88cb112c232491988964a5248bc02f2581244e33d92a2920b17ac93b48dd844648b2468c02f24b9231e3988754887b108421e42e3884e0b8a159c25905650ad612c82b48563096415844a3889e128a300c24323f111be2f48600889b11342374475889a11d21b3c42506cd09c612b827084db095c136426f84ae09ba135c25704d509ce12b827285cb109c172449f889e127a1b1c42506c50f1e21183c68667096c19948758842476a21cc421087110de2108436886b108421a446188961182281c02f23bd1176225845c88a311442814471889a11c2239c44d08e513fe22884fe8a0f1144283450188a214022cbc5eb0b2d12d62f784b48b2717ac2c9481f90ea207a439c87510e5219643a886490bb21d442e480b90ea202a10dc8dd0435206e46e881a913f237444f486791ba231a404c8dd1011212643388488fff219c3ff47f590ce1fd2008c8d1002122fe46888be9157234445547fd91a21ff2481c90512052276482889c90872414421483d920a20f2028c91700a1214e48b8852921f248448f48c592422312430c92110c1214649088509077248441d4829925620a23f4c92b0fd1230e49588c2912f24ac44b485f9256217a42ac92b10a923ee47d890e919f23ec46748bd91f622f2466c9131199229e48988a69123244c44847fb92261fea45cc91b1171229648d88a4908f246c42348279232209a3eec9190fb922be48c88ae8f6b24bc3da48e592661ed2471c92d0f69238649887b4905324a43da461991c61862413c8e10c31209647286188437209c10d4823904a086a40fc82904351fb6411821a8fd3207c10d40518fda0142008c7e900211f963f280108fc31f8400847dd8fba0042997c0410aa211aa1e2c42307890f2621183c88797108c1e545958bd6165225cc5ef097112ce2f784b2896f17bc25b449d889e1272250c44f0941126e227849a8a0b1144282532b88a64cba2f9c5f326554be615192f882eb17cc0ba460b8be2182a224c25308914bfe22992fea5e710ac97952fd88b24bf2948c65925214ab612292aca4d31f6c93452c78cf64b1a95ac24f25694a6e385929aa4e7115c9395235889648d2931c24d24c5499e2119266a4fb115c93e5259889a4962938c5f324e148ae217922a8eef10ac3bb534b8c7e4722474c03f11d10bc621782f085ef10bc17b44d38bee134a2d2c5f30b4911ae229846a8957115c25544a988ae12a2266c5f70999132e2fb84ca89a317dc2684379885a0de21bec42d06f90dfe216837e8a2f116428b43e188560f821edc42b07b50f6621583d88a3f116428f451988b214622b8c5f50ae115be2fa856e8adb17d42b64377885a0dda1bdc42d06f547d621591f48907115424144ad88ae12b2257c457095d147622c851c8ad317d42b4456b8bea15aa221c4290885110621484408c0f17c430345ad8be616b22d4c5f30b51169e2f985a68b5717cc2d551eb88ae47aa302c5f10c0918262f88608a64b115499252b384964aca919c5f5246548ee216923aa6931b1c37b48138252016c1414653922e204a179c27f050a194c1795347a3ee124a9a2c13f02e503c617780f101d20232410c82104354d0e0178462a6834afc231482f922e20ba42cc91710b14cfe36386f2a67b1c7c99dc463267321fc488533782624c2299ac24b088d4cce4078910a663195c3ab532f8c7611aa996c6a50d4e18aa995c1bf02e94ca602b806309254c9e3e382ed04614c96031865909054c8e07880ed0041118e2258462a6431754303531fa032447c0e68faca63b0c3c1888a10a637149c2a0853d20814be601a92f90c36098a98cc53523814c5e11d88df03b2207643a881ca62b160c2bf857515b94c4e36186c10c55245648b8914a623)) (q (ReplayFast.packedGroup 6 0x534e00f8170a9a310b4a67c4290769533643f8460a997080c20a54c996362c641f58b28a98f1d2c65754c581460aea196c32d104d52f63a183b4a977191c23ac04d08e9389632392e2990b1d3c657484d8e0204dc228480f827e05c21d9c7c10eb10e46a5c8e1f257a3894a628391085a10a471683b31bee52f40178549298e321437f8331109a212c407890b02c21c7c1d294baa98f52e41a68e1e876738b4215842d085251141d98e1f068e52eaa62ce270c664af47124391885a10a41d88390a9871bfc38f54bd885610b409681310672387a1c8d4bd08523884a61838b07222a2aa61ca53071a2deaa60c42d08520ec21d9ce2d085a10a471394bf195e0ecc3a68e20a97f1f043aa54bd885a1f0421494b91c3e38b41a38e210eaa0ecaa5dc3b11c4152e6215842d06760ce430f801704c552de216842f00ae09faa29c6bd28a552d61fe891aa967108c3b18828a9631f64121831f274552be43988e48e0b1c2438247938ec61e4a27cc25109f21822a56d2230442482aa55c6830d5112d607184b4a95313ec24b54a78f7a1bcaa52c04b005201e494c845e911708c40a1888aa94707043bc85a8a94303940738020a6eb4dd421e549f83521d8c1e4549d84a61822a4dc73d06fd52663e685b308dd4fce12284d927e5525e396818506cd52561279493875e49e2a48d1f52775523e20583f717d9238e43088e2a55b0fdc956548d8b663542a45cf57033640c2a44c39302f61ca41b3412b82563552a43d487232e1d3c8ec54878e961d448cd54858afa160c6bb54838d321e5aa40c18f0ae1051e2c291ec8287051c0a18230a8ff2b142e08a4aa8fb1a64605547b8026006c06a5477847e51daa3cc24d0bae1822a3bc3fd0f9e0e5c21c5475885606d411853fb81e61b149fd5473836a0f7aa38cd6709b228baa37c7d70d321d842d98792a8db51b46c78a4109b235d2a36d46d09ba136c6b9546d947a135c514546b8da203d42685469a6721c6aa1ac18528694dbe0f7922087970ab41f38767035e4dbc1e5886110d5504e0518838907b504c23048398d060afa16dc6bd07ce0ab416d8839107a4a2c43782e3041e4dda9efc41127bd519e123936ea8c7518c5105465836a4bcaa31cd5709ba356aa30c243256e1f6494588690879517e0d585b925754f8641493e0a8bb037c11b84d9289b4f2c8ffd1ff021d4fc63eb824527e14f8e9f1810e81ff14242b640fd8352108c11b80ff03aa03f408287ed0ca6068a07fc819102a194c3f480ff03454a56a2681bb0671112694a8d5b0892342aa2bc04b04e150de3689436a89b497ca26833a889311242068446a8a31a2c160444988521df46578ced28a216bca2b84490d5e302c18b869928ba335419490ff0672005c00f81b1027a0344101545d87522e74561807324ea3d1aa2bcced28a216bc3be8d5709ba16cc2de8d511a7e06dca2b86af18161a649ad913f18d213eca0d8fd50b4e14248f654518efa32bca288d570d5e302c18b8699229a175c69f871922a94a5694a8a20a8b7076410981a2a8b3055411a81d8a52b356c3be80d30d5e4a54a2bc317181551563b08792a52b2d2c94a8c0aa8a70c2c3745451a4ca302aa27c86303b1513638485a8a8970bbc15b91fca8930cd499148d9913a2362a23c32924cd50f60c2943ca88b04f419c5443831e15baa20c5bd24c950fe18e831716d550f62f684230e5a0ca41b2885d90ba2392a1dc0df01ba31ba9c7c7cd271d50e699182f4a86f03d417a54358e5a0d92a19c4cf1faa506aa18c1bf0b5550be00e816aa5d71f2c11b869901764baa9abd357022150b6113920aa8570ea493c5399924e076a431c81b10c54ab60d487632732076a932c699062e13743e692ad264223643d89264a85318cc2304011809619240085427807248a2a12c2270b55508e3f18618a83f09d417882ef0f7a507aa10c27505ea507e115837ca83b1424919541b81ea4d4aa0cc461282f0304a0ac7ff1101069e0a981a6a82719aca08c7e310f1503e126860aa81b00f499540538066014c010540b80a60232a04c2270251501e1ff93f6a6cf091c9b35405827a05c2a01c08b01ad4e6e15f82bb0d1a4e6aa00c25f04c200549ffc61d057d4ff601a921ca7f711ec26853f988ee1232462c8c511a94fde21d81db27eb206c43853f381be043a9f8c6bb27df037c97553ed8932133a9f5c22124454fa602b8020a7cf06c40d9807ea51b032c94653c983524f229f2c1b1036600829e4c3f727914f8e4038822a7c323f437453df836a4ba29eec6a111f31ffc47c53db8e6e1f1a25ac6bf09691c1638287c6a7b31afc17153d784964b9a9eac03f04c94f4e01680c48f4f1db42e587a6a7a3037435e92eaa79f100c3e7843aa79b0374183810ea79717043e6846ea7931d8c1e553c78d060af29e2c43b0f264f0e487886a91c3227c47053c1849a18240ff92b4a77f031433593bd8fc61fe2990c7d726424ab29ddc2ef05ea1b2c16053b9a3fa0df29dbc0e3096d4ed62e093b0a7671de42d641a7834e07629d8c23b09ba0c5c05d92ad26d6236410a8807021d4ebe8fe8376a75b16b42d585090bc94eae26e831f26cd4d9635d9364a753005c19e53a78c3e0cf29d2c30701ba4e8e21d9375021d4e86279929ca73f1af41849379273b2424374539b838216aa410c81710414e663c98927903a) (q (ReplayFast.packedGroup 6 0xc5c11e93eeaa9318f49ea55478d0212a2aa2c77903820f7a9e2c7cf0ec24f12aa1c6772a0318dca80554188ba54fea088668aa7b1d44149866a9b530a6c6d44a33946628da713c6311c4d54ee1de82c0aa73013c13746a98daa1aa2a9bc7550f7a1bc2a9ac60b0d5d54ce3a585868b1f163c69c55318d061ac2a97c6830d5954b634084acaa57161469d5529857e188c14155278d1a12baa92c0970181024e04987dcaa4717742f281b70b59548633b951f8db61a7224fc0970cee127a239c647009a11ca96ec679059e4b72a8ec3690509546e3b787a2aa331924a2b55178c8e19aaa88c3690679543e05680af07bd520639f9480aa1b007c06a54b98b324bf29fbc8fb066623441fb87209be74f3c3f488688a0b08e49fb4137826e1c042824deb8dba3ac26e5c00f06653716185826e9b2b4b8c4778c9790fe1172032c065004130f62c7850485874a6403c4161885610b419d861f02c24b0c6f94161885610b419c833b0c3e189c217801f05861bec09694fb2a1e067c64b8d952586376c6e58dcf05c215240178353085a10bc2148c3d02c2310264bc42b085a0cec30f94fb192e36569618dc4992f10ac21683390676187c313842f003e0b0c37d94b9192e543c6ca92c31bb536562a492c30896067c12b8dd31b960a9c33c8d951bd624ac6f2c6491049325ea869511192e37bc215842d0676187c9614c97889653ec711819f1b3a386c6f28dcb0a62325c6e994b905120a9c6ca8deb1b9e012c495864905c221dca8ad20504dd325e21584292a2a325c20b55159b8a0d4c6ce8dcb033e10bc2148dd71b9e0b842198c40aa27176c57b550faa1e18e431a95119bb6386c75a550f9d7218dca86cdf31c363bd2a85c017003e0342a84c6790d39541e00d80d0aa0b005ca81c01f019d5406231923d0d3953fe99e8450a9fb012c1c852378a6a1bf491b54fb885610b4a22471f8e9a1c7aa7cc647009a19a403b84db08e553de03b94f58fe619a21e5c2fb079536b66d68029004a376a6d6cdad005a3652a79c2fd0626316aa78c6470cd153be41b87fd29a93836185831f14f50e460148463253201da0cfc19f1c1a0e42a76c29d0052220443c87f50fc601e41c992e2a9d70e4c1d28bdaa9d30a1ca73c01304c952de31186b09c1b383415194b6a66f21643f651ed96ba0c1c5b1416d83fa05b2770c30b28a620fc4904ec38a924cda745c04d00f13a163a68cae9c1b53642494e05802600740b84db9812a03026d4c6dd0cd1067e31f819e999f508c335491f8cf2209a0cfc391085a10bc48f827f0f825364116856f033e088c6dc87431b52122c9118147999e35140a38aba9b731f04a6c822d0ade088c6dc82a509161d6c91191ec923f067c1c88057123e53046dcc2a1123d36a60cf8db90e96370248fcdb9085a1f04214875b1b521d4448f4dfd999e2aec2c28d448abf042450f419f8722157c0cf491f9586247c66a455f84461f042af932f1bf9157e11187c125fe157c2a58dfd8eaa181c667455fa9b210b43e084291bfa066c5538a991c0a29641508e850abe1d6c8f38ec28abf53646fe819b08522a9c2168a991c0a29642af8ee11d16479a702c289071653047424dfd9c1a157c7024ccf8aba47b42bc857d157d067e3e0839129b208b42b78abb085610b42178ccf033e0684a73846b0026005c14386250681333e21687c107225364116856f199e10ac6748abb033e066c0d094e708d601046fe54e78f820e44a6c822d0ade2aeca7387551a9137f665383291bf9539e21687c107225364116856f199e10a468182230faa52242c288551a8a21a449792630872352c2018b42a9bb18c41a694dc9d171f04150875a9d0b3a142af8e8a946715f42c28a32946f28dc4c5857b14795396a5e866aa9c722143f054e192ee0e3c4bd54df833601e2a6ec6ff1c4d5366216842f299719640318286a993006c06754c5a7ea07629e3c647089938b62cc92729c57025c0624e278e96150438f4e23885610b4710c1490e160d02354c77d0d51387e69283931991387650982fd18b937de215842f298937265fd838d17c53676215842f278d05861c7838d02c24ccc38f4b298c5e1b7434e4b1983f210521c8c7c5165237dc58c8e2b0722388c70f8e1d05a6389c37986dd17ad0e465948b1929920e443dd842b085210540ff87a08723387458c8e2b1bee0e443e2822f0446372416a94cb1c5a38841538d9d0242389c37981050dba2732a65cb192996388470e8e2b0f8a10b42148e270de61b746468c9f071a2a4aa65cdc91c3a38ac1c887c5045e088c1538d9d0242389c37981050dba27caa64c42b0852105a716c3531c592c6621584291632105c58c8e1b1b9237dc2158223045210a47118201039a387ca644b199bee325c7118b191c3f0d547164b199c3637246fb8c971c4607341118229040210a458c8b1a992f386c2158223045210a43cf94ca9633386c21582230452388c64b820116320f9c57c4e1b8c7a4b0a64bc42b07d20ffc5e64b29807e2ca490e8e2a9653386c716842d0856511470f87bb08521a3ca6c8e230f460d2c3c38ca316520fa464b54d99c3610ac21484149c3710b421594451c3e00fc3dd842f0852099430e863d057a38ac70d94d903fa1e8420b54db91f20312a6cc68f1c5a1eec2158e230f460d2c3c394d7877e325aa6ac0950189) (ReplayFast.packedGroup 6 0xccc8d3d1a706222d6a8d3cb5b062a580499a8e9f9722101c5bd4333abfe18fc31691ad234646dc81e802f0a92118c43b8879240a1f8cafc8333212e19248d382ff0cd10cce31f91a32bfe40f4017862d236e1524231887d11f621dc4258ea11d3e1ad413395ef2bd6458437f834d02620cca1e0c7b90f4657fc1e08745051e57dc7ac95ef21723ff41aa8bd6abef1ee43d183c10e8a0a6cafb9275259d57de3dc87a30e8a0c6c33187bd2bde26fc3aa8bfa8e8b2db45af83fd08121d12984cb6d26122d8410e81b5088e57da984c3eb07ee1d165b1933515dd0f068d695f916d218fc8d1861b236e57fc81e802f0c5a152423188772bf2481430e86e30782425c8d382df06161b4c27689a2878357fc81e91b70c7e468c7508e9f0c5a1ad413395f12bde437caf58b6122c20f041a686ff0a9200bc972874510ba4c22b09c6e50c3a18b46e296111e5e0b7cac850998dca18b484790991e42577c43c87e30e9619bab08c6492c1f19a447388ef240a21fc003846086674b9419983310e421d2439493090ec62172b06cbb308022e32b05c6ff2c1304c419955ef8c3e18743dc95f12bde0f7c1b48145067957e614d95f8ac0f3f347c48dc51e052d6e5ad84070802102c5939335193d2d6e660840507f22d6c99a8d26a1cf0a248d190e71b8a3d7ab02d53f08c1523e3dc87a3291d37163248dc4a91f3d64a478c38ac07012c01495df10ee220490287f52ae60c2c03b51a7aae6570c7af804f0912469aaf8c61d0c3657c2b00c315062e5804223824f1372102c4c756019722102c57855ff807e097aafec097283157ee1248120abf349d47af55a182625682afbcb6d15de100c5b155f586322fe2a47cbd707fa10245fc91f516093d6661c8bed291e0fac99a8bf89b8b00a4aef804b10ee220443c92050fea1f8c6e24da98c5a46b431f82a1054e46748488f590c922464a088da8abe73f3c16a91acabe30ba4141801b057d57be3dc83db07ba0ba405582beabdb0ba415e49bf888e4cd4a47831d049e26444df83f713a1523e582948f187157ae30f861b06d2547400e8340a1b3436416982c521d543668d682c921b147ee11391faa83300b4a0c483d8c6620f29e8c30b27a14e8e12193a2a42318dc908471f8c621c7aac1c6352b0557a60168460a46f0d5491b551f8c5e547a6d4c62f1b513b8635e8ee0a9071f2ca4153f189b64fc216dc30905b54e7e3ec939ea6b70fd49ad53a584864e92af3c53d2bb1579631b845c95c34c545704c3d8a5e30f29a1c6332685492e215924aabc700b423152258c6e4892a90c62f2a41518618f9460a79b090c9e653b588164ed29d5c24527554f069e092b8952b0bfc54a4933884e24caaeec2cf2bb909ee0c5827aa6f30ffc9bc5519852a5462a4fc3f7293d4f3e11c93cea79708ec9e552c988964b22495c44b1255244e12c891290eb1f6c43a53fb89d64fea853d0e905c2429aaf0c417083e06d41f055df8c662462aeec0950cf20ac2aedc53f08c5576631c8462abaf1664257416d807e05b20b9d22102e5510e39f9442aba31744ae855d58e520d92ae9c0a3013e486246cc46f11b212daae8c5092b99573e00f8017023e07d406755cd836e16a2ae5c7bd0f721c3498955c9844a087c10155c780ba08c213dc27b06f912e607186bf0971571612480e70461570e324826eab831c1419f55bf8bee03ac11855bd88aa196494155bb8472090c11f896c9bfb1d0c6fe55b9919a22caadbd5b72b72326c0aa8aa8ab73056c0ab8a8aab6f292458d8159166928f611e824114792c8e1f283e916452b865708ae915c215dc6c355b58d1a02bc2e984aeab67386c37c55b18d9218aaa03c23b0fb6501a498c7db126156be34c87cb0dd14de618a9378ab5b037c26d86bb096d56ae1298606ab53028c16055a78f721e82ad2c24509b25262ad1c2a12709568637f8330987b04cc61e542783f2509aacfcd651af61364516520d802a0992021c0432419567620887a4ab370d4c7425599a57a124a984c02f08c621dc425813106625224984559790f623dc34d5595a40a1fbaac9c6270c3e1ac2ac8c0a3057d163e295858eab1f18fc961558daa0a4b4aac5c74b0e35247e12c862f123d4e9e09e93a727a9508e19e83e08ccf508c333558985124af2ac3c6910cc95616a0892e2ab071e1438d5581877a20c26c0c7171b0155fe30e93d4aafb007c0b5557b91021ffc6dc5579827a05aaabbc55125ff18fc97f5575aa921bcaa0cc633020a5062ab3d56710f155ce324804b052a09baab8c683058155bea0a8460aadb2d2c2da8d56aad701cc05f5569a64a124a995c0412655559e3f18664aacb04f419f5563838a05aaab0c03504c95356a6a941508c952162c294848fcb1f94448849eaabf187416047e78fce21f2a5bc61b296d557631d932eaab7006c647555989ae2b029b1c31f26c5555e2038a8caaab552470d8202aaa70f3420a5333a6661c829ecc0e327b1554695f815caa9f22e443c53638fb21aec12184db26c610f2471c76711c6511a9b1d36310dd11ce44087f508e53a2e31386b088e711cc745554d827e147aaa5c13d25a5146609f8518a7ef1bfc098846310ee220443e884b10224fda94dc459253553e631e936ca7df0a249c24dc58cd2371403b447390f21f8c44087f510ee1f7c32394f908e6013433480770d76)))) (q (q (ReplayFast.packedGroup 6 0x317c3a2825d054e474c6d4908f22c30ebc95c8c3b14f2161461a508f97b22fc45fe8309063e0fec87389d1161203a4124961b024136a63a282a71ed6317c12e8da9088e4cd412780d31fe604148474da997e22fcc184831f07fa439c4de80e922c9317e8da87bd18be30e45eb871519231d5461b4c5f981a46d43de8bd10e2a1d54a3e4b1b8c3a586cad447458e8a0b5416992c51fa51d163a28bf3181226fe18d8b648e8b111c1278b1b0e8a26fcaf7825f006a2d6c3c3833318712d6e85b828d1ed52c6e8da863f2342111c1278b1b21ba57c484a825f258a00d47e98f5d051a490258dd5ff207648d444087ff005e097c96280351fa63d740828db886672db418e89d08517013c8d9833308861ee43d186210f8a1f0c8ec919706a210cc1458bcf16b6328c16882c5062e0bfc1fa840b1fe243bc4f58c5f19222c6c05182e904920bac0da82a904620f740a0807e8517465c21984431b520b1487795f1216a0a2c5c34da9a32e10cc3de875721310cce02791b31b520cca878c0e905dd3a7e38a8bce9b531ee43d1861d054e09748ec8da905a20b145ad8ff121de0c5418b80a32b520afc1758e9f088e4cd412792289d3f3a7c6518a15080a458459e4e9f8816101c58d916113d536a61538f6904ba0a8430f87c50f721f0ca478e9f17e236a4184831f21ce43c4175916517b227441fd835506962c2482f916d036a0924042836b046145961fe8403137a58a457c91618492586c09450f187be089c17750e7976a0ff45e44e9f888e4cd41278e9f24523fc408289d1211f264420489bc9d3f088410e90b50f720bbc87783df05c258645dc83f1179136a65fe8bcf06aa0d2c38a905f22da2fec1d6808486671ee43d1804f2366469c02791b30f721e8caff91d920be0d545eb874506360ccc85a828d24ea3da2199c7452be257bc87795eb137e2f941df916c809f013c19983c10f7a1d5c36e84431b523a7c843d08707320e5c5755087995e0e945494f5990fe577a74fcd25193e0e7c5584da98c7e36a414482c905a60b5436e861d0c5a45cc7de90cd01460afc16f82e92c22421a742cd271a4a1c5464f4da98f7a1d5c36e84431b520a645c68bb1074a29826d4c2c905a61b7486695f1210e0a3c5cd4b8f860e2f125b0cbd712cb1c541cc9178809f013c19987bd0eae1ee43d1844312ca0b145b08b5b062a0c5c17f8b8f18be0ba41548da9080e022c50a4da9811627aa62fcc41080e317a5c7d0d321e20d447424b6192ca0b143dc87a308862e3cb06829916c257c48694b8f8f721e8c221831506223a7a4b2c7bd0eae110c310861f0f7246dc8bb874d05321a5412e8caf068e0d4c8b0903d027a559419e827b004206f41ef82b712c6349417d8c8092c70c5417f8c5c8d2b2ec418a8b8e809f0ccc22187bd0c7e1d5c34a82891b52523c3728f5912c60aa42449099061210cc8459181230a013cae1920511ce521c71249638f721e8c5f88bf30612258c1fe908e92c71ee45ec8bb508060ba4a398af88d2b1ef43ab87b90f46110c34a896312ca2d84a438b6aa133521c5fd508f87f62f2458482e928e53d668c691d508660d445e74bf1ac323d641fe83e517e13d665f283f117f936a68db91770e9a2fec657839714ed2d861478299211525963de87570d2a1ee43d186212be20f7c0de81b926120a6414d8f57006a4fa24b1cf5912c6198c18d8bfa92c72d8c5b683eb16c11a568db91770e9a0a645b5466781d20924094433386660a2487383c10c7e0a84153825d0d2a1ee43d182d305aa18b4b0386672c3636a234ac2c905a60b5430e86950c5a581cad48f2f1b8a419a34ad0d72b523f32333c2c905a60b5436e862d1aba258c4b28cad2c0e1a5484c9613234a423c38887150c92199a873d16506661ee43d18289070218b431f82a1054e0974b0095f92c36439c1688b5b1f1e3f7c783831705fe57daafcc63f051257e45ad86e5062e0bfcb01d1bf1ece57dc8545601854e0a8431f828907021874afc82d1058a2d6c18b82ff2c0256a47c78fdf2bee3c1ab00d06d21ca57dc79955f98c7e58028b2d1650665543e05180d0a37730345f383eb17e545963dc82a70f4658548b296171ed9459612e863f05420a9cb0a948f0dca5884b1287b905121e8cafc961b0c3a543c30f961f2c06472c7ef91bb06960d540128105012e45948238085027a0d74a8c92d3105a07143fe80bcac070a24b01561f8c3a186c5ec961f137a58a4b15c4ed0da558a610580e9179e0484201824915f1589e10e82270241587e07c830b063e2ed45e786d1257213eab0dc61f0c3a1ee43e1961b01460afc06a80d105d606d408f961eabf3187431691d51ece46fc02595f91fd6049408289d1137a1c641c855f9abf2586ab12c7b90f465864606962387e22f9ab10c7b90f46585c85c561f87ba51d41b5961d82820cf2b0dc3df28e606f406a561997b22f341f583f7179e4cd457c5617981a2f441fe871517e60ebc6055615854e18fc1c096018c5a439aafcc0a3057e034416f80f92bef00a402595732b2a01daa87c7b9097a543c2565241820a268a848c24904010cce19986e517363024186830f1a124aac50f433386661b7484882d31811424619986dd07820b541648b9b051e0a6cafb90911e423e24833803501464902afbd5f1258a3e4a1e0c6dd18110cce3dc87a30782) (ReplayFast.packedGroup 6 0x417c0fc816eac53045cb12905f0a920e42b12c7c50f8607e491342ed85160a9c7b482a1216a012c12e828923b2481c30f862d05da3fc408289bd2c4a0ebcb1089ceac4b0a248ec91612bd6588638b839085db476417683a92aa6417ca81916d069a5882a81c33b067a1034a8156218336299a843d603195e1b4484342eda3b21ee48b095eb05da57be4de831f179d1d163dc82ed8e2e1c5417695ef0e890bb64e2831f17e90a2e8ec861b0f7a57fc12f92c520be004c01a8ff11ed204141769165049e0a2aafec61b0f7257c4a8e83e085db268c4de828d069a42d4a8e916c80ff0bb403f87bd0eae521c61b55ef8f4250662ed80d285330a6414d8f56a2cb4594967c22b0241473693f9099825203ac369407f85da01fa74fc7f300ed01fe8b08c370c3601fc15382a1051218fc31695ee937f17543d0407f97ae57fc5b4825f051e0a6c00980351eda3ca403f8f1485db013c1768e9f137e2f6601a808b04bd26fe74f8f670c3a186c5ec8125137e58ac1548f670f7a1d5c31f82e904ea2a248c08f571f92434c04a941897b31ef43ab8e9f1ece1b9430f861d0c3600ec96282a917b24264b1584c58f7213125ecc7b917f60c245e384c584ea0ba426287a103fe10545ec80d49ecf093c93c4e9f8f7a1d5c31f92cf1d3e3d9cafe9279043e4734151837d290e32bc53b8be3070e46048458fc9005a587e324883ca39b18fc74f8f672bfa4c3c3de8757259e1b9431682a92c36426427d84bd098247343a691811eae3f248c28105009a439ab0dc9cf195e580c53b827517c60e1c7ab81051f91586636884faabfb1ef43ab94872bd547368e58ff51eda57f48e655eb97f6531e18f89ce9ecf1ef43ab92cf16d62c6c9878b670b0a294274fc7bd0eae00ec9628f670546531c74f5099a31a1d348ea4e9f8f72523c74f87a103fe49da74fc3e3083e1d140f98e9f2336426418f89bd0732273a7b3d2c50076187c1548f67298f49e40f980d29ecf1ee4a47827505d213143d081ff019a10545ecc01f0142508a262c2e90f721f0c3de8417083e06d40f995eb24590bb6027861d0c360bb41538f67087e2f64a63820b024a048426286d2a98f0bb41d483af087e0a9c1508289070218fc31694c72c0657be3a595eeac07273c1858bc6a98f18fc16f86d11722531c3a59086a2d713ec194916aa10f10c41f189cf14ee2f8c60c960302f617bc209840f160e421c5f756178bae13eab0acbc906162742b09cbb5061626f2b01cc3b0892273a5ecc04f05da3d9c1d7843f08622f64176843f04ba0a9c15095f98c3a186cafc86d301d658062768128abf3187487895a90146103406a4bd985da097415382a105120f8caa98f4d2b4e57e45ec960113a12f6631f95a72bf2580c5ec8c3b0e2e156c610560388921c54389855b17a5554e0fc950302d53d9e02782ed054e0a8430e861b0f7a3d9c8b080c7024a58aca7ed0f101d204841da821f0492554c1bf547d863e270a7b3c04f05da097415382a105121b9431f861d0c5a186c8b0947d01f2583436996132c060c245e78bfb0e2e13b48df90a929fa3d9ab01c0f909da580ab09c6e509da4752b03c417083e0324b03560d8c4218743e190f101d256a405180d52c0f07cca3a91fd076951f617682a705420a241f1947d0efa107c0f995f91d3f3a7cb00c9bd0e2a273a74fc31f1d3e1122afcc63f0c5a57be8e590b91b8a3db2af5d61d07c1523ea47830b06122702a47cbbb063e26eaa3ec7b90e8a46ae3d08f4d83fe034a3a2cbfd063e2742179c1430a3d0bb630d92c504be004c01a8745087e0bb41418e851e990bb68b095ff258a097c00980350e8a10fc00b80150dca187c30e87b90f7a082c9678b5f23560ccc3d08413081e0b0419f82ed277608ac1bf83b685db2bbc36887c50f721f0c3de82ed05e60dbc9168a51038605542e584fb20a94b3e18e8663139d46ae5af8b6b13461c547fa81051ed945863de8754a10f055407e4f4d8c3a186c3698b5d0616268c07581209d0b0a6c9674b91a39642e47fa8f6d051e0414afb47458f7a0a2e3aa83ba80ff0d34a8e8f4c809f013c145874500fe0b2416982d5088618743dc87bd0f461d5c8da91751fa6437405182bf05d22e448438e8497230b4c16a8fd308861b8418a83170d322e448d58a15023a0aa203fc04f05161d1403f4bf1831e2d8613a837c92cb0e94536407f88861ee43de87a30eae01fc5fc8c39186e2d842198787233101fe3de8757088618843dc896528fa45845fe843306120c7c5ec8bf123322f244e883fb06aa0d2c584902f22b651cc09e82e9056e01fc154547d8f7a1d5c4b284430f0e46642198bf292cb110c8ba896517fa30ec1cc8bd892cb51f45f9896517a14fa60ac8b00a61312f43515241863a26428b2c61d0c361f14b1381212b7e03a436940c7a2ca270a061c0c70006030a873c02921cd469e189830f17192e4618a83170d320c444dc92ab1721459618f8bf2a2c32db4199831b25562ff258dcb1b13820c6c4d14c5f8b0a272a4dfc9bf17e52c6e18e831f16c51d163dc87a30c7e1d1414482a1054e097462f82d3234242547ae804b00520b4c16490dd05aa3f4c3168b1b2356042c873c077211f4a6448c4da98d32343262fc7b90f461d1412e82a718be523c6d4878722c22f645fe908f06120c7c1fd90e713a2199c5844da98dc2)) (q (ReplayFast.packedGroup 6 0x56438b90610dba418aa1fc1590e2e0d6a9a5c6990e2a4762984c585186d48e63de875aa39b12242b751ab80265322199c4f5066546460c3833ea30f413484c8a73216f15e453850998b0a15f4611504d94ee30cc822c57b184d317e1858c5f12e12d765ae8305063a26ea7f1c92f02dd3e3601c9552820320b408092589ecb0dbc1424b5d93460c2c5ae4f638142079c06a4b6192e20c2c53249bd831e29c225ecbf308a30c245de43c1871e29a2199c2510c3a186c06b909885db0f4c05593ba80ff0f4c160406580ca3022034cff3020a3daa032c3c100ca18fc027861f0c5a1ef437080690eae01fc98792791ece087c12582ed04ba0ccc22884bd12e20c2c53286d1137a0e245b08a68937b13ec8c544bd873e46648bf918b0e2e1c540698fc7259221ec47b86a1244a19e47b1445194ce16145ea4333995e580c6198a77160e0554199838716c22f8a199d19922fe40bcaa9816b02de3f1c096813d027e1484964915b232221dc37f88af0af61142176c25f258a493400b803f006a26f419991cd134625c44c8839d02aa40ba161c971063a294203fc06900ca1b841e0863f009e031c07c82ed00fe097425e8a6705863e348cc917f23163f1c38b8f6485870b0c7c6c39914d50b0e30e919922fe462c38a811d05863d54ac8802921a219e490844bd81f21b845e8839f233245fc8c58717097a3f1c7b2c02d259222043ff95251b723d8e8c3930921a112f61cf91990e2a1c5c370918b0f72047c161811717e65894184902f177e2f240aa95130f4101fe12f92c5007e00d44de807f073e3d540cd902e85db1ef43ab8c0a8587187c08e84c5055101fe528831b14d501a603283c1009e01fc03491ab054e0974150843f04d757e48b24069a3560ea41d7843f04ba0a9c1c0863f210e01a47b58f610dc23d9430f862d17a21c5c38a826b1e0a4b2443d88f7244a1a847b18679097a1a8c798426baaa6540c789834d1e9501a61c0843f23560ebc1d4908704ba0a84144806912e204141358ff324023e3401495e700960b0a135ca672aa609ac38a82ed14f109ae316934b216e4184014804b0586576a034c381087e46ac1d783a9210e097415382a105121b8430e861b17a2411403486d30b0a09ac4e584e9244509ae1858105178613a47f4406985be1b444e1819b0c3e1874082806900de3fcc9008f8d1efa1c5422595e704ae021443b887b1f72481447b826b244a0cac7f187dd011e12b2822c6e10c7e187430d9553208a1b4c0cd90530982124a822c63f0c3a1b440cd9061208a1c5401495e710f623dc912927d209901fe0278065078246ac12e82a705421b8430e861b00fe3d9406392390e862fcc184943f2c1a1b4cb168a64a87f1ef4a7e8bbca4731ef4b1046df83fa05ba03fc04f078246ac12e82a705421ef4a1f8743247201fc53583092c36299203fd239009e01941e091ab05420a9c12e943f0e8658a41c086df07c6187430d87bd17e60c2411f843910e2206c03f94fd024a1b4cb16c4f12c0f16145e1407f87c6188430e861b0f721f0c059960d0da603acb0387a10b5e07fc03f8af6a473013c03283c123560a84153825d287e1d0cb1486df2c5a48e2b17c0a305dd58b63a1838107c61ef41da8bf3063e08fc21c886d10a6066c1ab832706fe063c2be89c6ac5707fc2ad56298f7a57bc5e783092c362ed2a1fd1ab04ba0a9c15087bd287e58863aa87bd17f60c245e3961bac1a53f2a1fc7bd0eaa57aa91cca6b063e25c28d5c61f2bfe097c9628013002e00d44de91ab087e48e48b2943f06673dac7898715069a0ccc7a595fd881e0cfaa1fc61f258a097c00b8035137a47348b289c2a39b0c740828ff3239a1c5419f840f16d948e64de861f087e459492683ab067a48e47a58f6b069a3c4a926d43f139d48e630f861b050a0cf48e6810513460a345ad8ffb069a420a8e6cff31efa0d347dc51ab84be00d400b8013258a1ef458d83b12c4e459410f8249082a57f41bf923921e22d8e5b1830906362d725b1cb63060a2eea4decb5f06360c1418e8bcf176a082c4de4c258afa30928b6cc310b0a29d21e0c3c100c9371632486688ecb18b47c88dc51fc10bb620980d285171d94250407f82aa077a032c04f0f7a01fc0328757232e0a2c61b8bd7073e29d2145c065232e1ef43ab91d90c42187c30e861b051609741768f6723560d1c1a9916d20be04f4ab294a1067a48e41e7924d04f6507c0b580210da6092405884bd024d46ae6578bcf074a299a176d1d90f7a1d5c14591970c3e0bb47f891ab24f2087c8e6837d0546586c13a8f692c2604141cf8970a39b47341a3835322da021482f51cd995e299c1c98bcaa35757bcaf5839917e50bb63de875705da49e43a2c24b01a50bb68ec95ef0e8a57aa145d19704be00fc01a905f1ed20d4c14b8b5e80cb1ef4145828905420a9c85a8f69009601945eb82ed01f232448ec92070c5a5882176cbd705160a9c7b491d9139a04147f882ed22c230da176c7b90e2a46ac61c406585160a9c7b4825d05420a248ec92070c3a186c1768065087e45948e680f9216a012c316962880cb0bb4145825d054e0a84310861d0c361ef4b159627024a459410f8221049210548b094fd076a1b4c1bf8335097a13041e680b100c958ae176828b054e3da415090b50096476490380f9051218b41c885210a92) (q (ReplayFast.packedGroup 6 0x1e443cb87af131d2e062c18c1c96bf16bcad54b5d846e17049e589a711ae23540828653102e516a3a2c74517012c6e3dc87c30f7a2e7c9164aef923a1e3a4f9c5c127964c74a4149a78b824f2c94481de931f1b743a9496397ae0c3c4f9474596be0c5c4d3429985320c449204299931e0c5c577406993622d745b489cd06062f12032c92d16362da4afa89cc809f0194034829912c6013c93c821f1ece4c3c3de82a30eae0df43a28b8d1f8612242b784c5146e0c5c8b2cd8f15d6362e2bd8d8a9f871ef43ab8fc3098a518a5c6c9e9062e343a027c06522ca013c034829912c6022c3de8757054600d450882ed23224d2cb1f8b8d23194646310861f0f7a23741be944923220de29a5d62f269657e2b1fc7bd0eae42248c6c4c52c6d3f0e7e182d5231958be18a83172aa627dc1c489eaa2cb019414c916512c557c618a8317141557b6b1b9553862a0c5c5095165811645928f8c1ff083d45961518a11006258bc018950f05dd258e93a8298898b1a54a43874b05aa3f1a14cc06900ca013c262829924f23d9c10f896305521ef43ab916523e2554c6878275289631141cf955b99020bf45205553862e0bfc4f4827513ca274c1cf897293d3554c4f48975071225da4f4c393073e27a2aa9c9ff195e0e1c4c551658c3a186c3e287bd05d2556caf6496392c60a6282ac9b7062e2ec24b1cf6713621b4498795528533415414c82a90c3a186c3e287bd0eae57c48b2821f04921054b1f896323e2556e1e6955b057d58fe13a82e9151247c2af8ca1104ea0ba45c695f923e24d2e9a58313070627f29a5cd25071233228f8d34b1f920b1c8694b8d94221b4418a831713ee27ac50983890d2a1c5438b8a1514161d9427d46959f960b548cd4299925a45941288c5b05be03e43de863f0eae1a548f88b8d053257c4b1f82d51e023e1c7e38fbf25a257da14cc29926970b541648f94a3e30c541888a570b0a2e2a262c069098a1d1693c8f670e89462e4c9897302aa274a687cd0f195e32341c98a929a1f343c1cf83891539343e66e838715d526b618b8311135913160348065009e343c154861f0c3a186c01d9055098a1b4c2768a1194220c5418b82ff13b1258e4b1918b2695258e18a82ff12c5462e8c582fb073232028c5cab1073e34924b1c96314f60e7c6205089a3e2463436e918a9a1f01945d2cba51a1d2e365c6830d074e2ac25c6ca61074a2e3214cd19705322e6a78fd0891eaa0a3c78f508985360a34844563fa32e3d5c8c08e852bee422a34ac695061a0c44692563d9a120bec633563b8b9256aa641cc8305fa290a224c449148158e605280d0ac6f29041898d24ac6b48fc1bf5633a886051ab18cad71afd26d6016883c936326d418b82ff06222692496c9b1125a0c5418b89a880d358b40345629ac52287ab17c0ed01a158b61539274ac4334f434c8d40a9fb347c2c28ab098b7316c18a82ff06222dbaa1fcad715d635fc2c08d8e9ecb2acc69085811a2936360e083e09a1f2e6c1868d0898b7316c5c682fb16ed32f6031828299674a6403e4ba586220c545c34b9f80be3d925c8c699173d2a9602590e6937f03443f5c0ed2c5d0cce5d2830f145909ae32495730fd619a2034c04f0c3a186c3de863f00d2124c3aa849709821b4c199843f041600ec96282a104d50ccea7e83ba80d30ccc027806520aa1354b1084e900d2287a3b2c7b9137d01a631f849308da1ef43aa861d0c361b4c16f83810d6a0c4cb1482a11a1e10fc1d495ab1b1a32cc5529263125e034c03487151ab901a6187863f00d22e4416a87651e112a9669e83e30e2e160c54e8acd01be12dc44d885306b60d640ad8329149a10345524cb3ab561ad46598a93191a17bc06f84b7047a10940bd88a1103e160c65c92630b922c9c0d58cbc9b1b0f8c6578aeb1aea112411e80df096e104c2e5892f11322d646c68d7f102e517a687c31308da1ee435a95f91a4a343c06f84b71136214ca1f8d1324c626fc20f543f87c650fc5585629861e2e6ab10d0550c7e124c26084fa95af5884573857f15ad58862c285831af5360638a8d80ac37418cb06c2d51f010bb611382ed05dd11262248d92936b58344da82f913c5583617e830f16ed512e4c482fd150931164f982fd18890f3e1e7833ea8935124115944aa8931f143e187bd046251241bf55f9993e53ce18989f2a697327c17d8c44942353cc50882fb13c5469e2c2898898b70c3417c8c5a9363469c49689b48667013c31f806513620a8412e9161066610fc13595f906220bfc18b89ed14424d2cb06892f1445583650c858312f957e617f83172bf227944b9858513c157e6368955389f64152a89c97513e253262c28caea0ab18fc24b4333809e01948b089b1054218fc82a833306220bfc18b83150f7227ac509897b269628543d085d90baa05bca648a0aa0ab013c032916113620bfc18b831520aa53f44b18a7b0b0a316282aca1312f616145075053a0aa414aa81c3292ba94d2e34c871526963db485c95f7239553f612e82a10f7a586a82ac6e50dc2417a829d0550dba414a4d8c31105fe0c5caff825f258a004c8b083bb087e45944d286d1136e1f444d3843f0c7e0e041f186210c360edc4b794c9135a125c96d855b09aa50742d796171362263c0d5823502aa076440c881710a623541ad846f0e2a26cc49789b8a993) (ReplayFast.packedGroup 6 0x5a8c5f896a3034a226c82680c682e71f143e18172a10f102457e504d84a6524a44dc1a52d462fc444d4dc98a1e57325f8c4f52805226e0638a6d0d8e069495c82532d461d4c9878381210e15f460189c30d8e069495c82532d461d4c9878381210e1b445ff81a50f7a2454b51930f07021d4c02787b917e22f740bd92df2d2a142c23695ad1136364642c969f2ba92fc62c18c0097bf09d40c792330e160dfa0d2c1a5180d253613a88dc834b29b48b081a4922b116422a8568834b42640d296a30d961b3c02787bd2bd603a40459491129a18ac285856d043e2452537d4eb1b912456961812091bb063c1bf923308b21c2c31546ed843e1bb20d2d6a30f7a59640d288dd213229ca46ec1a5209a06942c290b68ea70ea4a1583c384ea23720d2d6a32cb606943de96a317e21b1c02796ab14ee30cca4896950a1615b410f822b24f2111c1c09087011649fc10584852a72155a0d2c743009e5a8cb5587bd17e21b44537968314e630545ef8d91034a272c12780e90116111c93f820b2a725a6c60d96950a1612142ab41a58e5205ec21285ef0fa21ee435a80df047a56b444d88991142227442c8915121e207c3da95d5034a0f0c1938beb23ea0f742078b0307c630d4b2e81ab0ea630ac36e85130b5216bc3cb4a6f809e5aac3de846d14de5a54b4d8c1a94df11b402796ab0f7a5a54b4d949114dd5aae36586cf2d5a5aac4a9862aad5b253c31556aba5be16144a04bf187522fc2b54c1e901a95a9e241806106fd5a962418492a7d31b1c9848a74929b116422a894f0ad215ec4a64a47a7d2299c537815b148d5a8e0278260ad431604536569f864e1c32b4ed6992d3629dc2c08c32ad37160c2bf8a72ad3329bca488c1aad2f2d94604831d13855a562858568ad27142c919524da49a30dab3ec9cf060e2f1aa4ed49d13953106b3e82fd18b12de662082fd13d526de4db830f05f227924dbcb7905fa26dab48c397195d5a3e20887a2ad1b029c15f568b9abe1c5c658420d82aa08325bdc92703b12dd638c8cae93830be452c49a993520be45bd49a998b20c345ba404f9352270402756898b0a2e725bdc2fb17152dae1cf83a516f50c065b58bfb06022f1a981c76103564c0ab43c08b092d2946528830114c926a64d484f7009d204e9c88812ad0b301cb41c58514d95a0691f8556ace7160c50549a9ace626a402789c30d8e59fe50482fb13b559f650782fb13c159ee4b982fb12f559e617e8c40acef055c0ee56739352013c36396732ceb0c4c17e8c54ace726a402786c72cdd59c62e99382acdf2fcc1838bbcacd329941838a6aa93b2fdc1838bc293535274b2d89a91442013c9d09668acdb13cc37c5669935225f44d49668acd70f3415e56698b0a28725b7c5eb11c526a64d482fd009e2dbc8f6c6c714f92dbe5b789a905fa013c36393a118c92dbe4d4949d009e161417e86c72cb631a24ecc155134d0f1e42a83c6935326a453649c18c7a1be21e3c85f06c60b841e349a9a93a013c4d489bba742301a4d4c5852cb6302a4d2cb6f134a26a418682f913b126a64e08301137526965b789a3134a0bec4d44b6f96de0c3c18c830317752dbe8f6831305fa2dbab33c18f06fd527602796670d8e527418782f913b55276363949caccb59944e1566796ca270c02786c72ccb0c0c5de49a78812269aa4ec9ab05fa2dc29ddcb6b139e0c0c5e349f3880a27ca5d9c79f29392bd63f593ba85870b0c188831712dd27ce38a89f2933f267c57a4a4397660c3c52154b3acca52cc593566582aa055c65c54b382b22d429f4d4b327d22be2a59c15502ae2f4a6c8cc3307262f7a42ec729084a1ad48fa92b319ee364419487630f922174aea4aefa66a4acc12583e30891280635a91f52566280451f876329661c5457748e3884a238a98bd31708dd584eaad8c3696cf584c4e9c2ff062e274a4cfcb05061e267a4d9c9b3062e2d9a82ad24d06224152b31c57b1755540eb3182fd1892540c627566393fa280ca81c17b2a0559865d8830f1481258e4b18744962b267c17e8b14acbf0be4633565d97aa1c5461a565b8f7a59661d78756ac07580cb2bc2ff062e27924eac2ff062e2752b2ad655062e0c2c5e1565593c20bfc4e556538d5e1e7cad541018202193ab28c21d0b51593e5588313131159361d2838d19b9592e12495beac9317542ad5647a6e21abab22ca11291d590e2c2897aabd71614af55641844a0dfab1fc17b2ba91f863f887e0ac5f16ac2d281bb25dd49b63ed926d10e9013e31e804e971f2844a4789cd16c72e3c5fc498f931e316c5b18bf906022f12b12c4051671581e5358a65061229d2afcd5f905fe0c5453d55f995620bec54255f59d3e53c2acad221032154e601c962487af1f143e187bd06fe0f5c11854918b02161460f545b88ee1b4aa24c1450461429e85386e1216a0b848774bcb872e0e345e553998efe20a2489c2e112254d2e0e081b90a394c76274929ca513063c1be4c5fac06317cb038a64a4830c54504464f8c9e54e28c8c1ff2b4d426684c904ca31b05141e74fc3ab2a55ca48dc2390806246a58dc1430a39263e62d8b6316d1077e12784470192079c0ef481983564e64a2a420d8b0a2c1a078c24f088e3d9c01880d51ec6028c58d80f083bf093c7b380e9163652420eec1dd041a077a3d7c7150f96206440d8915124a))))) (q (q (q (ReplayFast.packedGroup 6 0x103c67d44b38586083c49a86c7018e1ef42c2898906262ac493c821f0bf215e456b944f15bd0b0e1078935018e1ef418b82c32aa649e410f898b0bf21604517944f146d0b0e0638317062a083c49a86d10f721ad4161858512f625dc4bf92790886135c10e824b12da25d41f187290fae17a44f9898d081e25e4471857f130a260428785cf0b510b0e063893d0ea60b0a107c5f90bd21b1c36880c7009e0e0449d820f096658dca368a4119ba2bac0bd8caf0b222d64202815501fa2d7467d8d93081e317a2c8c43115dd12ce10786c7234e1f4c107893b126a17e42f486c70da21ad43de82450b0a2a7456684250e52136406f857915ae2b7cb4a850b08da15b425b88d902ee0894450889d0b5e207c3da92710b222b92107c93b126a17e436386d1018e1ee435a87bd062e1f5c107955328da262c51489ff2a26090451b8581145e142cb4a856d08da089410f8447096611bc2d79271147252642da8a4525662682259c3e311a6235442f8897121e12cc24c85ad1472511ca378a05081e2912107c0c7062e0c54b2187d7018e0c5c49d8381126a1b4435a87bd0b0a25d44bb897f09ae15fc2bc89811306142cb4a856d08da05dc112821f088e0f8c46b893f041e08ec2fe84b712da2264959890f131a1c54a41493f88de16bc9388985293216d44c692b312d9235e3dc87bd1b22235a49dc93b0d8e031c3a995ed12761d4c36380c7127a1614b27493d862a0c5cb21493b8d8e031c161893b13120c3c530493b818e1b1c2c288128587031c36388130b0a0b0a49ac93f126a013c96f845308aa022c24949358d8e031c02792df1276031c3638934927725ac18b893c926b24d42c28944926b0c5c2c28934927324e44ad8313127524e618a8317127124fe36380c7009e4b7c49f896b0622252a49fc0c70d8e16144a28311127d1d163a2831112c50a6614c899e90274154b30433394860c4418b89b8860326b4199420d87f6517a063d161018d0696b3789c2818f0c040d28a75041a031c409938d160d204e18081a512a629d2180c0c70602069461b820d10264e344dd4813860208340d293a1186d0c06106881324c60c02528c2e117790c061068813281e0c024dec6250c4e1b4a409c20d102626f45288a73160b17543b286ef0c0929ce0278a718d82253e279894e94a306940638b6324a627324dec813041a031c929858312832fd45df83071389204e1068253102624bc409820d25720f8c12981a51282254e9d0820c92832c1461c8bd7046a055430385af0b9230b40d58761124f0764493879090270834129860b060306945c0420d834a031c02787bd041a204c1808a75128229dc5398a6b26262944b4e8a71043e26f2180c813041a0694063804f0f7a4c2461b895306022f349894c1989ee253a5e6d69d21323064285821f0ad92bee9478263006a049257ccafb15f20fa45e64afb87f60f9457d494f8d621be2409c81314e6013c4a081a514ea4c4c106894f2d3a29dc7b3824f0f7a0edc4decc2714e1253e40981a514ea013c4a0931314e629dc3de969d0af226f45384813902608347b381a5186e30cc4a78581183e013c4a99313049e1ef41db8c1998324262613c4f701162fba4a7c813034a30dc027895326265a74b499098902708340d2804f0b0a30c4409894f26263d9c127969d0f7a0edc2be8c231833142c27b808b0ada2fbe1158128902708344a88585034a30c402780c70d861b0412787bd17de204c46e909897df069427b8c30878f1ee43de833728560dfa106c0c7041a26ec1e38b07acd225c24ddd67d17f50f1e2c2949c841b0694063804f2d3a26ec9dd8c3712a6273c53b8c3326260f1c93c824b160e32bc5f18a77070e0832583d69320890f1e0d28c370d8a30646198a77018e2f1c3dc86b507020ea45f18caf02f60834959933523ea30ec1f18bef0f9a1d8c194943d078e309c46995d12b4a30ba106ca7717c605ec6578c33034a30dc3628c1909b217a41068b0729d62fbca4883e3081e2d7461d5491888e087410f9490a9d70fbc07e549194ee1ee43de83dd24be15b484c49bbad0606944dd8c3094e315e4538944f8a1615b29f4c21d088d4aee14382a8897b08940ba41a594da031c0d284bc982f06a41f792ba834b031c9f481a5292a305aa15c22507c1500e23b856896f706ac5bd9454a7d34fa492981a4a7d3302c984c585180d1aae33e86aaa16f022c1544c918d0e564262fc7b91391305e5b2830517792f3e91f92329783527c1fb81a9289d2d865df830917e92bde5e78309176927263d189918cfa1ab24a8c3a91ecd069636a80c72c8a01a4b2d80c72c0606944a848e188ee5a520d2c1a5018e1b54b22930f16ce4ae41f1838104a62d8493188e10c0e08d40aa85af0baa1724b0a87af03b206ac5e0830b139125460638c5e91371b34ad841a5818e1b54034964516c2069444d904d0b025952470caf70616264244dc0c7034a2d842c19602834b2efc18589c4818f5a8c06381a522c21b1c9f48bf11861069636380c7009e5a8c0d28a750d8e1ef464886c7113630c44e686d1182e037c4a892df184a1b443638c170bde1ad43de8bdf0a1615b45f08569043e1094394846d0c0e488c49785c909aa30e461684b70f921d84470489ba2c21b1c98441a58d8e031c60e91610d8e031c53a86c7018e160c61b40c7834a) (ReplayFast.packedGroup 6 0x3f40278c1881fb03f406384b705fa25f225bc06501fa25cc063831723da2a12211d67b05fa0c4c53d40fd81fa01942118765018e216c25b481599961e4a25bc06501fa108c3b2806518d1108e063804f14220f1421182fd05f616145388a0e8847031c50886c1078a013c211858513c2253c5084423818e2844360804f0626108c4a78c588847031c2c283c481fb019406380fd084612dc1898c548f5f161462044b7884601944ed4423818e019407e83c514220bf417d8585141e2c14b3943c5878a27941898c5c878b0bf417d8a1281fb021c03280c70d6a1ef495983c52c261b143d78a3d195e218458b89e518de31fc05d840502aa50ec2f784d901fa49e4221821f081e314421181a903aa205444b87e9096e05f40bd846d18f6312c91d923f0ae103f64f286c518de13642f780c7136e32bc9598b1702aa101405d87b907020ea4625817b01fa314420787a301a61bbc7e74861878a031c42dc2fd14411ebe0328087078a1ebcb0943c58eca4acc07892b900ca103c0638087261e0f8c1e287afa57213cc5d9966c878b0e040348c45162a0ea411a81552a06216c42b881b10c21ebc17e8a0313fa0ab40d4832907891ebe62789e3035202ec0ea476581e2013c53880c70eca0bf40438a1e8ecb03c40438065009e29c463346ab81d6022cb0040f18d5603c42c287651ece013c3d783b7124f022c27b92c3024921763b085bb0356249a3d7c0c705f225445cc4765818e0bf450e46ab8b0a021c6aa420f8b6632a20efc58318e103c603280d6810f019406382ff18d203c40329253010d05ce34382bc81e3019406382ff01af16146324087818e0c5c17f86d52c8a580c2c29655010e160cad585d513b9021e06382ff062e1b54b2285852caa4c3c5b3838125720f8c4f385832b5627742d785d70b921ebc4c94065818e1b1c10780f100ca021c5588ae706260c344c48bf114c1021e03280f1041e031c1888315062e295c5578bf112f50196043925300ca083c49b40878d8e019406380870626287a043c6c701e23424032c06503be1aac128892f009e1b1c0ef80650d5626440638315062203c412880e909ea2fc406b938915e22e24043817302ae2172355c0c7062a03c41078d0683bf01940638317062a03c410786c7009e283c0ef89910ec9019603280c7041e03c418883150d56341a367c5831a011aae5f88b868b23160c688406580ca031c18b831501e2083c507926303bf03c40638315062e59ccaa94065818e0c5418880f1041e013c032925303bd11262dd8d0483bf1b1c35587bd166e25645c58d2308164b7c34c8d21193a107c1cf857d22ee34645ef83b480cb013c36386ab018e0c5c18a80f10f7a554c0328939142a266496f8699081627ac20f839f22ee15f41da8bdf141903c60ef820f01e2494c55f41df8d8e077c0788ac083bf03c4063831712f903c6218820f0d8e03c42c88d8f2572094c1f186cf2566077c22446cf8d8e083c07885911b1e4c3c95c82530da235d42f780c716b21b3c363820f24a6363a367c38107c610c452088130ea63374657844902f6055420794eb19f5164636792530b21217627a90528b231b3c07880c70622083c5d7804f0b211b3e063831701e228820efc4f5278103c60ef80f10d8e083c36792630b0634f2367c6c70da2013c6b885ef0d9e336c3a982608d9f32fc1259279070205ec42e40f18d9e24d449d8bf101e124ee10786c703be355249ac9350d8e077c656493583be083c36386d1126a1d4c49d893d2572094c497840f296624fc0bd89450b062d424a2c39f0b0628b46788d650bde53aa49fc58319ad24f61cf86c70da2031c02787b916ae35c451d8cdb02aa10142f7817b01fa33dc20789c8927724d43a981df041e1b1c36886b5126e24ecad585c919a61094394817b1aba1f245a482351a62287c6a785ef01be4c0a49dc04f0d56031ca59816f1b02418c961960c926f1b1c6aa493583be1b1cb1480c691af1a6465845fd8baa56aa0efc0c70622083c02788d71ece24d42fe86cf12a2077c10592b5091213d42be9443175124d646b8f67009e17f446b820f0d9e254449a80f189ea03c406b493592a2031c1888b9891af031c46b8753062e083c3688935126e498c2c18a18926f4cd41f192b30fa2289c4fd89f1147e17bc3948699140124d6107893525720f8c36380c711ae1d4c5c683170b0656acb29893b126e266a49dc253125e286249bc31713da16bc18b8155126e172451187af82aa08d418b87af03b206ac50d4937946205bc34c871520c524d606383171439235e06383170622083c363804f126e26cc96f930f076e031c18b83110b0615f41809693135d0b0e01d9228841f083c16188d691c715e456f48d78d8e2b0244cc89905a60b148694899a19a0b248bb47d3a3e63e4a161c585041e1b1c6ad40f181e24ad2107c2c31586031c18a820f0586342a107c20f1ece0b0c49a804f0bfa031c18889510b0215ec5d3969317550b0e06383150b0a2a9c161820f009e3d9c2fec3b70b23022c961820a896717446e442c3818e0c54188820f126a1b2c367804f0f7a16141618a57129a15e455542c392a215fc2bc8a5b2d262972107c5f90d8e1b44063820f058612ccb1b966128da49e4221875304962d6452080bb15d633740bd83e3048a58dc2f48b8d195e05544ec80fd1b26)) (q (ReplayFast.packedGroup 6 0x1e326b2c2430877100421d4d2382ce05a49914d2181c64d4268fc7310e5e18aa3c7c7b10f1d347635d84db0dd134461218d1099531cfc6544d1b8baa181268cc7330ea9344ea929231093d0c661218073063234469ba811099f70c7c51e4cf788ee125267ac47728d533c63cf820280fb1ccc2b7407b80fa000403d4ce38c72234437f933299c313a43024cdda29e14dc8994cdb8caa1f1a66bc2a72579015e010932300ae0bd2649c243087530de9ba810e945b57bc5eb4a0b9416335c18f83131839282e5168a0a948329041898c3697d3336c6498bd307ca2fa2649c3f907ce324a66dcbf519c2326a516ca2d062a271266bcbf52be2344a5fdcbfb2aa63492089d38b0225334e6698c9f062e27aa669c31529e52e265c4912d229e152480c4cbf89b652c240cc237081602ec40c4cbd8bb61ea2659c7b90de52f3e5e7923a9953063ca219233186658d2422c7b70ea910de44f884482cb1f649ce843682bf0594002815e992b013436e862f053657d263cc1cf03a6403a63bc0272bb531be31b95e898bf18d491b43cb848e0f2a62cc2ff26b5315e3778b0c955707ec5554393872658fa628c6bf276d310601495e689671dc42594c3b8eda59c261cc73f251130ce32c8cbc944f1044a32488b88aa222a49eca271279309e017954295df277c6ad43a395de0e8c6138d0a87470e8c1d38aa6986355ec23049df93be3552617d56d1aa130b63a7875122a5309e1d08ac2945328a46be4ab3956614f429f901e94e324ec1868a7098332ffc60384d718111a1634284a897df2be45f94baf8e962e9a5d4cbaf175215f452f4beb8b022a9a5efd1db263614fc292905a979b17145d9c8cd10f52eae68083ff16812e9e31c802f0a924cec3914b9d8c7a098a538ca7117352e265c4901f0a8640425c4c5470a8a44ca5c1c4f702492e06074812096d72a9c2bd8d0296cf1f5c9ac86e896c7152c97f4b5d96ba298c2bc8a5c96bb1614b314909921228f25abc57717512cc679b9111052a41c2597ca59170e0e345c14b27abba431a538cb9909ae2e4a369c65109821b4a1f4c3e914e12c5e9bb8909921228d22f9c5f32a592c3631d8990960b0b845684af1972e15ec52c4aef94b22dac5ce4ae5a05240cc298902c95af45542a4901c95a30a54afb4ab5956a15242999194956b460c29a917c92a7173c4a94ab3a26615048084aab807215349a24aa9a0264064808858f202d2a1600b950c8143028406a4a83923200a46594a81805e152497249b38e1626ca53dc679059e02549ee80c094e329c459b4a73a17a0b3c8914a6f859647748624a6b94de29aa538cce307e62fda52bc5b51a710f0653783c114ed28c6b418c0a8b233d942c88a3094870fcc66f4a3fa0b214c48214a3d8fb210f2518ca31155d28d63ec86e8946315fc55443e987d22cbc1f38b02945335e42bd8ad887d30ffc1f48bea81fb521498a80fd15a9289e22a8453092528560a48556941f1d840d585bb0b29283607f85e0940b1944a2d486387de499c431945e8427575410983c89403173c3d049ff8b9a4d724fdc5851a0d1eb62e187ac902b20549e449f18baa1e922b8c4770ae1277e2c28ac0932f0fec1f2899690bb102442e4449889234324eec4f30c0927261d484429383161455b49b988ee510a4dbc57d060d26ce0a4851c935f172c3d049ad935a26bc509839f12f526be1cb8399131526b665789eb074a25d24d4c9a929c20e941c989f69353284c4c5838d13fd269e38a871714610c1e18389ad13bd252e4d3894a860f26bc18583071a35269e4d4831f134d26be62b831f18f1252e4a58a3a935b28341848a349353347c1838c7c927f24fc4d48d25060e32024d4d1e125e924fe49f8a40933f267c706897b061225ca4d3c30b18b1267e5588989060e2a124a9c51f0aad252e4f08309141d24fe8f08a1291c31ef4470889a8f8704fc2a943cf8f8a1f0c3de837f04620f3c3e287c30282512221cc7d90871238e15382a306f9216e8b2885b11c62b9a42dc5850afa3612343c93f10b61a1c471894a90b724fc42d8d8b12a524fe49f8687129615e4555830915011a1e2c2857d0d0d24fe42d89530af624fa4ccc6510905264e4938c9f19ca0fbc59c498d953a0e3c5584985ac9a387a4b5c01f067d258e10f92ce92a7254c575495b8692457a4acd179204e0d348ab495395660c24543494f951629242048ab492972b9c4a58aae929b2144435494b86122a0a4a2c21f17dd24fe63d83091a391a1e3438c76927b4b6c32884929277342468384d719fd24e60d581a919e924de31b90e6926b0fec1f28b0c924f249c59383e91929249e1fd83e51661218634284ac90b7363c690830918fd1a1e6c283091a3113e6050809f046112de009801501ed0bee05096a885f31a1c15f41df815608c2043c23b134d0196063808700ca077c53e82ff1581077e0638065010e13e44e08a7c81fb15e456840f1843a5022043c2f9018e077c17d80871a120be40438d5b01fa494c07842f9896e031c0ef82f9173a13e627c80fc8ecb1b0435844f9809e249a25bc0fd096e216c27c8765018e019402789270b0a26a23b2c76501f9216e07e876501fa4e3406381df05f616462c2859083bf021c03281df18cd1d969c680f083bf019463484b701fa01942c281df18ca13e62ea84f883bf4e340ef44b78d82) (q (ReplayFast.packedGroup 6 0x223c460800325fe14848f688b309aa04dc24a92ff0a42000c45d88a709ca13842a78cf71cc5138645b88af09fe22ec45385ef0bd213846d948b3a5fe1484001854b23da22dc45d88af114e13fc2728e5e826f114c4568003006e11ac2438521026e22cc470854b1dee38f63ef88af119a13fc75f48e18d523b02459c8ad0bde17ac2f685e909aa16bc2aa88b31a5a350c6a688e120aa1822459c5ef0bda17a428785091a8a34ac304889b20a904de456803708d61484243800309aa4cbc2a78e3d11663a4c09b84ff1d7e1aa646686a923d93a4e33f86810b4938f671e8ede9cdf15047084cf7800617bc2f684d50b5e370c29c8d3719ee34a26e1c5ed0bd215546e186051a89370e2f785eb08ee36fe2848d2c89c3041c27048c19b863bb444780030bda17a43a585390b0e22dc3ef88cd1d8e23042438dbe9183000c2f685e91b863bb429c874b0b0e223c45b88af09fe3b9446092ff0a9e38543fa819b2b1239bc03d4dc3911e22b400185ed0bd24cbc70a874b0a82161c45b88af1d264bfa447cdc3111d3b9e2988e3d89fe22c445c91ec893b00b424e888d08c138be9ea8e089b87000c451c6311dcd223e456800309aa3adc4478ddd1cae139445488cf1b860b441638e971c7a54c43be85eb0bd255243cf8e031d5e151c2e244e58bde17a4372810909c9223e45684d52462223c35686b111464ac42f785eb0bd249f461d8d6c91471b542f785e909aa034c07c84e5114601c49a494131c7a0274753803b26c102762f785eb013a19ec251488f8bde17ac2f486710d021a0c7538e3d013a128c4478885114a2334751923701a603e47175237a4ce30ec91b52678bde17ac2f685e91b0611dc6b652378bde17a435786d509bd48c626a9231049a4e24a9a523189aa4d7c06952138c461ab28f9c3530e3d001624d80050a5123b645e88eca3db17b42f495329def17b42f488b72a653a4e290854b09fe3b92456c63f115938be77b84e4915b18f44564dc38bde17b460193f917fd22b68f68e93000617bc2f48eb71c5e370c45188ad09bd370e30e8071115e126c7538e2d1b863ab2717ce931bba3a4c75b80030bd217bc71784e1114601c424d8ea7115222f48f6861f1d6617b42f4874b0b0e14842a085271c0652e47564e2f9d2638ba8f6ce931d663a4c0018eaf0bde17b42f4874b0a72161c45d88a709be3bde3728e569de707140694eef90fa1172749c0031d2618b4773c5ed0bd214f43a5845d2a9e161a24ec5ef0bd61272737c10b1cdd3b4e43e88bd1d753a4e001862d1d2614f42f785e908ba21e445284df0dc239a2764c54d297114a62f585e90a5139fe2988e7e9d2718f47784e7f88c64cf427fc5eb0bda1bf427f4dc38dfa17ac2f68dc29c5f042472b4e198bd617b437e852d1c3256e427f4e198bd617a43c2852d0b8937d605280209b87149c27f4b9781460082456c6e11cad141e2f585ed0a621bf428384648a531e142e24507a67a13fa280c5ed0bd2066c29485890a0222bc45b40039de6000c2838dc28d5322f444440038bde17a473f86a91d26000c70c8199115a1fd4739810b052e01ea5c9c09f014a482a354cdf51b863bcc35488a31c5e1f7c4668ec9246e17bc2f68b9308ee2e5a24dc5ef0bd619dc24d4ebb83361622717c2891d760a847174ebb915a1fd40018e191bea370c013804b29bd39fe8f684e09beb3bcc283c6a911461f7c2838ebb119a121c76448cd8bde17b49e346a9919a3bca283c0031c3217bc2f4850310f2229426f86a91de5127604b849c8a0317ac2f681330a01001603888ca80073bcc0018ebb000a3b4c28388a3119b17bc2f484df0d531b9473945078bde17ac2f68071115e126c24e86170cee003c04b8ef70a0e37d4773854f281900160018ebb2aee000c75d804108a617ac26a8eef0d523bdc002846b0c3e3bcc36d88cd1a724bf42918ee6919b3bbc2f785e90c0a34ec6978d550a464fec2538ee7027e0082459c5ef0bd617b42f48d4d1a5a350c3048477043e15aa002c0031d76153c00294a30bd617a426a86051a99001635480031d76153c77b88b311620012459c5ef0bd2229426f86db1de51c0602684708d533bbc0018ebb0082114c2f585ed0c761a0423585210a9e3b9c09b84ff0df618ac35494a300091aa62f585ed0952350c240873b0ad1001629080051dcd04de2f785eb0bd222c445988a5119a137c35485c4800b17ac2f6850109fe04dc09686fb067e39fa001c5ef0bd617b42f4803f246237d4779863323e6370c73986e509be228c45287df00e222bc43c846100060014909849d1d923b4c22a8059014a008409f813d1dce39fc3808506a46f0a6c7395231805a17bc2f48e7302121384452887928523bca8f9d1ed0bde17a427088a510f2577c77951ed821639ca8f1c7510cdd0abe16883bf05c20aba250c67709414786324804b10ee53b49029456a3bb170420193aaa3b71f5c2375165a6da186c9c85157848e49b2869c24f0d55426621687350f8d35961898d64a0b302bca93505584421342822c04f0ded40b68f18286a0531cec2b74f6587aa51426c5c6c72456362c1784e1f8e0a0cea5bac71316e9383638387030f8d37266a08ca50e2a34fa6c8c4f30ded363e07692189b1703b41604d858652218a6bcc235046e25f26bac237081602ec0ed4d718ede0f822dbc7610b6e) (ReplayFast.packedGroup 6 0x14125dac0df197d2e4e06f93572b592d56ad9812496374b141054ae5849e103c2234ab580960e46319839087e3101c932421387e2084a535c0f51c1a2c6a0efc2bb014e077a4bcc3ab12ef1cd43ad4965956a2b924b0cdc916ea5a2a48ac4072c4523864709691158523861cc83a5151922ee7f8874d1fe922b65538cc3070e3262453d59504612296a0a80be87d7229460683eb17cd229620083e719dd0f061e08a6a914724542b68231027e528244dc6370c6618e48ec488fac423002029c88f00a635242bb8ac280a715d4029488f957234dc2be8d3e90bf2fcc4b28c0a90ab510c6198c38909f0eb43ad478f8e6a0dea29ad3130de50d0601581cd01890cb63c78e5510aa0c24215842f0a6a0af4313842d0576007c1a08e77109e3ad46fb8ddb05aa3f54752844f0ce2067c12b87c51d621bcc3248b290c5e2f845f6832d11e5215672a884f1d6a37ac2148e55109e3ad429a8df71bb60b543e286f317f11e3e72a884f1d6a14d46fb8ddb05aa10bc5de4535909e3ad472a842b085a10bc71d878f05922ee45db8535176a51141948e768a6b215474a842d085e2edc2158bb91c0214d473b8329176914d63dd842b085a10bc2148e211d563ae420b84150a6a1e842ed8bbe90ab10bc2158bb908522eec3dd83e307d61e8c5e4484f9caa10ac2178429109e367471d878f058a0f965dd8bb907ca2ed2427ce950f5b10ac11182290852552420b84151c3633c23c7c19f05c238ea1e0c43107811dc6910803302e11c7e11f8243130d1c3633c86a08bcf31e47b981d11f45168e5a08d410b8234ea289c45d26721c7a198c64906be0a4c33588e7240a212c138800d0661096612c80950fb9143e0828c94899b505c48c41658f9e0c5434c878f02c9131e4bb8979065225d2109c38906521d8c38a8213109e0d62109c85510be084a252c1b7049a17341024495843e49e222cc7330ad106fe2e58604837706fc0dd4453806237d2226c7330eb50c1e98986f68433093c220421184a2182209bc5091a7502b61d58f9680a7160c55d403783821de41ee400389aa000c45688a300a600dc9118221026e0844056937a842304dc02984d52446088c110821f114618142e48037115a179c4b0821104321ef444d85130ad9086636d87c724161cdc252862a826f014c45184d50c0a17242f78d2900a6135445186050b9600dc00185ef1a3204da108c6250902229201bc5ef0bda34ac02988a309aa18142e485ed1a6e014c26a92230442228c302938726be4a7401b88ad000617b422684531166133c90586c5060e086410885ed1a062d0c55d8403279e4fd43d64453a65e23d2226c05309aa228c30285cb0bda352a056c8e11165014e01b8003015a223c05688a7114622b400185ed0bd21354029844d08aa11dc23d84791aee1b6c2a98557098e16bc2e785d1029a36245aa8453094a129c31584590e1a347c3b88d8688b304f4010803308ad114e2f685e904221c4c9058cf30f7a226cb4f8bc0889b1354056848c80a702b445388a3115a179c2f685e909aa1164226848f092a35dc288850f1136132c26884a70b461664110822f00a6156a226c8a70bda17a423b8d44815b229c45188ad0bda17a426a845311761134056847708f635dc288850f08d2008444d84a701de482a056c4530bda17a424a8d770a22143c234854b1136133426884a70159125628988a4889b135445388ad006e228c45d8003089a12523b8c7151975125622985ed0bd212546dd8ee30a0211dc23d84791c2635dc36d855100821dc42d484a7037511362f785ed0bd2121ca358ec51dc613fc45888851172113492c85870c8238a43a79391054a3a3a45dc003115a00dc45d48f58a82384a470c52108d6010429c8e6f0b3215042938e0e9183010423548bb8a721504775932f1c2506ee0dd8020916714f429c85271d5e166475648a9802a55f2453c5ef0bd234ba452c89b09961344252822b205218aa263c227098e16b2451c5ef0bd617b42f484d5114622946c18d6d24ce15ac2b4822b0f7a1342452c8a711461354911821f0ad611dc2f788a49147228c453c5eb0bda350a451c5ef09aa1dd44518477114b17ac69648a391462294304854b091922962f785eb043e08842b787bd09a234b2451c5ef0bd6488c10f82210ade01f43de84d11ac235bc2c18ac8911f14f475947758bd217ac6a644cd899613343dc94248ee316942d387b928591c4e0e093b28db71dc43ba862a89cb03ac26844e18c7239fa09bcd350e2634ca01bc003006e228c36d86310bde17a43a584df1152229445588bd11ea23bc332866f0c260a2434d8787257a47b42a085390a423abc70186df1d2d033601d80cc807b14e47574037911e230409b92ff0006148401b854b23da22dc45784ff1c36379a01bc0030a4200f44568487006e114c2f785eb09aa47b445b88b90fbe38f448688cd0a9e377c70394dd1cf2052438584e11b7e1392270c89b0996134405280ad81e6008201ec52108a622b400184d523da22dc45784ff007a15546f38e3d0082138474988a708f611e4315877124e2169409d80ad0041229e272927d0b4a169c3db82250ad900f6001852123da22dc3ef88cd115a13542a7803d1b86377a01ec453007a125427085110a1e1424272847b11362e4c01044e58bde17b42f486051ad513863029266826f)))) (q (q (ReplayFast.packedGroup 6 0xd424486f9090e24fc4cf85850b06252c9c380cf03b6139a4f2c913184a29d24f1c1890ada14344898a750b06282a4dad62d0eb92666549838315611b86b16875d091258b404682a30dc24a7437c8aee8dc31d74844929d0df21b8465789990ea62b0c5c6838717c526664cc8c3918f60c2c51b4999995e27a41858a87070e312a046c03501191b868448751290e1d3c37091d292272fec5209553298d22ae45590350a7a40fa455c53f0a82469244ecb5d175121d65cc968914b119d6399873f076d023602c808c8bff007c00b93ae89cf2e6c6568d5b01162b0450f80cf073e45ec0848fbe89c745f4293918289bf323454e8397199112e6824853920850c9634583dc86471174324953e818f0c8c06384b913321b7424486f918fe0c945cd86330dba31fc33788ef10fe117429e85370a4a148428192a911560164244848701160a9c271961105be139c26f85810ae6262456f84d908ee2b3226fcd550bf2137c3ad84b10abf1954399848289cf50fc94e893e89c74bb47ff90af155642ca192c323018e266436e87510e9649d4153863318fe42346a7961111de0b8443f90d52bd20c947e544b99332122427184b90e9642aa25cc4e313320c8c36e80c70c66122437c8c7f0c9219a425c858315810ac616482b089c7031c4cc83230dba31fc319866f097214f429b853f0a42239c90288950912473c85590570c9205b48d782d3056243b419289b51fd912e6477887f1332031c1b0c63308b90c8e22a8059006a00844cc80c70c6631fc24483232152192425c866b11ce23bc902887f06c2028c87582e1000e118c29e91d489731d2c8ea43618c6657a47f543239332031c3198c7f0dca0c8c25c866f11de21fcaf483611f1d12e63a590b886c3117428185250a6e3ff48568aab21610c8e4cc86e508aa016401a8021018e18cc63f86490cd223bc43f95e90646028c22e961108c21484170802f02e2401a191c6330c9219a4477887f006a1174281852102e23dfa063c99909121be463f8487064646fc37280c721ca0c947ef81091736022c50f40c7890e0c8c85082e1133212248df86e50df231fc22a803506c23f7c08482c7018e2ddc04589e286c3115402c80350042121c24486f90fd62ddc15391810ea21d7464043239332122437c8c7f090e016422a86dd06460b5416483611f3200d4b1680210eba433c3f58bb10116556a1b0c487064a58b47df87510eba356a192c05908aa00c45cb42b185c219e4ae1800b05610c8e4cc8c7f0dba18bc5e186490cd223ac47b88e7112a122437c848700b211b422a80350042023c063832308a6028c90b83612a420c945324361a372244c87143238dba18bc324866911d623dc473889506463f6c6a190e3015e49148dc4323811e1b7431786490cd223ac47b9521064602bc0538fd913ca157a191c6dd0c5e192433488eb11ee5484478884911de22ac3fe88e7240a0c8ca8f432585c20ac2191c0030cea19cc33c8f991c72042434f84e30182139c1918325018612e400085ff0806228444e827110e61ed41b08874978718bc244848700b2115484e803500422f0c33788eb11ee548484d80af20d219e4a8f4bc38e96428a532c03100b211542298021014643824f0c04f04c9266602c8455006a278499182f52436266468c806493c31224636845500b200d401086f913c2029c05189e514ca276c18b8bbc94cb0c2c17f89c293cb022c093824f131d27862448c6d214e2f6437c8a65062e26c450882a7253a25cc4f085850eba2792532c6f900d2523c153929d14ca2f0c2c2875d178d031e99180c705e931b622a8059006a00842448bd91caa31b42448c7d08aa016401a80210df2398c17e81091fe20b247cd80a72c5a319c737ce5f05e9398e24486f9143d31f68e882d51fd131b637c80a30fd6029404f89b114220a9c94e8e63143e0bf463e84d91cbe482c6364e63a3a20b248744e5fa472019272ac4890df2302271ecca1076d38ee169924298ff0a2493a4c7b98f631fc2bd8a869beb1a0c6fa4e299a0e15e46814e2184420bd2707d5d301a1380601784609477469c51d4d4f8cd219243a5908c984f18cc3249604920b019437b4609aba603520edd29d1a7a51e45a48ac11a1208d43ea81db0b5e18120edcd1b1aba4a74684891b10d6243c43888671036100c30485c91a9e06aca2a890503b2076c16a8c268c1318247e2918904a2157a6e5c7bd0ded0ace1df8dcb056537d6ab882bd014e0bd2028c0510fb937ae36289989bb721143d14dc9a28214f48944dc381d20bd2650c7330ad91d9e11d85b508dd16563b3859486631bfc1a3833082bf4d040af4a6f87c63e4c6508a6e9b7f1cfcb334db3ab0a577a6c4d4ef25b9139623b84ed09c9361e8aa8fb3059e431a423c6492a7920ce41988470645143e012850e8b3f1a242cf84ae9b074164a0d84aa897f02a425f84aa9aef166428e4d6f84ea0bd2089c24307fe02ec0894d6d82f64cdc1c9488391064ada462c38d061224222cac23b0b6a476c46285949a870b84aee4d358a86578a58cc42b08522c6267bc04b020a439a679c5f527b533c6290816f171132fe18f84db162d325631e86b098f3063c39f923b06fe09d41dd45678ace120a5f6c24904092bae4c28aea97c310940bd881e979314ec29c901e97772afc5dcd559156d2ede3e781ab0b76) (ReplayFast.packedGroup 6 0x331e1c38cc6a3f7185c90851ed86d20eda0afc02f02bd117e0178163257e117a8f0c1070999477e3908617254d338e1a68ce29af735ec6b15029a052577a374c6bb09ae1f5c9b292850dd11efe1848b168beb08fc55f45f18bea17c43df8755028d47764708d0b154e0e7c64c51dba91a357a6a9d2971576160469b45bb9aa635646a685bb168d354e6a98b4d0b662d128eacac50b662af26a9c5b50b82354a107c20f1961295e123916c8b6316c42df8a568b632d142d88b40a3a7189c30f86ac926b0c2449a51d18c761ab2535c0132a0d15560a685548bef1b442fb842f14d535ee26c84db1af52a1e6058d0b062a356a53fca8714fe16146394a878afe160454351cf885238328e0cc33288546fe2c185811ae50ace37f86350f0e19e4390890b112a212c15951b98c7e4f52870d0e1031215aa8d3c74b08ba469643e887911f61f8c8fc41c183821de4aa283dd015e497c389420f841e32aa34bc86f12061f2c35e84dd23ba514c34b86eaa32b02eca265189a40a1f8ca8c835d29c9460e362917d89d61bda570c4eb245d1e060aa8f728e8f14242b546978d2e1a6418586bd048a03743eb85e9084e21c443488db10124a2c2378111021e4adc1728781004a0a5404a864910521d1c9df4a29902e35d207ec0fd15c228a28bdc0612b8d20662dd8818a2db0c5458b516581760c4c9d150eda156080a057c0af0d1a0afa875c0f3004143a61ff9366a1c751ec09050e18ad2510c39b833c90670b1c41995dca1bf386c867d2390de542ce2e48607043e03fa858c041027e153c0b8466f8dca042c03d87f511e219b6337860d0cd9336e01394de8ca3194466d49e5880e1e4200cc01913c914d600c8534a15f0064a1c44538032114a36dc0190db506ee00c81ba860f006418340578032015a691c0191a4542b600c928ca15700649f24d1f8032347a854c01927cd429e00c95caa1470064a5050a180324b7a84ec0192659426e00c9312a11f00648ef508d80324a92834c0192505415600c91fc923700648fd46b380321aca010c019004118ae00c862a8f2b100c48d93c30f29414e2e695aa9b1f595caad4d838d46360c3428d8e80a3014443b5043805a117a73fc5391cfd2ede2018bb6a0530a448f04a018eda28022b3c6550acd35be3638d6e9a6b18e469a471f848e1c7a67dc24319f5401e15191649fdb1cbc3aa4e0b81463d92001c0031c15396e0018e5a9d53000c7544db1800636c276dc0031db53b660018ed89d13000c7444e438006390a6f1c0031bc53b760018edc9d97000c7654ed580063b527f4c01926453f6e11d931693b308d44ec420d847208327ecc6370d353f3e17090de9cab1f5c72a483f8d7a1f5c95b883f0dd13a6e0018e9a9f8b47fc23747278bda1c9c414480b8fae1aec40593f29def35c420a4d658f9e3592688c0df1a213b9612384d716cd327e1218c9e86330e8418c4a358d76135c51a4495902e21ac21a4377892a0dda76fc23d00e6068a3d5c24d0bae080a3cbc73507611e563cb87ab0f293ae60ab815916393ad620695449d630f741ec868b2b213aae30995969d4b095c3249587104d3a3e0178e8e9d2b2f2480c4e9389ba270a747d55108c539fe29e85272381148e29c85370a46470a2f3c5e7263d39e67e791a9039e40e273bc5ad0b4e1db42f24e63ab7610d272ac24509ba4f4271cc7b90f4937ce21081ab1be5388605d8f729a9f10347cb4c4b8052312a3f0c7b70f4901e63f080788dd3137418b86e89a1f176c2ac4cbf87360e9c6574c9f8d7632fa271c4e30a7a14948ca4c938a7a44aa646c40328b24fd4a3b4c818e26178263fd4c51925076611c81ab03b12f0611b8bc08a0b0c4c05d850498fb1d74657484f8e6a213a63dc637123131b631b82cf0d3a48f448c4c4ba11e01e2612c7b70f45044e189811297f707f42ab4bc7848a13745b34bc38fa22f0a5cbc221172d2f0e06f84db0d760c74331934c97630dc41424ba98496524a410c17b084a2084a2c44418496104c2204b9785824862310c40f27d24bca00cc621003209925bbc225043e08125aec0f524292b7e1d58442959b0eac39a837b043e49ea29ac61b0c4a14d2186c30f061a28222e1c5c3168d2a765cd8b87062a2d922d0c7c70b422902549c7990f8d283650685e4902b0fdc40a4a65849e49ea2cac1a90b292906706851c94772ef45b28305181128de2e0823b271d19f633e867f0f8d28c6710844691bb11f439f88dc811b53e40464813902649324f4cb6506262e1a4f2d2df0c561a0c90c49e3a96629340ad8a92936f1e642ad49b590b60c4444e499f8cfa1a0c9b946e1a86e218437049999462301a4a5cf650f8d24fe0a492328dc31a8c17844df89be26641c68387193d17fe052938289cf143422ac1891941076e60096a1180d033e1109218811b2f6404640c784a2049a046d62d006a122402c808d0546031c37080cf2112076c3ae8a8883b7422400f86f908aa30e42ff93b9027a19548298483033a50dc4cf40cf8dc2023415180c7003e58b401a84890df2016422a89b5019e30e49dc8655090650dc49f89b7133d033e04684890df226d437082a3019e2844489806505ea08849118a3b062653f2067c08d09121be44da8d0f0dc20a8c06389e513c61ef406782f50442488c8b68912819f26d4370808d0546031c00f82892c5a)) (q (ReplayFast.packedGroup 6 0x2596aa48f770c7a099400b86270d0619fc19e83db1f6a0d14263831315151d26aa4804305460a841448491135911ce4cf86c704ea09e431e826500460054aa4804305460a84144849104ce067c16282d108e610cc3a486a5129f297454447498d621a0c7b88efd0332253a239c2d10d8e18f4347849111323f1c7808fbf1eea0b9c34195710c66006435892f524421df427587370e063f2c992896506aa2e9c7e0892b0e9211ca4cfc63d054212444cf827500ae137a4d6cfbd1ea245cc81381050a05267ea97889891770b4c16888ba818f031c16982d11f9122664cf82c505a23e52248d2c500ae0a8470d849125861874ac8889913d63e5c5c790df078a108c4d683a51c3a59e24f5c05701a5124601d80570921137e26f897b062a0c5c4fb838713d525ee4bd83152c9d25ee4bd8317156129c6b3a967e89231aac70740c79f7a0b548bb405780ae031c24892ab2551267e7de82c72199124606384f700ae2ce2093cf2f03324012063c057018e4af457d8c330c364e4424840c780865a1a040ce770bbd015e02b8081018e13dc0938d27066a082c53882d51fa6267c7814a719ebe46cc4cfc29b1539049e02b8081018e13dc19a80f90512022c15082750416010c0938f5f236645dc8d1863303422a0a093c2d51fa63ef436e84de818f03a402b8125018e049c01a82a3011a2e74a35926f14e257ca040c081023a267a040d2c50076022c35586670c11015e16882d3058a099c0cf805719ca43647f58f9d18b6086412782830102589c02d428385420a0ca94861b2419316e16982d11fe213dc62d82a11f9210cc7fa874d0eba31727f5d0d919ca015c27b82d1058a18f435786ad25561a0c9678c5b2c4e0a849748f950866046c9ea90908237046c17f8feaa1b34b1402b8ce509ee2ce6150821925b5046e08d8b389fd731341f98b0e9eff099c0cf823120aa40b2672cce51a4f0a8c93a4ce580ae13dc19a82d105a6267c7f8820b1e0e0a6c54e80e905a6015c4cf812104920b4427b83351e0e082c150804305a60b4419a8fc908663fc414d80f91fbe3394290892b110206843fa807a99cb05bcadb8f7e933f010c133819f0d564dcc49dd26709251aae02792c2866b18f44cf405780ae401c97b86f905a60b140788497257a0a8410c833521b243bc44c86e50866046c59c824925fe1aaca3c893a866b049401d80f1128a015c133819f01460cd491380d48237102c1f98d2725d2339202bd2f70df20b4416980e900ae3fac0638127024a0a8c046946b14e1015e0748267033e00ec98182a325f2046c57d861d009e574c02b937320aa56a40dc8230a607010c24b52f78c7a2bec0458e1b02494a664c882f0a4871edc3ab41e983ea07a41184d178e7e19f25a9cd1708020ffc5a9460d8052012c3064e8f880a1d1268bcd1708162cd263bc53f033631dc7478881001a490a920d241143d140e0cd8503253201ea3f7c7350ea9183603b90e70fde1834a8a52f5a6921ab24f4d2b1062e2b424d5c9e913554bb631d86b0a5cb191c95f528598821d2c942887894bb347c52e44d389a613ea8d2c74b0a7a4694620499f933e1ab296fc36d25194b6eb1e831505fe3152967ca110116316a95fc6332c094ac60258649053600a431992b0a56b18cca9f95e8a56309ac33482fd1d3d049e1278126a553269427b8c5a9d63012c32494f6866b56440518623066a0aea70ec397073e3872692c4f901a1317662e82ff1a490cd6010828703720cd47584b79869e2de2952c4431349260609e802092eb1e143c5912492db2604952897502b625b2952c15702b226524c0c98113de05544ce47f78fee36e25ebd0690f412bde57b8bd695d7007428f498d816200824c2c985131a2baa94bc8bd0b0d4a3e00f90aea51b1c1419e5289837a06e401052858fc619b248dc5d112354a0e1248ba2a4e30f3491f49879fd20bda02dc05f00b608c2385c4d7130d05260a4870b2a2114662a68518a3c300a48f052038c62480a82dd49b030e147a820c34d2b4123462a488d1257e576251fca3f24e2416c2a19040a4e314ac2969048947f28fc82e4689849606d42068200895712b425586890b51473e1d784428be317c48e7517b8be245ea925c5f1281519462f886509c3f17c470f467d8be219f22d0c5f10b4129062f88a40952717c4549494b8be2252a453c5f1114d077e2f881de914717c445147718be21dc2916c5f12b8113e62f884f89c1b17c4706502d8be240b284cc5f12131489e2f895c4a44317c492547058be21c12445c5f1111542362f8936e974717c4a3a41438be2050a5d0c5f1245924a62f8892896af17c497b4a5d8be2423252dc5f1244d1f1e2f89220892b17c43e342318be208c2106c23907f6125410642f38be2383417945738ae6296c5d1857b1741296e2c08b568ae7296c52e857314bd49b668f875883c317c40f09226a4cf018c01d80a32a1e035408f811709da42b499252599f120a8c781524d8e9e4b9265dcd33144213646ab45758afe15d465d4cb5996e15e465a51bd83363b0e31c8ec286bf1bfc1af95a1237a47ca921c7f519b548deac8861d258548c663b929919b520ce17086dd1065260e4c389830af2262a917c013285d486e009828291c7238c93a5217806655e290ac7511079482e16794d49d870d3476151ff8efa1c6a8fec0730185) (q (ReplayFast.packedGroup 6 0x1ea54ed2d9033a3be24d3cf7d05aa417a489c03b2a1d131648984c507120e644d3493b84ca1874027928f05810c4e77c8f79125a3df215cc31300ae03a4211893b05721044afd89f793ee4b0a15cc93b01d2108c4cf842f00ae105415c8a9d007e00ec12e8afb055209e413a82e914ba2a245454afb81d20a8417a8adf80ca3fb48504ab19ede0b547fe4a9d933e09940278dc3054209d454e875d151213145434a9d809e182249dc0e91276108e01a82a30846099249dc0e900ae107c021842f2bf6199c355893b1b852a3e0a192ee951713145618a8305aa522a541d2d91e0129162b1874094733dd416a9030942342e416a8f90933f284431e805704ca00544cf80cf9466397c067927894670a841d7806505e1267e4cf840f2ae114ee29f85410a764712508c0572a9218f421792c304ca005c4d08a331cbe507c90c82270442284492382029467268431e82a12531284620a841f251a35c24d0c63d2a5d1cf639e87390c55260e42d83171466260a371c05707c60c5c36e86e31342291451c823516f5229e50881e3114d16ae36d81bb0b5528bea8580d1032213e2508c497098e124a4fbc61d2b5127d66578a8f0b0a32da1e9c42f05720f4c315823119e606424f4cdf505e126fe00f8190934f27dc18b8cc892db491c2ad4937ab5613ea493c49507c21c143a047d389be1f4c51783171afd1f4e3e983171b0232e23e9c9a713dd137e5ba84df148a0c5c6c947af802a55c226fc71716ea330418b89f4898f11dc27d449187a608c2239c96d062e52cc4f18ab888671e6c24a4423809e0bd21e2c29b257d0cc64c882f4858f029c07b4283858e1d443a791b482c738dc5828e9c82374ccc0b140c78d621da4315405780ae4af4962826124ea18f42484057878a10cc08d82831f2e015c154803501164b3c13284230c7a433c063966d098e0cc21e2c43302360a0c7cb805705520f1401a808b0fa6031c132861d009e249c26f443382360a0c7cb80572586386c02782a9011610cc3798a108867015c14182a9011600ec4df43c588e639ba198c3310eba0f12198c433058f45e43a59174858b1d3431883308507046c02b82a700860b14248863d04ca0054163883905050b1e31e847305ea48ac4c842c580860a9c02b803b2586386c30e804f058a0b1cac845678cfa2a4c35843158ace124a169c2a7092d0b46b139090858f370ca87411b82360b4c221804300ae0ebc153806509221ebc141c2d1062a0a0c54582c721ba24b486b47af8c7a099400a8a311071124602b89e91562124454582d5236624b48d147498c3a189c9d4826485a70b4c06942c580ae0b143d78a830e9224b486e82c923650b4e08d828900ae03e4045949500ca010c9618e1b1b861874ac882c50f5e2a0c49b8748858b0b14169906d21de3ccc49690e495073d7c1648f2e926f012c30689371f9d1d2686b82c92345046e02b811b0e9200d415382650c3a18f402780d30fa6031c26f8a71124f0bd4857822b014e4e4c160474982360a2402b82a914e22a0c021805705be2a744f484911562249c3a48a8a95633d7c16a8f02924f249c30680251f992a7601d927695072a0c5384a8b9fa624b47e642d1858a0b447c18f9b1dfa24b47cc4a838c7a015c541925d25312a0e217863d04ca005c00a80570d0655c497a86ad0d621bbc9159221044e4b7c97949278096183403b8fc32341046e08d926f124e4b6a4f4c2d305a2253e7838ff11f1e3f7c496c9e905fe4ac2493c0571133370c093d16100c9046e02b808b01f218f470d8265024a589c00b84f723a61ab419a86830cfe0f7c19f811b05060c5434195490086049cafc4313a4820c4c18b8d088f5f419c164909689233e2416a909688670e943d74315a0ce0b1c7c442839e5e0b1c7814127833640ec8028b052069046e1ec811b062a249a02bc0570506049c2199335134910ce09382830922015c21987d304be098400a803f0c3a0b04344933f125910ce9c281278506015c1508f9714e212441508127018e1f4c1418f9700ae09d417484de824f253c31e828305423e5c151849100ae10ccaa48265058e0b4400a88391132049c211494f8c7a0a8c141849104ce067c13c847300321884363894f269241a427587a519e6176c97f9568929f124414182790c7a11cc74580188c4318f423991d3003111ce11382212a920802141c49100ae11cc31089b1254a4e143e986f30506006c17c462188e6124402b894f0c4227ae36389ada70a1bca310c2990c42110a4cfc63d295518869c287d3133e0ccc12f82610026005430d861d2a3a188416049a98c360a124cfce8f04be09843a280130c360a1456f88130e2a3f5c16a91b6929f11cc02b892d267e11cc9c246578cae2ec2239c2a1088611cc02b8a709177397c37944738542110c24884730fa60ba413a82a1018e015c26f474985aa04147af44df8de6137a263c2d105a622ec7fa8351195d11ce150844300ae11cc538443380ae1244aa4863d04ca005441c82a1113210cc13392591eee06642114433858a0b442198b791ee111ce31e8265002e5524151805704ce067c13c8275133e1b1c2398749129e0b1c26386b114ba26a4189896581762cca263c6270d0619fc19e81271e5e0f6c8648105098d253e363827504f2552431e849100ae099c0cf92591eee06644b2894f0d61) (ReplayFast.packedGroup 6 0xa1496292c3292a186c30e861f009e49f43a2840d019207fc3598741092a1dec2d3888b09251d16076805700763d8c21480872586186c30e9591009e1354a3d8a8514b61f4c0c884930ab615945ef963105fe310c6388b1318e627cc63a45cd947e318c17f96308667007c07b430f8026006c9ff8264861b0924101430196ae40b214cc79d09290a1608f8117046103b696d808781da021c93a40ed81da0c3414286c70de649749aa82212b4649e2142c30d050a0a6403283ab1cbd0a66142830d06664acc02b80ed2836021c9b982f124321d1414c8227044208ac93c8371061e2e840aa879d0eda1da495e825f2bfe005c24b84fb125e0c0428e8a3e86670c341428979010e03b403293730d5e48641108227050a0bc4409830d283610bc02b927906e2125496292bd04c2097c01f849706661034101877b0b9a13ea493c6a50d4e1e6c476c73d092921363db83d106f50c3607688ed26d20c32142c0ed010e098412f861b009e004c14282f0861f21341878311131103b6043927501d904b66a98d3a81db24b4076812d12f20194379892d025a25e44968927041603b40438057102625bc4a7833386660a644cf830f062225ec4c4499f85320ccc426897babfe1d1438a81552c3504b64968927041603b40438057267e04b44a7c40d129d25be207894f84be098400a955e825b0a644a7830f062204b44c4494f85322134096d2bd092647dc3a2825f02aa00fc096493ba86e13ea496c0ed267e23b2186c087061a26aa493c0872589195e12f8261002626a2076c087085e015c34182b90f36249c20795710036007c07691d32a5e57f402784951bea1aac32b8acd0e7e4c3c4da4927810e0ae447686a704c123b60438ba4917f2a1492a48a794a653245bf484d92de0c5c53040ed885e1b1c35380ed1b151aae5ab828481db12545ab873d0509021e04380ed0d564d5492e8221054249e23e9c41d0bc21de49d689268f5f497c87046ab810e4cfc355808701da4d5402b8417082a1c163cf87048ee7151451f4713947e152498647058442089caaa46ab810e03b492e827926aa089c363842f0d5635c499f870521391aae355933f010d1b8664e8cc7155d1aae04380ed24ba09d413c9355044e18f435583e104ca005c745833c8d5719fc3b9862a8c9f33cc39d862a8c1b170458e460985de137e55c84c5aa5634fa177c2ef0b0615fc55f42ef958616046ab40ed85de021c01a80ed04c911ce31382c088472dac68343d388fa196a189c4d919fd0bbe04386c700ae0c4c379863d05de103c3d782648627021c02b8313267e18f434186c7085e1e6c24a8d1f0e7a4d2413283b50026005400b82a92ae209e4173841107a6364427b825487ab0f5420b4313810e0bbe36382b90de50b2655389fb1a150ae631e953081db18f499f40cf8926125c2759324819b1b1c21786a714b9021e04380cf019a010c15c80ed14664c3ca0d94a884d74354164919a81db021c06682b9133e09aca0f875d01d90bb6164900281db334c032921901da131416ac03b01a10ae606780e926e61aacafd426b8086021c06780cd133e0a8487882f1009e1aac9ea897b00ae0bb41778221040643c4669941b092e585c5058159025b09ac16a86e0819f00d415189e105e1033604380cf010e267c096941f1cbe4dcc90c8cd301da03343ae84c4825b021c15082f1009e2b7a043c0570572021c206812d006a0a8c49d412d8572021c5d48057081a27dc1258753133e082c096930f055209dc173842f0e26010c4538056825b0ae402b8087081a27dc105804317524acc125899f054250dc176893b007e080c09687d32c2e125a096ca11025a0b5430691d8825b3f847f9892d1e11021e15c8753133e0b7c02b8043010e04b415480350846099449d822101d218b4207949305860aa41448b8d0d2a137c18982d5211646048cb8649005a118c43b8879240a1f8c3278669230a122484443139f0e3efc7e38fc90c921b74b07412d85720a8c1748313010e04b43ae82c3010e0ae43a9899f0e2504b623982d505720a8c174831304f2021c3a9899f085e1d740b7852127aa187c161804300ae2e34969954b0c121a548c08f57232e04b409f915d0e8224ac8c986ff0aba53fa239c0870eba11ca389cb8d151511ce15c82a305d20c4c161808700861d4c4cf828908e51826969801f129511ce5c686951f7e3f1c7808fc90dba4a12189c20b00761822043c2b900ae10bc1d7806505420bd4076894b1b8658b43a9899f0512021c16a805700ca0bd40768f650586010c21783130dc211cc2ab84930ca2158c94946e3885e194494946e19562269c78a892d208d0c4e16a806505ea03b4a1b804305be015c0a6803f25a64f540b7813f1276186c30f8521081e1d042ae8553092e16bc37084fb0e2617e4189860d0e962b0c371858711da19b2306d0b9239624b47b64313a40e42d47b481050c19021e144899f05721d4c02b962d05420ebc0328dc3085e0bd4076894b010e3d94161804304d611cc2ab84931c1a1944522426b86262ac2043c05705860b7c0a6803f25a64f54aa5816f027e24ec30d861f081e1d042ae85210c5a010c24b84d5129e213436e826b0cda2d646c98caf11de021c45f8586909b48047f98f051f723fbc620933d109909ae3a586dd142209ac7844a25944a135c5154afb820a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc5e18b92ea929710a44a54b9d8cf231b25c6c4251ad9231635e88c482cb10040b24b8b8d763b92282c3ff0a09278e29089e291bb2374a214b83859e36225bfc29d23c527065bf84d9138234ca5bfc97d0b0a2882189ca090626341a5becb8714b20e5c5be4b7b80ae599229bc0f70461124629b84908a7734ec69484d9143112e629d84b896f338a468544918a7a12425bac5570ab6174428f4aafa35e46742a490388717496c1c543e1846a0f8252fca5f155e32741cd8b8a94bf2dd41cb839514bd2dd654883a116fd1dce82a837a8c5300fc314452f8a5e1dcc8e14ad9873e345254dc399072e2b624d4c9a915851b863708b7515220e0c54d4b75871a0e5c6454b71828a08c21c5caa707162a620dec01f037a508a598cf1f166107769fa81dc96b31acc2b64b5784822a9a5aad1610de51c4e9868713263228fa59ec5f9167929060a18a40967b168c2de85bf16992ce6353909d20d233ca58ad0cf0d4e1a949364b13874a5a42584d593060d09f6133819f04f9193e327849495bf30ec6154a839506421c5fe4adba67e279a569c3d124592b3620f9283082d2ac60c68086953b107c8814a8b9fda1d543db8731213a1e8a542c76d09292a0e1fe83fb161129fe35a86f694e73bdc20f441ba156106a538c19f16ad29be6df8c33290129868e08dbe94bb29b4601857b180d294e5368c030afa302a27bd26f09ee4e124f9c63113e516ae23e847f0b55291611280b120a9229601688a520850f9e1f383ff165928e606480cb147106e61ef81b9251a0f6a51cc42d20aa0084118814506fd28ce00f952c945f2b4c56a85b315b51e5e3cb87548eaf372c3ab4a2b867a57822dcc55b0aae07ac2ce85e08b6316c46a68d3b0b722d1a32dc73b0cb50f4e39d83d2942317845fd85dc9407063c0a349fd885608c21e5c3cb19cd27ee3e381430aad27ce14a8eb088374a2420d49e784c2097c30d921a93c311fc01049dfa31a0dfa4edc41f22450af634582bc93af1a2c24a49d5a2423ce414a9072879f29bc02b8a731f250f1e1e383ce87d70fac66f83f51a1926c62ed855a84fb09f44d849d380ae3ebc16b915089ef13dc0458b54937f575c98249b587f210142038b3c93631a94353906911d926ae353830693532b1455182131531269e85f8fa5059e44c24c1d4f500f525ce319862f2261253e02b92ae927f059c496d0a32bf5222e02b8d8690af015c85d9113059e3e82428ccaf151a161465547d39a7624c4680419d833a0684786477b8e7a0dea055ca9d150501fe055807e8ef3092c93c474583362ae234ac1f9117d13e62ab8bdf1571124629d905c86ef251417e42ed9c1a155a135c93f247503b624881de81af347c3aa40a1a6621d5c39a8286810f032485640698ef2363202bc0a1010e1dec3e9805701ae01a4379962d2471035e02b87d30ef6021c06b86f312e648e206bc0a100ae021c96783af0eb9015e3e9877b010e019402b86f300d1015e03287d30de6035c05080890fa61dec0438057259e24b46c792b3081e222c3a2839f01da0ea41358a39242e0a8c1bb426b80ae3e3442882ed2061035e03287d30de6028404487d30ef6021c96780d7125a363c27c888b0e2a0e7c34a805704d6214691480a3081a0aea17fc6330a7a469a076c08700ae0f8c4968d8f11161d1407682ff06520e4c42b885106ad1f4e9fe80a08ef72f6405044f9ac5a028217ec4f901a9013e3798065009e1dea050c0a105fa253c04387d30de648e4027826112e70ebc53848138086124a3e9c0a105fa1d9603286f285fb0bf49c245f1803626fa2e6d17b09050f860aa885c85fb02844b98429010e015c17e879b0d4e1a943e98065092a1cf440980a112e6253c17e86a50d4e015c3e980650852103c3cd8495010e4acc3cf9183087e010c1328013002a005c25b83152a5a08c40e185a50be2427432a849285fb02844b9808700ae1d94a5b86ef05fa49e415485cd0c7a0874125953107c2107217ec043014225cc21487650dde021c1d48983092a0ebc27994b7129e552431e86b10c4e1d04249856317be155c50c82fd14fe31c24cfd329050d260e33f8c9492f738349774973810e29c44a7c0a1129e49ba4a8c5851a15253e0508e1b17051d9637b90450ec924de111822f02411dee7f6909a8ed31dec24942ff85fe280c17e8c4e85ff0c5c17f89d686230aec15e80150c3a0992076c9d50ed1028604380a101da0c5c17f89da81db287c17e8c6681af320c18b82ff13cd028604380a101ae597c5cd40d7810e0bfc1888b708143021c0769495126e0284043812509ea277c17f80d714f924de63482ff1ab524b6a25831705fe25ca445c9d318891dee5e793248e8b1d143bd481385522d5c2e647d3875e49b23bdcc452896055458a476993fa0bf46244745862e0bfc8c545cd855218f4a74433394b605ac9178332814303b42148087014217344d883a9261e00ec4bc80d301a2092c27c818f13050f862149279043e213424a837507c1173605080ed12a24b12050d58f0076015c05080ed0852034c7a680d10496006c51784970926064623b8936814303b402b8745258a4b0c0279495256600ec21480870142434c24b947b150a22fc27a828503220c5414c84930ab615945ef85cd157258c417f8c4302aa2c4a3a2c0ed049e015c01d84291ec6125c27a84ed022e) (ReplayFast.packedGroup 6 0x4d2a23cc497092611e427d4cc5998a26ca66cc9b909f53316aa2923e937b0cec4de8e1e8cf7096c33d8de493fb27f419e4c898ca218aa0f6c1ed1a492f8e752869c94cf299c1c3839f17c51b6e36d85ac948707f49854389871232241cc838319b10e266448cc5071234521f3c3e714862cca4b2c96517e624c460349659ab224c44b24f0980ae3e826acca1d01762d1a59ec2452329170e59e85c31ab1344e0828d12991332bc64d838f19113c1e7838353068e408a783d03f068a458a053d17b0462029c01040edad1a03b2781c13d24593bf65368c011df3160c605497b802e25ea0d2c057034925964b28a089def00dc2ee4ee5a24a448c3c2911e9d63015c758498b93162a32533ca6914ee0e245334eb1a03a40041678f7293af37dc4eb95a89d5719e4a804ea5a47a1182522c22b14893a561108d2304053a4e3b784149cdf301c5ff84d9138536a630f826499c70d2c1aa902087d70fac8dd4cbf8a22573265ac4611d564afa5e1c79f0ab52e16154802296372afc8ea893095d321441fc82c8953f101c1fc8d0c9523155c2b28722941b383428b48a780d21782285c50b0aad15d66578575114d0e8e657857f0b062a42011c75d257a0e8c0118497153e13d42748a0c953f13cc24b4a0d938629b46058b65181216ac5ff49cfa4a6273c50643a38eba0e8a54bcac112fa136c55b4a63833a2a5a51ecb4101762862506d38701a5273e279964701a50e8e95e8023261e015c24b84f307464444aff8a9715862b043318a5893174b5454c496981763e8a0a0c1410679259e27986ae914f32d465740ab8156272a42ac73d06f921367ac882c903318dc55240f58da203d217bc4f701a503d607a82f68e47155c2ad856314191c7624a86510e8101d601480748c2336a468445ab80e608f45e144f990fa1d2c94b443b8b564bf21cec7230c221c721c2c05718e50a0e34c87cb103109ae02b843a832b08fc51e40238eba008c4cc40ab939e16144b840238046015c3ae8c73158501463888826804709ac3ae8023074632fc214889d114e298c39f8855031e48cc91d86c7247e125442684428047015c639805704d613dc36a875d195e2e1495e825f258a0984aff8493092e008c31680ab08da13542758d57144234cc4b489670482160403980b701be3d540888f531e1e201460d8463032a0544324805084d71d744cc875d00ae3634135875d15dd09ae5c2875d05060e8c65f839d070a2ba454f92bd04be0984aff8013002e186c30f863d0926125c27c8b1b1316338c576826b1d2a4bba58dcb1b09da21542414ce3880e4994a2085af1cde338a141cb850eba3a4c95e92c504c257fc561863d0cc6521c8bf8fc7233240bc76182d7059e456c141896b21a13a56130863d0c3e097c00b92bd0aae2804263851e9d27015caff8a969d1f19246d94e8b89da33d25c2c75d10e9298e5c28a63071229525c2c39f170909ae91d826b067e57f4a8d416580ae49a4435890f080205942fd94828dcf015c34c86e69cdf4af4930825e9cbf03a4b464e29828a0f7a5c8c141067d12e65c88b9a8923124425c4e1d9412136c67f4033806607c40f2924a9c1f34046a083fd194937ce0ad815914952d4e4da8c99163a100c6584b0196a630845fa84031601364e82c84ce98b7089462d498f83ee07ac118459d8ab616742ab489989ee22644c74d8f83e6079c1184d8d98e632ba5b8d00f224a0d3487a414182822dc251fc3d320d11c4e8079117224a234487a45478f8e05c2297c713147e151c29747978f2e0eea5eacbd52992299a6c4c3b72886014a1cac3951b1112a631384a89aef575c3138d769b17406c8a9834d21f9362654683a1193127f60a2814113fa0cea2cec59d0a3d361e91f8552970b32fc1c38b849b034b5c66a4d7fa01a44541a690f29adb2ff485d4d319a521f646884d1f8c7200b438d93392bb133ce34091d0872b0e6c1ca8aa6996f441429f900c98e318742564a17942e32da53dcfa5226229ec85f4a3b98e200bc0168f728fef19e43fb4a17942e287c26c8d30942b4264355498980ae28ea4bfc13d14291c2e4c4870b12fd339602b969699c70e6c55c4cdf92fa2b0426e8abe99bb32b44f684dd195523b621688ec99a746a47f381cd20a1218609393728b3f21842cf84949993174c1044cc7a8363f545ae4cb7943a34bc26d8d54993b30247498c0699174ae4641c05713312cbe892900f0a92445a1c5c38b165d31fe69d8a1909ba34f263accdd0a7a14e48964bc997923a542a0914e918b318c69e8d01199a231455c4c73985a44443a5911498e33e94015901098db186c9094c31805a30c2633c7bd06fd31760968d531a8a15dc55f4c1b8c66559c23149c59836271426c8c0e98b7087c100433589ee0cd21afc35306bd1a5e1ff916485670d2c159466f853619ba18fc31f0d2d202e26b880a974308e45d04c4f83f258aa462c23f1189235e46b8bd09893015ca034af980ae4a8a541c3e715f126d64da8a82988b195490f40cd8d4a0332468c02f11a1310e2a48ce297fb00b49054bfb80ae56ba594c05716510b6602b82d88643015c1904bcf89b64d92257c5990a961874257801f0c3e14724b5c3cd0c3e18744b582c097630224041802094e3099c5384ba78c5e3a925d2c23718fd208611a88208a2718e428944cd805213325d0c5eb1be5)) (q (ReplayFast.packedGroup 6 0x53643274b7b99264a3259bc34d21ed28be8408ff7069a41ba4b3d01921f60d348a74307860e125c2758493296e4e1431e82a10d620994009848316f60ed24a0c19b145d169e02b894083db034c01c81ec860f564c9c2830712ce1bbc30485a709250c1e31e83068b4f0ea421495930c7a4f5435885570cfe2cda255c4ab0b4d2f4e33e8c888a57150c29591489763474cab24b2583c605aa371c6e305e92c7e3de8dbf06fe062c6f549959bd61bda1f6c3ed19dd136658f8b2509b226525c8c71518192dee7c78dbe92a7254c8a74b3d8f3e051259bc67d0ac61c720dcd1d303712a4627996528b372a442ad859b0aad2c8e5bd8b6496430a5483c4ad39dfe0a547c24acf956e2b045538c9f12f9229e8ab8bea8833229c20c4acb8bd217b42f78d6a955b1ef490c4aa1807205c2542ca71050d261637289848f1b1f243c64a49a4665a9a51fcf5d051a4252086c24326ea043251cc34f195d166e2f0859b0e3928b664c91571955145628a8bb08a63450c298914e944b32ac65285bd196127d678781b283c308a40f049ef80ae2cf2158c28f05610a4e1498f9a88a746ac22942b3859a0aca366c40d27ad120636684809393174465f49ab88522a12135c7cf04d5265e207951a862b092451c418d831a0c520f0c21d03c125663dc8ad28cf726ac37c43c580520f122c8d5690551146e2c8946d0a3619ea2c8d43f0b221aec4ac91bf159e15fc565467bab3e19ec5124959958e358c2c28d6692a744b480c88d121f51dde35d8c6a8ee308941158a3e8cf713746bd465ba022402c7fb90012026406c22586390cf6577a0b3c16902ce00822cac33d1c520cea0e8c1d119a51326264840507f62fda264cb0307f22cda263d62517f10f9e1f38bee89832fcca3e8c08895b1dc48994479844a15aa1f4ca0b183a303c5fa86bb0cb50b766c980f4828b55240a241b9892e124c27d84c108ee1c720a2d3850d5e05142148c6d23a618f402193fd132254bc83489c90372110c15089e9257211e211bc0572d31051634784c700860b7411b82dd0c7a1ab41328017002631b4a9793fd0086131c8e983e9085a051433e873f1f310fa654483b5067a25643bb92f117d22a0c38b8f94828b095431e86ad2a5e264402180d323a61abc1f482a105e22e3c0a2877716e22acc5f44145998a051498285e716810fa62568c3901f90b76636863d0d5e39e44288c6d0c7a1abc73c86ad04ca005ca978043098e474c16e8a89076a0cf44ac877725e2265c54183e91326155c2ad84fd0b9e16145568aa10b2a292216ec4c718da18f43578e790d5a54bc8e982dd0542423c5c78f8f0eee36fc5918b7085bb18f43578265002e54bc02191d305ba4ba419f923b095a0de44a987e0895b09d45c7834e85bb10b431e86ad04ca005c02191d31a2e167211bc3d715660f5c5908bd313de32e464d8a3d046e1f641ff82dc87af015c51642eb81762f420a2c36d06d610b42ef8a931f1e0bac6629545067e2e4400f81451cee132425642eb885a0bac1eb8b9085d70bacb4646238776008a263ce1b2a92188a23cccdd092e124c23c84c70e81188e0e291d30d5e08247878cc90bb618f413280430d5a54bc00b862327be147419f933500322e3c389d30517d21c4a1d1c3a313e93e6e3a692029f2703745c6434f869e3e4a783cf0712b13e66249849709d2120a7cbd103222a0d2c8794f95ab6e40ca1a7cf95203e0d3c8924f9586a20d4c8074f93a20644541aa900c8ad328142b44e1d9c3a34227c8c859072511262248b32836706cc0584f8f885a0db433e4f8989d252b2640cc8108313e1e14a8ff69f0746341014e79a0d227c20e8c1d11cf13df624294429ef7483c7d744d3890a134a7bcd1210e9644926cac6331b29324e21583388ee3149c649473d8ee208022c8d43f0e7a1642229d50508a53dd629e832c854b0a9493a4f519ea2341a795c5530f86147a484d2a11e751c2e2bb8d028a3715fc2c1870a83a7146c29141d183a2074c7bd47c38f86156a39ec71f12110cde39e83372c824bca5bac28f05363caa4fdc9fb16e93dc691f85588e0f1c1c3274f6fa5260bd27b6cf39224241cc14a8e8e87b70f6c9824f5f8ab63d6e2a9813f25a53d66290816f11552b9e57384968ddb1bb4911452da25644cc296912c9eaf506c82c8b5c8c4b189494d905a925b589c49690909eab495409cd58d027204ec1424f53a00a40d481d8f11160a3fe27a8cc6506123552799c2a125213cbe01f94049d1f448479c91171d1e41ca78fd54b25a604e41bf4f159e1a3cec79a88d11e913c3e11382210401130e24b84c30925318635d8c60925b059c0b4892c9d4b30cc2494cdd99ba125a674d11f21263d6c8cf90db160a46c25bccfe9243102a6054952c96470fa49788b790af22c8c6744e7f969e05c482a813d06fd3796328848299bb1b4c2494ae789d255a2385c70b1596136c5734a3381de43aa369c67d0da612524cbccdd07d2264c26e89971411196eadd89088be717ccaa344818902196a28bc51725de28ccb174d15abb218e4a344b519b7e33149194b4f802a534a59ac243121128fe05886b2931b11ec26184bb13191c26a2280850e1251ca4cecb51166a267464f8b4e8e0f1ee451f4525803a547228dce0d0a35148e291852487b755144d983da8a4b39fc8e2852523ad0f6e1ed83d90e0e) (q (ReplayFast.packedGroup 6 0x214238fc1250e0713d430446d395661f4a32ac5630caa1c0c3a0451b8a3629ea315ce9f0cd518969b38c988c1b0a8496245ff944e3bda2f9c7b90f450c9602b8af683bf5a3419281de8bb3406c7c38f0c8943025c25045cd80760bf22c7d11d223e445c2c791188b732d8460e45a586720cec00b8da88b3f3da41478f288a6f226c28dc51b239218d48e3451b8c5e18c48e543919e7241cc02591171e720e44890450ba2a23da414690b4896f18d4350923d246911fe658860d1955106641c8a7287df16d462443c7980e2ef46048aff18162f745f38c050d7a1f5c39483ef16dd0dbe5418be507de2bf21b6c5630da50d5e31c87e6866718445f940ed8c3e18740768a2a860318c4ac542c7988e33041848ca284ab1b5c9cc414b8456052c51941c3a23e453c8a690fb05664302053c1c303a6029c1638cb30f461e842a681fd0baa074c5aa8797076a09549179183085a48cc99f86f30666022449e41c383a6029c4cb842914020b1c95988a9245e32cc3d1843f060225fca228f0303860dac36286c70a6d0c060e986f9014e074c65987a3058e1e8421f84eb08521bcc99f85a52bfd029e2cf81d3058e029c180841f16aa0ed43cb847f0df213cc19383e3029a0e040d282c910a21c7c1ab894d08690c0616380a712fe167c0e98b55060210fca7d89592af2142c1db91ed06da0dac24a86c10d8a1b1c25b966b078e1072180c1fd081a361a053c1d30df20b1c2cf830109e613ac1b787c30aa6074c5aa83b50832107c0b481e303de029c2449632814f529c659842d0926146c2b280a72bc110660e9830119660b1c2cf84f309d60dbc7af93830d4657821b7c54d03fa10643518c808603074c37c859f087e182c21481d316aa0b1c36a84eb06de1bcc99f8f8d00ca16942a981470a120a9c7af8999092647d42b281df15f20c04445874b23b6355a2d2c54d03fa429c12e833286df074c5aa83b724ea124c37985a506de2c7a2cfc59f0b5b074c37c459f8b5a1e5c2cf85530b72497c4278149051213cc16382a71ebe11fc0d2899910a217cc16445b983a62d542d683b50f2e167c27582c703a632cca538553054e3d7c150803f1b7e0dfc28d91ef0bfe41522d6c59f0f860b1c99a92d28b4b169499f8a608b3f0b1c2a685ad12fe167c3cb85b922c21fbc5bd45b9876a153491994fb09d60a9c24993d52a96186c0f281f10b9916b62d68797058e153427581d316aa529c1da82a727aa0a84249861b149116b6163854d0b3f074c21484eb09e64cd42238cb3294e1784454821d0b3e16b2285c13d07520ce420692d288ff348c6b743019e8645348968fad173a4302163c1d30df2074c5aa855b058e176c0698a010efa16bc2ab830109e6135436a8381076a0eec2168289294e013c37989290bb228ec361850b0c5625943168fb11f4a32d47d742c78aae156c18085b9058e074c5aa83b5077610b4a5385d9031e00ec0dc42c78ab613cc2dc85e103a62d542ab830109d60ed41dd94a70bb2063ca2191cd08fe0b1c3638c7904ea35bc17892711e1d0b1e1da842d0bc213541c08625131e0b1c0d289990592253c758819b163518961dd8289034a266442882c9054217ce1fc8f791d1d176627582a70a3516e60e985f28603074c2dc83010aae265c91f84f30daa2d542ec82890752013c379933f14761b0c0b9899f10a226645178af911163ac46138b368bb32d544cb84f3267e18945aa81468b73156c0698f4d26690c060e985570ab610a427986d516aa17cc2f0824b23ea4cd491f85b90bb20a241d4804f19661bcc99f8301147605cc1538851133228bc4d48af9184e24222ecd1f50bb22d5499f862599520eda2f9cb550aae13cc28481468bb31bcc93a825f002624f22d2d4a7019e0dfa2cdc29522a5146e249929b019e1894b53451785da166a1e9c6c307a5143600f850d16b10fa6a2187ae860f015c4dd42f3875e26620e9d385054e01720dcc0d303ea349202ec05d092d05060938b8f085e125202ec307270a06e41d7875522c252fc399805d17de050450581d30a2d05069c281b9092601745f784d5060e31d43aa8733108a45841d783ad0d1e0a8437188c480bb5524179851b037223749c287550e661cc4a5f84931fda0ebc1d684d5060e1a3c1c08ab30b4a13a44e785d91f32180c1f48ca5147a01740a08bea8b4b146c55982f3037204b63aa873302590bce46e81b9270a1d5439994bf22c20ebc18385d50bb6173c27d825509860bccaa485568a3706e49c287550e66124c4229161075e0c1c02b8b8f0dc62b9c52e45178922282a0dcc30711ba2cf40a2879b0a2e06e4548860723a60ed411194430e7e18f45e941b98a2e2fdc183838103720ed449d89b90a3506e646e8307270a0ea421481450f3606e228bc8dd060e05143cd83e317ee2cf43478bf909d22a449ae91d30a2e05bc29185f30b4a282c652899d155205545674bf981fa2fde18388dd167a2fba49dc307171e4e141da827512752fbeaa4855a8a371a3c28d4beb9ee63ecc1a68f9e91bb1abc183c8dd060d2a86a858aa091bb237435286a701ad23768c194b71a32124c24187078c7a539a183c3070d4a1a9c24b84f30dde2fbc5f58bf70e0e2374a674bf7aa92156c07e4beb892656f45f54bef892e1bbc249830723061a9c352879911da099400994cf0c9e37925f5c493019e) (ReplayFast.packedGroup 6 0x8dc95584f5046e14840de8037051203e41da82a12372589c49688a92a963c7c6df87b70f7a30941ee8dc316a60aec1e3839085331a2c15f42718baa1ea211bc1bd006e589c4b18237006e00fc132861d054206f44b188a92a9609c415f820b1b86319c1da4271806e552c8dc81bd2c4e0a2453982710efa0a644cc805715f2222c17f89a68533093c4974271aa9646e420e806909ea17847af4237a44e57ec0728166837b06f401b91b905a506f60de80370072045c08f8f5503c208c40649055088e0ed20dec695006d06c63a58d72831b152c235418b9abe1a646ad40d58f72382c9b9403783be386c0c692ab260600dc290818d03be00ec150828901f2045c08f80d50086099430e861f03165644ad480a31b861ee4093839116a606d45d183dd20aa58720c5c61f0a4203e4878818b07222d4c06480f181e2156a0c5c4f7066503c60f486b313f5035626a80370a4206340ef803b05420a241c080f90be61ea42ea8dc30b5e176c02182fb01aa028c97480f107ce0e42078c4f701f2015c2288af706de015c7a9815515fa455c5814037831a4aac01b818d03be00ec150828901e2010c132861d0316032433382bf03620cdc1f583db1c1d06c607c8237155e47940d89121201e41cc79c9125004e27ca0d8c4f701f2015c22881bd15ed062e14484f716a608dc0c58aaf2b2247946e189e3024e403a078c037031a077c01d82a1051217cc6e1804304ca1874ac880f125d206c45f48337156506c64558236831713dc07c8237155e47944f18f53201d00de0c681df00760a84144811725fe00dc3d482650c3e062c1388bed094a06c40da851d0a5e2fa411b42718f5213dc06a8b530fd608dc1998cf0846f03e411b8390831700ec132861f0c3a062c5f691eb036206dc0da851d15ea0c44138852f17d2163a0c5c0f901aa2d4c0518ce91156168a01bc1df031a0a840c584f500760bec14282650c3e4bfc08f81170bca17740e280c90d66415454789fd006e2bd4188871304e313dc07c80570b72114457b91bb037b05647a9418b89ea077c150818d0be6370c01d82650c3a564417d82850c3e047c08b8ddb076a0dcc5a8905503160c5454780a5010106360c681df2b1e0b4a0c6c1bd03be563c2ad81df023e06f40c692c30c3e1874ac7803b054209c4a4995ab0c1109c608f8117083e2b3420b81c501921acc82a8a8f13fa14bca519273046e2aa44a98f1526ba250211bc4f7061106f60c681df2586187c01d81ff23e2107412783a906ee045c4fe80d5014601a427a85e0831b077cac7818d0ab6077cac782d303be4b0c30e82a1031a569c6e195912616187cac7803b022e047c3aa81bd25660ea4ad5840f13560cec5208236837b0ed40de822513bd06f6142836b20aa0324539418d83be563c169879d03be00ec0ff92c30c3e1874ac782a1023e0bf406a8f630fd6028c0de83a90be213dc2768493140a063414c41bd882a29cc1b581bc83bf010c17684f70d5e077c2ad84f705da077c09287990b9e0cd48e98c6d09da155c249836d04e119463c4897522a9140e8a68787229d0bb602182ed2556140c07c828903be148415082ed072224b45a996491bb62ba44cc450385da4aac150833688a3015c27b9606866f13dc0938dc30667015c5f9845118110bb60ef84f705da010c4b642ed808619440ef962705da1eac124830d0bb6258cadf8b810a420a84144838109ee03e4199868917520ea418889bd10a226644d48a2f066e2422199c1252c4e0c343d585db0b5e0f8c26a84f701f20ccc898901d0a063d1a199c12b22ae0cca328c1df05da589c3d580570ca22ea44cc465183be0bb402b81252c4e0c342d787ab07c613541c0851b97e6455c60342ed80860bb228bc6350c5e454a1e3d0f109ee1a1a176c1df05420a24176824f29260ea4127812101ce258c09284f509260f1c28b872312790f1e2ab84930caa049427a925f0ab6082c29084f701f21df42078a0105320c440938a3b0a3621441e38a2f066f2be455a894e85db049427a81df05da107c2ad8557024a1d542e78fed0e661cc428f801d061f13b4b5242ed83be0a8414483b5083e156c1878a3b14021df42ab855b024a258c07c82ed0f7a0dfc938851b13322be417f888a861f13dc0938dc305321cfc34342ed89da124c3ce865105da0a6439f827195d6120a128c64904e1077eb1384f703be4244186924703be09245c0812525fe09443448ba906220c3c27a969c861f015c758894f15661d12128c12509ea589c0ef812525fe0c341248b810b5e13541c086d32c4e0c342d7909107c6049426a84f700ae30044538f5083bf0c3c95592ff03be18f41328013066e04943aa873304a10cde27b92ff03be18f4132801500260c3c15083b50d5e049419b8b5104a10cde41c86832ae2370c19b90a084a313dc276849318da120a0efc30f12c6589c128824f29260ea410592b902421c7cb46874903bd094618792ff05420a2427b80f904a221148b087a31b862d4c7ac83910b73015c2dc4251861e4bfc150828909ee03e41288b531eb20e44184c057024e2fd460e8dc306122efa128c5f31b86182412881210f4603943b582bf079e3bf238fc3cf2d390c3e150871f075a45846e19495024a4bfcb13875509da124c3a0855f061e29ca3a0d1610eaa2dec00e855e846f14bc2d8823712ce)))) (q (q (ReplayFast.packedGroup 6 0x70e02185530a421ea49ea861f028e063c2848565010a0cd40e1899900ae0fb424982a70a9f43d4892834722050fb648a83ec83871ea45ea820f00ae070a1e2c877231221e21dcc1fb0f510d0e01483c4858f3e5c1a18351000d0ace15982230c0e07ec45f42b396320b1c415822d0f8210bc21482b3155615b4a5f8686856739c415983b91ee90ace05983b902c237dc7388e4f1ca638c415995491cd90b1e05983b902c20cb4415842f085237dc58c82c7171e1eec3d2842b085e39c47278e611c62394c2a18789077e0acc67c8a0719fa395462942c7963237dc05983b902c220ac216842901f2153c16383810adf0ecc54442c78f761e9421582c71ce2393c7188e5306961e24a6b42c7865a067c1638e7b1cea38cc58294c1054e369a163c32d0f761e942b782c70f121e2caa48ef48adf067c71b8e9d1d022c14a6082a71b550b1e21784290ade39341a582c68adf067c215842f05c20efc629454f87720cb4415819f1cc237dc72282e101f210b42148ee915a236d493a811d054e3b5c74683b313090ee62a7842d085249d4a5f83b90045153ea5f94d10766088c41a854f0916488a2a7c8350a9e08b43e080fd090e15ba2a7c22d04461f042a785510ada181c0a34835833e099c154482b8f8a55d23fdc29510565462384d37115bd18963128caa8b9b43dc808834d22650f66922809729b50cd60da870907b104ee09d8b24850f55240218bc280bf20d43ae87fb04ce067c3cc8a710baa173402b8127230e2a4c19a873f133e0a1ca65854b00be15aa2e6c8350eba1e7c10c85db11362f6427b8c730c7a54bc2e692f12242479c79c489b906a1d743cf82190bb62f6427b91030c7a31cca9785cd25e120d63fd8267033e1e6453885db17b200dc41a916121322854140947b04161a522e6c42b25d2087411285cd2c4d20d63cf92ab07751fee3fd90b70ff62f6401147fb97b21fec12786948ff71e7c5ec84470d291c36212842117b5135e35d84d714ad0e3e3ec8421071e1ca4a578cfa8cff13a468d84d100a506360c6854b12f5031e33f80c686d30da432b466f83421d4433746698eba566a1fbc2df015d001e02191670e1a3eec70d92c522e2226c144916f0ff63d3c1519101210a015c36e8649184e19a447388eb112a481447b80070562491416f83f68ff7010c8b3870d1f76386c8b8883522dd1c360219167005a1c348af916f11ba3d3c14e87fb2bbe409444081990fea2bec88048dda2de010c8b3802d24ea4ff41518289220245c484288c58dba309a3fdc04322ce55243fd91708e1b010c386962d1cfa4e14455c08b00b91c36386917122de58b47a7883580521fee1e291008e1b010c8b343c58dba18bc02b83c50c262f8a1fbd169015e432a062c095106a1fec47b92dd018a0fdc386489991322692453cb7516b5228e97681d2913b015c5b24861812e489447c93d290733c1c671895b206510de21b8c508fd72ae43f58a9b15b11fae65783a519351f9e2f986f28f5f14344f047ab802e0074a8590ec8ed71daca85833e8ed73e0c104430b977a302418589c280ff56a403f82028a6313dc43083328a5b2ecc231452b8a5a14ac2984749a2263e846b691048e8b490c3d04741956247ba391c09707b51c7e2ad8d3e8e071f0c69f46eda5561a5634a80370f2d022e04580368d2b10b4a5f83b48d1710743bc84168d13180c2ad45258c3e186c29295108a5f497ca51929489a314bc26840a789ee029a333c6f3171d1956887900d1f4244148798917222917d639a942082371bfc098811a8be30ebc58a458f86360e8421e44d189d211dc9f584d08a5f13a423b86ec8a1749d401142bf857e29ca273d39724ea0492240c03f049e49d4273812112c6082c07280e71302142c09f848114de38f2285d275049e428c090448195e21202273c6952555120624095ab1731120601f824f08524aac36f81fd24ea154452d8481022e125a240c03f24a60f7427383ab0901139e01f92ab03fa05ac36f922f0aa20edc2739275024a231c18744b983f63d52091cbd90245078608b81e1050912969b88fe2890348cc44e4473885252540de441986720cec00f847287bb15344074395872a2df21edc02d2ade4f4a1e3c3c70bea341a1e3c24716ad0dde6838abf072e32aa1b9c38d072e321a1b7cbd927290db6919856d155a532a1b5c5c90a1242cc30387b72ca10c561a6960a86131bbc59c406180c23d1217ec48116710bee25c8b6485772b5c898423781ce438a103ce850a15079651f829b051e3c82030c19b203501064548418806f0104aa4803680830184020849680c346e401b4041806e06f415d806105f601040f2824912c656fc9138493007e09942af88a3046d010615d80610492010410342fb8082018415d81bd006e42c442287a324a60bec2a8932f2a462d3c2768c7085f70924103d627040d010615d81bd006e07f4076804085db07f4076c8450f41010602082bb006e078c1248061170206f41d69495108a00fc13289630c3603b4913813f08aa0c3a020c2bb006e07f41248061170206f4a4a8041108a1e84176846b280a05c430e95e12d1a4232176c041127d018615d8249006e00e408b81e101921f1c142802100c246e424942bb837a00dc0b7922f09da46e4249855f007e4b4c132850d046f186c18741bd837a049401b95490e06) (ReplayFast.packedGroup 6 0x1bca0b1c4f7017a37dc02b893f033e099c21784291132058c1548e35023a0b8474386e5178902f610080bd17b20f9205ec42f017a3674111420184022f640e9842f04471f142148666840302f449f819f051e0cb43198d9d040237bc67b8dbc84030cb40cf893f1b5a0a3c46241638852015c21683b3078102f60b1842d085215bc11684f701f2058c49f819f051e0cb471a8dd3005a02f43d688331d2102f66e98095033e0b8402b842b085e10a4740820129f639d415783bf106e313461f87fd07f602f2100ce811ba610ac1118229085e10a46ff8201039a264c5878935161508b6492816307ca015c11687c10ca213cc8e6875b230d0f960cf82671709058e49f832d045e24dc0b18d9f0686074c7244163833e0b841f28162845f0a9ca604163865a067c133842f085208bc44c8dd7054e36ac082816287cb015c215842f08520f9249fce67033e099c2148337085e10a40d249258f761f042148140845f1eec21587c5045e1f04214962d0f5a1054afd86f302810d7e2a4835e8c57012c01486330c9218aa3f9c04b19b61d2c3f984be91570d3437f9235150221dc3a1884b11560eda2ccc5490c724fda25fc29524050d5e017854906ad07d630986648287029c27d40f183ea02942cc8e2d028612fc31380f0902b1e1c5d7479383521e4c9568815124a0964023821a8237009c08d493b854247da03bd5df11021fd443b92050c920a5402595732a323654a528f9300ed24a614a8c26922b0b5c47848f983363ce2478c7870c6a477a32dc74b20f912de32d8617096d058e0b1819e872327541c8435786ae576246ed073064718cc1914721a2a61bfc87e46eb937e2e2232dc6350e424ce4964463fa01e0b34800462d80960a5487342e79e263d2c18a8f6a83db339c6a08d3d03da3002172c6bd05c90b0e27b805f0d5d04be31f90110c5a14f40978c97122104be31e901d0e9618fc808853d05860b9c01d812f12d61bac96290010efa1e14144901903fe10749b083bd2026579443b8879112a1f8c96386990cd904be161863f202214f4316863d203a1d2c8078787073a1c6c1a786150dfa04ba173c63d203a1d2c31f90110a7a18b47b98a3b05ce403c3c382d723f61c6a173c63f202218f480e853d1ee64b2444087ff14760b0c193896b0dd64004758878510622ff45e08db8858718fc808853d0c5a18f480e874b0896186c80586ff29860c04ac1834b068e35fc3be9019201e0b0c7b992c910ee21e444a87e3174e3fdc1508b9f054237ec32b825f13ce0dc400a82df2bba400417382e9131e252c20f42c3a0161bfc6fd803b258a07fcb16860d01160b0c9b0865b1e191bae4b590010c7e404429e862d0c7a40743a5871b0dfa405c91f83bd10623dcc962828905fd04be80b925f02920d747fb87fb2c5a3c32024c0950c6e478422586790396071c01292110d0e246426687cb10ee03ec44a95dd0d7a1bac483821b025e012412c446b895e152c2358015002e35da45fcc1909ee39ba455c35d2081226e2ed85d3136521263ae8c84906b15440b745458a8a4d0a25cc2b309711fe631b92448b1f08fc2c7450d802e143214cc29927351fc63638d908f1713dc4d046878c6e2f8a043c249010d143e3b689ae868310943e487290f690c861679064852f00dc1d8426d84da1f643e78d5c84db34243e58d0c83bf00ac1a081cd001e057202ec50f00ba418c80f9061064221220a1ce2d0b32189c25f851d2b9e050a02ece1b06420a5c1368e17270a077c02e4297a0c209b478b901f20660a5c02b83212092386c7c081050c66226a337c1a112e10c86190850f84da3c5a190d01f20c2015c14d850f1f02386c831862f0dba0c8407c810b0d0e415a190d0610a1e3e0470d90630dba015c19089cd20c2143c7c08e1b20c61b74317829b00ce0c8470b866f20ae121427a904b0c8e53c44c188e703421f7c81994bb006e15ec5d6466fa0c2143c7c080671c36418c36e829b00ae0c8470b866f206600dc5b4450fa0c20a6c02b80b3004a0414287904f012e03043fc87f10f16121403b804d20951e2e02b80670642415c09286e51399143e830850f20c60c84679450f8a1e412c36e81050166019c1908485024a287a190c26d1e2e0c84831901f106a3e0483086f90a1e412c1a1878a9137439c00584cc906b407c190906304da3c5c830883510930d0c82448358642418c830862f04da3c5c80f829b0df2015c27b86d50d0f244c2429009209653c447588f72a110c8680f832104da3c5c14d906086430c8470d8f80864309b478b84f7203e015c08289a300861a1a136d275203e049c02b82a31ffe09b480482f114a109b683082a31ffe192415390330512407c02b883527fa418c31786dd1b8a29d447388f111d6481442488f7248a413c05782df04da0e341904835854e4ff445d901e905700c4b1c478b890a4122343ce1700ce22ac819906103421d443ae8a7700ae407a32cc04d29c652ea328c7c50ded15b62b686510d4e5582328d18309ee074c24b8493170a1644377865929b22ce22b6c4690d4e0992299cdfb0a6639720e8c1d115fd140e57f9281180d0fb6113822104050cd677286510a05070e48981c283db316463141c381a62a8493181fb00862a842a9803901a2029415981ed1c3607e49ea861f258a070c422875d27060a9caa685650925)) (q (ReplayFast.packedGroup 6 0x1d0c1dd80d500ae5a1493a813d03ca13d493f40d581aa079444e827324ea494c11b4273a4ea04f407492c52bf508de27b813d00ae30346048a6d15fe301c18d8bf324fe082c26a8bd1016627620f2c13d13d6339206ac127135a049c0f28ce5017a04f402b8dc324ea30245b2831b17e64acc127820b2556299411b80d50d55079602b8c0a827b015c09e81e504e617e4146ca5d13320ebc22641e583ca015c0938d91180d09ce0f284f700ae2c8a0f2c1e500ae0c2a0f2c13d00ae079457f898925662ea46068c0b17a2322c2068be704262f741d4930f1331081e2c28b4683cb262409e949503ca015c1038c0d04c729b46058bd10b0a0f84603963b1809081e02b8a6d292a302c1278585125e301a0f2c13d00ae29b44c48c01292a3be20efc1c502de06944b0805c834b07140af8ab91be62a320afc15502ae32920a7c6cf1a1504f619984f7034904be53882a8820b25cc873406d80da406a061c537222241c488a91051f4243cc88990bb04ae1924225802d08c21bfc33c882480eb088c657406d825e0172024c0bd1a49003614492750512003402b8075009200b40618105027a0a3c0369385040e1b74964954310ee3aac792884b1e3257fc1308fd51e16229c4b583bd062a3c72036c00d027a01d431980c30092015c0f293ef040e4b2443e887b11f623dc03688a6827b0414061804900ea0034144813d029e4e142cf414f83ca3c9c45392c910f623dc43e88fb11021ffc43b9205005a015c14488f1029e38ec953834b1e260c7418286131e964a7c060861f001602141ae8272827b00340828f270186012403a8289270a081c9648877112a212c6a18f312bfe098412f861d12d60054a9d82e6820b0034453800d05360a3403a8049018604141628ffb00ae0a2409e81e5029e4e1485a414f86aa1e1c25b413d805a4e1485a92c910ee220442587ff1b72549483590a51faa0ef41e683152105030e03a800d0a7a229a03ac00d051201d414d828d257a427a03ac00d051201d414792bd1e4501d614492bd1ec10126024800d051201d414792c51df501d60248289258a3c12024c00d05124b14968400d8512003402492c51f5d0126006828900924e148a8404980922754163800d20fa012c14492bd25960cb4014863705ae4b2443b888110fa21ec90288110ffe23ec47b80c500ea176401f929f0c3e0acc3c38915254e1a7c1a586130c2e19cc87e871b010a04f43e8835d04e6030c083888281871ffcab180c280eb077c0e691fc809302cc0068e651cd20b1c14492bd25960cb49c29151259221dc42595ff0bb201d48618af9009101d6144825f002a098430e95ff0bb200344b582c104c61c846c583bd2c1101260248bfc801b0a2400695ff0bb101b63c392a70d3e185c331871a801b0b1c1448295001a4b147c2400d85660b1c144829116624af4965832d125622043ff87f510ee18cc14a815f13aa4e1483f800d00e601ac761906f00da04cc1709271247e5604832406d8052112c1448259029e0982006c289270a41fc006826100da3b0c03a906f001625ac19084cc80db00a4225828900da22ac12c906f029f25ac832400d8052003c00680bf029e01d20afc92b11021ffc319802906aa073422f815f001e55aa196c53d05650a4614e829120f90b865909144858f3d241448f45257a3cec16285d90a920b1c00b803b15a64fbc7a392c905c221ec30b86fb0dfe1bf447b8f351e820cfc1de88311e5a49c44ea832585ae4a9a170cf45058a1764163803b15a60a2478d92bd1e761524319844b0c92095c964887710fa21ec425891f104e23ec47b8f2d0cee3cf47ea8261077a0c5479a896b13aa0d5448a42c78512097a162c2892bfd0ace7a4859b2101098e8378f35052a43f2084c2a10a4a098a046d4cb24664c92000c001008640d2000c2b31e220004151810908b60234246410982123ddc1598f1100020a8c9624109a076042481e900f0dba0acc7888489206e191c31b8c6f10f21f8c33282b18e960172046c08d201d00068078109207a40ec36e8ff9051e18dc00090051b8a239c44a9205056100068078ff920761924084903d0dba0a3c31b8dc5256a309c47388eb1eee000490288f72b862ca416f86712b210ace084903d201e0d0c81d410ba01e015c27b8109207a302436e903a8213403c16282b32072403c0938057138604240858f771e2200c4a8580d32a1e2de499a81a48567403c02b82c513860acc78881051c363dda162c78b255614c2159c48b206a0acc807902700ae386c7bb802d058a3c44082866e858b1224a7c903b206e0a2432392148567074c3c592ab0a62403a0eec1c5072e05540ee8e62855f1e7c221422f947a3002116c545267a30f2114c6490ff5088e163854e833f44f488591412b36405208ac115022e4c0a0b1c0bd01160aa20b0c6c72c31004604b86770021050622780970fc902f6021819f065a24fc05e81411ca2058c0b08dcf1c9e0acc6fd835f1ce1058e05e8e71065a00b405e81411ca224fc319819f058a0a4c72788ef1c4653ec43f853308c5050611780bd033e24fc324832d085a10a46d18295297a36ca05ec7c5127e02f405982b302c6386c379822f02c2067c147832d0f7610b43e0842f0852050419280f9076a1d0c3158da71b320d346e04163817a1eec3e287c10852058c0a082019c36) (q (ReplayFast.packedGroup 6 0x18e424e8e1b09de14c42b384dc8a6312f406b85d90c721274357877d0a9e3b343cf8e990c7a54bc72082cb0a622bfc0e68e2e89df378c0168edb036314f427c40d78362386c6f1863b097a035c765809709de17d43a58eda8beb17bc2f585ed0bd2161c45b88b900e2243404e84a31c86183c30b91ff2a6113be29085412656000a06bc1b10c761a0406b8cf3120a396a0d8c63b1c3612f42f785e918ae12142fe85f50d0233cc27784eb1b2239a406b81b08bfb121431d85ef0bd617b42f485fd1bbe3b1404b874b0c46161c45b88b900e2243404e84a31c7e185ca98877d0601188e29085412656381a2fec48b0bde17b42fe88cd08e201346dd45fd8c76222444387df117a2244473809d0bfa391c34184ef1cd117f632386310c7617b42f4874b0b0e199429085410daa4caca978df88beb17b42f48ecf1d7a1d2c4668889117a161c2908541265638222eccea9097a17bc759874b0bb213d427481d30eba34ca2ecc5e90bb2074c3ae8d568bb317bc2f484ed159634646b945a1810e396a2cfc0571ba1166e2f685e90e96161caa783608adf1bbc4c844f98bda17a427c456780ae39622a7c5eb0bd234d42a18bcc89df049c02b85ef0bda17a435686b10a9e1db41a18c1109de308a2a7c5ef0bd617a460984ef1855151e2938eac8a8b576492488cc89f313e4aec45338c7a1ab2298c5eb0bd21c22292c1c52a9513762f785e909e613ac60a44cd80ae344a260c5ef0bda1c0225ec0871ce511d630c86bd110a1f8c23a866b250e314225bc8d71959049693a82490249125614492750702008a102c1b5081a081223cc243186d05de236817700f9117e02b90e8825b15ec69b41298252494c09644339a32354a094c43308be2f642188622824b049408ac1150251117e22f8c6288e72ae41cb8ca488bf2f645f8803708b31d7430443bb849242a408e83ba887306945a044339a0210cc0458f66886710cc5b989e7001910ce68080e9049e2f640908f6708e64b1218ec0570d322d9a0c4c7330da24b8423b8b5d03120c7422c442fa8e235f2216c12724322e3a215c7a91d261e8214bc99b167e136c5a440bd817a0a5a078c0bd01e104e605e8138885302f4b2543ef817a151a17ec0bd05f9063605e818c811702f404541e1817a07821f2c0bd0e810c2605e8308806f02f401b41b9817a06e21dfc0bd124d0eee05e873c876702f450641e9817a07a21c6c0bd0e3900ce05e803286e702f46c7435f817a2ce21acc0bd08650d0e05e864e850b02f4142405b817a016a19bc0bd0acd0cce05e917a865b02f470f4321817a19f218ec0bd0b410c6e05e922c85eb02f470642f3817a40b2178c0bd244d0b9e05e8c8e858302f452d42b3817a1f1a148c0bd092908c605e823084ef2f64988426383560fba07bc0bd1c0a03dc2a341bd810e44147d09109037a4442120c349069601720dec6330e4506465538073170d05d606a92c482bf4e144b78af881ab02f41d780d517b206f209ec583125e2d0206ac3af0752035409e89f919aa2a642c28cd104a64dc40698b2b017624bc0af413da56604f4546897d075e2b0406a80871496034c05d840502be17f455f84dd27623ea42d785b5157a051c284819108f205d20afc08702de06947b9413d875e0354043813d144232bc9598b4b01a602ec0aa8f7302de17f46578b4b080a288405d8d5b010e355ca3193b11f5215ec2d78c2f09f6352423b8509097a1d1a09ec13d02bd08de120823d046a28749b8899a82bf0ebc42889ed075e0354043825326e224bc58e80d302de057c710413d875e03542c1813d04a64dc4069892f010e2d0451e816f0f0104f61d483af01aa161404392b301a62d1c6ac840502aa3dcc7d1840f19d651141948f9e81ab08dc536408780ae03540438a6d04c604f41d78237981616142c18c070bfa300209ec0cd010e049c06a82370279098e02b8bd100ae0a446058c0d04ee2f740438213076a2f9c13191f515fd098e13b808705220ed402b8c0d04c6077a148c0cd010e049c06a813d075e08de11b82a11b85033602b827717ba021c1c080d5027a13dc4e1829104ce09e41598bf304860c2c99f80cd17a23034a5a886d10b2525c68c8c028567021c06a805727420bca148c4f7010e035409e8291267e15b497f81d2852304f427b812705e2021c99f8683114509de093813d01aa09d417a822b04ee0dfc193808707520cdc11b805714da2fcc11f8bd1075a302c1c08291181a0ff4a5a871510da214c1ac429185e248846fa933e84ef021c06a8057075a1cfc5294087824e035409e82c10bea021c1738290810f015c5368bdd0582049c06a813d04ee0acc604808715fe52546e1823517e6099c1c6843910da2164a4b844d18050b0606a813d06160b04159430b80ae302c53682e726110c164ff8d04821706940b7810a85cf1fc409e42e184722a9a043c2e707c6035402b808725720bca043c0d5027a08dc1708bf1010d0b8602b82e085cf0f8c02b82b304ee0864170caff17e60fec5e842c5951a0e0c54c4277856603541628ba905c2021e05e8249027a03a406a8057066e09dc5ec8b81010e2972170c2b301aa2fc409e42c786e622b2162c13d05660354160cbf119050ace11b930f0523015c147c999089a2972139c9a9151908de02b84c081ab035428541e5968615f452540d581aa) (ReplayFast.packedGroup 6 0x43dc2e6811a81ef1dbcb4740a9809a0a9c05440d794863092054c0a901ae376c05482ed01af02a406b8c25197a013495980f7076a09d401f8e7e81ef02a406b8cbd007a1ea48dc81f1007e2d3c1f784c301ed035e05481fd26161044959937127aa23a430f9565076a280c1bf40a9a37200f40e9404d8a164acc3cb403d81ae02a401e804d022e0324065811d04924acc3d495a70822079c1b9811513ee4b0c96293730c363dfc1544115823a415405e40d79c360132054d371256600f4026811d03fe176c06580c9022e07a435990551c3602f4612875901f90136021937101ae01342ed81fd015257ecaa481db079e55fc72f40a981ae01340fe85db007a49d408c83ba809b4acc05480d709ee4dc45ec95fb01d2039c0728f5108a2059c02640a997b257ec8f4841101ca039c074896301ae02a4aff93d50c52058c985861b05cd02a69b880eb082213dc95991d3015230ec14392fd0a5604a46008d391a020f2c69d40d781ae0c345ec962681af00f426a92b326e216bc2ed808717b22acc55c819d0fa502760fc83b8809b16042dc403d8492139c5ec81148073226c98240338d023252018c697042a1412002c63308c5000e00292ff000600c400285a1097a14842428ddf0d5237b2018d58f000b12f40188005007a1374002c11f006600c40028029026e04e404e804d007258e204ec031000a047c0148137006604e401c80d71dda05b4b1c8ecc809b12f431c846310fa233c43b807101ae17ac2f4804d0b8a3b443c4809d1d42509c72541398062001408f8029097a0c9406b84bd1c22013470a4005806600c400180d7097a17ac2f48ddd1d6e3abc3c2800511963bcc2e340058006377401981c3097a1f7c2d080d71d6e00c475780051d4e1e1408f85ef0bd617a42608ea30976156c6b18d610a1e35a208fc0330062000c06b84bd023e377475b8eaf1b5e04e4002882b1d4d04e608f803103f5047e25e853d027200cc018811f1b6e05ac0e18e1082d700c42d084bd005e122476085451dd5047e06b84bd023e00bc0268ef1097a00bc0d8411f806604e406b811f0386385208fc4bd0c72047a09cc4bd0c7200c400180d71be237a42a1811f8a52233c77740338066047c09c85a0823f000c5ec8d96806700cc01885a10006035c25e85ed02d6377475b8eaf1c06047c08b87850072395c159805702e20b0492781e1197a0f9461441fb807a12f20b5c1fb02d5013631c804c83f712f429e8029097a310427c887d119e14a4775416b8052035c25e8eed0a8613e47784139823a021c6d24137897a18e400180d71be237a4026c52d0a5100ce0a680310b4217bc2f484910ab613d42768d628063168425e85eb0bda17a40198031026e04e47018541009a04746d7819b02d62b54571850915b905ae2f785eb09e22b242e48ac6809b01340698032827304dc5558032826f00cc01881371c0612e42d04137897a00c42a38ead09fe22bc48586fd01ae3adc62f8e97026e389c7594137806200cc25e83531d063d34078c08b2589013625e80d700623adc01981ff1d2e1e1c0fd8e030a82013407885d726e23082078c5eb0bd230ac2e98c34806300c401985a1097203c4014802f1b3503c625e853d09f2576443e88bd099a366c25e853d005e13e46dd40318b4200cc01880f103f604e40b540f181e212f429e85a10912381c3548e1281e312f429e85a10066047401880d7029a00bc27084f91de23b8c0b68ecf01e2114a019c003097a37740198dc7005e152409b43258a9217b42f48ed3188105b624d888d08c904de27c8dec8067000c0198de7000612f47738dec806715340b684bd0006035c6f88dd90f0e17ac2f484dd1a7235043d38d3a800700cc25e80d71dba000c76c87850a9e010c7544003806612f406b8edd00063aa429e859b1db5000e09b8ed50bde17b42f4846b0a963b2c33b849f112601c445e88f3064a3a6c0b680030a82161c2c4874f03363a2466b8db082db04fc0b641378bda17a409b8ea91c323b6429384ff116222e424e8551000614042c38db10e9e335c744449d826e4bfc754447189a234da09bc02d0a0d013602b8e568067127406b84bd00663adc2428ec71de22334318874b0fbe239cac495168067127425e85ef0bda00cc2548eb309163b146dd804d08e2222444388b5117a224424f8ecf099a04dc29085270a72230477184af1dd504de27f81371dc513362f685e91c2623d475d44a9890a3aca019c49d097a00cc24284891b5e13bc2a085270a72380c7568eaf0952009475385ef099a395a254c4bb116612a476444ef8066121425e849d0e9617b42f48587116e22bc27f81371d5900ce25e849d0e9617b42f480331d4613bc2c388b7115e13fc09b8ebe89df12f429385391d7e2d8c76040338e9618d42f685e9119a191c44487df117a239c2c3866b0a42150429c828909de122c5ec8e031d5e00cc97d44ef8512566224ec4bd0a7a127409bc5ed0bd213bc2748775026e3512277c5ef0bd617b46958d2d0a1234a226ec53d0979127625e802d09c206c477140d7897a386c06b85d909de1274298859f09b914c6277853103a637542f685e90c7a26843568dcd0a7a1d3c34085871bc222dc038809c8a6317bc2f484f509da167c60a449d897a035c2ec8e1b09de127434085330bde17a427584f31a5d127625e80d70bb2))))) (q (q (q (ReplayFast.packedGroup 6 0x12aa023c78b26e501160cd80430146019c1aa834d06a61d2c3188541092e124c26a846d01a2310443b888110fa21e403887f5117a1f8c2c6858b0aba05ac8d28c77250a336c03d92e30efa1f3411d85c127961b549b5800b008a011c30986410c8a190c46c88d3042e06ac22b84a302321abc7f2416b80ce0a6c7d08f9f09263ccc7c240d19f7e3edc7998f8a81470a543f9409fa2c20802036c2f7090a13dc05181d32a1629ac0e2816d09d612240b589130076183413280d1014e186c30f809f090605c419e8765156601b455c819b1e2905c60c7837316a1028e0b684eb090a122427b8b85264a05c400a809f01460bdc9aa808d2996159491d81b906e6156c662417189ee0b520b6c4f7038505ae0b584eb0abe1d520b5c4f714d5058e84e87a082c305541fd80008273006406941378666157a001c003068101de0018076823f000c3c9411d80060e3a08cc00304a9045600193e081fb000c41040f780062e3206bc0032411030e0018be08153000c9f140a580061fb2050c00310450276001821a80cb000c3f4404d8006207a01ec0030f6900e600188e4803f000c4144019803202a401e92b3003e174c2ed803903fa013402b8b8f024e169c58a87e70d4e1a943cc932b068623b428c83c109c50136026801f007207f42ed80a91e5e088a026c0390152552406b804c8073007c2ed85d3003202a401e92b300722e3c032879f23a60d3c652809d0a3a005c90e409d80864c12032c0a90eba00640328411007a4acc01c8b8f0622007c2ed92ff03fe02a495981c515661fac3a44065807200f4054801925662e3c1a78c25009b1d646c640398152013458a801f0bb6174c00c92b325fe00e43f3811901ee1bcca5388bb03d607dc18886c30d8a1a1403282f30b4a030a032c065170a0df401a8a4480cb0a8c3b44039803e176c02692ff01522c5400c879f0f3218f43528e1b243a4ff462d801305522a14476877b00ca00e41a78ca4803f007c00c80a9007a4acc3be81c5013a02843d495a70e8a010c20886f30b4a2e3c5c480a50ab60e22052d105222a403462190f28143006404e80a9009a02843cd921d27fa004c09792ba8143007c31e92c30411027600f80190152013401e92b3013a18f402180a501422e3c093827d0d4a0efc5bb8854814b4f7c20894130411028600f8b89013a18f400c80a92566386c90e93fd2b92004c00b80fd1a1e045419f862710aa02843f580a4822b2e243c787eb0ca903f691f923b06f61dec39c86810229029602680a9051207148829115201a3cdc31c8c76813b007c00c80a9007a4acc3be81c50f524c2cad38745008610443798311171e2e2404e92c30076187c0529105221e44548069111188643cc91f910d2c721bf41169108814b00ec07e923b06f61dcc3f58187014a156408acc3b0a3d03f691f8d0f0fd502765c481c52b921d243f58f7106f5007e00c80a9009a00f495981c5003e2e3caa487a926161d1404e841100864f5412e83110c3e559407e827b00fe2d3c29091dd0e9103f69ea861b03de078c5c782f301872a24061407f93021dca00fd5752a92569a00cc1150152013400c87bd2b4e1b1c3658e39023a007ca0f83c304ea01fc5d88378803f006405481270da21b1c01e92b326e248e45448161142e442a00cc115003e006407e8cb30f4103f608a80a9003e006408e804d162a4dc42b689e904f20d7c07e411d8ede567200fc11501520134a10827526161f8420889e88033045405480190e8a047420880a9022a4acc3be8a89003e07e40219445010e443c88a91051f4243cc01685430dfe31cc68a401fa5662a2408e84110152045401e9371003e04dc30e81392866506c66395a9090a047a09cc4fb142e067c8c7915920560d341eb401f86720cec00f87ab0c4e2e5a09bc1150152010c961811f810e195200cc11d082201344f4827923a61c1431e8018823b02a408a803d0f521f843ac8144822b04749a4811d023e133c08a85db007a4dc43be81c5142e4bfc09b813918da188209cc087226e446c894913f1f520b5c43041378076542c70d89131fd217cc90c411f8ba656d4a0d8d82823b00f408a937102c2176c054811d0f32047c58a86a70d4a0d0c07e411f8eba051208ec03d009a04549b881610bb6174c05492b3038a30943d180f7284232cc19684fb0eb2506c7ab95b513ae121423b85750446015c1e081bc822b1e7c2ed92ff267e04540fb81fd0bb6174c054803d26e213ec2fb875d17be137a08ac79f03fa10441f185af015200f4959937124ae50cc50b80870c4a450480a8353221500e601c8b88815302a408a8e1b02331f9c8c886f2822b045426a80a902321f9c379933f07c6049cad385db01ee0c4409c41158152010c01e85ac81534dc401e8043023a013415084fb286e135408c80a907024acc5c7811f022a1ea42d786d2822b02a402682a70232010c29b811d26e200f415084fb286e4acc5c7811f022a13541c083e308220c4409b81398b5e010c054838125664dc431287d30a364c144458eb1113615242e64137971e2e246318ce71a0234f450c8c01055a518208ac043009a0a2401e92b30efa071401d89132c724b0ca8593df1876187c28e833f260a1c4c78a81ff022a31dc554411f808602a44d8411d85a6013208dc6490789046601e81178086074a08ad0112266) (ReplayFast.packedGroup 6 0x125c01a913d0e96001408c887921f21f8c0f5810920ee003490141efa37207bc24b4011804a18bc00841efac5a44f48a08043221644a431981eb202a37245ec81c31f5200b423188790fc60a4c693907683d719a4885419f8eba067a0f4c84728220012054c1ab017602a20f3c75d03ce05163cf8013028a017c5ec92ff092d079e021875d09ee00840f389050dee442c63986c51975079e0f386fb09ee0064069877d0dde0bd42718087220a44547d08c731a3d079e27b801901a6427432080870daa444488291151f4231cc29e802d18350796523816f02e1078e5a98a9c83c345443a59154837b0b7c91b406d80da124a0dcc1e303de08c20d8caa7158225f45da8ab6831b06d41f5414b925e087c98385d526e200845eb84671ebd03466798b0d0995020614883d1063501260f98048808f18f4276856f0102052c02380d082971d6c383855e81a3008426a84ed0d5e3d9c00c89990d1e007c1e38aef05920ffc9cf8c6122d902065ec8812802702045ec92470dda02040de82c302de02040de924701a2474c63682190f16008416185df2a8a18f42b7833717b21d74010921d0026005c187833f0e7e2a2441c83a281a30b0c97f408180421abc0d8863d13421d5439a87330eba006435686810ade1abc3cc91d3248e13ec0e984d32aba06342ca8227010211a40a54021a4a6045c0dc80210c7a03420dcc02113ba182c1268d91024e31cc3ae879f0baa05bc51c40218eba494c98781bd01a606e40d886070c0a087411092750c7a2684245842d0112020c3568c7318ea1a040588703004106f600c86ae837318f4a9789910d5a1a0419081b90362181c11092190c0a13a401182a9102602369928563011906e601182a90e663e24992881283632cf4357406b80d609620d1c2271d29067602b8b06830f49ec0b58a5482ef092c1024171810e40320b6c26912421ecc1b3416b8512195c006413d8512142a08ec2890a6a4cfc140800c82331bfc1a68a80821b4af493a800d12f24d1a068c4f3161259b2042c08507021de48ee408587021d7203dc38314d101be4dc8dfc80831df436a86af14da1a6400f80870816276a015c56d0de9007e00f81e51496007c1038a4b003e00ac57f806f00822d32037c01f04a604f2015c01f149600ac27985831682346c5a6808515fd00ae0438b33005656ec00f87d514960e9421e886f120621c444f899b09a22cfc06f855d128e25245a4829700de1aec68e938126c656b423c86770cba198423694bb012e510c44388851656224430c828b023901060428583168100ae525801f0b0a494c5a3401f9696007c525857b1a322d0a00fcb4b168e007c279802b09ee266c27993491622037457f860b04a62ccc4ee8a4b047a021c5a6826b01a221a42f1928b008229fc171404195fe0aac1568b2d083e5512015cfed0cf5007e5a58b471496021c5a4807b166610843ec823f00820a241d0858f10da21c44348653105e20244339253133601cc03784e909a233845a185af02fa068c2bb8b410baa17245a686af168a1d8408c801f16220374a3092751e8e0434032802b035e2e0a00fc4cf05ba12641338593053e158436c801e823301cc18c8601042a2c449f6859680df266c5a487d9010e2cfc14b8d1080832d1c9298af316922d2c5a3807b16661f6452589471292021c4cd816b07020eb40ca8b2b10da21c4437817b10b2227c4818041286a0d941b18b430c9a1cac2688b3f052e4d8c5e795ad1a3a344433b81010c5e11d2020cb4b168e292c5a4807b1666021c0b58381032a21c444f886d0ca62bcc1d68b2b02f62c744cd8041047e10844a38949064e0ca41958b2d023205b45a08eb90aee068c5a1806f09a22cfc06f9363179e56b404e809b0cb105b63b7892f0baa346c10e86890f4235c4233952e82332d2c5a38b4900f6266c5a68b530232292c03d8b33047e021c64f8b3f09a233845a185af0aee4f145a085c9168904665a48119169905ae3ae8b4a82331a6457f407b84a601eca498af280f7292c129807b169a24bc5a08eb9163a021c1cd811916864a7426a9253133608dc039931d167e4b0440288010ca6225c76f81772b590466525825300f62d344978577168103460428b43010e13dc30584f313ba266c11982530b5e17245998b4508421f3c2008d650ec24f14434868f0dee54dc35a8727169502160428b4909ee4e844ee899b166616bc2e48d6508022d144358761121e34645a58791163902162688b3f00f62ccc52586bb0d32021c11f8401193e2c5c4cd84d5042216bc2e493c5168901ee57f87cb0d3203440428923120601ec929899a81a3101c58e40858d321f2c04295ab0b5e51545a285c916821c6458e408596be520a03dc0871a3a4c7459f40418daa05340438381075a0ebc5958b33149605ec11f819510da194c42c81a300ce010401b807a808305bc5258b2b02f648bc1c08fed0eaa211468c88c7010a1c945a183670af6099c5a3892f0baa27c47cc821d04421e842338331008101ee52583ad165605ec1d78b33047e05341c08087032a21b432981a3133601bc033886f120621c444f816f11521b541448743169a2d4c03d8119052e034459f411999c213a441a849681a31f649b186bb1a3a2f3cad68bb50c5e2fec71593bd2a2d01ee5a3857b27562d0c2d785bb0e6603fc2849403044a)) (q (ReplayFast.packedGroup 6 0x6c602f8ac500562b040d7c69914d905d609281a50729049602f8ac524c62ae40ba929d09d22adc02f81a514da04944be802b15822b143e58699010e347447f890f24c62ae42db90531579049627a8124834b09340d28aa7035e070427a8a7d036225f20e0c05f0ea6524c8fa82728363017c562802b158206bc2748ab70d7613540d28aa714da2fec47f890f11fa4a2c34c926315721f2c62c92b715460aac75a8d4f157a0ebc4b085b6835f069494e8aa6834b00ac560805f158a29b434c8401034a25f464f81a9956e13a49c341a5849a49420bac7191519051e02f8ac5027b0ff4546406fa83629f202fc13d24a629b40378aa7005604f49b8801f07fe017c4be80bb0cfe06c209ec05f14da00ac560806f154e1f6455f83c7027a25f466f8019003e0ffc9bc869701764ec4438821504c616bc0a3860910362af40ea85090aa904f655f805f158629b40158ac100de2a9c3ec8019003e0ffc9bc887111b615fc55c8147027a2eec0fe87670d1e280455e413d827a139431e8990827b2f6407584ed09ca3a2c23b937b0f7a569c364856908d6123a085c01f02de081a037c02b021629640af813d12fa017c5618ac1010e29b406a8441003e034c05d8175157e202c7d08ab700de262a0bac10b14b200ac06a930e82bf03547b3413d8032007c4be805f1586042c52c802b010e29b406a80d301761d447d0410b821604f4144802b010e4aac95c844719be2afc10f80a309f6017c5618579157619d4970410b827a042c1d5816a821729b409e8289005605d45608ac30cc6057a02fc0190216017c5518ae502162f6434a875c8217017c551876f003e00ac560897d0216008428787a1132e2af42d78aa714da06ac3ec850480bf06bc02f410b805625f402f8aa30032007c5608abf02160f8c2078a6d276216bc10d81ee821700ac66f805f1546006400f876f157e376c3d281fb03a616bc536845f055e2a9a02fc019157e007c11d81a900562b043eb808700be2ae42df810b1bb60f8c54681a5182e3f6c40b84d519be2eec4358bd901d6519c9358aa68217007c55f805f157216fc0158ac114da0fcc9d8897d0382042c00f41c183f62ae4043879f19e1017e0d78abf003e21140e08a6d07e6017c0f587a480bf29b40158ac10b5e017c9d8897c83d707ec3cf8f5b1785070642281af157e007c0158ac11bb61e841f185af03822a9c4bc8a6d276225f4a4a824283830ef42188414835f00840d785d501d906be010850f157a007c9298d79151a2ae400f80871be6218c6c2816f00ba2a641a38979041a2a9a0b1c16f03d500ae0158163035e104c00f84f712fa29b405d80d3151a021c0218fb31f5e07042f88ac30e9a1c5c7d080a71571070652c938515b600320d7ca8d00564cd400f81af080a29b20d7c02b266a13dc00f897d010e29b4069896882c7058c5628a8d005613dc043844325724cd455f8117003e51fc204911f0bca17840d78a5903822b0c4bc811c83831d0c1db941d028d06be0158163266a4ae45628a8d003e10240438abf28fe447c2f084f70886045c8e783a9267e070413941638056058c9d08abe82c72b145368a8d005613dc4be808702c6092c00f80d3017651747d98ab70e2a08dc56141638bf206bc56284f712fa021c5368163003e02eca2e9183156d08de27b821b15c106be62e8d190c11058e015840d154629b42fc83e3158a08dc2d785d1157a06bc0b1932709fa010c508424382d629620b1c763151a23244618865123a0f244f28163158508de015840d04661a2c8dc80a68467010c2ad422daaca1daa0c3d27b02d5058e0159493151a0ca40c3402b805647741ca884f03e100ae10c8abf154e021c934887111b61f6c27b897d0486058c0a38609005608b423784d513822b8423b81fb091908b62d791d5283a1424a518272805708640b18609028e2afc5538087005624c42d7822d0d86569c18480a2845b08640b181470c121bcc27b81fb06be15b435386a503a60f4c1a1802304ee26da015c4f709aa27043628ae127f626e467a802b04fe0bf20b1c219157e2a9c0439161045a1d547f6884515161cc40b183e3213a16bc9b384d50de908b610c8abf154e021c93488711a32354c8b08abb113e21b442c822d0b5e17eca3f91d509661d7442287ef118e029c4e49383153207ec234846709324c04a4b8ae104ce2adc4c384b514f908b643888db154e086455f87db09ee25f4121846f09aa1bc410dc1fb03a61d7210cc0212cd9085e35d80df17f61a5c5629371003d08462e185a2840f06940b842058bce007a0fecac114da2adc55384d7157d07ee97f8469243907de3ae814683e7105c00c841483d318cc0f441f1915a0b1c162404789ee011a0cec307033a2e3c09380570b0a3644a4e41ef8856107a0f5c1a50001079e0f38f0910ae015c887863d27aa05c40e781eb0d5e006400f41eb90ae015c0f541e790ae015c0f386af03d7444436a8057222a18f402b804304c24ff48828289250a3cda0e5c0290c6e53344164193909a546208fc6ff005a112c1a6891702620d5c91a88d102323b0c43b81cb0f92064c425811f062900462278010833f021c8904109a2061d4489040a3a28207bc80a8109257a067c79f81eb054244f4051907683d707bc80a910b0e9e0d4c63e419f83de335c0cf410983de40542a09129005e) (q (ReplayFast.packedGroup 6 0x4a669d84330c1104762398d01023a34fc4bc8ccd0282329208ec02b073e329208bc4db258101f665282131999019e03381fd172a49d4015807d030e494c6808a190742045c26a93870239045e04380a309e613a46988d3c80fb00ac93a8067172a021c03e8d0107423cdc09483b1022e13dc01b81ea822f34ec3ed802b0742021c50c81171a22354c4dc8d28822f045c63f8ae10a7501f693a806700fa3504094c019023b021c0e9407d972a07f403e81ef08b225e408b811c80cf07f45ca802b00e628640338d0100fb29940b54067972a00345ca802b00e6286427b8d3d028e21a4945812905be07f49298d3b00ce021c1338c331a4234a4276894500fa04b20efc1df003d07f60fe8201010e028c2798608840307f427b8a191a7e2e5404384d524ea00ac1d380731e6e1be4023c1fb008d07f626f8b951a7e00ac69e857d1a6e07f42688d2883fb16ac9298a1883e31aec69484e9014507be3be8a19172a021c93a802b00e61abc0f5c88f1e8d061e129818683a710e40b78f0c83833e947d78eff250a3eca036c06d092d06e602b90c11f5a0b2c88f41b7810e3c3479a834d1e9101062e0804081cf092411380e501ce059c101404783a600de01b8047036d00de5ec8037270906de5ec9302836706e491741b18d7a1efa034c069003d06be07881c283530d54805412784822dc204fc20100861ee40d486c719220bdca398019266a049c01d84f703861b5404f825f07d60a240009121224a445c597959b2206183446e41a99c3613dc093809f035201b437c41a983863d345c4962d18e61c7a09cc4f70271069e1fd83f915fd068e2ea80210f41060e3d483351819057e27b815e82ef00a449440e3843e038a0b4c23505c1051e3ec858e82830e1c015413d810e1892092c0870fa5048e319954081eb14f492640c5859a0312075c36d0ad5038e11583e481670b3c3fb408196f60dd404040ada8d647dc16e406f8176287c34c8a2280d30bac4f6405f8316302a02dc4e91a3501064f793cb042a28a446a402b80562b0402f8ac500b6010402f8ac500562b040d780b3024a2afc03482ab00b62a9c043946710d620ec16c8a6c80d3049402d83c7154e2afc0158ac100be2b1404380690362038c12480eb0b5e47542de80b3036e2ae4a33820310de05a4481891b146a02b455b806f162d03ae0718249036201a4092805b078e2a9c55f802b1582021c5c58ab701d602b45b3806f8d7a01ba071c125005625f40d8805b154e2afc560805f158a021c0599467193e0c7c0378ab68167017c562805b027a2a9a056c4d5024501a60158ac100be2b140d7812500b60f1c553802b1582021c0348ab717761aec0a38b1680d302cc092805b078e2a9c55f805f158a00ac560941b14fa39544be8249019603240758a6d08020b6c1358aa310d62e8c487905528de2af4aa2806903fe14ba02dc125157e017c562802b1582021c5368699015a25f40718a7d02ee016c05993f128362ada02dc17714da049455f805f158a00ac56080ad12fa4ed400f824b0d32050455183f50ec64c848ea9441157212cc2d781b7045a2a340718a7d19be1abc10181a302d208c40c1816720aa016c54c80f522d5060e0928abf14da02b44be802b1582017c562814115460fd4a208ab90d321d8c99085af276a007c0718a7d034605dc8ea81b30932129c3748ab682ef29b40928abf00be2b140158ac1015a25f49da801f0d32050455183f50ec64c842d791d5036e038c53e824b1faa4e0c3db87b90382275caff82028283038c53e8a6d024a2afc02f8ac500562b04056897d276a007c0c182b7028216bc2de81770d9a2ae45358166828329b40928abf00be2b140158ac1015a05044be418394da049455f805f158a00ac56080ad12fa4ed400f8eb523aa05061f88a8c81c729b40928abf00be2b140158ac1015a25f49da801f19be1a6404386bd107e31645e382ab15463ad48ea40ad80be2b140158ac114da1a643578125157e021c12780ad292a05040ba801f151a101c891840d154609cc62c875314f902b602f8ac500562b0453686990d5e021c52c8183003e125405680e924ea444c07895fa815b069c0c1801f14b2017c562802b158229b434c8125157e021c53e8a9518b223f447f8aa32516243c0da840d03522adc07193d912660aac54c8eb507be02b48ea875f15862a3438a878c835313b40c1801f034e29b402f8ac500562b0453e8c591546103434c86af2aae46b20d3c24f0281060e127805f158a00ac5608a6d024a2afc0a08175881608ec2e08699063a1ec451b4141824a2afc01584d506de2ee2092c12507024c3c0928381028225dc0f84141a3ba049602f812502ea107c546808700be2b14092801f02ea2a9c9e7886f1206100c929897d00562b043e5816302822adc54b821714d90506043805f158a049400f8175154e4f3c43888671036100c9298d7912fa250c25884d119c22aec2d781a70352172455e8bb703564dfc0c180b901b605020b1c163003d060e9e7887110ce2edc0d5937f174202e40c18140835316bc092801f00be2b140ba8aa70806494c6bc80870f2a4f1438c8abd0b922ae20bad25312fa00ac98e8a9700be2b145608125003e2adc35d80df062e29b2092c175035206c40928aa700562b040439253270e25f426a8b34835300ac56086bb0351) (ReplayFast.packedGroup 6 0x16600b86ae80673e84882802d0165005e9fe8043092600cc8be8033002e011c99286f709122e12019c017008e1b146f5932500b22e1200bc021002e13dc023844d08fa11dc019835f0612241406c8443003232ec45f831302120fe41ff84d8806700cc03680210422179427b80d32b26005c31e92ff0d621a0404584910a4600fc09f408b89ee011c1178fd108862c02036c0332b2611dc23e8021002e18f404f92ff2a62031c358909b0d02552410489f500da548c2ee851529f100ceaa480330042005c27b808b01a617840438204811718f404592752a62022c044809f002e022c24484770066551c4fa80c8811718f4092808b08ee11f431e80c72b26426c0fd806d808e005c5c2806d1e1e0a449aa808c8117005c31e812508ee00cc01085e10b76022c242855a811713dc06981b901b500ce23e80470a1200cc31e81250d621a0436d8225044e01260758b848067121c2ab4017a70a005c02380bf0042121c019875d0f3e15b448284f72306028c63a808a806702fc04480330196012404f82b90ee1012605f808909ee02c402480d28163011c065844d002e00cc05f80890042182405e821d04420ae405880c99b961eba05ec021017e011c065844d002e121c30480c90112016493c841b0462033c7f480bc819f372c28640cb802e02fc02c8994817b0a2427b86d5008e1d5c31e93d5033a107c04280bc81930a8c05fd303002f011c00b938509120aa424280ce802f011c00b84890045005e377801706b20c8464a4017808e113437787b70e761cfc39b8563188a0c2464a868309120aa4075822124f2005caf040bd996e41c48888323220902ce883911125ca4412045c42f070a2712033c4d50042011c06881f6803b2f6424b80670166021c045801d006e135405f80bd126102fe045801d006e02fc05ec5af017902fe045801900ce021c059802b09ee13d46aa819510e2206c6558c0707f2022c01b8043003e05540ec8d4d140205bc559803080cf02cc043808b003a00dc27a84d5003202fc21585af00ce4d9c370884f14bd019e1f180670f4502fe47080b2817b006421540b3803a13d4683802b01661fbc00e84f5059102ce00e8951003a2f6405e875c8117021c00e84f5011602cc1bb801d070247742268b6a8167022c00e84f506ee00ac045839716260e042bd844d194d022e045801d09ea02cc1f189b507d6038c05f80cb01920a1454f8140817f092427a8bd912c657ec168892d25ce0bc407285ff007e2602059c01d006e010c5ec80f901ce444c8828f3703c6440c0148637038a092408e841702ca04847d083bd110203a405987ff217602fc05780972211039e00e80ff026e105c0da80f101cd05063598a5c81cf13d400e83c717b2135427b89632bf610a407481530282146c0ed85af01cd0506074802b028216bc07385810061054e6838d550256054a0a0c4f5003a0f1c26a84f722ae1844684815f16cd04de015803709ea2f6427b9123025616040a08031035e24b207fc02b011600740218bd901f2107c00f816302aa148400088e90721038e0c68b5281172f4400e84f509aa00ac65580e308fe083c51285850b5e32bc2bd808b194d038e5168c99080232c2045c01d0e6603fc28480e32946105a00ecf67026e007427a808b10e905d61a48598826f0a24962800d0512010c5ec820b1d4900767b39495049e49ec5ec8043092647dc006848109da13d43aa86750e5e157c09b801d0b3a15ca0b3ceb90055059663789191e01057e35e8c54823b00ac5ec8f37220607e408e415383621ddc58b41478056055400f4141800223e4015413f827e10ec977412d83422bb206bc64d0f061dfc06b41299afe0d4c1a3900a81033e947ee86dd1fbd005e90e801727fa02045c24125808e54c42b68022823b066c0b840db917e036a089c24b175249ec0b58b9a81e709147e240ef81e60fb4077816681a3285c23b80d081b708240e840d98dde028a033c3e70ede2d4a018cca50252019c69e8031001213546008087274200ac68083f9270e181400f822f01b1019e018800909aa300436a8c7f00ce007c1178405253a34040438605005603662d781dc80fb15f401540678062002436a8c7f09aa4e1a018c00917b2135498140099802019c08e812d1a7a01f400f80311a7605d46a0800902be00ac09284c50b6231743b6873322c20a42004c12d1a7a300403e801f006234ec0ba8d41023a019c0438a1901a608bc0a080091a0203547d040099a7e34ec11d87d700ce0a244ae895f26f20ffc34b81130b0a21c410a80d901b6002403c881b03aa054c65241418fae05046808bab176a4e946948c630312354a0a0c067010e0ebc7d0403180fa007c0968d3d1802019c0a09253045e00c48268d008063494c50c83ff0fb200c45da85af19c234a20a0d25300fa3004033811d025a05040a38bab1a0200ac69e8d3f143208bc5da857d08e234a20a3c0d5021505060ef807d825a34f46008067010e01f46808141034a4dc411f8d41111e10040f88b16828301f4680812d1a7a04746008067051225744af80871a7649a443789030c121d0c00c8d4102ca2fec37386310d6e1ae46678711194901f60a08609028234fc0968c0100ce4dc46a0888f0d5e051c67381ed0ea601f20a3cd41081a32944b08407236d0506125949300cd04b604380a309e6)))) (q (q (ReplayFast.packedGroup 6 0xc444b582610ea607ca01cc7d91749000e015803902ca000c03f8d028073007c05e805b19fe037c0018d0302fa01e45c38073047a021c93a8da100fa3cdc01c88051002029432980651dfe3b7c0c381c9009100e605e8079170e01cc043805b19fe08f408b80392581029611e88051002194c03281c71dbd01f603c839480b7000c681816509d2460c6848ce1270e007c2bb803100b62fca03cc0791a16000c03e8d0280f302940b282191a1201e462a8cff0d7e2fcc05e80dd0006340c0b2884f19861cb421280871a120574051813d015102960018d0302ca213c661872d030a109401080bd010e1fc46848bf300f233fc0ae80df0d7600ac11e80a5015334341368611062e045400f8761060902960b280bd010e4dc4287801f0152341203ccbf302ca000c6818ce109d24e1c015801f00f2016e0b280bd00b6172468682831a0901fe93180798aee00c2001c02b0346000c0b2923309fa01e400f80bd06d6052c68284491a1a06ac50788c9103a02b203cc003031e059405e8087049a00ac11e807924c6510c9c38ca113fe11b426a89b30f1e0eb40a289b90c1633fc5c98d0880f301e4015400382ca02940d2800280f305b40a7400382ca000c10c8d088073038c684400382ca1b5400184d102b9000e0018079007200c203cc14b02c900e60b0807f1a15000e00f80030072007c68281ab089202f40808c5501ba03f201cc16506d60584018400382ca342c05a8cc30e521b541368d0d0202315435e80a5051210940b28761000600e44038079022102d6682836b00fe00c203cc0bd01be10944aa8957010e05a40d58117021e01340618025016a060403c40fd998632645a980fd005504060b287f102fe057404381b1003e02f4080816919fe037c08780bb17e506c60528165034b069493181a39a32053a0bfc4d102c904060bf803105be00ac6848801112e201442c80a50512330c2ae8165017a134467f95ad020252240b08d0a82ff05b400f802b02ca0dac68281ab02d220046618425017a05ec03280df022105b69318164814b05940bf836b03460294401881724c6343468280bd003e11240d580ad9aea2fca052c02b170e0e2c05e8cc302f605940bf836b028a08f468280a518aa021c05684d5258204462688cfe815b02f404380ad19fe045c9a48d08814b109404380dd0362044426a9479003e06ac05080a5108621640b641b1900a200442c928b02d9068e0b2814b02ff00c401585831a160ec422641659a0e0b2468c8b6a80f305fc03c40ed804203b20b0c02b1a321c2a0aac397086207140aa816103c905560e284310042036c1cb823902aa05943ae415582aa07140d385af0b9230140d581d9191a205c090886b19f610d40668c0882cb0714023816101b6021c20f8047030505860e2804702de058420f850f010e0e04600820d180904f6021819d034600643ae8755008e4c2c2d78d1907c613543ae838109d2021c015801f027a146c05d81650845068e00c884522c21d7426a80471a32011407281a30a1e05bc1d98bdf001106760108dda83370034b0f40378fae00da0cac1a7098d05d601781748323005c659411b852a046a082c45b020901de014807682db0c0c0b64145832202f206ac02301a903ce31b862c80eb1d7463980748043008400940c9803e302c05d80f88027010c02c80c9002e05145f780128193011c3ae403783ae08540794013810e005c01b8013008631d40184037802e028c0a180a3006e123423b8c5c815f02bc064418d802e4cfa030c909001a01846ca86491e36066c7fb4189803203420c3c0872b1e0344627958f01a207fc0d78b89006102ae158901a803b00740554173803a50620b3c01d19b101be00e806e80d300740344165803a07720b1c01d0385057e00e8c9c82bb007470e4153803a35620a1c01d142d050600e8912827f0074b1c4139803a398a09bc01d1af1049600e9462824300744e8411d803a272a084c01d12e103fe00e8a1c81f3007451040f1803a271a075c01d13d903a600e8a1e81cf007450940e5803a13ea05ec01d141102c600e89c28113007450d408382ce00c203fc5830055019e017815d101a21f49a1846522a1013e225882518dd00de01b80668093021c79c4045802e2d52011c01709ee32cc379808b0fce1e843628023087e011436f8551009101160218044809324bc0a140458046005c02794a7003204e427b966d014e58b43aa8ab3157208bc1d180611dfe3ecc0228f728047005c4cb933f0de605cc02794a7003204e4867930f24f2087c0119275010602246398caf00925584471861f067635fc6c580b114cd012665788a900fe360405e4023802e1f9c93c8221043e265c99f86f302e632cc3d080230dbe06cc2a8854d009224f2011c017009e006409c8017219e13dc36a802318e6298c1448043149e0702071c4d50115036e2ea842a81b3005c86740d3802e529a068c01d01a5033e83f90810f0a41ea065c01d01a600740e18043010e07fc5c48c4f00610076021801c8023095c00840c9a6fa0a6415e9430818f021c1528f3900da43d44748001237a4492033c01700cd02fe00b86f2810b1d74042808b0912122c10c86d5010e18242909275220a444488382890c8e048a05ec1e7133102ce4b582648163222cacd8eb0811b1a64942408b802e1be2036c2a106d1) (q (ReplayFast.packedGroup 6 0x322007c03700260064068802f0a42010c0438023001600540948049001e0ef4b404015806e021c021801901a20134b168043010e00640688a3b0e861fbc24980151276362c2e6819b145d01360138556807758b424b4015806e006406880150aae009c68c929a806f00642ea8021006b56ac2154027802a006401380351f663eb4617874b1f5d00d60648035229e1d2c8a540358a06007c0a985b501760222013c017002a00642a680352536497c1f4847702ce009a01ac00b17d6362c3a580c8805f00640ce80210f5209c42d78173010e00d401789970a9a48fc012402f802e00bc01087a902e616bc61285f304e2067400c8037006a265c22387a3043e00ec0af80a301ca15c48c3403b80460f3c16b8043057a445c0638a30806b00d47bc81a702c900de7d98fa306aa0d2c7b9954b1f3d00d600b812501923ecc7d18355032a069c2648b3b006e039a017c019005e021caa58222805f021c1a740158b9e1db400a89f100261ea200ac02f0a22005400c92d2805f1db42e794a30b5207cc10e9279008e280200ac5cf0465003e02a835320223dcc41890008017010c89991530c660174017844b006a00541a78025224a011c03683270046420412b800b007658b409f8f492276012c63d8105189621dc11e815102b21f7404d80768017008c8a9805d226600bc32486331f6631bc16b81cd256a587c43b887b07b61b5c90280c50016003c04780970122570c863825122760b8c34686eb10823e440334015802a0084011401580b60c9c00a83e3008644cc8a9863300ba032c86386790d1e44cc0178fb31116013404a92110d0e0f6c3b181cf293e332c966405b802a431c02e8007068a445402380230cf2010c89991530c6600bc02d8fb31116013404a9211077a0f6c3be81c50839016e02e8345030e4452026d133005e3ecc418815b1705005602e8049000e0d1488a8035008644cc8a9863300ba58b47a48015210201160259230802b0a8400a4035808644cc8a9863300ba00bc144800d006a009400392c5270a0d1409891152c5a3d240228015a802097c32b82e9002a0dc47b28290808b008c7d98c6f10ee112c44590c700d630c201ac00d0512454c021913300da0d3c88a80cb270a0a747d980231e9231bc01a900710ee02cc16f8895164d00ce32d9080805b124c49e838c804f050c051402596e2049c0d48006804700947a38d2720fe00947a380430046058c7d89131005a58b48898033008644c429e9154804b078401181631f62009401f91511cd6010c89889732bbe21dc43e8879112a23ec3f1802722260a74814883d1c4a19b483f86130c2a1914321913500c6455402690ff1e5e26040228521011e431438d87cb00b6041c77081150ec60ad202dcf2f0a421494452404da2aa010c8a89131004e444c14e802302c63ec4012883d0c2a0d1c07a4045a2aa008c0b18fb1004a010c8989151004e444c14e883d0c2a00fc79780b30a42448c1a88512804f455402191512262577c43c87e3004612fc474907e80474544032804312e60114898844b009a40747a380271c0221dc90282bb00e243fc036907f001a095c025961f2a3255cc01194a506ba0b7c06e8fb1032e016c91b80f70fba0264862407180860114898901d1e8e4554735807102ea3ec4065912280cb013403282a100f24b147d84079809a01147a3804300ca01b487f9131203a39ac8aa807182ea047a032c04312e601148988f4720fe0034552405b826604c48a3925f21fd0136022901d1e8e444c0cc802a808b010c80e9131008a58b488940458a7e00bc8a881e91a4e41fa019c1e922a1008e32480fb0206041c012804b04ae39ac4b99131089620f448c8c2718961f4443b92052a3209bc0bd94531202241c42c809d072604d404940178046005c95e8045002e086443a8017092600340c68c32804749d400bc09f031a010c10c8017008a029c3044017802e204c069875b011613548c180170552099c066846d18e634cc63484371a41005e045848b0432022c00b82890daa00cc244804d054e021401180650c8e01c402d8fa480e30bbc09140659f4e016e3a880c8809b0c2c019c2a701b1008e14486d50065006e00f8003133204e422f8871101201f200bc09f00360a9c8c1802300ca1a8c1558043010e006c14480170daa08648a88e651f5e3d148979139054231bc012844b0c6e025c33b907d10ee21ec12b8aa5009601c447b87dd01f6040c62584a1093e1a6c0bc81ad0142013442188df27b256940c68c648047010c0438023038a460c00d82a7002e1b548a88faf1e8a44bc0128637173a0f6402d402381c6006c00b8087003e008c14491511f5e0a9c150804301763d1483e8819225d008e00f8023010e005c36a80b122a23ebc89c867701721a1c021912e8047022c279918300360e0424c86a300ca2ffc6038023096a06345de4023810e228444b887311a649a49e580790046303203ecc0701fe31940a993cc80cb005c57c401b803600ac042821900ca034404380d900fa054c7d7407d81a2021c7d785850191019610c8c070b0a1d74605405ba1861a8c89c401b831a027c00b80871e8a3ebc0129151008644bc31b846110f623dc36a9183173a430c35191390ff2274c0cf918301a606445c28043025e02fc36082f92cd6006c1738a85031e1642024c3cd0832) (ReplayFast.packedGroup 6 0x6c43c887b0fc623dc97186130c921a8484080cf0a7a009c1ee801f08aa00b201cd12f1e8a406c83e8637008900de3a18035802600ac021800705422acc0304013801e00d402191050eba000463991150a7a004c60f403580021d7442f40258a7a5794018802510ed00c690886171a29009e3a5842705fe11746ca877f0f06220443d86130c8a190c324803d0ffe23dc34e8f1b1f0a210c0148026805f3cec1149074803f3dbc00f402da15e007a013c2e501ba038406040258d220142010c00116c9007e0008bbc803731bc48c8efe8033048453c807316d9005e0008108802b01cc015400f80022f42002c25324f2021c0238003004e008a001c003002a180c25280170eba0014222800f23ba05c2007d371001e0052002c017002a1d742e5803726e2003c00f8031021604dc002805d23ba32bc2078018802f00dc00b8031010e2aca00bc003090a00dc00b8d890006005c00d8f7d01aa0ed200dc03700a5005e01b92ff006e00542e591611a320ecc5ef80308007346c9b8816f0c0a16bc0df929d000e008400f8087000600c4007802b004a006c0ce951b002d009604380eb01120e5c106401b81460f8c2d78f0d020e0684b3b93f50271006638b83471aa2218c6764017806200ac00f8157010e000c1f38583004a03e449c8038800f58b4003808718e5001e003962d0eba004c6574007ac5a1d740218007002e4c3c0168ab318ea3cbc36f8074802f58b422c4007ac5a1d740008c1e800b05c43a7805c800300040b180068003001c00081870009000602b8e1b0046010c0008017202244cc88b8355005d005e9628005054258b4961861d0512015c70d80230032005c786901b1fee18fc02581cb037a570a00cc0571e92454c84091250096072cae182cd05be56448634017a46a21e43f1887708964b1400282a10512015c70d8023000205040178355033e41cc85e864924061c3c48f400580ae386c0118043000a05c488a910501964444881834f10290016002800700ae008c1c08c2d0eba006a003c00100ae01640118043005e004c00b8ab3007e203c25680010032015c0218059004600bc0098017156657fc01f962d269e14f400391528033015c02c80230eba31cc01d400780ae00840118517123221e43f18877051200644458fb305ae44940598007006a2dfc3368177222a0a84019403584b600a422580570042008c28b86990d2600d415090810c92064c079804b009e02dc19787dc806b000402b875d18e604b488a4019811a0bfa002c059000300140108019006a0004ad580da800301240008850809300140764035800a006402b816f179200c200ac021003200d2007c5d501050016000801900d2015c00c80d11f6600542908057003203447d9800f00021df47bd80051f5e0e747b98911106a21fc1b08fa4802b05bc01885411ee5003e02b801901a200040348fa110923eca000c0010032051a000c019009a000402b800b069e04a40c4802100923ac2000c0190efa015400780d100ae011c011800b0c6a00547b98eb1000258b402180491e1a362c808900b2bbe096c37f887d10f221ec47d87e311ee016c0188fd90e2e07d202dc0572022008c31a8693009e197432f8ab323f1015600c804d801e05ba00bc017111d010600b8c088077005c0c5402f802e12da016c017150d009600b8d5a800b010c7d985411ef63ebc0a68fa51476112c002887710fa21e408c88fb0fc63e7c0128fab02923ebc00692031f09009637e874b29ba47cc1808f9f1f4200840118ba700da3e1200dc0170312062a00ac04300160d541f1834f203600940368ff70c92003451d80ab107a4042009c017001e0084009801500ae008c00d861107f2498c068841f1f4601bc00f401b802e004c931800f0042005402b8023261e009c0c592b9030e005c02b801f00de3dea00ac087002e003c0108023002a2fcc00d802d00be0e645c89114805b006c007801517e6004c3ac92630e6a078c5e5807a8037005c0078021004600545f980130036017c9318aff02aa00aa00dc017001e0054606871500160e045f98c09016233ec436885307fa05341ad4015801e303400b800f0042008c009930f004e017c38a800b029a498cad5801f0b9204dc42e8c048027003c0108013010e008c02180150036009c4cc401b802e057c0108087004604ac1c08bf3126216bc2ad81af002e057c010802302562fcc49885af048e30243eb843d014603940c180b1181a107c18f80ef177a4d4c00b815f0042008c09583e3083e0f54606851b14ba16ccae88c04802b004c021800f002a005c04380a301ca0084011812b070258b4249847b08ee006c30889310b5e156c3e181af007e4f54474861f286e3cac0dd80af1319006e00b812b0036009c02f85791a95009e00b83ab075e05ac17d401b802e1a640748d4710b601042bd81131499005626a803a8027005c043800f0042008c3ae8c7300bd003e043800f003200bc00980ed108a15443ae95ff27aa58b4474803f22c20ebc30e8d1909261b8cabc813b11520afa009c017006e00640688013004e0e04007802f07c6010caff93d52c5a23a42a982d30c3e124c2d7879d09aa039423d8477286e00b41d4801a8027003c00c80d10efa004c00a8c2d019100567d983471f3e010caff92171f4a0a247d791a51dfd004e0688fa118e6))) (q (ReplayFast.packedGroup 3 0x57fc0db806d0019006e003810d0041004e003800105190046000828e800f001c3cb850b000f021c0078013000e0a840218011003606bc02a80011816007c5c89152803f00cc7bd80470046145c3a58f492266046c637401b8086004c1508007008e008c1448039001e002c3a580348023003c0218007092e135424980130542011c011800100820a243a183ad0e1a00dc0d7805527aa00fc9d385170c3600448978f4520fa454c225853d0052095c01280310c96035a008c743108a458401185170002010400d913320ea020479d90f7005e480c1a586ff0656239c7b68011240a578489383f72ae5006e3a180230002) (q (ReplayFast.packedGroup 2 0x1e00a80050026001c00880010752003cad5929d09aa302c5ee802b0426160c5f38009081a172457f83e118090056008930f000d004e00892b9000d00160088005000d000e00180118002004400e801b000e00040088017075e0474226857b01e1002eaff871500150046007801324ea00840088015001b) (ReplayFast.packedGroup 1 0x202c40018001000a00540078007010e49d4010800d00e600640058a76800f001c00080031819)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34974 : (runProg 6 (evenMask 217) (s34974,get4 s34974 0) p34974).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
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
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6309 := (m.poolC false [20, 33] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h44 h76 h82 h86 h88 h90 h100 h102 h108 h116 h122 h128
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s34974 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3392,(R Z7068 u88 88),(R u1 Z3 1)⟩,⟨Z718,Z4845,Z718,Z718⟩,⟨Z1515,(R (R (R Z5383 u38 38) u86 86) u102 102),Z1515,Z1515⟩,⟨Z2478,Z6130,Z2478,Z2478⟩⟩,⟨⟨(R u100 Z174 100),Z3641,(R (R Z7319 u88 88) u122 122),(R u100 Z174 100)⟩,⟨(R Z965 u81 81),(R Z4960 u76 76),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z1808,Z5506,Z1808,Z1808⟩,⟨(R u113 Z2732 113),Z6450,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z360,Z3828,(R (R Z7500 u88 88) u122 122),Z360⟩,⟨Z1187,(R Z5081 u86 86),Z1187,Z1187⟩,⟨Z2105,(R (R Z5718 u38 38) u102 102),Z2105,Z2105⟩,⟨(R u49 Z2932 49),Z6719,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4744 u76 76),Z7650,(R u15 Z529 15)⟩,⟨Z1394,(R Z5232 u90 90),Z1394,Z1394⟩,⟨(R u44 Z2255 44),Z5851,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3185,(R Z6900 u122 122),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3462,Z7095,(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z744 79),(R (R Z4874 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5402 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2528 113),Z6246,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3688,Z7360,(R u65 Z225 65)⟩,⟨(R u82 Z998 82),(R Z4991 u76 76),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z1896 u38 38),(R Z5540 u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2778 u38 38),Z6527,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z400 u88 88),Z3875,(R (R Z7519 u88 88) u116 116),(R Z400 u88 88)⟩,⟨Z1204,(R Z5108 u90 90),Z1204,Z1204⟩,⟨Z2136,Z5748,Z2136,Z2136⟩,⟨Z2990,Z6768,Z2990,Z2990⟩⟩,⟨⟨(R u44 Z585 44),Z4766,(R Z7694 u116 116),(R u44 Z585 44)⟩,⟨Z1411,Z5292,Z1411,Z1411⟩,⟨Z2338,(R Z5973 u88 88),Z2338,Z2338⟩,⟨(R (R Z3224 u122 122) u128 128),(R Z6947 u88 88),(R (R Z3224 u122 122) u128 128),(R (R Z3224 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3539,Z7131,(R u65 Z70 65)⟩,⟨(R u15 Z765 15),Z4901,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1653 u88 88),(R Z5420 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2594,Z6319,Z2594,Z2594⟩⟩,⟨⟨(R Z270 u38 38),Z3732,(R Z7407 u88 88),(R Z270 u38 38)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R (R Z5026 u38 38) u76 76) u102 102),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2009,(R Z5585 u90 90),Z2009,Z2009⟩,⟨(R u127 Z2834 127),Z6587,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4060 u76 76) u86 86),(R (R Z7551 u88 88) u122 122),(R u65 Z446 65)⟩,⟨(R Z1287 u81 81),(R (R Z5158 u38 38) u102 102),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u44 Z2152 44),(R (R Z5801 u38 38) u102 102),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3068,(R Z6800 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z660 79),(R Z4788 u86 86),Z7755,(R u79 Z660 79)⟩,⟨Z1465,(R Z5322 u86 86),Z1465,Z1465⟩,⟨Z2364,(R Z6026 u122 122),Z2364,Z2364⟩,⟨(R u127 Z3259 127),Z6973,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3591,(R (R Z7171 u116 116) u122 122),(R u65 Z129 65)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R Z4934 u76 76),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5473 u38 38) u102 102),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2658,(R Z6386 u88 88),Z2658,Z2658⟩⟩,⟨⟨(R u15 Z314 15),Z3765,Z7445,(R u15 Z314 15)⟩,⟨Z1130,(R Z5045 u76 76),Z1130,Z1130⟩,⟨(R (R Z2052 u36 36) u38 38),Z5656,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2875,(R Z6662 u116 116),Z2875,Z2875⟩⟩,⟨⟨Z483,(R (R Z4596 u38 38) u102 102),Z7586,Z483⟩,⟨Z1350,(R Z5196 u86 86),Z1350,Z1350⟩,⟨(R u44 Z2192 44),Z5818,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u63 Z3127 63),(R Z6845 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z702,Z4809,Z702,Z702⟩,⟨Z1499,(R Z5349 u86 86),Z1499,Z1499⟩,⟨(R Z2398 u102 102),Z6071,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3319,(R Z7000 u122 122),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3397,(R Z7081 u122 122),(R u1 Z7 1)⟩,⟨Z722,(R (R Z4850 u38 38) u102 102),Z722,Z722⟩,⟨Z1519,(R (R (R Z5387 u38 38) u86 86) u102 102),Z1519,Z1519⟩,⟨(R Z2504 u128 128),Z6139,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u100 Z183 100),Z3647,(R Z7340 u116 116),(R u100 Z183 100)⟩,⟨Z970,(R (R Z4966 u76 76) u90 90),Z970,Z970⟩,⟨(R u100 Z1851 100),(R Z5514 u90 90),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2743 113),Z6467,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z369,Z3832,(R Z7504 u88 88),Z369⟩,⟨Z1191,(R Z5087 u86 86),Z1191,Z1191⟩,⟨Z2110,(R (R Z5722 u38 38) u102 102),Z2110,Z2110⟩,⟨(R u113 Z2956 113),(R Z6730 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4748 u76 76),Z7669,(R u79 Z551 79)⟩,⟨Z1398,Z5261,Z1398,Z1398⟩,⟨(R u44 (R Z2264 u36 36) 44),Z5859,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3196,Z6921,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3467,Z7108,(R u1 Z39 1)⟩,⟨(R u79 Z749 79),Z4881,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5407 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2537 113),(R Z6283 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3692,Z7381,(R u65 Z233 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5005 u76 76),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R Z1918 u102 102),(R (R (R Z5554 u38 38) u90 90) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2800 u102 102),Z6543,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z404 u88 88),Z3880,(R Z7524 u88 88),(R Z404 u88 88)⟩,⟨Z1236,(R Z5114 u90 90),Z1236,Z1236⟩,⟨(R u44 Z2140 44),(R (R Z5789 u38 38) u102 102),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3025 63),Z6777,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4773,Z7714,(R u15 Z621 15)⟩,⟨Z1425,Z5299,Z1425,Z1425⟩,⟨Z2344,Z5982,Z2344,Z2344⟩,⟨(R (R Z3229 u122 122) u128 128),(R Z6952 u88 88),(R (R Z3229 u122 122) u128 128),(R (R Z3229 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3551,(R Z7136 u122 122),(R u1 Z90 1)⟩,⟨(R u79 Z786 79),(R Z4910 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1657 u88 88) u128 128),Z5440,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u49 Z2598 49),Z6342,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z275,Z3741,Z7412,Z275⟩,⟨Z1080,(R Z5031 u76 76),Z1080,Z1080⟩,⟨Z2019,Z5605,Z2019,Z2019⟩,⟨(R u127 Z2846 127),(R Z6599 u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4155 u38 38) u102 102),(R (R Z7556 u88 88) u122 122),(R u65 Z452 65)⟩,⟨Z1294,(R (R Z5162 u38 38) u102 102),Z1294,Z1294⟩,⟨Z2156,(R (R Z5805 u38 38) u102 102),Z2156,Z2156⟩,⟨Z3082,(R (R Z6805 u88 88) u122 122),Z3082,Z3082⟩⟩,⟨⟨Z677,(R Z4794 u86 86),(R (R Z7767 u116 116) u122 122),Z677⟩,⟨Z1470,(R Z5326 u86 86),Z1470,Z1470⟩,⟨Z2375,Z6038,Z2375,Z2375⟩,⟨(R u63 Z3265 63),Z6980,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z146,Z3614,Z7297,Z146⟩,⟨Z922,(R (R Z4939 u76 76) u86 86),Z922,Z922⟩,⟨(R u100 Z1753 100),(R (R Z5479 u38 38) u102 102),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2670 u36 36),(R (R Z6391 u88 88) u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u79 Z334 79),Z3794,(R Z7471 u116 116),(R u79 Z334 79)⟩,⟨Z1168,(R Z5052 u76 76),Z1168,Z1168⟩,⟨(R u100 Z2061 100),(R (R Z5674 u38 38) u102 102),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2883,(R Z6690 u116 116),Z2883,Z2883⟩⟩,⟨⟨Z503,(R (R Z4615 u38 38) u102 102),(R Z7611 u122 122),Z503⟩,⟨Z1369,(R Z5205 u86 86),Z1369,Z1369⟩,⟨(R Z2236 u108 108),Z5822,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3151 127),(R Z6881 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z706,(R Z4813 u90 90),Z706,Z706⟩,⟨Z1503,(R Z5356 u86 86),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6087,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3325,(R Z7019 u116 116),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3420,(R Z7085 u88 88),(R u1 Z18 1)⟩,⟨(R u15 Z730 15),Z4856,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1536,(R Z5391 u86 86),Z1536,Z1536⟩,⟨(R u49 Z2511 49),Z6155,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3665,Z7346,(R u1 Z195 1)⟩,⟨Z978,(R (R Z4975 u76 76) u90 90),Z978,Z978⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5521 u90 90),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2755,Z6486,Z2755,Z2755⟩⟩,⟨⟨Z378,Z3848,(R (R Z7509 u88 88) u116 116),Z378⟩,⟨Z1195,(R (R Z5093 u38 38) u102 102),Z1195,Z1195⟩,⟨Z2116,Z5734,Z2116,Z2116⟩,⟨Z2972,Z6737,Z2972,Z2972⟩⟩,⟨⟨(R Z562 u76 76),(R Z4752 u86 86),(R Z7675 u116 116),(R Z562 u76 76)⟩,⟨Z1402,Z5267,Z1402,Z1402⟩,⟨Z2305,Z5870,Z2305,Z2305⟩,⟨Z3200,(R Z6931 u122 122),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3517,Z7116,(R u65 Z62 65)⟩,⟨(R u79 Z757 79),Z4888,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1606,(R Z5412 u86 86),Z1606,Z1606⟩,⟨(R u49 Z2543 49),(R Z6294 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z244,Z3699,Z7393,Z244⟩,⟨Z1046,(R Z5009 u76 76),Z1046,Z1046⟩,⟨Z1977,(R (R (R Z5558 u38 38) u90 90) u102 102),Z1977,Z1977⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6558 u116 116),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3885,(R Z7529 u88 88),(R u1 Z414 1)⟩,⟨Z1259,Z5135,Z1259,Z1259⟩,⟨Z2144,(R (R Z5793 u38 38) u102 102),Z2144,Z2144⟩,⟨(R u127 Z3049 127),(R Z6790 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4779,(R Z7727 u116 116),(R u79 Z645 79)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5310,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2349,Z6003,Z2349,Z2349⟩,⟨(R u63 Z3238 63),(R Z6957 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z113,Z3564,Z7154,Z113⟩,⟨(R u79 Z793 79),(R (R Z4921 u76 76) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5452,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6354 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3756,(R Z7431 u116 116),(R (R Z296 u86 86) u102 102)⟩,⟨Z1090,(R Z5036 u76 76),Z1090,Z1090⟩,⟨Z2028,(R (R Z5621 u38 38) u102 102),Z2028,Z2028⟩,⟨(R u127 Z2852 127),Z6623,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z462,(R Z4304 u86 86),(R (R Z7564 u88 88) u116 116),Z462⟩,⟨Z1301,Z5175,Z1301,Z1301⟩,⟨Z2180,(R (R Z5809 u38 38) u102 102),Z2180,Z2180⟩,⟨(R u44 Z3091 44),Z6818,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z690,(R Z4798 u86 86),(R Z7830 u116 116),Z690⟩,⟨Z1480,(R (R (R (R Z5331 u38 38) u86 86) u90 90) u102 102),Z1480,Z1480⟩,⟨Z2381,(R Z6047 u88 88),Z2381,Z2381⟩,⟨(R u63 Z3269 63),Z6988,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z153,Z3618,(R Z7308 u88 88),Z153⟩,⟨Z941,(R (R Z4946 u76 76) u86 86),Z941,Z941⟩,⟨(R Z1787 u36 36),Z5490,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2700,(R (R Z6398 u88 88) u122 122),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z343 79),Z3800,(R Z7488 u122 122),(R u79 Z343 79)⟩,⟨(R Z1177 u88 88),Z5062,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2065,Z5690,Z2065,Z2065⟩,⟨(R (R Z2906 u116 116) u128 128),(R Z6703 u116 116),(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4735 u76 76) u86 86),(R Z7632 u122 122),(R (R Z509 u76 76) u90 90)⟩,⟨Z1376,(R (R Z5213 u38 38) u102 102),Z1376,Z1376⟩,⟨Z2241,Z5832,Z2241,Z2241⟩,⟨(R u127 Z3162 127),Z6886,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z710,(R Z4822 u90 90),Z710,Z710⟩,⟨Z1507,(R Z5362 u86 86),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6095,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3352,(R Z7034 u116 116),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,(R Z7091 u88 88),(R u65 Z23 65)⟩,⟨(R u15 Z734 15),(R (R Z4869 u38 38) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1549 u90 90),(R Z5395 u86 86),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2524 49),(R Z6167 u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3682,(R Z7352 u122 122),(R u1 Z211 1)⟩,⟨Z988,(R (R (R Z4982 u38 38) u76 76) u102 102),Z988,Z988⟩,⟨Z1871,(R (R (R Z5533 u38 38) u90 90) u102 102),Z1871,Z1871⟩,⟨Z2768,Z6503,Z2768,Z2768⟩⟩,⟨⟨Z386,Z3866,(R Z7514 u88 88),Z386⟩,⟨Z1199,(R Z5103 u90 90),Z1199,Z1199⟩,⟨Z2131,Z5739,Z2131,Z2131⟩,⟨Z2984,Z6764,Z2984,Z2984⟩⟩,⟨⟨Z579,Z4757,(R (R Z7686 u116 116) u122 122),Z579⟩,⟨Z1407,(R (R Z5281 u38 38) u102 102),Z1407,Z1407⟩,⟨Z2326,Z5958,Z2326,Z2326⟩,⟨Z3211,Z6936,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3527,Z7121,(R u65 Z66 65)⟩,⟨(R u15 Z761 15),Z4896,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1629,(R Z5416 u86 86),Z1629,Z1629⟩,⟨(R u49 Z2549 49),Z6309,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z258,Z3726,(R Z7397 u122 122),Z258⟩,⟨Z1064,(R (R (R Z5022 u38 38) u76 76) u102 102),Z1064,Z1064⟩,⟨Z2003,(R Z5569 u90 90),Z2003,Z2003⟩,⟨(R u63 Z2811 63),(R Z6566 u122 122),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4008,(R (R Z7543 u88 88) u116 116),(R u65 Z434 65)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5145,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u44 Z2148 44),(R (R Z5797 u38 38) u102 102),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3057 127),(R Z6795 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4783,Z7741,(R u79 Z656 79)⟩,⟨(R Z1445 u76 76),(R Z5315 u86 86),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2355,(R Z6018 u116 116),Z2355,Z2355⟩,⟨(R u127 Z3254 127),(R Z6968 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3575,Z7159,(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5460,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6371 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3761,Z7437,(R u15 Z302 15)⟩,⟨(R Z1098 u18 18),(R Z5040 u76 76),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2039,Z5636,Z2039,Z2039⟩,⟨Z2865,Z6639,Z2865,Z2865⟩⟩,⟨⟨Z475,Z4540,Z7571,Z475⟩,⟨(R Z1310 u18 18),Z5190,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R Z2187 u122 122),(R (R Z5813 u38 38) u102 102),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z6832,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z694,Z4802,(R (R Z7852 u116 116) u122 122),Z694⟩,⟨Z1494,(R (R Z5339 u86 86) u90 90),Z1494,Z1494⟩,⟨Z2390,Z6059,Z2390,Z2390⟩,⟨(R u63 Z3273 63),Z6993,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3633,(R Z7314 u88 88),(R Z165 u36 36)⟩,⟨Z950,(R (R Z4951 u76 76) u86 86),Z950,Z950⟩,⟨(R u100 Z1797 100),Z5496,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2707 49),Z6415,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z353,Z3817,(R Z7494 u88 88),Z353⟩,⟨Z1183,(R (R Z5074 u86 86) u90 90),Z1183,Z1183⟩,⟨Z2076,Z5704,Z2076,Z2076⟩,⟨(R (R (R Z2911 u88 88) u116 116) u128 128),Z6713,(R (R (R Z2911 u88 88) u116 116) u128 128),(R (R (R Z2911 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4739 u76 76),(R Z7642 u122 122),(R u15 Z513 15)⟩,⟨Z1389,Z5220,Z1389,Z1389⟩,⟨(R u44 Z2248 44),Z5841,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3166 127),Z6891,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z714,(R (R Z4829 u38 38) u102 102),Z714,Z714⟩,⟨Z1511,(R Z5370 u86 86),Z1511,Z1511⟩,⟨Z2454,Z6111,Z2454,Z2454⟩,⟨Z3373,Z7057,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3393,Z7070,(R u1 Z4 1)⟩,⟨Z719,Z4846,Z719,Z719⟩,⟨Z1516,(R (R (R Z5384 u38 38) u86 86) u102 102),Z1516,Z1516⟩,⟨Z2495,Z6131,Z2495,Z2495⟩⟩,⟨⟨(R u100 Z177 100),Z3642,(R Z7329 u116 116),(R u100 Z177 100)⟩,⟨(R Z966 u81 81),(R Z4962 u76 76),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1817,Z5507,Z1817,Z1817⟩,⟨(R u113 Z2733 113),Z6455,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z364,Z3829,(R Z7501 u88 88),Z364⟩,⟨Z1188,(R Z5084 u86 86),Z1188,Z1188⟩,⟨Z2107,(R (R Z5719 u38 38) u102 102),Z2107,Z2107⟩,⟨(R u113 Z2952 113),Z6720,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4745 u76 76),(R Z7651 u122 122),(R u15 Z530 15)⟩,⟨Z1395,(R (R Z5238 u38 38) u102 102),Z1395,Z1395⟩,⟨(R u44 Z2258 44),Z5853,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3188,Z6917,Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z35,Z3463,Z7096,Z35⟩,⟨(R u79 Z745 79),(R (R Z4875 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5404 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),Z6250,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3689,(R Z7361 u122 122),(R u65 Z226 65)⟩,⟨(R u82 Z999 82),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1897,(R Z5541 u90 90),Z1897,Z1897⟩,⟨(R Z2779 u38 38),Z6535,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z401,Z3877,(R Z7520 u88 88),Z401⟩,⟨Z1205,(R Z5109 u90 90),Z1205,Z1205⟩,⟨(R u44 Z2137 44),Z5749,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2991,Z6769,Z2991,Z2991⟩⟩,⟨⟨Z586,(R Z4768 u86 86),Z7695,Z586⟩,⟨Z1412,Z5294,Z1412,Z1412⟩,⟨Z2339,(R Z5974 u88 88),Z2339,Z2339⟩,⟨(R (R Z3225 u122 122) u128 128),(R Z6948 u88 88),(R (R Z3225 u122 122) u128 128),(R (R Z3225 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3540,Z7133,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u15 Z766 15),Z4902,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5424 u90 90),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2595 49),Z6323,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R Z271 u38 38),Z3733,(R (R Z7408 u88 88) u116 116),(R Z271 u38 38)⟩,⟨(R Z1075 u81 81),(R (R (R Z5027 u38 38) u76 76) u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2010,(R (R Z5599 u38 38) u102 102),Z2010,Z2010⟩,⟨(R u127 Z2837 127),(R Z6590 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4085 u38 38) u76 76) u102 102),(R Z7553 u88 88),(R u65 Z447 65)⟩,⟨Z1289,(R (R Z5159 u38 38) u102 102),Z1289,Z1289⟩,⟨Z2153,(R (R Z5802 u38 38) u102 102),Z2153,Z2153⟩,⟨Z3071,(R Z6802 u88 88),Z3071,Z3071⟩⟩,⟨⟨Z669,(R (R (R Z4790 u38 38) u86 86) u102 102),(R Z7758 u122 122),Z669⟩,⟨Z1466,(R Z5323 u86 86),Z1466,Z1466⟩,⟨Z2367,(R Z6027 u122 122),Z2367,Z2367⟩,⟨(R u127 Z3260 127),Z6975,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3595,(R Z7172 u122 122),(R u65 Z130 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z4935 u76 76),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R Z1736 u36 36),(R (R Z5474 u38 38) u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2665,(R Z6387 u88 88),Z2665,Z2665⟩⟩,⟨⟨(R u15 Z320 15),Z3767,Z7446,(R u15 Z320 15)⟩,⟨Z1153,(R Z5047 u76 76),Z1153,Z1153⟩,⟨(R (R Z2053 u36 36) u38 38),Z5659,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2877,(R Z6663 u116 116),Z2877,Z2877⟩⟩,⟨⟨Z484,(R (R Z4609 u38 38) u102 102),(R Z7587 u122 122),Z484⟩,⟨Z1362,(R Z5197 u86 86),Z1362,Z1362⟩,⟨Z2229,Z5819,Z2229,Z2229⟩,⟨(R u63 Z3128 63),(R Z6860 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z703,Z4810,Z703,Z703⟩,⟨Z1500,(R Z5350 u86 86),Z1500,Z1500⟩,⟨(R Z2399 u102 102),Z6075,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3320,(R Z7013 u116 116),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3399,(R Z7082 u88 88),(R u1 Z8 1)⟩,⟨Z723,Z4852,Z723,Z723⟩,⟨Z1520,(R (R (R Z5388 u38 38) u86 86) u102 102),Z1520,Z1520⟩,⟨(R (R Z2505 u108 108) u128 128),Z6143,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨(R u100 Z186 100),Z3649,Z7341,(R u100 Z186 100)⟩,⟨Z975,(R (R Z4968 u76 76) u90 90),Z975,Z975⟩,⟨(R u100 Z1857 100),(R Z5517 u90 90),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2744 113),Z6470,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z372,Z3842,(R Z7505 u88 88),Z372⟩,⟨Z1192,(R Z5088 u90 90),Z1192,Z1192⟩,⟨Z2112,(R (R Z5723 u38 38) u102 102),Z2112,Z2112⟩,⟨(R u113 Z2958 113),Z6732,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4749 u76 76),(R Z7670 u116 116),(R u79 Z555 79)⟩,⟨Z1399,Z5264,Z1399,Z1399⟩,⟨(R u44 (R Z2266 u36 36) 44),Z5860,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3197,Z6922,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3498,Z7111,(R u1 Z40 1)⟩,⟨(R u79 Z751 79),Z4885,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5408 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6286,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3694,(R Z7382 u122 122),(R u65 Z237 65)⟩,⟨Z1023,(R Z5006 u76 76),Z1023,Z1023⟩,⟨(R Z1919 u102 102),(R (R (R Z5555 u38 38) u90 90) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2801 u86 86),Z6546,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z405 u88 88),Z3881,(R Z7525 u88 88),(R Z405 u88 88)⟩,⟨Z1238,(R (R Z5118 u38 38) u102 102),Z1238,Z1238⟩,⟨Z2141,(R (R Z5790 u38 38) u102 102),Z2141,Z2141⟩,⟨(R u63 Z3031 63),(R Z6778 u122 122),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4775 u38 38) u102 102),(R Z7715 u116 116),(R u15 Z622 15)⟩,⟨Z1427,Z5301,Z1427,Z1427⟩,⟨Z2345,Z5986,Z2345,Z2345⟩,⟨(R u63 Z3232 63),(R Z6953 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3553,(R Z7144 u122 122),(R u1 Z91 1)⟩,⟨(R u79 Z787 79),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5441,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2607 49),Z6343,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z284,Z3742,(R Z7422 u122 122),Z284⟩,⟨Z1084,(R Z5032 u76 76),Z1084,Z1084⟩,⟨Z2024,Z5606,Z2024,Z2024⟩,⟨(R u127 Z2847 127),Z6603,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z455,Z4248,(R (R Z7561 u88 88) u116 116),Z455⟩,⟨Z1295,(R (R Z5163 u38 38) u102 102),Z1295,Z1295⟩,⟨Z2167,(R (R Z5806 u38 38) u102 102),Z2167,Z2167⟩,⟨(R u44 Z3085 44),(R Z6815 u116 116),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z682,(R Z4795 u86 86),(R Z7768 u122 122),Z682⟩,⟨Z1471,(R (R Z5327 u86 86) u90 90),Z1471,Z1471⟩,⟨Z2377,Z6042,Z2377,Z2377⟩,⟨(R u63 Z3266 63),(R Z6981 u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z147,Z3615,(R Z7304 u116 116),Z147⟩,⟨Z938,(R (R Z4941 u76 76) u86 86),Z938,Z938⟩,⟨(R Z1763 u102 102),Z5484,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2671 u36 36),(R Z6393 u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u79 Z335 79),Z3795,Z7472,(R u79 Z335 79)⟩,⟨Z1171,(R Z5054 u76 76),Z1171,Z1171⟩,⟨(R u100 Z2062 100),(R (R Z5676 u38 38) u102 102),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2884,(R Z6691 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4724,Z7616,(R (R Z506 u76 76) u90 90)⟩,⟨Z1370,(R Z5206 u86 86),Z1370,Z1370⟩,⟨(R Z2237 u108 108),Z5824,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3152 127),(R (R Z6882 u116 116) u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z707,(R Z4815 u90 90),Z707,Z707⟩,⟨Z1504,(R Z5359 u86 86),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6090 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3326,Z7020,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,(R Z7087 u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z731 15),Z4857,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1542,(R Z5392 u86 86),Z1542,Z1542⟩,⟨(R u49 Z2514 49),(R Z6159 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3666,Z7349,(R u1 Z199 1)⟩,⟨Z979,(R (R Z4976 u76 76) u90 90),Z979,Z979⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z5525 u90 90),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨Z2757,(R Z6491 u122 122),Z2757,Z2757⟩⟩,⟨⟨Z379,Z3854,(R Z7510 u88 88),Z379⟩,⟨Z1196,Z5095,Z1196,Z1196⟩,⟨Z2121,Z5735,Z2121,Z2121⟩,⟨Z2977,(R Z6745 u116 116),Z2977,Z2977⟩⟩,⟨⟨Z567,Z4753,Z7676,Z567⟩,⟨Z1404,(R (R Z5277 u38 38) u102 102),Z1404,Z1404⟩,⟨Z2316,Z5872,Z2316,Z2316⟩,⟨Z3201,(R Z6932 u88 88),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3519,(R Z7117 u122 122),(R u65 Z63 65)⟩,⟨Z758,Z4890,Z758,Z758⟩,⟨Z1617,(R Z5413 u86 86),Z1617,Z1617⟩,⟨(R u49 Z2544 49),Z6298,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z247,Z3701,(R Z7394 u122 122),Z247⟩,⟨Z1048,(R Z5010 u76 76),Z1048,Z1048⟩,⟨Z1998,(R Z5563 u90 90),Z1998,Z1998⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6559 u116 116),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3886,(R (R Z7530 u88 88) u122 122),(R u1 Z415 1)⟩,⟨Z1260,(R (R Z5139 u38 38) u102 102),Z1260,Z1260⟩,⟨Z2145,(R (R Z5794 u38 38) u102 102),Z2145,Z2145⟩,⟨(R u127 Z3050 127),Z6791,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4780,(R Z7730 u116 116),(R u79 Z646 79)⟩,⟨(R Z1442 u90 90),Z5311,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2351,Z6007,Z2351,Z2351⟩,⟨(R u63 Z3241 63),(R (R Z6958 u88 88) u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3566,(R Z7155 u116 116),(R u65 Z115 65)⟩,⟨(R u79 Z794 79),(R (R Z4923 u76 76) u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5453,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6358 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3758,Z7432,(R (R Z297 u86 86) u102 102)⟩,⟨Z1091,(R Z5037 u76 76),Z1091,Z1091⟩,⟨Z2029,(R (R Z5622 u38 38) u102 102),Z2029,Z2029⟩,⟨Z2855,(R Z6627 u122 122),Z2855,Z2855⟩⟩,⟨⟨Z465,(R Z4308 u86 86),(R (R (R Z7565 u88 88) u116 116) u122 122),Z465⟩,⟨Z1304,Z5177,Z1304,Z1304⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z5810 u38 38) u102 102),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3093,Z6819,Z3093,Z3093⟩⟩,⟨⟨Z691,(R Z4799 u90 90),(R (R Z7831 u116 116) u122 122),Z691⟩,⟨Z1481,(R (R Z5333 u86 86) u90 90),Z1481,Z1481⟩,⟨Z2384,Z6054,Z2384,Z2384⟩,⟨(R u63 Z3270 63),(R Z6989 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z158,Z3619,(R Z7309 u88 88),Z158⟩,⟨Z943,(R (R Z4948 u76 76) u86 86),Z943,Z943⟩,⟨(R Z1788 u36 36),Z5492,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2701 49),(R (R Z6399 u88 88) u122 122),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3810,(R Z7489 u88 88),(R u79 Z344 79)⟩,⟨(R Z1179 u88 88),(R (R Z5064 u38 38) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u100 Z2073 100),Z5694,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R Z6707 u116 116) u122 122),(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4736 u76 76),Z7633,(R Z510 u90 90)⟩,⟨Z1377,Z5215,Z1377,Z1377⟩,⟨(R u44 Z2243 44),Z5833,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3163 127),(R Z6887 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z711,(R Z4823 u90 90),Z711,Z711⟩,⟨Z1508,(R (R (R Z5364 u38 38) u86 86) u102 102),Z1508,Z1508⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6098 u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3357,(R (R Z7035 u116 116) u122 122),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,(R (R Z7092 u88 88) u116 116),(R u65 Z24 65)⟩,⟨(R u15 Z741 15),(R (R Z4871 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1550 u86 86),(R Z5399 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2525 113),Z6234,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3683,Z7354,(R u1 Z212 1)⟩,⟨Z989,(R Z4987 u76 76),Z989,Z989⟩,⟨(R Z1892 u38 38),(R Z5535 u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2774 u38 38),Z6507,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z390,Z3868,(R Z7515 u88 88),Z390⟩,⟨Z1200,(R Z5104 u90 90),Z1200,Z1200⟩,⟨Z2133,Z5740,Z2133,Z2133⟩,⟨Z2986,(R Z6765 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4759 u38 38) u102 102),(R Z7687 u122 122),(R u44 Z580 44)⟩,⟨Z1408,(R (R Z5282 u38 38) u102 102),Z1408,Z1408⟩,⟨Z2327,Z5959,Z2327,Z2327⟩,⟨Z3212,(R Z6943 u116 116),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3528,(R Z7125 u116 116),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u15 Z762 15),Z4898,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1630,(R Z5417 u86 86),Z1630,Z1630⟩,⟨(R u113 Z2573 113),Z6310,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z261,Z3727,(R Z7399 u88 88),Z261⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R (R Z5023 u38 38) u76 76) u102 102),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2004,(R Z5573 u90 90),Z2004,Z2004⟩,⟨(R u63 Z2814 63),(R Z6567 u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4040,(R (R Z7545 u88 88) u122 122),(R u65 Z437 65)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5146,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u44 Z2149 44),(R (R Z5798 u38 38) u102 102),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3061 127),(R Z6796 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4784 u86 86),Z7746,(R u79 Z657 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5316 u86 86),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2358,(R Z6019 u116 116),Z2358,Z2358⟩,⟨(R u127 Z3256 127),(R Z6970 u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3578,(R Z7162 u122 122),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4930 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1712,Z5461,Z1712,Z1712⟩,⟨(R Z2645 u116 116),(R Z6375 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u15 Z305 15),Z3762,Z7440,(R u15 Z305 15)⟩,⟨Z1100,(R Z5041 u76 76),Z1100,Z1100⟩,⟨Z2040,Z5647,Z2040,Z2040⟩,⟨Z2871,(R Z6643 u116 116),Z2871,Z2871⟩⟩,⟨⟨Z478,Z4544,(R Z7575 u116 116),Z478⟩,⟨(R Z1314 u18 18),Z5191,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z5814 u38 38) u102 102),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R (R (R Z3122 u108 108) u116 116) u128 128),Z6835,(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R (R Z3122 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z695,(R (R Z4804 u38 38) u102 102),Z695,Z695⟩,⟨Z1495,(R Z5341 u86 86),Z1495,Z1495⟩,⟨Z2393,Z6062,Z2393,Z2393⟩,⟨(R u63 Z3274 63),Z6994,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3635,(R Z7316 u88 88),(R Z166 u36 36)⟩,⟨Z951,(R Z4955 u76 76),Z951,Z951⟩,⟨(R u100 Z1798 100),Z5497,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2719 49),(R Z6438 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z354,Z3823,(R Z7497 u88 88),Z354⟩,⟨Z1184,(R Z5076 u86 86),Z1184,Z1184⟩,⟨(R Z2080 u102 102),Z5705,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2912,Z6715,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z518 15),(R Z4740 u76 76),Z7645,(R u15 Z518 15)⟩,⟨Z1390,(R Z5224 u90 90),Z1390,Z1390⟩,⟨(R u44 Z2249 44),Z5847,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3175,Z6894,Z3175,Z3175⟩⟩,⟨⟨Z715,Z4834,Z715,Z715⟩,⟨Z1512,(R Z5371 u86 86),Z1512,Z1512⟩,⟨(R u44 Z2465 44),(R Z6114 u88 88),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3375,(R Z7065 u116 116),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3394,Z7071,(R u1 Z5 1)⟩,⟨Z720,Z4847,Z720,Z720⟩,⟨Z1517,(R (R (R Z5385 u38 38) u86 86) u102 102),Z1517,Z1517⟩,⟨(R (R Z2501 u108 108) u128 128),Z6134,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩⟩,⟨⟨Z179,Z3644,(R Z7331 u122 122),Z179⟩,⟨(R Z967 u81 81),(R Z4963 u76 76),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u100 Z1845 100),(R Z5510 u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2738 113),Z6458,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z365,Z3830,(R Z7502 u88 88),Z365⟩,⟨Z1189,(R Z5085 u86 86),Z1189,Z1189⟩,⟨Z2108,(R (R Z5720 u38 38) u102 102),Z2108,Z2108⟩,⟨(R u113 Z2953 113),(R Z6728 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4746 u76 76),Z7658,(R u15 Z531 15)⟩,⟨Z1396,Z5245,Z1396,Z1396⟩,⟨(R u44 Z2261 44),Z5857,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3194,(R Z6918 u88 88),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3464,(R Z7106 u122 122),(R u1 Z36 1)⟩,⟨(R u79 Z747 79),Z4876,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5405 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),Z6254,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3690,(R Z7374 u116 116),(R u65 Z227 65)⟩,⟨Z1004,(R Z4999 u76 76),Z1004,Z1004⟩,⟨Z1911,(R (R (R Z5552 u38 38) u90 90) u102 102),Z1911,Z1911⟩,⟨Z2781,Z6538,Z2781,Z2781⟩⟩,⟨⟨(R Z402 u88 88),Z3878,(R (R Z7521 u88 88) u122 122),(R Z402 u88 88)⟩,⟨Z1208,(R Z5111 u90 90),Z1208,Z1208⟩,⟨(R u44 Z2138 44),Z5750,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3018,Z6771,Z3018,Z3018⟩⟩,⟨⟨Z618,Z4769,(R Z7696 u122 122),Z618⟩,⟨Z1413,Z5295,Z1413,Z1413⟩,⟨Z2342,(R Z5975 u88 88),Z2342,Z2342⟩,⟨(R (R Z3226 u122 122) u128 128),(R Z6949 u88 88),(R (R Z3226 u122 122) u128 128),(R (R Z3226 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3542,(R Z7134 u116 116),Z88⟩,⟨(R u15 Z767 15),Z4903,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1655 u128 128),(R Z5428 u90 90),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u49 Z2596 49),Z6334,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3735,(R Z7409 u88 88),(R Z272 u38 38)⟩,⟨Z1078,(R (R (R Z5028 u38 38) u76 76) u102 102),Z1078,Z1078⟩,⟨Z2013,Z5601,Z2013,Z2013⟩,⟨(R u127 Z2840 127),(R Z6591 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4112 u76 76),(R (R Z7554 u88 88) u116 116),(R u65 Z449 65)⟩,⟨Z1291,(R (R Z5160 u38 38) u102 102),Z1291,Z1291⟩,⟨Z2154,(R (R Z5803 u38 38) u102 102),Z2154,Z2154⟩,⟨Z3073,(R (R Z6803 u88 88) u116 116),Z3073,Z3073⟩⟩,⟨⟨Z671,(R Z4792 u86 86),(R Z7765 u122 122),Z671⟩,⟨Z1468,(R Z5324 u86 86),Z1468,Z1468⟩,⟨(R Z2369 u38 38),Z6030,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3261 127),Z6978,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z139,Z3596,(R Z7293 u88 88),Z139⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R Z4937 u76 76) u86 86),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R Z1737 u38 38),(R (R Z5477 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2668 u36 36),(R (R Z6389 u88 88) u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u79 Z328 79),Z3773,Z7451,(R u79 Z328 79)⟩,⟨Z1154,(R Z5048 u76 76),Z1154,Z1154⟩,⟨(R Z2055 u36 36),Z5660,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2878,Z6667,Z2878,Z2878⟩⟩,⟨⟨Z485,(R (R Z4611 u38 38) u102 102),Z7595,Z485⟩,⟨Z1364,(R (R (R Z5199 u38 38) u86 86) u102 102),Z1364,Z1364⟩,⟨Z2230,Z5820,Z2230,Z2230⟩,⟨(R u63 Z3136 63),(R Z6866 u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z704,Z4811,Z704,Z704⟩,⟨Z1501,(R Z5352 u86 86),Z1501,Z1501⟩,⟨(R Z2400 u102 102),Z6078,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3321,Z7014,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3417,(R Z7083 u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z726 15),Z4853,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1529,(R (R (R Z5389 u38 38) u86 86) u102 102),Z1529,Z1529⟩,⟨(R u49 Z2509 49),Z6146,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3661,(R Z7342 u122 122),(R Z188 u76 76)⟩,⟨Z976,(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),Z976,Z976⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z5518 u90 90),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨(R u113 Z2745 113),Z6478,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z374,Z3843,(R Z7506 u88 88),Z374⟩,⟨Z1193,Z5090,Z1193,Z1193⟩,⟨Z2113,(R (R Z5724 u38 38) u102 102),Z2113,Z2113⟩,⟨(R Z2961 u122 122),(R Z6734 u88 88),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4750 u76 76),Z7671,(R u79 Z556 79)⟩,⟨Z1400,Z5265,Z1400,Z1400⟩,⟨(R u44 (R Z2268 u36 36) 44),Z5866,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨Z3198,(R Z6929 u116 116),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,Z7112,(R u1 Z42 1)⟩,⟨(R u79 Z752 79),Z4886,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5409 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2541,(R Z6290 u122 122),Z2541,Z2541⟩⟩,⟨⟨(R u65 Z238 65),Z3696,Z7386,(R u65 Z238 65)⟩,⟨Z1025,(R Z5007 u76 76),Z1025,Z1025⟩,⟨(R Z1920 u102 102),(R (R (R Z5556 u38 38) u90 90) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6547,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z406,Z3882,(R Z7527 u88 88),Z406⟩,⟨Z1248,(R (R Z5129 u38 38) u102 102),Z1248,Z1248⟩,⟨Z2142,(R (R Z5791 u38 38) u102 102),Z2142,Z2142⟩,⟨(R u63 Z3037 63),(R Z6779 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4777,Z7716,(R u15 Z631 15)⟩,⟨Z1429,Z5307,Z1429,Z1429⟩,⟨Z2347,Z5990,Z2347,Z2347⟩,⟨(R u63 Z3234 63),(R Z6955 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3560,(R Z7149 u116 116),(R u1 Z92 1)⟩,⟨(R u79 Z788 79),(R Z4918 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5443,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2609 49),(R Z6346 u122 122),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3745,Z7423,(R Z294 u86 86)⟩,⟨Z1085,(R Z5033 u76 76),Z1085,Z1085⟩,⟨Z2025,(R (R Z5618 u38 38) u102 102),Z2025,Z2025⟩,⟨(R u127 Z2849 127),Z6615,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z459,(R Z4292 u86 86),(R Z7562 u88 88),Z459⟩,⟨Z1298,(R (R Z5164 u38 38) u102 102),Z1298,Z1298⟩,⟨Z2169,(R (R Z5807 u38 38) u102 102),Z2169,Z2169⟩,⟨Z3086,Z6816,Z3086,Z3086⟩⟩,⟨⟨Z688,(R Z4796 u86 86),(R Z7817 u122 122),Z688⟩,⟨Z1478,(R (R Z5328 u86 86) u90 90),Z1478,Z1478⟩,⟨Z2378,Z6043,Z2378,Z2378⟩,⟨(R u63 Z3267 63),Z6982,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z149,Z3616,Z7305,Z149⟩,⟨Z939,(R (R (R (R Z4943 u38 38) u76 76) u86 86) u102 102),Z939,Z939⟩,⟨Z1765,Z5485,Z1765,Z1765⟩,⟨(R Z2672 u36 36),(R Z6394 u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u79 Z340 79),Z3797,(R Z7473 u122 122),(R u79 Z340 79)⟩,⟨Z1174,(R Z5056 u76 76),Z1174,Z1174⟩,⟨(R u100 Z2063 100),(R (R Z5678 u38 38) u102 102),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z2885,Z6695,Z2885,Z2885⟩⟩,⟨⟨(R Z507 u76 76),(R Z4733 u76 76),(R Z7630 u116 116),(R Z507 u76 76)⟩,⟨Z1371,(R Z5207 u86 86),Z1371,Z1371⟩,⟨(R Z2238 u108 108),Z5828,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3153 127),(R Z6883 u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z708,(R (R (R Z4817 u38 38) u90 90) u102 102),Z708,Z708⟩,⟨Z1505,(R Z5360 u86 86),Z1505,Z1505⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6091 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3343,(R Z7021 u122 122),Z3343,Z3343⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3451,(R Z7088 u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z732 15),Z4858,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5393 u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2515 49),Z6163,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3668,(R Z7350 u116 116),(R u1 Z200 1)⟩,⟨Z980,(R (R Z4977 u76 76) u90 90),Z980,Z980⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z5529 u90 90),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨Z2762,Z6494,Z2762,Z2762⟩⟩,⟨⟨Z380,Z3860,(R (R Z7511 u88 88) u122 122),Z380⟩,⟨Z1197,Z5099,Z1197,Z1197⟩,⟨Z2122,Z5736,Z2122,Z2122⟩,⟨Z2978,Z6746,Z2978,Z2978⟩⟩,⟨⟨(R u44 Z569 44),(R Z4754 u90 90),(R Z7677 u122 122),(R u44 Z569 44)⟩,⟨Z1405,(R (R Z5278 u38 38) u102 102),Z1405,Z1405⟩,⟨Z2318,Z5954,Z2318,Z2318⟩,⟨Z3202,Z6934,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3521,Z7118,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u15 Z759 15),Z4891,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1627,(R Z5414 u86 86),Z1627,Z1627⟩,⟨(R u49 Z2546 49),Z6302,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z249,Z3703,(R Z7395 u116 116),Z249⟩,⟨Z1049,(R Z5011 u76 76),Z1049,Z1049⟩,⟨Z2001,(R Z5566 u90 90),Z2001,Z2001⟩,⟨Z2806,Z6562,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z423 1),(R Z3976 u76 76),(R Z7537 u88 88),(R u1 Z423 1)⟩,⟨Z1273,Z5141,Z1273,Z1273⟩,⟨Z2146,(R (R Z5795 u38 38) u102 102),Z2146,Z2146⟩,⟨(R u127 Z3051 127),(R Z6793 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4781,(R (R Z7731 u116 116) u122 122),(R u79 Z647 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5313 u86 86) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2352,Z6014,Z2352,Z2352⟩,⟨(R u63 Z3247 63),Z6960,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,Z7156,(R u65 Z116 65)⟩,⟨(R Z810 u76 76),(R Z4924 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5455 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6362 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3759,(R Z7433 u122 122),(R (R Z298 u86 86) u102 102)⟩,⟨Z1092,(R Z5038 u76 76),Z1092,Z1092⟩,⟨Z2030,(R (R Z5623 u38 38) u102 102),Z2030,Z2030⟩,⟨Z2859,Z6631,Z2859,Z2859⟩⟩,⟨⟨Z471,(R (R Z4517 u38 38) u102 102),(R (R Z7566 u88 88) u122 122),Z471⟩,⟨Z1307,Z5179,Z1307,Z1307⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R Z5811 u38 38) u102 102),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R Z6826 u116 116),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z692,Z4800,(R Z7832 u122 122),Z692⟩,⟨Z1482,(R (R Z5336 u86 86) u90 90),Z1482,Z1482⟩,⟨Z2386,Z6055,Z2386,Z2386⟩,⟨(R u63 Z3271 63),Z6990,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3620,(R Z7310 u88 88),(R Z163 u36 36)⟩,⟨Z948,(R (R Z4949 u76 76) u86 86),Z948,Z948⟩,⟨(R Z1789 u36 36),Z5493,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2705 49),Z6402,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3811,(R Z7490 u88 88),(R u79 Z346 79)⟩,⟨(R Z1180 u88 88),Z5070,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u100 Z2074 100),Z5700,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R Z2909 u88 88) u128 128),(R Z6710 u122 122),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4737 u76 76) u90 90),(R Z7640 u116 116),(R (R Z511 u76 76) u90 90)⟩,⟨Z1382,Z5218,Z1382,Z1382⟩,⟨(R u44 Z2245 44),Z5835,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3164 127),Z6889,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z712,(R Z4825 u90 90),Z712,Z712⟩,⟨Z1509,(R Z5366 u86 86),Z1509,Z1509⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6099 u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3359,(R Z7036 u122 122),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,(R Z7093 u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z742 79),(R (R Z4872 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5400 u86 86),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2526 113),(R Z6238 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3684,Z7355,(R u1 Z213 1)⟩,⟨Z990,(R Z4988 u76 76),Z990,Z990⟩,⟨(R Z1893 u38 38),(R Z5538 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2776 u38 38),(R Z6522 u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z392,Z3873,(R Z7516 u88 88),Z392⟩,⟨Z1201,(R (R (R Z5106 u38 38) u90 90) u102 102),Z1201,Z1201⟩,⟨Z2134,Z5741,Z2134,Z2134⟩,⟨Z2988,Z6766,Z2988,Z2988⟩⟩,⟨⟨(R u44 Z581 44),Z4761,Z7690,(R u44 Z581 44)⟩,⟨Z1409,(R (R Z5283 u38 38) u102 102),Z1409,Z1409⟩,⟨Z2328,Z5966,Z2328,Z2328⟩,⟨Z3213,Z6944,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3531,Z7126,(R u65 Z68 65)⟩,⟨(R u15 Z763 15),Z4899,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1631,(R Z5418 u90 90),Z1631,Z1631⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6311,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩⟩,⟨⟨Z268,Z3729,(R Z7400 u88 88),Z268⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R (R Z5024 u38 38) u76 76) u102 102),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2006,(R Z5578 u90 90),Z2006,Z2006⟩,⟨(R u63 Z2815 63),Z6571,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4044,(R (R Z7549 u88 88) u116 116),(R u65 Z440 65)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5147,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u44 Z2150 44),(R (R Z5799 u38 38) u102 102),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3062 127),(R Z6798 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4785 u86 86) u90 90),(R Z7747 u122 122),(R u79 Z658 79)⟩,⟨Z1447,(R (R (R Z5318 u38 38) u86 86) u102 102),Z1447,Z1447⟩,⟨Z2360,Z6022,Z2360,Z2360⟩,⟨(R u127 Z3257 127),Z6971,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3579,(R Z7169 u122 122),(R u65 Z127 65)⟩,⟨(R u82 Z906 82),(R Z4931 u76 76),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5462,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2652,(R Z6378 u88 88),Z2652,Z2652⟩⟩,⟨⟨(R u15 Z308 15),Z3763,(R Z7441 u116 116),(R u15 Z308 15)⟩,⟨(R Z1102 u18 18),(R Z5043 u76 76),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2050,Z5650,Z2050,Z2050⟩,⟨Z2872,Z6647,Z2872,Z2872⟩⟩,⟨⟨Z481,(R (R Z4593 u38 38) u102 102),Z7576,Z481⟩,⟨Z1341,(R Z5193 u86 86),Z1341,Z1341⟩,⟨Z2189,(R (R Z5815 u38 38) u102 102),Z2189,Z2189⟩,⟨(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R Z6836 u116 116),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z696,Z4806,Z696,Z696⟩,⟨Z1496,(R (R (R Z5343 u38 38) u86 86) u102 102),Z1496,Z1496⟩,⟨(R Z2395 u102 102),Z6063,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3317,(R Z6998 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3637,(R (R Z7317 u88 88) u116 116),(R Z167 u36 36)⟩,⟨Z952,(R (R (R Z4957 u38 38) u76 76) u102 102),Z952,Z952⟩,⟨(R u100 Z1799 100),Z5503,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2727 113),(R Z6446 u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z356,Z3826,(R (R Z7498 u88 88) u116 116),Z356⟩,⟨Z1185,(R Z5077 u86 86),Z1185,Z1185⟩,⟨Z2083,Z5706,Z2083,Z2083⟩,⟨(R u49 Z2920 49),Z6716,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4742 u38 38) u76 76) u102 102),Z7646,(R u15 Z519 15)⟩,⟨Z1392,(R (R (R Z5226 u38 38) u90 90) u102 102),Z1392,Z1392⟩,⟨(R u44 Z2252 44),Z5848,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3177,(R Z6898 u116 116),Z3177,Z3177⟩⟩,⟨⟨Z716,Z4835,Z716,Z716⟩,⟨Z1513,(R Z5372 u86 86),Z1513,Z1513⟩,⟨(R u44 Z2467 44),Z6118,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3378,Z7066,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3395,Z7080,(R u1 Z6 1)⟩,⟨Z721,Z4848,Z721,Z721⟩,⟨Z1518,(R (R (R Z5386 u38 38) u86 86) u102 102),Z1518,Z1518⟩,⟨(R (R Z2503 u108 108) u128 128),Z6135,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩⟩,⟨⟨(R u100 Z180 100),Z3645,Z7332,(R u100 Z180 100)⟩,⟨(R Z969 u81 81),(R Z4964 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u100 Z1848 100),(R (R (R Z5512 u38 38) u90 90) u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2739 113),Z6466,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z366,Z3831,(R Z7503 u88 88),Z366⟩,⟨Z1190,(R Z5086 u86 86),Z1190,Z1190⟩,⟨Z2109,(R (R Z5721 u38 38) u102 102),Z2109,Z2109⟩,⟨(R u113 Z2955 113),Z6729,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4747 u76 76),(R Z7664 u116 116),(R u79 Z550 79)⟩,⟨Z1397,(R (R Z5259 u38 38) u102 102),Z1397,Z1397⟩,⟨(R u44 (R Z2263 u36 36) 44),Z5858,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3195,Z6920,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3465,Z7107,(R u1 Z37 1)⟩,⟨(R u79 Z748 79),Z4879,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5406 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),(R Z6282 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3691,(R Z7380 u116 116),(R u65 Z232 65)⟩,⟨(R u82 Z1010 82),(R (R (R Z5003 u38 38) u76 76) u102 102),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1912,(R (R (R Z5553 u38 38) u90 90) u102 102),Z1912,Z1912⟩,⟨Z2790,Z6539,Z2790,Z2790⟩⟩,⟨⟨(R Z403 u88 88),Z3879,(R Z7523 u88 88),(R Z403 u88 88)⟩,⟨Z1235,(R Z5112 u90 90),Z1235,Z1235⟩,⟨(R u44 Z2139 44),Z5751,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u63 Z3024 63),(R Z6776 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4770 u90 90),Z7703,(R u15 Z619 15)⟩,⟨Z1414,Z5296,Z1414,Z1414⟩,⟨Z2343,Z5978,Z2343,Z2343⟩,⟨(R Z3227 u128 128),(R Z6950 u88 88),(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3546,Z7135,(R u1 Z89 1)⟩,⟨(R u15 Z768 15),(R (R Z4905 u76 76) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z5430 u90 90),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u49 Z2597 49),(R Z6339 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3739,(R (R Z7410 u88 88) u122 122),(R Z273 u38 38)⟩,⟨Z1079,(R Z5029 u76 76),Z1079,Z1079⟩,⟨Z2016,Z5604,Z2016,Z2016⟩,⟨(R u127 Z2841 127),Z6595,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4153 u38 38) u102 102),(R Z7555 u88 88),(R u65 Z450 65)⟩,⟨Z1292,(R (R Z5161 u38 38) u102 102),Z1292,Z1292⟩,⟨Z2155,(R (R Z5804 u38 38) u102 102),Z2155,Z2155⟩,⟨(R u44 Z3079 44),(R Z6804 u88 88),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z676,(R Z4793 u86 86),(R Z7766 u116 116),Z676⟩,⟨Z1469,(R Z5325 u86 86),Z1469,Z1469⟩,⟨Z2371,Z6031,Z2371,Z2371⟩,⟨(R (R u127 Z3263 127) u128 128),(R Z6979 u116 116),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3613,Z7296,Z141⟩,⟨Z917,(R (R (R Z4938 u76 76) u86 86) u90 90),Z917,Z917⟩,⟨(R u100 Z1752 100),(R (R Z5478 u38 38) u102 102),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2669,(R (R Z6390 u88 88) u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u79 Z331 79),Z3793,(R Z7452 u122 122),(R u79 Z331 79)⟩,⟨Z1167,(R Z5051 u76 76),Z1167,Z1167⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5673 u38 38) u102 102),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2882,(R Z6671 u122 122),Z2882,Z2882⟩⟩,⟨⟨Z492,(R (R Z4613 u38 38) u102 102),(R Z7596 u122 122),Z492⟩,⟨Z1366,(R Z5204 u86 86),Z1366,Z1366⟩,⟨Z2235,Z5821,Z2235,Z2235⟩,⟨(R u63 Z3140 63),Z6867,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z705,Z4812,Z705,Z705⟩,⟨Z1502,(R (R (R Z5354 u38 38) u86 86) u102 102),Z1502,Z1502⟩,⟨Z2401,Z6079,Z2401,Z2401⟩,⟨Z3324,Z7018,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3418,(R Z7084 u88 88),(R u1 Z12 1)⟩,⟨(R u15 Z728 15),Z4855,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1530,(R Z5390 u86 86),Z1530,Z1530⟩,⟨(R u49 Z2510 49),Z6147,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z194,Z3663,Z7343,Z194⟩,⟨Z977,(R (R Z4972 u76 76) u90 90),Z977,Z977⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z5519 u90 90),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2753,(R Z6483 u116 116),Z2753,Z2753⟩⟩,⟨⟨Z377,Z3847,(R Z7508 u88 88),Z377⟩,⟨Z1194,Z5091,Z1194,Z1194⟩,⟨Z2115,Z5729,Z2115,Z2115⟩,⟨Z2969,Z6736,Z2969,Z2969⟩⟩,⟨⟨(R u79 Z557 79),Z4751,(R Z7672 u122 122),(R u79 Z557 79)⟩,⟨Z1401,Z5266,Z1401,Z1401⟩,⟨Z2300,Z5869,Z2300,Z2300⟩,⟨Z3199,Z6930,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3510,(R Z7115 u116 116),(R u1 Z44 1)⟩,⟨(R u79 Z754 79),Z4887,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5410 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2542 49),(R Z6291 u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3697,(R Z7387 u122 122),(R u65 Z239 65)⟩,⟨Z1044,(R Z5008 u76 76),Z1044,Z1044⟩,⟨(R Z1922 u102 102),(R (R (R Z5557 u38 38) u90 90) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6555,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z408 1),Z3884,(R (R Z7528 u88 88) u116 116),(R u1 Z408 1)⟩,⟨Z1251,Z5134,Z1251,Z1251⟩,⟨Z2143,(R (R Z5792 u38 38) u102 102),Z2143,Z2143⟩,⟨(R u127 Z3045 127),Z6782,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4778,(R Z7717 u122 122),(R u15 Z634 15)⟩,⟨Z1438,Z5308,Z1438,Z1438⟩,⟨Z2348,Z5991,Z2348,Z2348⟩,⟨(R u63 Z3237 63),(R (R Z6956 u88 88) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3563,(R Z7151 u122 122),(R u1 Z104 1)⟩,⟨(R u79 Z792 79),(R Z4919 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5451,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6350 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3746,Z7424,(R Z295 u102 102)⟩,⟨Z1086,(R Z5034 u76 76),Z1086,Z1086⟩,⟨Z2027,(R (R Z5619 u38 38) u102 102),Z2027,Z2027⟩,⟨(R u127 Z2850 127),(R Z6619 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z460,(R Z4300 u86 86),(R (R Z7563 u88 88) u122 122),Z460⟩,⟨Z1300,Z5165,Z1300,Z1300⟩,⟨Z2171,(R (R Z5808 u38 38) u102 102),Z2171,Z2171⟩,⟨(R u44 Z3087 44),(R Z6817 u122 122),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z689,(R Z4797 u86 86),(R Z7829 u122 122),Z689⟩,⟨Z1479,(R (R Z5329 u86 86) u90 90),Z1479,Z1479⟩,⟨Z2380,(R Z6046 u88 88),Z2380,Z2380⟩,⟨(R u63 Z3268 63),Z6985,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z152,Z3617,(R Z7307 u88 88),Z152⟩,⟨Z940,(R (R Z4945 u76 76) u86 86),Z940,Z940⟩,⟨(R Z1786 u36 36),Z5486,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2673 u36 36),(R Z6395 u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u79 Z341 79),Z3799,(R Z7486 u116 116),(R u79 Z341 79)⟩,⟨(R Z1176 u88 88),(R Z5057 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2064,(R (R Z5679 u38 38) u102 102),Z2064,Z2064⟩,⟨Z2888,(R Z6699 u122 122),Z2888,Z2888⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4734 u76 76),(R (R Z7631 u116 116) u122 122),(R (R Z508 u76 76) u90 90)⟩,⟨Z1375,Z5211,Z1375,Z1375⟩,⟨(R Z2240 u108 108),Z5830,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3154 127),Z6885,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z709,(R Z4819 u90 90),Z709,Z709⟩,⟨Z1506,(R Z5361 u86 86),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6094,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3351,(R Z7024 u116 116),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,(R Z7089 u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z733 15),(R (R Z4868 u38 38) u102 102),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5394 u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2518 49),(R Z6166 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3680,Z7351,(R u1 Z201 1)⟩,⟨Z987,(R Z4980 u76 76),Z987,Z987⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z5531 u90 90),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨Z2764,Z6495,Z2764,Z2764⟩⟩,⟨⟨Z383,Z3861,(R Z7512 u88 88),Z383⟩,⟨Z1198,Z5100,Z1198,Z1198⟩,⟨Z2130,Z5737,Z2130,Z2130⟩,⟨Z2981,(R Z6747 u122 122),Z2981,Z2981⟩⟩,⟨⟨Z576,Z4756,(R Z7685 u116 116),Z576⟩,⟨Z1406,(R (R Z5279 u38 38) u102 102),Z1406,Z1406⟩,⟨Z2319,Z5955,Z2319,Z2319⟩,⟨Z3203,Z6935,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3524,Z7119,(R u65 Z65 65)⟩,⟨(R u15 Z760 15),Z4892,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1628,(R Z5415 u86 86),Z1628,Z1628⟩,⟨(R u49 Z2547 49),Z6306,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z250,Z3725,(R (R Z7396 u116 116) u122 122),Z250⟩,⟨Z1063,(R (R (R Z5021 u38 38) u76 76) u102 102),Z1063,Z1063⟩,⟨Z2002,(R Z5568 u90 90),Z2002,Z2002⟩,⟨(R u63 Z2808 63),Z6563,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3984,(R Z7539 u88 88),(R u1 Z426 1)⟩,⟨Z1274,Z5144,Z1274,Z1274⟩,⟨(R u44 Z2147 44),(R (R Z5796 u38 38) u102 102),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3056 127),(R Z6794 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4782,(R Z7732 u122 122),(R u79 Z648 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5314 u86 86),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2354,Z6015,Z2354,Z2354⟩,⟨(R u127 Z3253 127),Z6961,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3574,(R Z7157 u122 122),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4926 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5458,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6363 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3760,Z7434,(R (R Z299 u86 86) u102 102)⟩,⟨Z1096,(R Z5039 u76 76),Z1096,Z1096⟩,⟨Z2038,Z5635,Z2038,Z2038⟩,⟨Z2860,Z6638,Z2860,Z2860⟩⟩,⟨⟨Z472,(R (R Z4519 u38 38) u102 102),Z7567,Z472⟩,⟨(R Z1309 u18 18),Z5187,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z5812 u38 38) u102 102),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z6827,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z693,Z4801,(R Z7839 u122 122),Z693⟩,⟨Z1490,(R (R Z5337 u86 86) u90 90),Z1490,Z1490⟩,⟨Z2387,Z6058,Z2387,Z2387⟩,⟨(R u63 Z3272 63),(R Z6991 u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3632,(R Z7313 u88 88),(R Z164 u36 36)⟩,⟨Z949,(R (R Z4950 u76 76) u86 86),Z949,Z949⟩,⟨(R u100 Z1796 100),Z5495,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2706 49),Z6410,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z349,Z3813,(R Z7491 u88 88),Z349⟩,⟨Z1181,(R Z5073 u86 86),Z1181,Z1181⟩,⟨(R u100 Z2075 100),Z5702,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R (R (R Z2910 u88 88) u116 116) u128 128),(R Z6711 u122 122),(R (R (R Z2910 u88 88) u116 116) u128 128),(R (R (R Z2910 u88 88) u116 116) u128 128)⟩⟩,⟨⟨Z512,(R Z4738 u76 76),Z7641,Z512⟩,⟨Z1388,Z5219,Z1388,Z1388⟩,⟨(R u44 Z2246 44),Z5839,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3165 127),Z6890,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z713,Z4827,Z713,Z713⟩,⟨Z1510,(R Z5369 u86 86),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6106,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3372,(R Z7054 u88 88),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3460,(R (R Z7094 u88 88) u122 122),(R u65 Z28 65)⟩,⟨(R u79 Z743 79),(R (R Z4873 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5401 u86 86),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2527 113),Z6242,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3686,(R Z7359 u116 116),(R u65 Z221 65)⟩,⟨Z995,(R Z4989 u76 76),Z995,Z995⟩,⟨(R Z1894 u38 38),(R Z5539 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2777 u38 38),Z6525,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z394,Z3874,(R Z7518 u88 88),Z394⟩,⟨Z1202,(R Z5107 u90 90),Z1202,Z1202⟩,⟨Z2135,Z5747,Z2135,Z2135⟩,⟨Z2989,Z6767,Z2989,Z2989⟩⟩,⟨⟨(R u44 Z583 44),Z4765,Z7693,(R u44 Z583 44)⟩,⟨Z1410,(R (R Z5284 u38 38) u102 102),Z1410,Z1410⟩,⟨Z2329,Z5970,Z2329,Z2329⟩,⟨Z3223,(R Z6946 u88 88),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3536,(R Z7127 u122 122),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u15 Z764 15),Z4900,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1644,(R Z5419 u90 90),Z1644,Z1644⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6315,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3730,(R Z7401 u88 88),(R Z269 u38 38)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R (R Z5025 u38 38) u76 76) u102 102),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2007,(R Z5581 u90 90),Z2007,Z2007⟩,⟨(R u63 Z2826 63),Z6579,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4056 u76 76),(R Z7550 u88 88),(R u65 Z441 65)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5157 u38 38) u102 102),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u44 Z2151 44),(R (R Z5800 u38 38) u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3063 127),(R Z6799 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4787 u86 86),Z7752,(R u79 Z659 79)⟩,⟨Z1452,(R Z5320 u86 86),Z1452,Z1452⟩,⟨Z2361,Z6023,Z2361,Z2361⟩,⟨(R u127 Z3258 127),Z6972,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3589,(R Z7170 u116 116),(R u65 Z128 65)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R Z4933 u76 76),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5463,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2654,(R Z6379 u88 88),Z2654,Z2654⟩⟩,⟨⟨(R u15 Z309 15),Z3764,Z7442,(R u15 Z309 15)⟩,⟨Z1129,(R Z5044 u76 76),Z1129,Z1129⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5654 u38 38) u102 102),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2874,Z6659,Z2874,Z2874⟩⟩,⟨⟨Z482,(R (R Z4595 u38 38) u102 102),(R Z7577 u122 122),Z482⟩,⟨Z1343,(R (R Z5194 u86 86) u90 90),Z1343,Z1343⟩,⟨(R u44 Z2191 44),(R (R Z5816 u38 38) u102 102),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3124,Z6837,Z3124,Z3124⟩⟩,⟨⟨Z697,Z4807,Z697,Z697⟩,⟨Z1497,(R Z5348 u86 86),Z1497,Z1497⟩,⟨(R Z2396 u102 102),Z6067,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3318,Z6999,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z173,Z3639,(R Z7318 u88 88),Z173⟩,⟨(R Z964 u81 81),(R Z4959 u76 76),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u100 Z1800 100),Z5504,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2731 113),(R Z6447 u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z359,Z3827,(R Z7499 u88 88),Z359⟩,⟨Z1186,(R (R (R Z5079 u38 38) u86 86) u102 102),Z1186,Z1186⟩,⟨Z2104,(R (R Z5717 u38 38) u102 102),Z2104,Z2104⟩,⟨(R u49 Z2921 49),(R Z6717 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4743 u76 76),(R Z7649 u116 116),(R u15 Z524 15)⟩,⟨Z1393,(R Z5231 u90 90),Z1393,Z1393⟩,⟨(R u44 Z2254 44),Z5850,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3182,Z6899,Z3182,Z3182⟩⟩,⟨⟨Z717,Z4836,Z717,Z717⟩,⟨Z1514,(R (R (R Z5382 u38 38) u86 86) u102 102),Z1514,Z1514⟩,⟨(R u44 Z2471 44),Z6122,(R u44 Z2471 44),(R u44 Z2471 44)⟩,⟨Z3380,(R Z7067 u122 122),Z3380,Z3380⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34974 ok34974)
