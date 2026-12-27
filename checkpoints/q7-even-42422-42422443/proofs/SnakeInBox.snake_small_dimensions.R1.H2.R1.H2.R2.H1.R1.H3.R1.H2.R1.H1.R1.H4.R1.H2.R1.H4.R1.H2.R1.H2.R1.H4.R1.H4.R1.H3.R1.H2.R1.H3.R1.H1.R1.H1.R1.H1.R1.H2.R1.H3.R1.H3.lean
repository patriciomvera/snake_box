import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s33706 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490079) (lf 945837292588253204) (lf 155653)) (node (lf 15100813457) (lf 1117002669690388552) (lf 134154512400466) (lf 15100813457)) (node (lf 119310502125705) (lf 85770229153820) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852630117) (lf 134155384815676) (lf 7852630117) (lf 7852630117))) (node (node (lf 9597722763) (lf 3424597) (lf 1062960569982205988) (lf 9597722763)) (node (lf 1351139265865875468) (lf 9150287701274697891856) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 1071978770998051014) (lf 963869282075836468) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211023) (lf 6272640657369000624136) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 3539327) (lf 11408998442) (lf 10134659219)) (node (lf 1098979476296319124) (lf 918829986595848216) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1777753) (lf 8265123239698251857992) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 8117234002149041668108) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698127515) (lf 819750800632234030) (lf 16375513148) (lf 14698127515)) (node (lf 8389107741) (lf 1117010363385823256) (lf 8389107741) (lf 8389107741)) (node (lf 68725987057749) (lf 1004410478170505224) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007735) (lf 9002956940865608237068) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1597579) (lf 3457327) (lf 11140382756) (lf 1597579)) (node (lf 127005875364007) (lf 1117005970372755534) (lf 1098993765584797778) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 810743598760230958) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781959) (lf 1099000918181838922) (lf 16577781959) (lf 16577781959))) (node (node (lf 5167620109) (lf 3473761) (lf 1098999263142838308) (lf 5167620109)) (node (lf 1974417) (lf 819734302656217104) (lf 1974417) (lf 1974417)) (node (lf 981902380672499858) (lf 1008905280899776564) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1657386792662171752) (lf 7969795155348894924808) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 83418980732527781374738436) (lf 1008913528579162128) (lf 1098971775352242218) (lf 83418980732527781374738436)) (node (lf 135801968418983) (lf 98964368424984) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526426865689) (lf 8265123241897275113548) (lf 66526426865689) (lf 66526426865689)) (node (lf 66528305946681) (lf 6272640659568023879692) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85837127663780156267462668) (lf 107214061666350) (lf 8117477227315245695044) (lf 85837127663780156267462668)) (node (lf 1613893) (lf 8264925057125391384604) (lf 1613893) (lf 1613893)) (node (lf 1008927827197264028) (lf 1004393986301149204) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 1153058960071049438) (lf 990873288056274964) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 1105927) (lf 3440955) (lf 11945787428) (lf 1105927)) (node (lf 7046897673) (lf 1080983770423492698) (lf 7046897673) (lf 7046897673)) (node (lf 59929625469003) (lf 9150666020136072118318) (lf 59929625469003) (lf 59929625469003)) (node (lf 7449960523) (lf 6272523563778688778248) (lf 7449960523) (lf 7449960523))) (node (node (lf 1140973579) (lf 3441009) (lf 11140562982) (lf 1140973579)) (node (lf 8929061901273753084066) (lf 963849490866536464) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133264076821) (lf 9150666024534118629430) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443662515) (lf 7748515291257270468616) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838659603) (lf 13086916632) (lf 990893079265771576) (lf 5838659603)) (node (lf 66524279119897) (lf 1116994970222805016) (lf 66524279119897) (lf 66524279119897)) (node (lf 51133398278219) (lf 981902372551442516) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315284664) (lf 97865930522636) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 270359) (lf 878304194132918326) (lf 990899677141106756) (lf 270359)) (node (lf 1026932878448541828) (lf 7379535384781250838556) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 12987084341976450695200) (lf 134155384815652) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3219847) (lf 97866467393556) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1677795333) (lf 3424585) (lf 129749620326436) (lf 1677795333)) (node (lf 1053937981793255562) (lf 918813493921251344) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 130305886871693) (lf 8855337974269622157364) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930637) (lf 666607518621007880) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10035172900632860393480) (lf 3506553) (lf 134151559610406) (lf 10035172900632860393480)) (node (lf 33538930286613) (lf 1116971880747565072) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038939215151126) (lf 9150666026733141884986) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329169461) (lf 8117513223126915891208) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 48932092846089) (lf 900827138327379996) (lf 972878681561825336) (lf 48932092846089)) (node (lf 138001260109979) (lf 1117004865827602456) (lf 138001260109979) (lf 138001260109979)) (node (lf 8191345281055680184474) (lf 9150593984532266614870) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1130536563082215610) (lf 882782499758440460) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 1826971) (lf 107214866645050) (lf 118760812511306) (lf 1826971)) (node (lf 8486466154191170060422) (lf 7896125283639350624284) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876131) (lf 122607492366386) (lf 1876131) (lf 1876131)) (node (lf 3326229) (lf 107762072190996) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506473) (lf 8707836061681529323540) (lf 77978150488493595035746308)) (node (lf 352291) (lf 112163272949836) (lf 134154915053656) (lf 352291)) (node (lf 110514207752328) (lf 981870488995971100) (lf 110514207752328) (lf 110514207752328)) (node (lf 7852564517) (lf 1004418178778546244) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476787339) (lf 3424599) (lf 852004) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 783705505637187600) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8781650092016033906830) (lf 1116991671688134708) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 7231871349203642138632) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013723795) (lf 783715955024183312) (lf 1062942977796046890) (lf 12013723795)) (node (lf 31339772796967) (lf 95665833492504) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106603545) (lf 9150666034429723279432) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712130775) (lf 801717702841630732) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111115) (lf 900827139535339566) (lf 1062968266563715132) (lf 14698111115)) (node (lf 1515681) (lf 1117012562409111576) (lf 1515681) (lf 1515681)) (node (lf 68725987057693) (lf 122604942032908) (lf 68725987057693) (lf 68725987057693)) (node (lf 909375) (lf 9003001976861882023948) (lf 909375) (lf 909375)))) (node (node (node (lf 1089541) (lf 3277107) (lf 1062940778772611108) (lf 1089541)) (node (lf 1035923583015338118) (lf 123158389325908) (lf 1062968266563846232) (lf 1035923583015338118)) (node (lf 129207314784459) (lf 900815588623450158) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584161895) (lf 852063) (lf 7584161895) (lf 7584161895))) (node (node (lf 112710479093899) (lf 3162467) (lf 765703200144965670) (lf 112710479093899)) (node (lf 32439284424723) (lf 7600896307069098344464) (lf 32439284424723) (lf 32439284424723)) (node (lf 51133264076883) (lf 8264979114614571089974) (lf 51133264076883) (lf 51133264076883)) (node (lf 16175194349) (lf 7969822176946659196936) (lf 16175194349) (lf 16175194349))) (node (node (lf 83418980840616371656237060) (lf 107212852920344) (lf 972875381952970802) (lf 83418980840616371656237060)) (node (lf 1107986675685277846) (lf 927841584031383576) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 66526426767385) (lf 9150666036628746534988) (lf 66526426767385) (lf 66526426767385)) (node (lf 113643749955258445950812216) (lf 7231871351402665394188) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 121506572230797) (lf 900827139937992756) (lf 118760409858116) (lf 121506572230797)) (node (lf 97926090784102505085681668) (lf 7600869292068403839004) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 794719) (lf 14966489108) (lf 794719) (lf 794719)) (node (lf 8658067553) (lf 7231871355800711905300) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 101159096746020) (lf 10134560903)) (node (lf 1333122668064702472) (lf 1117015863829921888) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 51132458639373) (lf 819754093865517108) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846266603) (lf 7453115184498247565320) (lf 16846266603) (lf 16846266603))) (node (node (lf 3154239499) (lf 3539313) (lf 1062940778772791334) (lf 3154239499)) (node (lf 1482805) (lf 1116971880478834704) (lf 1482805) (lf 1482805)) (node (lf 64327672045637) (lf 918836584202731578) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315699) (lf 9002893888271801679880) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159239) (lf 123156241842200) (lf 107764488110136) (lf 12282159239)) (node (lf 16711622839) (lf 109956800512024) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357895706) (lf 117656066375764) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410180837560) (lf 8707691942095406694412) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 221199) (lf 107214598209590) (lf 1098986069003403332) (lf 221199)) (node (lf 98531217785703672605851654) (lf 8855274910680699322396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1013431976714764448) (lf 1004411579695415334) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326211) (lf 9002812830075578630164) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4899151881) (lf 3293515) (lf 13153894436) (lf 4899151881)) (node (lf 2885984269) (lf 981863889643962384) (lf 2885984269) (lf 2885984269)) (node (lf 130306960629901) (lf 918833285667848244) (lf 130306960629901) (lf 130306960629901)) (node (lf 110016824881924623630630988) (lf 765686706262540296) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1224996691971768328) (lf 3391869) (lf 9003001991155533185062) (lf 1224996691971768328)) (node (lf 64325255864341) (lf 900805692213133336) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441748119) (lf 918844283468480584) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641320629) (lf 8707836055084459556872) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 84628054252196339615170568) (lf 85767544397852) (lf 1098979471933636664) (lf 84628054252196339615170568)) (node (lf 137451504287898) (lf 1080977167783411736) (lf 137451504287898) (lf 137451504287898)) (node (lf 1810525) (lf 1008926171620704346) (lf 1810525) (lf 1810525)) (node (lf 68727329235005) (lf 111060070252556) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 999887088542466190) (lf 1116994973108994106) (lf 7969939306820854759498) (lf 999887088542466190)) (node (lf 57729259987013) (lf 9150503880653881835548) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990891) (lf 1004418177570586674) (lf 1990891) (lf 1990891)) (node (lf 3473689) (lf 882786897804951572) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1335429) (lf 3326251) (lf 9003001981259928535060) (lf 1335429)) (node (lf 1466531) (lf 1080976073842098252) (lf 15838576744) (lf 1466531)) (node (lf 1663051) (lf 9150666010240467468316) (lf 1663051) (lf 1663051)) (node (lf 16443547845) (lf 1004413780866187334) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624500363) (lf 3359067) (lf 990907372917112868) (lf 13624500363)) (node (lf 11745452175) (lf 7527082309176361648144) (lf 11745452175) (lf 11745452175)) (node (lf 50033483997203) (lf 9150548929844295155764) (lf 50033483997203) (lf 50033483997203)) (node (lf 16040943791) (lf 747672311913824264) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161436819) (lf 878304191582781456) (lf 11409358890) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 918833285130780696) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882121) (lf 963882476215369804) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577781975) (lf 891789696731217932) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537050976269) (lf 963877534318641198) (lf 1098999263142838332) (lf 33537050976269)) (node (lf 565315) (lf 123153624596504) (lf 565315) (lf 565315)) (node (lf 68725718491165) (lf 1004410478438940684) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105583) (lf 747678904554389524) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630814725) (lf 3359031) (lf 945849385739436068) (lf 4630814725)) (node (lf 2617548809) (lf 136352529055828) (lf 1099008059235991656) (lf 2617548809)) (node (lf 8043708269824413548682) (lf 9150503890549486485550) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528037642313) (lf 16375513151) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112710479093893) (lf 3309923) (lf 801731997163995174) (lf 112710479093893)) (node (lf 92487031319405306755432466) (lf 7600959357463881646096) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51132995625029) (lf 963870381587464246) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852679251) (lf 9127297032) (lf 7852679251) (lf 7852679251))) (node (node (lf 85771907383428) (lf 107214597963800) (lf 115460666966066) (lf 85771907383428)) (node (lf 3825655861) (lf 1080963973643681816) (lf 3825655861) (lf 3825655861)) (node (lf 136903762043081) (lf 1080977167783460942) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775554777) (lf 8707610877302113878028) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 121506572181645) (lf 107214463991860) (lf 134153572876356) (lf 121506572181645)) (node (lf 125907840344261) (lf 8264952078723155656732) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843423) (lf 122607894986788) (lf 1843423) (lf 1843423)) (node (lf 17249018097) (lf 9002758786880050085908) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 990893079265738788) (lf 13355835527)) (node (lf 3959775243) (lf 131952335093872) (lf 3959775243) (lf 3959775243)) (node (lf 12249124496039062568972) (lf 7527109350565335220276) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040943787) (lf 8707493781512778776584) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892722831) (lf 3309941) (lf 7969876236634862157862) (lf 13892722831)) (node (lf 64325255864371) (lf 9150548910053085855760) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632900) (lf 1008908577555513402) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727597867123) (lf 111059801817096) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13745439023113) (lf 136352529055768) (lf 108863999754296) (lf 13745439023113)) (node (lf 33539064487979) (lf 1117002666804314136) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003542139083) (lf 1080987063388209236) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615675) (lf 990868890009960460) (lf 8389615675) (lf 8389615675))) (node (node (lf 778255) (lf 1008913531129298998) (lf 120959567364166) (lf 778255)) (node (lf 113812943986823) (lf 900805693018800156) (lf 113812943986823) (lf 113812943986823)) (node (lf 843877) (lf 1004421475300212774) (lf 843877) (lf 843877)) (node (lf 3440913) (lf 7748461254658811691028) (lf 3440913) (lf 3440913)))) (node (node (node (lf 900799099506311300) (lf 3359055) (lf 107759119400996) (lf 900799099506311300)) (node (lf 7315218445) (lf 79173158895632) (lf 7315218445) (lf 7315218445)) (node (lf 1062970472097464460) (lf 9150503893848021368884) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131957302051044) (lf 882780298319003656) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10805715085) (lf 3506557) (lf 7748434245155675324458) (lf 10805715085)) (node (lf 64324987297813) (lf 963856087935844376) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211661586583) (lf 981894675970031688) (lf 118211661586583) (lf 118211661586583)) (node (lf 136355885498548) (lf 9003001974662858768392) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 3959660571) (lf 981891931620196380) (lf 107759119401020) (lf 3959660571)) (node (lf 33539064504349) (lf 119852807913496) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555816989) (lf 1117015861212676192) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672121417788) (lf 115458116829196) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6509830173) (lf 918844288233209928) (lf 9003002010946742485066) (lf 6509830173)) (node (lf 57729259986953) (lf 8855364982673246896156) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990819) (lf 14966784056) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 115458653700116) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335431) (lf 3522861) (lf 801731996492808228) (lf 1335431)) (node (lf 1368103) (lf 963883583041880142) (lf 9002984000946279481426) (lf 1368103)) (node (lf 50032947060747) (lf 7527082325669036064814) (lf 50032947060747) (lf 50032947060747)) (node (lf 7047274535) (lf 1004423676470984774) (lf 7047274535) (lf 7047274535))) (node (node (lf 1140957189) (lf 3318163) (lf 1062968266563715108) (lf 1140957189)) (node (lf 1071952929991475342) (lf 8264952072126085890064) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102158438020455122562727954) (lf 9150566944242804670516) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8855513644349823500462) (lf 765686707470549000) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 29139004497941) (lf 79170474631184) (lf 8707836073776157229098) (lf 29139004497941)) (node (lf 101717107859607) (lf 981883680853491736) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769429) (lf 1117004865827668044) (lf 66526963769429) (lf 66526963769429)) (node (lf 2039929) (lf 972854491231846412) (lf 2039929) (lf 2039929))) (node (node (lf 85835946946058649289785356) (lf 1080971124630487086) (lf 108864805060676) (lf 85835946946058649289785356)) (node (lf 1614019) (lf 6641611578635998052380) (lf 1614019) (lf 1614019)) (node (lf 123709890863261) (lf 1004421473555382284) (lf 123709890863261) (lf 123709890863261)) (node (lf 2056415) (lf 882786895388770324) (lf 2056415) (lf 2056415)))) (node (node (node (lf 10000375941) (lf 3506487) (lf 1098971775351734308) (lf 10000375941)) (node (lf 7046750217) (lf 1080981571400237142) (lf 7046750217) (lf 7046750217)) (node (lf 1679437) (lf 1008901980485746734) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487820872) (lf 1099000919121363032) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 918820095555379338) (lf 3244397) (lf 8117396146029278461990) (lf 918820095555379338)) (node (lf 133603213615283) (lf 900799098633388048) (lf 133603213615283) (lf 133603213615283)) (node (lf 46734814781461) (lf 100063880314934) (lf 46734814781461) (lf 46734814781461)) (node (lf 111830139851395719213236274) (lf 1098953083654209544) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 98966516703364) (lf 112161125400600) (lf 9003001997752602951730) (lf 98966516703364)) (node (lf 8120639543) (lf 102260219002904) (lf 8120639543) (lf 8120639543)) (node (lf 136354006221000) (lf 981897976786665550) (lf 136354006221000) (lf 136354006221000)) (node (lf 141303956283577) (lf 7748398199865981878284) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 990879889489084556) (lf 1080971125033140276) (lf 9002956971651933814852) (lf 990879889489084556)) (node (lf 1026932878649893058) (lf 7527091322972686172188) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1843297) (lf 778276) (lf 1843297) (lf 1843297)) (node (lf 2105585) (lf 765693307493105684) (lf 2105585) (lf 2105585)))) (node (node (node (lf 7305658333200028598407) (lf 3211591) (lf 491556) (lf 7305658333200028598407)) (node (lf 129205167055019) (lf 810727101253746704) (lf 129205167055019) (lf 129205167055019)) (node (lf 130305886871749) (lf 7527172400960118521908) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 7231790284410349322248) (lf 1941613) (lf 1941613))) (node (node (lf 13892706439) (lf 3408249) (lf 8707755006783841157158) (lf 13892706439)) (node (lf 29140480991253) (lf 9150593946049359642640) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106587207) (lf 9150566947541339553850) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727597867093) (lf 120955406614536) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 18143619751945) (lf 878300893853155356) (lf 129754720993336) (lf 18143619751945)) (node (lf 94905178124558541550665754) (lf 963882476215304216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 120410684874907) (lf 131949717749844) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 7453367388276404027404) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319055) (lf 100066497888310) (lf 972886378143219782) (lf 1319055)) (node (lf 127008023044231) (lf 9150485866255372320796) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892581) (lf 1004410480452206634) (lf 1892581) (lf 1892581)) (node (lf 3522835) (lf 9932603412) (lf 3522835) (lf 3522835)))) (node (node (node (lf 109960827576452) (lf 3195219) (lf 972886377069330468) (lf 109960827576452)) (node (lf 7315365901) (lf 7600761199080276983824) (lf 7315365901) (lf 7315365901)) (node (lf 12322920488879339945998) (lf 8265069185507607035956) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 131957302001868) (lf 990866690986508296) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 3422724115) (lf 3408255) (lf 101166478721066) (lf 3422724115)) (node (lf 134702322573461) (lf 1116978477548142616) (lf 134702322573461) (lf 134702322573461)) (node (lf 8191327264458147414166) (lf 109959484964936) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 666609714691473420) (lf 2023543) (lf 2023543))) (node (node (lf 6107389979) (lf 1116999920441557020) (lf 14496235580) (lf 6107389979)) (node (lf 68723570860061) (lf 8322187288) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605901) (lf 122604673597448) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056887) (lf 129751768203276) (lf 1056887) (lf 1056887))) (node (node (lf 10805813393) (lf 981894683016511560) (lf 118761349382226) (lf 10805813393)) (node (lf 57730333745161) (lf 981870486714220572) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315726437) (lf 122609103093820) (lf 7315726437) (lf 7315726437)) (node (lf 3522845) (lf 129752305074196) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 286725) (lf 3522847) (lf 8707809040083765051412) (lf 286725)) (node (lf 1843361) (lf 1117002671837872200) (lf 120960775323736) (lf 1843361)) (node (lf 119310502109321) (lf 8265105201110486532124) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693637) (lf 1004411581708681284) (lf 7315693637) (lf 7315693637))) (node (node (lf 10403029131) (lf 3490133) (lf 14093533220) (lf 10403029131)) (node (lf 1433647) (lf 702640715028725776) (lf 1433647) (lf 1433647)) (node (lf 999912930287337614) (lf 981883680853753908) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584210991) (lf 6567788562548890320904) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 95668450910254) (lf 972870983906459690) (lf 10403094675)) (node (lf 134152566751380) (lf 95663149137944) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332287348821) (lf 8855446071655795523656) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986667575) (lf 9002677717688710758412) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627475) (lf 878301994572759086) (lf 1098993765584617532) (lf 12550627475)) (node (lf 516155) (lf 117656066375704) (lf 516155) (lf 516155)) (node (lf 53332555767837) (lf 1004411577682149384) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007727) (lf 972854492306014220) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1335443) (lf 3506479) (lf 945847186716147748) (lf 1335443)) (node (lf 127005875298439) (lf 113262784905294) (lf 9003074072938827055186) (lf 127005875298439)) (node (lf 120410416455883) (lf 819750795330633774) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577781927) (lf 14966997074) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000833945388945089052676) (lf 3490145) (lf 129749620686884) (lf 81000833945388945089052676)) (node (lf 16107552912) (lf 8264961079325340647440) (lf 16107552912) (lf 16107552912)) (node (lf 1089988771729391762) (lf 9150666023434607001652) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1657395039200723052) (lf 9002812823478508863496) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 83418980840616371656237074) (lf 1080971122617221136) (lf 828760191998033970) (lf 83418980840616371656237074)) (node (lf 135801968320663) (lf 837769590141796376) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769417) (lf 981896877275037772) (lf 66526963769417) (lf 66526963769417)) (node (lf 66527500640313) (lf 6567788564747913576460) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 85837127663781805736230924) (lf 878301994975412276) (lf 8707773037675025088580) (lf 85837127663781805736230924)) (node (lf 46734412161093) (lf 6715425576528734748700) (lf 46734412161093) (lf 46734412161093)) (node (lf 121510666272924) (lf 1004403881905946644) (lf 121510666272924) (lf 121510666272924)) (node (lf 2105473) (lf 81370840072212) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764803079) (lf 3473723) (lf 972875381952888868) (lf 4764803079)) (node (lf 1333096278577676296) (lf 1117012567442522202) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 51132458688525) (lf 1116988373421981742) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449960491) (lf 630578718649188360) (lf 7449960491) (lf 7449960491))) (node (node (lf 1140973575) (lf 3457393) (lf 972868784883204134) (lf 1140973575)) (node (lf 8929043885775664726162) (lf 981863889644453904) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610181) (lf 1116992771468492854) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880275) (lf 7969876220142187741192) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838921751) (lf 117658683621400) (lf 101162049568824) (lf 5838921751)) (node (lf 8120639513) (lf 102262903357464) (lf 8120639513) (lf 8120639513)) (node (lf 67626072694859) (lf 1008923970718318676) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445854497302812229816) (lf 7231952416195958210572) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270351) (lf 900827140072210486) (lf 8707854102468317904964) (lf 270351)) (node (lf 1630279) (lf 7527109337371195686940) (lf 1630279) (lf 1630279)) (node (lf 12987084341976450662432) (lf 1004400584578973734) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3285391) (lf 7748434233061047418900) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1677860873) (lf 3457353) (lf 134148203708452) (lf 1677860873)) (node (lf 1053944578863022218) (lf 927820693310210064) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130306960629957) (lf 9150485879449511854132) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389533805) (lf 8707529810309797806088) (lf 8389533805) (lf 8389533805))) (node (node (lf 1224988445433233416) (lf 3539321) (lf 9002956955159259398182) (lf 1224988445433233416)) (node (lf 64325524332597) (lf 783712100156669976) (lf 64325524332597) (lf 64325524332597)) (node (lf 103367511432038939215052822) (lf 1080966173472718906) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 112434676557187077582389332) (lf 8707809033486695284744) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 84626873552489231146975240) (lf 918823944650850332) (lf 990893080071340088) (lf 84626873552489231146975240)) (node (lf 138001260044443) (lf 112158508154904) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224371956933029675162) (lf 1008923972597448790) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732084829) (lf 8707745985290935238668) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1237135) (lf 1008913531397734458) (lf 120959835799626) (lf 1237135)) (node (lf 8486466157489704943750) (lf 8043699236229295472668) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925351) (lf 1004410480989077554) (lf 1925351) (lf 1925351)) (node (lf 3375385) (lf 7748515297854340235284) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1106053) (lf 3522857) (lf 9002983966861419020308) (lf 1106053)) (node (lf 417827) (lf 963882483530252364) (lf 14764802140) (lf 417827)) (node (lf 972888033719779464) (lf 8855446047466539712540) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 6778560549) (lf 1004421477313478724) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624270987) (lf 3473751) (lf 15838576676) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 6715425569931664982032) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1728595) (lf 98964368687156) (lf 1728595) (lf 1728595)) (node (lf 16175194319) (lf 7305658325498614562824) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161207443) (lf 878297594512916496) (lf 107763548586026) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 819754091852234776) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348809) (lf 1080973870054113352) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130743) (lf 828739301008506892) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698373275) (lf 918841538044854318) (lf 1098997064119550012) (lf 14698373275)) (node (lf 2105529) (lf 119855089664024) (lf 2105529) (lf 2105529)) (node (lf 68725718556749) (lf 1004393985764278284) (lf 68725718556749) (lf 68725718556749)) (node (lf 115457138689183988937637950) (lf 1062926485121990668) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630618117) (lf 3309875) (lf 1098969576328445988) (lf 4630618117)) (node (lf 1035927981061849222) (lf 131948912214051) (lf 1098997064119681112) (lf 1035927981061849222)) (node (lf 120410282221707) (lf 8265042160611307880494) (lf 120410282221707) (lf 120410282221707)) (node (lf 8121032807) (lf 1826920) (lf 8121032807) (lf 8121032807))) (node (node (lf 86321394720901) (lf 3195235) (lf 8117333095634495160358) (lf 86321394720901)) (node (lf 63225878470707) (lf 8855274904083629555728) (lf 63225878470707) (lf 63225878470707)) (node (lf 48933972369477) (lf 8855337975369133785142) (lf 48933972369477) (lf 48933972369477)) (node (lf 17248952557) (lf 8117396129536604045320) (lf 17248952557) (lf 17248952557))) (node (node (lf 99516339626131) (lf 95668450738200) (lf 97863514685490) (lf 99516339626131)) (node (lf 1107986675685179542) (lf 100061195714584) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 103972048106303450790821912) (lf 1080976069077368908) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 113643491687329514818043960) (lf 7748380185467472363532) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88521223348365) (lf 918833285130903604) (lf 120959433146436) (lf 88521223348365)) (node (lf 97926681079912863791333380) (lf 810733700471226396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778331) (lf 1099000914557960212) (lf 778331) (lf 778331)) (node (lf 8658034801) (lf 91269397528596) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11208302727) (lf 3178821) (lf 882806686598234148) (lf 11208302727)) (node (lf 1400875) (lf 1117015865977405536) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 7896026217641687826484) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 76974940848136) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301985295) (lf 3424627) (lf 1098969576328626214) (lf 5301985295)) (node (lf 33538930286643) (lf 79173159387152) (lf 33538930286643) (lf 33538930286643)) (node (lf 51132995510293) (lf 9150503897146556252218) (lf 51132995510293) (lf 51132995510293)) (node (lf 16309182643) (lf 108860778528776) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642887) (lf 123158389325848) (lf 7748515317645549535288) (lf 14429642887)) (node (lf 16711622837) (lf 963880277192015896) (lf 16711622837) (lf 16711622837)) (node (lf 121510733439179) (lf 1008926169741606996) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 9002839847275296391180) (lf 2056315) (lf 2056315))) (node (node (lf 188431) (lf 963877534855512118) (lf 9003074065242245660740) (lf 188431)) (node (lf 98531217821732469624815622) (lf 9150422815860589019164) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9445746397716005191840) (lf 1004413778718703654) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3326221) (lf 828743699323617300) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110510650499207) (lf 3342667) (lf 945863679390810148) (lf 110510650499207)) (node (lf 7315218469) (lf 1008885487810838544) (lf 7315218469) (lf 7315218469)) (node (lf 1062970472097464516) (lf 8043699249423435006004) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057873101) (lf 801715503818375176) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9731956877) (lf 3416479) (lf 1062940778773151782) (lf 9731956877)) (node (lf 33538661720085) (lf 918820090991050776) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 927851480038883400) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641205941) (lf 9002983960264349253640) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 84628054252200188107210760) (lf 85767544659996) (lf 13153894460) (lf 84628054252200188107210760)) (node (lf 137451504222362) (lf 1117005965339246616) (lf 137451504222362) (lf 137451504222362)) (node (lf 53332555817045) (lf 1117012562677792858) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658419804) (lf 8117477196528920117260) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1318945) (lf 1116999922454822970) (lf 9002956974950468698186) (lf 1318945)) (node (lf 40136939708425) (lf 918820094212669468) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925315) (lf 1099000916571226162) (lf 1925315) (lf 1925315)) (node (lf 3490073) (lf 9002893894868871446548) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 1098959680724336660) (lf 1597573)) (node (lf 434213) (lf 1117004870861127756) (lf 16375513192) (lf 434213)) (node (lf 50033081294923) (lf 1080949680798302236) (lf 50033081294923) (lf 50033081294923)) (node (lf 134156258156740) (lf 14966898758) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 7453250302387237781643) (lf 3391835) (lf 1098993765584617508) (lf 7453250302387237781643)) (node (lf 16040452267) (lf 7600869285471334072336) (lf 16040452267) (lf 16040452267)) (node (lf 63227623530515) (lf 963869284625989684) (lf 63227623530515) (lf 63227623530515)) (node (lf 16040911055) (lf 8707610875103090622472) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 900827137522073616) (lf 129753781469226) (lf 1220629)) (node (lf 101717107957927) (lf 927840484519739416) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106505241) (lf 981896874993287244) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577781943) (lf 909804095509135372) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129237020685) (lf 981891932828155950) (lf 129749620686908) (lf 51129237020685)) (node (lf 581699) (lf 1117024657037197336) (lf 581699) (lf 581699)) (node (lf 123709890977997) (lf 1004411577950584844) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105567) (lf 801722100888141844) (lf 2105567) (lf 2105567)))) (node (node (node (lf 9463472261) (lf 3408183) (lf 972870983906312228) (lf 9463472261)) (node (lf 7046750245) (lf 13087244372) (lf 7046750245) (lf 7046750245)) (node (lf 8634004080183119200394) (lf 927837186387722286) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121098345) (lf 16376389748) (lf 8121098345) (lf 8121098345))) (node (node (lf 702640716170477700) (lf 3342691) (lf 828753594928267302) (lf 702640716170477700)) (node (lf 102816619602099) (lf 900799095949033488) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327672045651) (lf 1008906378532257846) (lf 64327672045651) (lf 64327672045651)) (node (lf 7852679219) (lf 990866690986704904) (lf 7852679219) (lf 7852679219))) (node (node (lf 98966516703378) (lf 107214866432024) (lf 118759201898546) (lf 98966516703378)) (node (lf 31339772813337) (lf 1116992771199516696) (lf 31339772813337) (lf 31339772813337)) (node (lf 136904298930377) (lf 1117005965339295822) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775554745) (lf 9002758782482003574796) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 720662262378037388) (lf 963877534721294388) (lf 7969939303522319876164) (lf 720662262378037388)) (node (lf 112713432342661) (lf 8855247889082935050268) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827035) (lf 14965768228) (lf 1827035) (lf 1827035)) (node (lf 17249018081) (lf 6789167512429386874900) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 1062950674377408548) (lf 11208417415)) (node (lf 7181131819) (lf 131954482577520) (lf 7181131819) (lf 7181131819)) (node (lf 12249124504285601153036) (lf 8043618184630142189620) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16846250187) (lf 666607514057605128) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745222795) (lf 3342709) (lf 8707745999584586399782) (lf 11745222795)) (node (lf 33538661834789) (lf 963849493416689680) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762974726248130400632852) (lf 1080966172667183162) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528306159701) (lf 8707773004689676255240) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 31337759301653) (lf 13087244312) (lf 8707755016679445807160) (lf 31337759301653)) (node (lf 67624059232307) (lf 109959484866584) (lf 67624059232307) (lf 67624059232307)) (node (lf 121510733373595) (lf 1117015860944044116) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255332411) (lf 76972793757708) (lf 8255332411) (lf 8255332411))) (node (node (lf 86441664369572614215221262) (lf 1080963977066709046) (lf 13288407110) (lf 86441664369572614215221262)) (node (lf 127008023060679) (lf 8043681221830785957916) (lf 127008023060679) (lf 127008023060679)) (node (lf 876647) (lf 1004423674323501094) (lf 876647) (lf 876647)) (node (lf 3457297) (lf 828743702276407316) (lf 3457297) (lf 3457297)))) (node (node (node (lf 900799099506311300) (lf 3457359) (lf 1062957271447273508) (lf 900799099506311300)) (node (lf 4093943821) (lf 6641530507245635469328) (lf 4093943821) (lf 4093943821)) (node (lf 8707854107422429315212) (lf 918833288352202804) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080994218402152652) (lf 891787497707962376) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10805715081) (lf 3539325) (lf 9002812842170206535722) (lf 10805715081)) (node (lf 93091568025198314593337380) (lf 981870486713761816) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116164759) (lf 1008916274136907848) (lf 135804116164759) (lf 135804116164759)) (node (lf 1117027414004498612) (lf 1062924286098735112) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 6107144219) (lf 1008913529384468508) (lf 1098986069003108412) (lf 6107144219)) (node (lf 68723570860085) (lf 123151745450008) (lf 68723570860085) (lf 68723570860085)) (node (lf 51133398294605) (lf 1117024657305698416) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852565098911132447113276) (lf 118756651761676) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2214797329) (lf 927851487487967304) (lf 1062960569982451786) (lf 2214797329)) (node (lf 57730333745221) (lf 9150512887853136592924) (lf 57730333745221) (lf 57730333745221)) (node (lf 1597603) (lf 1004418177973239864) (lf 1597603) (lf 1597603)) (node (lf 3440925) (lf 118757188632596) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597575) (lf 3359023) (lf 91263491948580) (lf 1597575)) (node (lf 3691372583) (lf 981897981551394894) (lf 990907373722501202) (lf 3691372583)) (node (lf 58829040082955) (lf 810743596075876398) (lf 58829040082955) (lf 58829040082955)) (node (lf 6912794663) (lf 1062972120894373958) (lf 6912794663) (lf 6912794663))) (node (node (lf 1946296333) (lf 3375457) (lf 1098997064119549988) (lf 1946296333)) (node (lf 1433745) (lf 8855247882485865283600) (lf 1433745) (lf 1433745)) (node (lf 133605361377491) (lf 981883683135504436) (lf 133605361377491) (lf 133605361377491)) (node (lf 1974385) (lf 93467615510536) (lf 1974385) (lf 1974385))) (node (node (lf 46731190542357) (lf 107212048072720) (lf 8707854088174666743850) (lf 46731190542357)) (node (lf 135802102669479) (lf 1008905279020367896) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332377) (lf 112158508220492) (lf 53332287332377) (lf 53332287332377)) (node (lf 66528440295481) (lf 76972793561100) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 85837127537679366701088780) (lf 1116988376039227438) (lf 7969885260326791331908) (lf 85837127537679366701088780)) (node (lf 1630403) (lf 7379481341585722294300) (lf 1630403) (lf 1630403)) (node (lf 123160135155916) (lf 1062972117002059788) (lf 123160135155916) (lf 123160135155916)) (node (lf 2023663) (lf 9932406804) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221601413) (lf 3522871) (lf 828760191729549348) (lf 13221601413)) (node (lf 3825508361) (lf 1117010368419266646) (lf 3825508361) (lf 3825508361)) (node (lf 51132458688581) (lf 1080959575597416494) (lf 51132458688581) (lf 51132458688581)) (node (lf 1925227) (lf 5460866824533992112136) (lf 1925227) (lf 1925227))) (node (node (lf 918820095354028164) (lf 3285391) (lf 8707691956389057855526) (lf 918820095354028164)) (node (lf 102816619585683) (lf 918813494458548240) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135158293) (lf 963870384137617462) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896691) (lf 7305793433487435923464) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 112163272884248) (lf 1098976173398753330) (lf 1237015)) (node (lf 66524279136281) (lf 963872580610506776) (lf 66524279136281) (lf 66524279136281)) (node (lf 1117015867454570696) (lf 8855446074954330406990) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905641107641) (lf 765688909446594572) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 990878240020267148) (lf 98966986260532) (lf 8117540277710028996676) (lf 990878240020267148)) (node (lf 918844288368394372) (lf 819740899725983772) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 12987084341976450695256) (lf 1826852) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105569) (lf 6789203541226405904404) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1122313) (lf 3260743) (lf 118753161871396) (lf 1122313)) (node (lf 129205167022219) (lf 819734300642705424) (lf 129205167022219) (lf 129205167022219)) (node (lf 112713566560397) (lf 900818887158333492) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930667) (lf 81372987424776) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13892968591) (lf 3424633) (lf 118758396592166) (lf 13892968591)) (node (lf 64324987412517) (lf 1008885489690476560) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426781003847) (lf 981886981670387770) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727597867061) (lf 9127657480) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 31337759285257) (lf 819744752848519196) (lf 134152767569976) (lf 31337759285257)) (node (lf 94905178124558541550600218) (lf 981896874993221656) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407855771) (lf 136347764326484) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250203) (lf 107761535320076) (lf 16846250203) (lf 16846250203))) (node (node (lf 1826977) (lf 107214598537270) (lf 9003002008747719229510) (lf 1826977)) (node (lf 8486466157489772093634) (lf 900805695703154716) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925349) (lf 1004411579963850794) (lf 1925349) (lf 1925349)) (node (lf 3178773) (lf 972858889278554132) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1138699) (lf 3277139) (lf 108858631045156) (lf 1138699)) (node (lf 1351139265865924644) (lf 702640712344371216) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 12322920488879339913230) (lf 8855364995867386429492) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1957999) (lf 74773770305544) (lf 1957999) (lf 1957999))) (node (node (lf 5570207763) (lf 3441023) (lf 7969822195638356869162) (lf 5570207763)) (node (lf 134702591025301) (lf 85770228695064) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571222) (lf 8265105225299742343240) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147507) (lf 7231790286609372577804) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537361555) (lf 107212853706780) (lf 14764703804) (lf 10537361555)) (node (lf 4094074909) (lf 981902372551442456) (lf 4094074909) (lf 4094074909)) (node (lf 51133398229021) (lf 1004393985495842824) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056879) (lf 134149814779916) (lf 1056879) (lf 1056879))) (node (node (lf 1319069) (lf 1008916278633300040) (lf 120960372670546) (lf 1319069)) (node (lf 12101532535098123534344) (lf 1008892084881096732) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7852597349) (lf 778300) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 134150351650836) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155655) (lf 3424553) (lf 9002956945263654748180) (lf 155655)) (node (lf 303139) (lf 109964250021960) (lf 14496366680) (lf 303139)) (node (lf 118760746303684) (lf 8855401011470265925660) (lf 118760746303684) (lf 118760746303684)) (node (lf 7315693605) (lf 1004413780731969604) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476770955) (lf 3359063) (lf 14496235556) (lf 11476770955)) (node (lf 25841409253391) (lf 6641611572038928285712) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978770998050958) (lf 1008905279020630068) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7449731119) (lf 6789149491433807593480) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013707411) (lf 107212047581200) (lf 990885382684377130) (lf 12013707411)) (node (lf 134152768102548) (lf 1080959575597105176) (lf 134152768102548) (lf 134152768102548)) (node (lf 48934106603593) (lf 9150593976835685220424) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712130803) (lf 747674506507878412) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698111123) (lf 837765199141748782) (lf 990910671452045372) (lf 14698111123)) (node (lf 516151) (lf 1008926169741606936) (lf 516151) (lf 516151)) (node (lf 68725987057741) (lf 9127583752) (lf 68725987057741) (lf 68725987057741)) (node (lf 974959) (lf 9002983962463372509196) (lf 974959) (lf 974959)))) (node (node (node (lf 1597587) (lf 3522863) (lf 972868784883023908) (lf 1597587)) (node (lf 819750800901554310) (lf 117660831105108) (lf 8707854113463434182744) (lf 819750800901554310)) (node (lf 129206509478091) (lf 9150404811357684154414) (lf 129206509478091) (lf 129206509478091)) (node (lf 15503777959) (lf 14967046232) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321394720907) (lf 3514795) (lf 134148204068900) (lf 86321394720907)) (node (lf 1466419) (lf 8855256889685120040976) (lf 1466419) (lf 1466419)) (node (lf 1089990970752647314) (lf 1080962874937835572) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1657395039200723048) (lf 828737102253850632) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 83418980840614172431630340) (lf 1116999919636250640) (lf 9002839868166017318962) (lf 83418980840614172431630340)) (node (lf 828762948696850582) (lf 900819985864507416) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332287234073) (lf 9150593979034708475980) (lf 53332287234073) (lf 53332287234073)) (node (lf 113643749955258445950943320) (lf 6789149493632830849036) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 86322065875085) (lf 837768497676632116) (lf 9002920942854914785348) (lf 86322065875085)) (node (lf 55531042086981) (lf 7379508363183486566428) (lf 55531042086981) (lf 55531042086981)) (node (lf 123160135041180) (lf 122605479100436) (lf 123160135041180) (lf 123160135041180)) (node (lf 8658067577) (lf 1098959680723779604) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4765048839) (lf 3506491) (lf 97863514603556) (lf 4765048839)) (node (lf 1333122668064718884) (lf 119859854671962) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 59928551710733) (lf 7379517383576880857140) (lf 59928551710733) (lf 59928551710733)) (node (lf 7181262891) (lf 7231754255613330292744) (lf 7181262891) (lf 7181262891))) (node (node (lf 3154255887) (lf 3482023) (lf 990883183661121574) (lf 3154255887)) (node (lf 8929061900174174208146) (lf 1008885487811330064) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48933972254741) (lf 8855337977568157040698) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880243) (lf 8117450172732132589576) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159251) (lf 117660831105048) (lf 1062950674377441336) (lf 12282159251)) (node (lf 12416639157) (lf 918844280247222296) (lf 12416639157) (lf 12416639157)) (node (lf 50033349713947) (lf 1080981565829988436) (lf 50033349713947) (lf 50033349713947)) (node (lf 1121531563521802424) (lf 101164465455116) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 778273) (lf 918841538581725238) (lf 9003002007648207601732) (lf 778273)) (node (lf 47834058006599) (lf 7600896313666168111132) (lf 47834058006599) (lf 47834058006599)) (node (lf 141302345474265) (lf 1004403883113906214) (lf 141302345474265) (lf 141302345474265)) (node (lf 3293443) (lf 7969795161945964691476) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40133852274697) (lf 3162443) (lf 891820483057057828) (lf 40133852274697)) (node (lf 8633913991695749628042) (lf 79170474541072) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121509793800333) (lf 900818889842688052) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194637) (lf 9002677715489687502856) (lf 7584194637) (lf 7584194637))) (node (node (lf 1224996691971784716) (lf 3187075) (lf 972868785957175334) (lf 1224996691971784716)) (node (lf 31339638464533) (lf 810733698323546136) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038389123694614) (lf 1116994970491748410) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 112434528969722038816768052) (lf 9002956938666584981512) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 84628054144109948558278664) (lf 918841536836894748) (lf 9003002001051137835064) (lf 84628054144109948558278664)) (node (lf 102816283967642) (lf 113255335444504) (lf 102816283967642) (lf 102816283967642)) (node (lf 9224371956933029609626) (lf 9150666042126304673878) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084797) (lf 9002893890470824935436) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1826967) (lf 1080966176089964602) (lf 129755928952906) (lf 1826967)) (node (lf 1646665) (lf 8265060165114212745244) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 1004411580500721714) (lf 1990887) (lf 1990887)) (node (lf 3408153) (lf 7969876226739257507860) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138821) (lf 3244331) (lf 990873288862040084) (lf 1138821)) (node (lf 1368227) (lf 981896882039767116) (lf 129757136912476) (lf 1368227)) (node (lf 118760746303624) (lf 9150593952646429409308) (lf 118760746303624) (lf 118760746303624)) (node (lf 16443613413) (lf 1062972120760156228) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476885643) (lf 3490135) (lf 16375513124) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 6862999522521609830416) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033618231379) (lf 8265105214304626065460) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194287) (lf 91268592222216) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013756563) (lf 878300893047848976) (lf 118758665027626) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 837768490630152216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769431) (lf 1117002667073142856) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880279) (lf 76969840771084) (lf 16577880279) (lf 16577880279))) (node (node (lf 8043618171440365453450) (lf 95668451049518) (lf 120953259130940) (lf 8043618171440365453450)) (node (lf 17181376672) (lf 1080987063388209176) (lf 17181376672) (lf 17181376672)) (node (lf 51132995575837) (lf 1004400582834143244) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105595) (lf 1098955282677825548) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483200005) (lf 3326259) (lf 882798990016725028) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 131948912214083) (lf 1098999263142936668) (lf 8486322024707295297670)) (node (lf 129206509461643) (lf 900815591307804718) (lf 129206509461643) (lf 129206509461643)) (node (lf 7047274569) (lf 15838576735) (lf 7047274569) (lf 7047274569))) (node (node (lf 112709673787525) (lf 3228003) (lf 765703203097755686) (lf 112709673787525)) (node (lf 63225878437907) (lf 837748703850086416) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327403610195) (lf 900819989354315830) (lf 64327403610195) (lf 64327403610195)) (node (lf 140753663541484) (lf 828737105206640648) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 99516339626117) (lf 107214061027352) (lf 1098976173398392882) (lf 99516339626117)) (node (lf 1107986125593821334) (lf 963870381587218456) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709622509769) (lf 1117004866096398412) (lf 123709622509769) (lf 123709622509769)) (node (lf 113643749955258445145505848) (lf 7969741114352389636108) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121506840682645) (lf 918841538447507508) (lf 13154189380) (lf 121506840682645)) (node (lf 97926681115941660810297348) (lf 7896017197248293535772) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778327) (lf 122606686879780) (lf 778327) (lf 778327)) (node (lf 8658034785) (lf 7748380189865518874644) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 12348489764) (lf 13355786375)) (node (lf 3959808043) (lf 123158389555296) (lf 3959808043) (lf 3959808043)) (node (lf 59929625468941) (lf 8264961099116549947444) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906726059) (lf 8117197971152999383048) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956875) (lf 3178869) (lf 107763280150566) (lf 9731956875)) (node (lf 31339638579237) (lf 8265105194513416765456) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327672045589) (lf 9150512904345811009594) (lf 64327672045589) (lf 64327672045589)) (node (lf 9224480056519836713138) (lf 7969885227341442498568) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429905047) (lf 131954482479128) (lf 8707746009480191049784) (lf 14429905047)) (node (lf 136351858475188) (lf 1008916274136809496) (lf 136351858475188) (lf 136351858475188)) (node (lf 138003542139091) (lf 1080983764853276756) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615723) (lf 882782497342455820) (lf 8389615723) (lf 8389615723))) (node (node (lf 516119) (lf 981884785264377910) (lf 115462009143366) (lf 516119)) (node (lf 118211393167559) (lf 7527172387765978988572) (lf 118211393167559) (lf 118211393167559)) (node (lf 1153045214564941984) (lf 14966636582) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3375377) (lf 7231952420594004721684) (lf 3375377) (lf 3375377)))) (node (node (node (lf 110510650499205) (lf 3391821) (lf 972885277557686308) (lf 110510650499205)) (node (lf 4093992973) (lf 1080943082922508304) (lf 4093992973) (lf 4093992973)) (node (lf 990904631520952460) (lf 8265060178308352278580) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057823949) (lf 828737101985251336) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9731956873) (lf 3441021) (lf 1098969576328986662) (lf 9731956873)) (node (lf 64325524299813) (lf 927827290380009496) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804250415255) (lf 927851482723237960) (lf 135804250415255) (lf 135804250415255)) (node (lf 136355885498596) (lf 990866691792273416) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 84628054252200188107194376) (lf 107212853379100) (lf 972885277557686332) (lf 84628054252200188107194376)) (node (lf 1126002723126591642) (lf 113258019799064) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332555817037) (lf 9150666047623862812768) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792889672658419772) (lf 8707773006888699510796) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 2214830105) (lf 102265521143866) (lf 9002983996548232970314) (lf 2214830105)) (node (lf 57730333745223) (lf 927827290783072284) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925283) (lf 122607895019576) (lf 1925283) (lf 1925283)) (node (lf 3522841) (lf 111060607123476) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138823) (lf 3457325) (lf 9003074038853966594068) (lf 1138823)) (node (lf 303109) (lf 112163273277516) (lf 134156257230956) (lf 303109)) (node (lf 58829174317131) (lf 1116978477817331740) (lf 58829174317131) (lf 58829174317131)) (node (lf 1892455) (lf 1004418178912763974) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3440987) (lf 990910671452045348) (lf 1155085)) (node (lf 11745419407) (lf 810727103401459728) (lf 11745419407) (lf 11745419407)) (node (lf 63228026183699) (lf 8265123228703135580212) (lf 63228026183699) (lf 63228026183699)) (node (lf 16040911023) (lf 9002758780282980319240) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944596496403) (lf 918841536031588368) (lf 134151828045866) (lf 15944596496403)) (node (lf 101717107957911) (lf 98961684070424) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882073) (lf 1008918473160163404) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577650871) (lf 9395535884) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569877) (lf 1008913530592428078) (lf 134148204068924) (lf 51131384569877)) (node (lf 614467) (lf 131949717749784) (lf 614467) (lf 614467)) (node (lf 123709890977949) (lf 9396019212) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056439) (lf 828743699055018004) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 990885382684229668) (lf 10000343173)) (node (lf 3825524745) (lf 981902379597906006) (lf 3825524745) (lf 3825524745)) (node (lf 8634058123378647646346) (lf 963865983540953134) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584161865) (lf 1004421478253002834) (lf 7584161865) (lf 7584161865))) (node (node (lf 7526974222789667537028) (lf 3178857) (lf 101166210285606) (lf 7526974222789667537028)) (node (lf 100617462112403) (lf 8265042144118633463824) (lf 100617462112403) (lf 100617462112403)) (node (lf 51132995624981) (lf 1080963973643927606) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255332435) (lf 74773770502152) (lf 8255332435) (lf 8255332435))) (node (node (lf 98966046916740) (lf 109962102112280) (lf 134152364916786) (lf 98966046916740)) (node (lf 66524279136309) (lf 100063880069144) (lf 66524279136309) (lf 66524279136309)) (node (lf 123159866687688) (lf 113258019848270) (lf 123159866687688) (lf 123159866687688)) (node (lf 136905775325369) (lf 7231889365801174908940) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8117288054694580748428) (lf 981891933230809140) (lf 8117513256112264724548) (lf 8117288054694580748428)) (node (lf 125907571875973) (lf 9150395794262824747036) (lf 125907571875973) (lf 125907571875973)) (node (lf 1827031) (lf 122608700391460) (lf 1827031) (lf 1827031)) (node (lf 2105593) (lf 765693304540315668) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13355901063) (lf 3342661) (lf 1098979471933243428) (lf 13355901063)) (node (lf 90068884532267569981440010) (lf 136352529088632) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12249124504285601103884) (lf 9150422829054728552500) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16846250155) (lf 6567707497755597504520) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892706443) (lf 3252619) (lf 9002893904764476096550) (lf 13892706443)) (node (lf 33538661834773) (lf 981863891926204432) (lf 33538661834773) (lf 33538661834773)) (node (lf 102762974726248130400518164) (lf 102262903570490) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727329415253) (lf 115457848393736) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 48929945346069) (lf 783715955829489692) (lf 118759604551736) (lf 48929945346069)) (node (lf 67624059232299) (lf 927853678659469336) (lf 67624059232299) (lf 67624059232299)) (node (lf 138003542139035) (lf 123153624596564) (lf 138003542139035) (lf 138003542139035)) (node (lf 8255135803) (lf 1062926485121630220) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319067) (lf 1080971125167358006) (lf 134153707094086) (lf 1319067)) (node (lf 118210990497927) (lf 8265042150715703230492) (lf 118210990497927) (lf 118210990497927)) (node (lf 942183) (lf 1062972118746890278) (lf 942183) (lf 942183)) (node (lf 3490065) (lf 8707691946493453205524) (lf 3490065) (lf 3490065)))) (node (node (node (lf 109960357789828) (lf 3490127) (lf 1098986069003108388) (lf 109960357789828)) (node (lf 7315365925) (lf 7379400270195359711248) (lf 7315365925) (lf 7315365925)) (node (lf 1062970472097415308) (lf 927840484922605620) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 131957302051020) (lf 9127100424) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 720655664502898824) (lf 3359103) (lf 828755793951522858) (lf 720655664502898824)) (node (lf 101716973740181) (lf 1008892084880637976) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 1080973869248577608) (lf 135804116066455) (lf 135804116066455)) (node (lf 134706416615604) (lf 1098953083654569992) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 3959644179) (lf 1080953531236483100) (lf 13556596796) (lf 3959644179)) (node (lf 4094124061) (lf 131948912214040) (lf 4094124061) (lf 4094124061)) (node (lf 68725718605909) (lf 1004379691844468744) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792886373586534460) (lf 120955675049996) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6509830169) (lf 109964249694280) (lf 1098989367538286666) (lf 6509830169)) (node (lf 48933166948361) (lf 927827293467426844) (lf 48933166948361) (lf 48933166948361)) (node (lf 8929278100447367282850) (lf 1004421476508172344) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473693) (lf 120956211920916) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204363) (lf 3408175) (lf 882796790993436708) (lf 1204363)) (node (lf 3691307015) (lf 1008919579315667022) (lf 8707854110164899299410) (lf 3691307015)) (node (lf 58829979639883) (lf 8264952088618760306734) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911047) (lf 1099000917913403462) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143965709) (lf 3408225) (lf 120953259130916) (lf 42333143965709)) (node (lf 1974447) (lf 9150395787665754980368) (lf 1974447) (lf 1974447)) (node (lf 133605092909203) (lf 8855446060660679245876) (lf 133605092909203) (lf 133605092909203)) (node (lf 13577380161132323242088) (lf 765686710423339016) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 46732801155093) (lf 963877532305375248) (lf 9003001993354556440618) (lf 46732801155093)) (node (lf 135802102669463) (lf 1080962874132037656) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426865737) (lf 8265105227498765598796) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528306077785) (lf 1062926485121433612) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85837127663781805736280084) (lf 1116999921649516590) (lf 111063828348996) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 7527055294175667142684) (lf 1663171) (lf 1663171)) (node (lf 1008927827197264028) (lf 1099000914021089292) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2023647) (lf 945837291111481364) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 97860561813540) (lf 13221666949)) (node (lf 7046897701) (lf 117660831416406) (lf 7046897701) (lf 7046897701)) (node (lf 59928551710789) (lf 1116988373153251374) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742795) (lf 630578717038575624) (lf 7315742795) (lf 7315742795))) (node (node (lf 918820095555379332) (lf 3375473) (lf 9002839861568947552294) (lf 918820095555379332)) (node (lf 133603213631667) (lf 8043708236831480463376) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133264076869) (lf 8855446061760190873654) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846332147) (lf 7453367386077380771848) (lf 16846332147) (lf 16846332147))) (node (node (lf 3691192343) (lf 113262784528408) (lf 12348522552) (lf 3691192343)) (node (lf 3825639449) (lf 1008908577555300376) (lf 3825639449) (lf 3825639449)) (node (lf 136354476007624) (lf 9150666037728258162766) (lf 136354476007624) (lf 136354476007624)) (node (lf 141303956054201) (lf 9002776796880513089548) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 990879889489035404) (lf 107214464319540) (lf 972885278631592004) (lf 990879889489035404)) (node (lf 8412634141899923931268) (lf 7896026204447548293148) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600517664) (lf 122609640030244) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162371) (lf 801722101559345172) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1677795335) (lf 3293511) (lf 120952453562404) (lf 1677795335)) (node (lf 837765199679471754) (lf 837748699420622864) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130306960629963) (lf 7896107282434980642868) (lf 130306960629963) (lf 130306960629963)) (node (lf 68726792478797) (lf 7748299118475156291592) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7600842263877932630150) (lf 3449251) (lf 11140923430) (lf 7600842263877932630150)) (node (lf 64324987412501) (lf 9150666003643397701648) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215151174) (lf 9150593969139103825978) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528306045013) (lf 129751499767816) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 48929945329673) (lf 878301993364799516) (lf 8707809059874974351416) (lf 48929945329673)) (node (lf 102816351084699) (lf 1008918473160097816) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003407790235) (lf 981902374833176662) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250171) (lf 7748515293456293724172) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269911) (lf 918841538850160698) (lf 1062958370959196230) (lf 1269911)) (node (lf 7896134315035445444742) (lf 7600977378459460927516) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990885) (lf 11409285162) (lf 1990885) (lf 1990885)) (node (lf 3277077) (lf 81370840268820) (lf 3277077) (lf 3277077)))) (node (node (node (lf 5033271307) (lf 3293523) (lf 13556596772) (lf 5033271307)) (node (lf 1351139264657915916) (lf 8264843985735028801552) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 131405532717255) (lf 9150512901047276126260) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211051) (lf 1062924286098178056) (lf 7584211051) (lf 7584211051))) (node (node (lf 5570453523) (lf 3473791) (lf 8707691958588081111082) (lf 5570453523)) (node (lf 101167217918100) (lf 810743593928343576) (lf 101167217918100) (lf 101167217918100)) (node (lf 9076798002144061472918) (lf 9150548940839411433544) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147495) (lf 81373255860236) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537361547) (lf 810743601377476654) (lf 852028) (lf 10537361547)) (node (lf 8389107765) (lf 1008923970718318616) (lf 8389107765) (lf 8389107765)) (node (lf 68725718605853) (lf 1004400582565707784) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056863) (lf 8117513225325939146764) (lf 1056863) (lf 1056863))) (node (node (lf 15100813469) (lf 1008916280780783688) (lf 14093713490) (lf 15100813469)) (node (lf 119310502125765) (lf 1080949679992766492) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047258181) (lf 1826876) (lf 7047258181) (lf 7047258181)) (node (lf 3408159) (lf 7969939277134040809492) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 286739) (lf 3457321) (lf 8117540251321749930004) (lf 286739)) (node (lf 319523) (lf 927853686511222860) (lf 129756868477016) (lf 319523)) (node (lf 972888033719779464) (lf 8265123215508996046876) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7852564549) (lf 14966882372) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624254603) (lf 3408215) (lf 14764703780) (lf 13624254603)) (node (lf 11142112669538808283150) (lf 7379481334988652527632) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1071978770998018190) (lf 1080962874132299828) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194347) (lf 747672308961034248) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161191059) (lf 878287698908119056) (lf 93465468174378) (lf 14161191059)) (node (lf 1499191) (lf 1116988373152940056) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 1008916276016054344) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130791) (lf 765688905285795852) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627467) (lf 878304193596047406) (lf 118754235842620) (lf 12550627467)) (node (lf 516143) (lf 1080983764853276696) (lf 516143) (lf 516143)) (node (lf 53332555702301) (lf 14966390792) (lf 53332555702301) (lf 53332555702301)) (node (lf 909407) (lf 8707854071681992327180) (lf 909407) (lf 909407)))) (node (node (node (lf 7158066364012550996100) (lf 3162419) (lf 990883183660941348) (lf 7158066364012550996100)) (node (lf 1035927981531652258) (lf 119859854393428) (lf 9003002018643323879512) (lf 1035927981531652258)) (node (lf 113813212455051) (lf 9150422825756193669166) (lf 113813212455051) (lf 113813212455051)) (node (lf 1108016365720617126) (lf 14967079004) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112709673787531) (lf 3539297) (lf 1099008059235991588) (lf 112709673787531)) (node (lf 32439284441139) (lf 9150404794865009737744) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056095482002) (lf 1116991671956865076) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1657395039200706664) (lf 101164197019656) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 83418980840616371454885892) (lf 107212048400400) (lf 11945869362) (lf 83418980840616371454885892)) (node (lf 1107986675685277862) (lf 918834384642424856) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 66526963769369) (lf 1008918475039309900) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445950943288) (lf 747674507984289804) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121506572230805) (lf 900818886352986164) (lf 115461874925636) (lf 121506572230805)) (node (lf 46734412128261) (lf 7527082315773431414812) (lf 46734412128261) (lf 46734412128261)) (node (lf 1826911) (lf 1004411578487455764) (lf 1826911) (lf 1826911)) (node (lf 8658067569) (lf 747678906030800916) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 1098976173398310948) (lf 9597689991)) (node (lf 1333122668064718856) (lf 1080987068958376032) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 59929625468997) (lf 7527091336166825705524) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040960235) (lf 7305541231908302716936) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301739535) (lf 3506545) (lf 91266444918822) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 1080943082922999824) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327403610133) (lf 900822188377571386) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846315731) (lf 8707745983091911983112) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429642899) (lf 119859854393368) (lf 1098979471933276216) (lf 14429642899)) (node (lf 136901614297269) (lf 927851479636181016) (lf 136901614297269) (lf 136901614297269)) (node (lf 104576584825608357357961242) (lf 1117010363385823316) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315055288) (lf 828739304229896204) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 221207) (lf 927848737836482614) (lf 1062957271447568452) (lf 221207)) (node (lf 56630687948871) (lf 837755298235498524) (lf 56630687948871) (lf 56630687948871)) (node (lf 1153045214564942040) (lf 1004410480183771174) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3318163) (lf 801722104512135188) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4899086345) (lf 3260747) (lf 909834881834975268) (lf 4899086345)) (node (lf 4093992997) (lf 963849490866044944) (lf 4093992997) (lf 4093992997)) (node (lf 130305886822541) (lf 7600977391653600460852) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501005) (lf 747672307484622856) (lf 8389501005) (lf 8389501005))) (node (node (lf 1224996691971784712) (lf 3375485) (lf 990883184466690086) (lf 1224996691971784712)) (node (lf 64325255864357) (lf 837755296490422296) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748167) (lf 918844280784126024) (lf 119311441748167) (lf 119311441748167)) (node (lf 112434676543674628493180980) (lf 972852293282758664) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 84628054252200188107210772) (lf 927848736091652124) (lf 1062950674377801784) (lf 84628054252200188107210772)) (node (lf 137451504287914) (lf 1008919572671741976) (lf 137451504287914) (lf 137451504287914)) (node (lf 9224371956382669815962) (lf 1117010363654537302) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366077) (lf 891789699013197836) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1826959) (lf 1080971125435793466) (lf 134153975529546) (lf 1826959)) (node (lf 48933166964805) (lf 8855355975473992138780) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892547) (lf 14966734898) (lf 1892547) (lf 1892547)) (node (lf 3424537) (lf 8117450179329202356244) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 8707854076080038838292) (lf 1204357)) (node (lf 1400995) (lf 1008918479804039244) (lf 134155183489116) (lf 1400995)) (node (lf 118760746287240) (lf 1008892086760243228) (lf 118760746287240) (lf 118760746287240)) (node (lf 15906676933) (lf 1099000917779185732) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624369291) (lf 3277145) (lf 972892974139195428) (lf 13624369291)) (node (lf 11745452199) (lf 7379508356586416799760) (lf 11745452199) (lf 11745452199)) (node (lf 63228026200147) (lf 8855401024664405458996) (lf 63228026200147) (lf 63228026200147)) (node (lf 16040943823) (lf 8117315064743311228936) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161240211) (lf 878301992559493136) (lf 120957688315946) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 900818886352863256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348761) (lf 927853679062138956) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577880247) (lf 882782497342259212) (lf 16577880247) (lf 16577880247))) (node (node (lf 1286173) (lf 107214061338670) (lf 1062970465587003452) (lf 1286173)) (node (lf 1597507) (lf 1117015860944044056) (lf 1597507) (lf 1597507)) (node (lf 68725718556701) (lf 122604942229516) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105591) (lf 9003074034455920082956) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630683653) (lf 3375413) (lf 11408850980) (lf 4630683653)) (node (lf 3825524773) (lf 131954482479188) (lf 9003074078436385194076) (lf 3825524773)) (node (lf 8634058124478226456770) (lf 918829987132964910) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8121032805) (lf 15839518828) (lf 8121032805) (lf 8121032805))) (node (node (lf 112710479126669) (lf 3260771) (lf 8707628905994274553894) (lf 112710479126669)) (node (lf 92487031301390908245950482) (lf 7527172381168909221904) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48933972369429) (lf 918834385179476022) (lf 48933972369429) (lf 48933972369429)) (node (lf 1990771) (lf 8707691939896383438856) (lf 1990771) (lf 1990771))) (node (node (lf 810733704834072708) (lf 107214463729688) (lf 9002893911361545863218) (lf 810733704834072708)) (node (lf 1515577) (lf 1008906378532012056) (lf 1515577) (lf 1515577)) (node (lf 136904298930391) (lf 1008919572671791182) (lf 136904298930391) (lf 136904298930391)) (node (lf 113643749955257345633878072) (lf 747674510937079820) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 121506840682637) (lf 927848737702264884) (lf 129755526299716) (lf 121506840682637)) (node (lf 97926681115943859833552900) (lf 8043591149838238384156) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 778319) (lf 122607492284452) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 8117315071340380995604) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 972878680487821348) (lf 11208351879)) (node (lf 7181033515) (lf 1117024662070427760) (lf 7181033515) (lf 7181033515)) (node (lf 12249052438445024641036) (lf 8855256909476329340980) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040943819) (lf 630578721601978376) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956871) (lf 3277173) (lf 7748515307749944885286) (lf 9731956871)) (node (lf 31339638579221) (lf 8855401004873196158992) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 981886979388637242) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 891787499989942280) (lf 2007157) (lf 2007157))) (node (node (lf 963870385950048390) (lf 136350381572120) (lf 9002893914660080746552) (lf 963870385950048390)) (node (lf 1531963) (lf 1080973869248479256) (lf 1531963) (lf 1531963)) (node (lf 121510733439131) (lf 119855089664084) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615707) (lf 9395732492) (lf 8389615707) (lf 8389615707))) (node (node (lf 516111) (lf 981891933365026870) (lf 118760544075846) (lf 516111)) (node (lf 127007486189767) (lf 7600959364060951412764) (lf 127007486189767) (lf 127007486189767)) (node (lf 1153045214564909216) (lf 1004418176765280294) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3408145) (lf 101165002326036) (lf 3408145) (lf 3408145)))) (node (node (node (lf 79174032212100) (lf 3490125) (lf 990899676335603748) (lf 79174032212100)) (node (lf 7315365931) (lf 1116971880478343184) (lf 7315365931) (lf 7315365931)) (node (lf 1062962225558880396) (lf 8855355988668131672116) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1080994218402152652) (lf 74770817515528) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9731940489) (lf 3473789) (lf 7231925411090868355114) (lf 9731940489)) (node (lf 64325524299797) (lf 85767544340504) (lf 64325524299797) (lf 64325524299797)) (node (lf 135804116164807) (lf 963880277192114248) (lf 135804116164807) (lf 135804116164807)) (node (lf 1117027414004498612) (lf 8707854069482969071624) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1269787) (lf 963877533110681628) (lf 990899676335603772) (lf 1269787)) (node (lf 4094124085) (lf 117653516222488) (lf 4094124085) (lf 4094124085)) (node (lf 68725987057755) (lf 1080987064193646688) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 9002920912068589207564) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 2214830097) (lf 107214866972730) (lf 8707854105766852788298) (lf 2214830097)) (node (lf 48933166964745) (lf 8265069172313467502620) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990851) (lf 1004411580903374904) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 7969903248337021779988) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204359) (lf 3506477) (lf 765703198936973348) (lf 1204359)) (node (lf 827429) (lf 113262784577614) (lf 8117540285406610391122) (lf 827429)) (node (lf 58829979623499) (lf 7379508373079091216430) (lf 58829979623499) (lf 58829979623499)) (node (lf 7047274567) (lf 1004421477447696454) (lf 7047274567) (lf 7047274567))) (node (node (lf 42333143932939) (lf 3490139) (lf 118754235842596) (lf 42333143932939)) (node (lf 16040452263) (lf 7896017190651223769104) (lf 16040452263) (lf 16040452263)) (node (lf 102158438002440724053245970) (lf 8855419039062914973748) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040714415) (lf 6789167505832317108232) (lf 16040714415) (lf 16040714415))) (node (node (lf 15944596496389) (lf 927848735286345744) (lf 972870984980430890) (lf 15944596496389)) (node (lf 135802102669491) (lf 963869282075574296) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287332425) (lf 1080976068271833164) (lf 53332287332425) (lf 53332287332425)) (node (lf 9150697582724241866934) (lf 945832893064970252) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51131384569869) (lf 1080959579020197934) (lf 1099008059235991612) (lf 51131384569869)) (node (lf 680003) (lf 136347764326424) (lf 680003) (lf 680003)) (node (lf 121510733389981) (lf 14966423564) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056431) (lf 81367887282196) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221568645) (lf 3473719) (lf 93465468026916) (lf 13221568645)) (node (lf 7046897703) (lf 1008923977362178134) (lf 7046897703) (lf 7046897703)) (node (lf 8634058124478159274122) (lf 981880382318870574) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121032777) (lf 1099000918718709842) (lf 8121032777) (lf 8121032777))) (node (node (lf 918813498284261508) (lf 3211625) (lf 7969822193439333613606) (lf 918813498284261508)) (node (lf 102816485367955) (lf 8855337954478412857360) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327135158341) (lf 1116992771199762486) (lf 64327135158341) (lf 64327135158341)) (node (lf 7718199347) (lf 1062924286098374664) (lf 7718199347) (lf 7718199347))) (node (node (lf 810733704834072708) (lf 109964249595928) (lf 9002956961756329164850) (lf 810733704834072708)) (node (lf 3825655833) (lf 918836583665713176) (lf 3825655833) (lf 3825655833)) (node (lf 136354476007638) (lf 8855419053356566134862) (lf 136354476007638) (lf 136354476007638)) (node (lf 141303956283609) (lf 93467883945996) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 990879889489084564) (lf 1008913530995081268) (lf 945863680867319876) (lf 990879889489084564)) (node (lf 125907840311429) (lf 810733703155580956) (lf 125907840311429) (lf 125907840311429)) (node (lf 1827023) (lf 122608834625572) (lf 1827023) (lf 1827023)) (node (lf 17248952545) (lf 93468420816916) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 107756703416356) (lf 13356032135)) (node (lf 102816082649227) (lf 702640708586242064) (lf 102816082649227) (lf 102816082649227)) (node (lf 121509793849541) (lf 837768495059386420) (lf 121509793849541) (lf 121509793849541)) (node (lf 15772246187) (lf 666607515668217864) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222791) (lf 3375481) (lf 891803992664358950) (lf 11745222791)) (node (lf 64325524299827) (lf 8855446040869469945872) (lf 64325524299827) (lf 64325524299827)) (node (lf 1761367) (lf 8265123232001670463546) (lf 1761367) (lf 1761367)) (node (lf 68727597867109) (lf 118756383326216) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 48932092846103) (lf 878297595318222876) (lf 12348883000) (lf 48932092846103)) (node (lf 94905178124558541550665770) (lf 112155823800344) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138003407855819) (lf 1117024657037197396) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 1098955282677465100) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319063) (lf 1116999922186387510) (lf 9002956972751445442630) (lf 1319063)) (node (lf 127008023109831) (lf 8855337961075482624028) (lf 127008023109831) (lf 127008023109831)) (node (lf 106994141370981130044981282) (lf 1099000915765919782) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522833) (lf 9002839851673342902292) (lf 3522833) (lf 3522833)))) (node (node (node (lf 109960827576454) (lf 3162451) (lf 13288128548) (lf 109960827576454)) (node (lf 7315169293) (lf 7526974222785304559632) (lf 7315169293) (lf 7315169293)) (node (lf 61028197556295) (lf 8043708256622689763380) (lf 61028197556295) (lf 61028197556295)) (node (lf 130307833233612) (lf 972852292208590856) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1204243) (lf 3383707) (lf 7231952432688632627242) (lf 1204243)) (node (lf 134702591025331) (lf 1080949679992307736) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798002144061571270) (lf 1117002666804412488) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136355885383860) (lf 9003074032256896827400) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 6107127827) (lf 1080971123422527516) (lf 14093533244) (lf 6107127827)) (node (lf 8389107771) (lf 136347495596056) (lf 8389107771) (lf 8389107771)) (node (lf 51133398294557) (lf 1004384089891045384) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056891) (lf 9396092940) (lf 1056891) (lf 1056891))) (node (node (lf 6509830161) (lf 963880284506996808) (lf 9003074068540780544074) (lf 6509830161)) (node (lf 57729259970569) (lf 963856087936303132) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876069) (lf 122608834625596) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 9932963860) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335435) (lf 3440943) (lf 891803990382395428) (lf 1335435)) (node (lf 6912663591) (lf 1080977173353726030) (lf 9003002015344788996178) (lf 6912663591)) (node (lf 50033081278475) (lf 9150395804158429397038) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911015) (lf 14966931530) (lf 16040911015) (lf 16040911015))) (node (node (lf 5167521805) (lf 3440993) (lf 1062970465587003428) (lf 5167521805)) (node (lf 16174669969) (lf 810727106085814288) (lf 16174669969) (lf 16174669969)) (node (lf 1089990970954113218) (lf 9150593965840568942644) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13577380161132323242088) (lf 8707628889501600137224) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 46732801187861) (lf 981891930814890000) (lf 1062942977796407338) (lf 46732801187861)) (node (lf 100617327796375) (lf 1116991671687872536) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972287513) (lf 9150548943038434689100) (lf 48933972287513) (lf 48933972287513)) (node (lf 66528306077753) (lf 1098955282677268492) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127663781805736280076) (lf 95668451377198) (lf 7969903274725300846660) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 783712102706954268) (lf 1728707) (lf 1728707)) (node (lf 123160135155868) (lf 122605478903828) (lf 123160135155868) (lf 123160135155868)) (node (lf 1958111) (lf 972858889278357524) (lf 1958111) (lf 1958111)))) (node (node (node (lf 882786900221427845) (lf 3391803) (lf 882803388063301668) (lf 882786900221427845)) (node (lf 7046733833) (lf 1008926176385433690) (lf 7046733833) (lf 7046733833)) (node (lf 42336231399437) (lf 95665833803822) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742763) (lf 6124949611188743929864) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171471) (lf 3408241) (lf 882796790993616934) (lf 1171471)) (node (lf 6863008549520194945170) (lf 8265069165716397735952) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327672078421) (lf 9150593966940080570422) (lf 64327672078421) (lf 64327672078421)) (node (lf 16443662547) (lf 107761266884616) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838675991) (lf 10939432984) (lf 972878680487854136) (lf 5838675991)) (node (lf 8120639541) (lf 1080966172666970136) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 1117005965608026190) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284696) (lf 801717703512834060) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 270363) (lf 837769597188259894) (lf 9002983993249698086980) (lf 270363)) (node (lf 1026930679425286276) (lf 9150404801462079504412) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 106390194929471084095537184) (lf 122610042732580) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3187075) (lf 7231925398996240449556) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1140924421) (lf 3342663) (lf 6979813412) (lf 1140924421)) (node (lf 1053944579064422562) (lf 900799095143333904) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 121509793849485) (lf 8265042163909842763828) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389501035) (lf 8117233999950018412552) (lf 8389501035) (lf 8389501035))) (node (node (lf 1187857) (lf 3473785) (lf 129753513033766) (lf 1187857)) (node (lf 33538930286629) (lf 1080943083728535568) (lf 33538930286629) (lf 33538930286629)) (node (lf 103366625961301253300994070) (lf 1008908579434659898) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528305913909) (lf 134149546344456) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 48932092846101) (lf 878304192388087836) (lf 9002956965054864048184) (lf 48932092846101)) (node (lf 138001260109995) (lf 1080976068271767576) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029675210) (lf 8855446079352376918102) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846119099) (lf 8117450174931155845132) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269903) (lf 927848738104918074) (lf 115462277578826) (lf 1269903)) (node (lf 8486430125394151096454) (lf 918820091528314908) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876163) (lf 1004403883919212594) (lf 1876163) (lf 1876163)) (node (lf 3293461) (lf 1098959680723976212) (lf 3293461) (lf 3293461)))) (node (node (node (lf 5033517067) (lf 3342675) (lf 972888576092618788) (lf 5033517067)) (node (lf 1351139265865924620) (lf 8855139796094808195088) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 131405532684431) (lf 927840487606960180) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211047) (lf 1098953083654012936) (lf 7584211047) (lf 7584211047))) (node (node (lf 82814444134824463330082835) (lf 3506559) (lf 9002839863767970807850) (lf 82814444134824463330082835)) (node (lf 134152768102578) (lf 819750793317302296) (lf 134152768102578) (lf 134152768102578)) (node (lf 9076798001593970114710) (lf 963880279742267464) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 7748299120674179547148) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550643867) (lf 878300895061114926) (lf 15838576700) (lf 12550643867)) (node (lf 68723570810909) (lf 1080981565829988376) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555767885) (lf 122604673794056) (lf 53332555767885) (lf 53332555767885)) (node (lf 1056831) (lf 945832894541742092) (lf 1056831) (lf 1056831))) (node (node (lf 1319057) (lf 1080973874818842696) (lf 129756465823826) (lf 1319057)) (node (lf 110514274869385) (lf 1116978477548601372) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258149) (lf 122610042732604) (lf 7047258149) (lf 7047258149)) (node (lf 3440927) (lf 8117513229723985657876) (lf 3440927) (lf 3440927)))))))
set_option maxRecDepth 524288 in
private def p33706 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26c37b81c9033108a631282288ffb1ff40e95343805e0eb29a0d2e30759201646e8804a67f018c736488d914a223241ac8dd10694cf60bf81b2a6771b941d6885311a13ec607c930e9f5b3eb47d85339852202241305337813e496299ac6230e8122de30788b6a667012c02b840aa663015c31283e281af035c0698026875b0e441d6532f8bce006c95350cfa19e12b426384c31fc5433e86784bb096e3f92867cffd099e46ca251c39f09453eb69978fad099e433a997c4bb096e3ea2996c17103394cae25d91b4a653133c25d91b6a64f062406681e8a64b1eb42d69321091a224444988f711d6226c44392db03821382991c7ad0a32160c72b81f1114e06743fcc8490ff14c860bc8755091a151a98fc25906cd4bbe977906b1f3212d483745c38b52170a1dfc037077d1a2629085190a0e2df2343c6890d0e17d298ec89f11b7237446d4e578b5207c42c185be9c77395c98e8195032e38ea98ece5f0322393272bce571c86064c759531b80964c6601a806ea62f2be41ba8b409edf10f42258f6ea62b209c42553139fd646fc25791b8a62340448e284b9243d4c3e1c8802f024a4b8c1d644a38d96128a86ac5b50e220f4c27e4fb19f62438c25c90d49c6f36ac71b84b91c1d460e7ef9183097245ca251c11109454c365bb806315914c2e4a8806312494c261ce86570be94c1e5c7806315b14c162f3801b04550f0601d83c09023211c4085303820e1292980c013003601ba97fd2f325ed4bf601a813125f7005c03752f98b6a16c429b52f7809608aa97ac5b30b6a127a979c6230c3e1e82157c20b055d4bc61cf810709454bbe9778f9d09623e82977c4cb09724242976c39f094548de3ce9236a4bb00d403a481ba4ba206a975c0c505194ba60bf81b8a3b3195c0488262a3371e9436d876e8d2b1a5434885f48a57136429543a987220ea22e7c7b70b9d43ee87d91bd07e2466a87dc3f707d647627b5c52919f53d8e28a850f0a2634127afcaf9013629ba7accf591ec63d7c21e8f869ec73d647b5843b1ec53dae2208f599eda3dac2238f589f673a5c7d9815d21f54b9e3ca878d0e8d4b96221843f2385214e44c88528fbf22643ef52e390aa1f8642387e09de33b8477884b71d894b862f185e50ec14b7e2ed85dd0ec1479631291e4a5bb047c0ce52db8a3216fa242c5b101a2121296cc7bb04060e3296bc7bb0b994b563418387018a0a2a969c7a70e9e19842bc87710d464b4647488eb117d4b3e34186630d454b362d487af0b814b2e1cd85b70b6a0f8a964c7bb2591209e4728826a59316c410185cea58f034407a52c58c02180c8d852c38222129a187c385061d4b06281850f16ad4afe1cd805101b60f8a114c20d00ae0a5c11452bd8a06143c5bc52bb810e10c295cc18102fa10c295bc5b50cf2009c0bd81e8a56b23dc40d52b38b5217040cd92b1913a1fc647587f0a55f149c93952ad8e024a6a955c7af0b521a0423d86a5017b497443840b98172003405e52a7841a08a2926c08708654796106924c9ed33da48d792a723393da67b4843f087a3de27b4d1e508963da2768cebf1dba10f476852a982e61522953c445087a3d6a952c6830d494a8e341821b051949962db80db24c94a860438434a53f4a7c8d784491ef14a7e223844d1eb54a767ba920d089646aa451c8a511454a6e1c2821b0d060a340e58310a5331d540bc8358a52f1d7434387a0a52b16cc3af87a0a5271b2c08882c2837b1aec2fa87070de506ee0dd81d503794a4630d804507954a3e077806e8e9308043dd92708e8b1d243c78744a51b221447b87e2a51700cc07780b691ab02cc0d281ab03d122e646a88b8a5131d9c37352878e2a053419452858bde17741e0c46507814a0e364875f05894a0625d80fb024d49fe38a814d09f549f60f881d30b7e1fec47b889a8fbb22ec3ee527b827e1bfc93cc16b24ef1cb493ac7eb114a2382939c385027a1c04188872d027320c447b88d6826704e4007813280f30214059407780f2002c03b52718b62173a936c39d24d949be933812ea4db195c0488432a4d702141478260a4d304bc00e926701e202ca933c103020207a2932c697090921ee43d902ea4c716dc34b8488a06b09bc81a43bb87320eea922c21105f24912930c5b70909217644c885ca4bf0a3c151525d91ee22f2432c8e510c9215e1cc83c08f7f1efc42b40038006000416b925c90f709bc82c4869873221a23e1c7c310f522de23183c08f831f0445b525d86a21acc15848298f8620a242cc7c110b1496e1cc83be90d318441e047c78f8e21a2406c8d5101949660fa85a900c6170492bc0e924ab22843e9c8c50fa519e60a3814b004d19d633c85db0ce9494e0a48145004d494606280e6a49f199c04f8452a49b015c11541cf839e07243a8835b0ee2492e41e88f711cd492617a810505851bde04d80e08de31bdc2ee86f0a48f146c28c85031701491608286c10585490e0eb81dd037149060be8181086948e63c9879107360e742445237834e06b40f4516583b2077c0dc5047a2ca0bb48284ecd87d20fdc1f98ecca07740ec91b923920c60b34896503ba0760b8c16582df208d48fe506848d141548f63c6923b82fe0da291cc2d105ce40f291bd237207748e416b82ed207548e682a82d3224948de824912305b6451a91ac04f00a607a2919c039026d) (ReplayFast.packedGroup 6 0x228446187d311364ad40628683254a226411c80e6a7fb05c49fdc75106b54fe63db85cca7ef193412f53f587464672431c86311414fce126835aa7e3019407353a783024e9a9f7d37d0d454fb60fb80650a4a4fae2e1934502d54fa63d7935b25994f9e01d83baa7cb1f9c3e853e380ca149407493e1a4aa170a9efd2b50f994f763aa84130a914f6e065847aa7b34bac07253d78b124e329eac75f0acd4f4e08d8166a71b07c404d92cd271a22840e487d301c94f4638193cf8286138a9e6c41108e14f2e0c58564a7931fc43fe48f38ee21fe63fc88f2a78f09dc79b53c582f21d541ad5363833e4d8c07253c382f215229e0c04b254d4efe9ad83caa77b183c1dc53bb827e05aa9dcc1ed163d4ede3f3816ca6ff4dfc0b253b5830215929d9c68108f14ec631283e0a75f077c07a53ad82e615f49d5c74f0a914ea642388f0a74f108c2b2538d83e24e329d2c42324c94e463d3939125994e8e3a888f50d0609349bdc8bd256a20f49bd828a839f1d443b881cf11ce4ad414553a183fa16642e6539f83161d7c2b2539d879a120a9cdc593193232240b9939982360672353c3cd090e1e6c27e46a18d4e1dec3505397879607d458f5391913a228446788c327214e560318b1ea72716542e653918ee24e3e3c186a2a71b4b349c5d2b1033d4e264518822a70f05c40cf5385810e02ea9c1c2a119454e0610085cca6ff1fc43f241b5822606d29bed36f0b854dee0e4835aa6f34c9c039537782e61d3c2468546a6eb164c24f53738d021a929b8c3cb26df228c463536d8b1e32229b5c68505194da640588c8a6cf4d8c0cf536581ce4bac35253638fa61fd29b0c74f0a8d4d7e9688770a6bb16fc9adc77126b3233c44e5357a59a4d5692a80e6a6a702bc0da535183fa49c29a7c8ad11354d360c08c98a697018c04d80e8a4af07dc04f925707954c9e023804903d14c963e287fea643495c966531383a622c297fc0e50d464bae3eb88c8a5cb1a2c24352db806602cc96bc01500dd4b3e303933aa56722ec2eb52af8b023222956c68b0d594aa61e684fc90931d3c424529f818e039a94ec7a924fb16242df527b82221b2c1625269807249a246ac03911a949ce2d4927ca4d71bfc9924901841a4bfa47fc1f1256523f619c92ac91f7145493d48f9a19e4c4a47bc7ad25b523d63d392ce91d70cec93948e986764aba472d29f25391bde0f786f691bb16cc99348c58b564c82452c44525c922661c392ea912f16c496b48498b564aa22e0c20f24d50a2e1c3828a84ab082412a4421872a10821e5c5a90b810eae1c983ca86230e14188428d870e0a32143c387050d0c361c2830c86170e14185435787060d5a144c38705110ac610582b087230e441d543af87220eba24bc397092d0f261c983c88a9316ac2a444798b5e11e23fdc8490ff503fe42480fe9077212441d48259092209240cc8491031202e424880a8fdb21243f647d790921f5a0e9c8a503a5220e45288828fef22943fb486f914a21ba43ac8a510e9211e45288968fab22943ea47eb914a1faa004c84700111f2e42387ca905b211c41647c591321f1243ec89910f9230e46288c290e723144394863918a218a410c8c5104120564628814900f231440346b991ba1ae2440c8dd1101222646e888890c3237443048cf91d623a2449c8eb112521b6475886c907f23ac41f481391d6204a456c8f711591f2647b87c8912323dc448488591ee2212438c8f710e120f647b883c906323dc41848bb9176233a447c8bb111d200e47288028f7b23943de487791ca21da3c5c8fd0f15232e480878a916723e43c548b191fe1e2a457c8fb0f1522b647a878a8d73232c35c45d7915e175a455c8ad0bad22a645585d6900722a42eb48019166175a3ffc8b10bad074e40081d28ff7200c0e947d98ffe074a3e4c7fb03a503fe3ec80fe80131f2400447c58f8a00223dec7bd00114ce601e885686b30e0c1ac435b87060d6a2a3c5ab0a8d13762d684dc89c316b427044e58b5a139226fc5ad09bd138e2d684e288f716bc23d4499872e12622dfc5a90b7d16ee2d485ba8b7b16a42de5331841e4ce245bc399116d0efe1cc83be8b9f16c42e752f7841a4bda1e0c39907814c261079308a6070e7c98152cd83ee4b3295cc39d25714aee1ce92baa5871b2c96152a1873a4a82941c21125054a661c19298a49b0e74926529187264a42942c03b250912262db848884bb083c12e4261841e098212fc20f04bd0ef61cc83bc8abf16cc2af43b987320ee221bc39d086d10c61ce8430885f0e74217524984224922241c5b7090512062db8480890f16dc243449f873e127a115c20d0455089e1068226845b08341164263841e098a15fc211057d0b0e10882c2894f0e7c25344a1873e1282112c20d04490f861cd83e089ff16d427f44fd8b6a13f227dc5b509f50b1e10882c68583084416042c584220b12132c20f04c90f8e1cd83e287bf0e6c1ef43db87360f6a1eec39b07b910ce1ce8432886b0e7421a44a5873e129227bc5b509ed13e62da84f88b9716c42e545678b66159a2b1c5b30ac515862d985608acb16cc2b25241873a49022e4c5b10b91171e2d885c68b9b16c42e6530587364cc297ac39f25e9476610791d88be717cc982527f8b6a49fa949c21125254d2601e8868a68f059c9a2c89f0fcf23743f3419983de)) (q (ReplayFast.packedGroup 6 0x20d442054ad8c160eb2479c37911e552ae44f88a111b6230c39687850d3952a641d88a6a94f149c2878d66a94b494c01382b50651528e34086a29fab3abc0ae8fd4a94315f42bb8d54a93f140429185270a1a13dc5a5549d83e205cc2b8938ba71616faa46c33b2919524619d813d0e020c427b5c5150a42350a7b1cf63171e2d342888b7c9ec73d8c7b58d60a907520c5bb851716a133f6a488cfca9371bfca4788e1114622342e181c109c14dce3199372a9231494a4854998cc61dd2a4bc14d09fd4fae0fa93eaa92b15bc57d549383ea05aa67ed49319fa149c5a554938a1a143c5a854918a46142c5c0548f8dfe1ca2a46c13d28fd47be0bd81b2a3433d6445291a1089647baa45c10f021607a2a44c63507f5521e2c285870ada3022a42c5250a3633daa41c5230a322d22a40c5850b0e15fc600547f8f5a07d429393eaa8fb05fc0f44c6381b21a2c631547b82fe0daa214c18108521592a12c0652849464e130868f232551e634b80db090d50de0a19436a8ef00f409a5475810a51ce3268260a8e320f41ad5419a832062c644836aa8df077c998836aa83f22b4a0f546b813a51aaa36c0c728d707bca34d40128cf495407254338f5e07dca19415583ee16a407387cd0fa61f2445081550b85519601980b285830b040c282bea8c71834377545780ca05aa160d29328ae0b02a30c1c706b5517e3a78770a8bb1fac41c545ba8b630342c88d24a8b716242c28be8a8b31e54387871525e2158aa2bc6c90ac5515601a807090e711e443988a0a5330a9c94c544f8b0207d4a275453829a13f2a28c5812721513e28d93598b7e4d643b7544d9076232a0e7c24d039d4efe3d493bea8970e7c1ce8560a89305fc0db54378e060c3aa0cc42b03121592a06c4232819505e3d381ef0cc6026c97f53e5a7ca058aa09c18503d150363c687910aca077c93053f98ea21d3c66c53e98ff2067a479c1710ea223cc0cf47d98fce1f629c8c66327214f2e01c80b2a793077c2b2417582ea0d623e5c7cb10a921363e0884ca77304fc9e4539b837645940dc939b01e94ede0fe93f8a73700d40359426a72f00ec45b5395a4ce04d29c1c035264e009a9b6c03526cf4c9c037535fa6b216fa759ceb3218a08c482e534d806e0eea8c9c65724c1329e830823f23250f461e8848299473adc864823120c1327e33a80a11ea932660b9936698e31fc40cf4c1fa3ca10325dac03502692a7654e82a119462ed464c80af18e21994077829b183e1a0c653867511ea3b748bf908b117a099c11892b50511326654e829b183e0a846518bb503f2329c47a87a70cc622fc467934d193e4d7c3dd8c990b9a1d3c2b485990ee219d47bc827321154d3654e8bb503f20a84651829b183e23d446388a30f4e4d349cb535f830216540dc4c8984c2097432b93ca976b2ed46538c8918e2329c54e80a107023d3c0778c919d6245f411f9058991332245da838126d932265da93b90ad22ed454e8c892802327c2c98c990e9e0e0414d82a1183e328c33187a726be23d2644ca9d1142230c14d8c1f11ea4e0a63ec889113d318e1e8848698ab09d48434b1f84e6421a54ecca727362a740fd8b1f012a315464f87bb259217342b48599036216546388c9919121bc43338c910cea1aa414e8c1f018a4e5407187cd0f9e21c44369413249e115463e84110746120463183cf07a2100495392af9db639d41198e8c99233fe490a84cf097646bc8ff803b250a0eec296849e98ab2c7c04a8ca7153a3154651829d183e4abca0c4c55994e1ea454e8b1f012a198c62a92af03ee0f2c99090872892228262aca9d03ee329c3318095282e307c34d8569286e31c433a940d22fe099c8454b1fa73607ec6538a9d1922327c96c87bb2592173419785010b3231c404f86671e9e3de41bb867518aa0a740bf8c1f036603149ca811301c62c7c3e881f3276d32469cd81fb153a07dc3d4934d079622843e98c9119460a7460f80c5272a039a648c7a9153a07dc9cd81fb269a0f2c45088c3113a21b444f88890cc6505c35186a1183e1e143c1867b0d024fa463e83770b6e499406d84870c6a315420883c318c605fc92783cd03d231c4648813b0846139464c848d19114e6e9cd8ca6a89308fca23c8c30d41511608d819aa7372a745da809b03de0e047a780b9288a328c3dc829d183e031407287cf0fa61fc44509401193e080c2e6856927362c7aa22ca9d01360e047a793d70cc6327c8bf94438f76080c23485cca8834954a01543f8476421aa1ec893113950ee0fe859927f150e60f9806301cd50de04a8a9d0ad2117c9669265114231f43e99435818e03929b6d36d22f550ce34080c725fd50c62089264a85f221444d85c2a85b228c1e552b781564ada9fdc17127f550ae34192a32853206c351542782f605f401353fb86f24feaa12c13d02d5508e0c081b8a5d718d403386a125d603a2a10c1e9063e0a62a0fc8bd0d45507631a806726c9506e9f280e6a83307dc06280e50fa622841e587a9194d4d162e1934502d9505e3d781f727fe4abc96654158e1a1e82a09c41328231a1423c540f8eb20da4362c6c50f410a2e342828aa81b19949669321113a228440988c304fa08fc350540b83f64ba2a04c8a30b854d362b4856f269a06e2a03c3811ea95016062868325fd500e06280e4a80316243d483caa7ff) (q (ReplayFast.packedGroup 6 0x38462d885b50a69372e2da85b70c32185c6e593051c21561e3f1816aab0b54fc71155838fb205929f0c0c703ee385e9f080e69c0716d42db86190c2e371c9828e029ba316d42db8dd1260a385aac0c0352aff012c03a4e1d8b6a16dc6eb93051c39386608282c49ba716d42db86190c2e374c9828e18aafb1934338557ba6de1a8aabccdbb04e637f2abbc8db115d55ceabb85b10b6a55cc6a355778b6216d47b555758d6e125aa78c03b0c1e53c2ab9c50f1aa555c62d885b5080614d2ab7d31d0e593dae2938f6aaadb04fc0fa850f0f524d1c2df48fb868623eaab5c04d259555a62d885b308ca166aab3c5b50b6e559aa89c5d92a25559e02683ff07b9559623195638c1e4ce2ab0c5e9094d557e2d885b31802353c2b88d54aabb16cc2db955b8122195c21b55598d820b12aabc015016555562858b1aaaa716cc2db8431085e00342ed8856aaa316d42d99538aa9f041409a4af395e6553c5c285891715553e2b8857d1721553636086f48517032c145554b8b6a2dbaaa4c5b50b6615bc2c08d409abb16d42d98d490ad63572090d2e30241551e3d792cd2a8b4dbc3525543880a01d2aa0c515191954fe2da85b32a7554f635f92f4aa77041c2505539873e4b0a6c9c307055d362e6c993051b1553d62d985b70c9610baa4acc0117f315bc5fc53b18ebe062c1b553af8a4e1614394931d0b7d4a2602b93b0a50316a42c086d911ee4c743944af395e6525457a52318f621d1a568c1d5275d2b365668ad0a45317eca7a51f384d23a7a72ace5505b60b747294e559caa0bc473546b58d6a1adc1ac507f8f2e157a43ec87d105541e63d8873f1e0f1e6c3564ef78a66173a726c5411a25391e326867291a30a3ca3947dd96ae149c68a46e58dc6198431c45f784c20ede2f192a6876b195c21a407d807600dc01e86110c1e0edc1da807d0bee1b9425d8f7a8f8b09d47ab46e58bee12ec84685f7097609dc90a465f8b3606042d2463f8b3616941f7c1810acd01f603e83ef0bef3bf47fc82771f3514fe16d8fc087df176c2fb85d90052003400583ef0c7e14fc73e8e3d20fe39ba29fc6b101f60e5c10282f10cba394432f84970932135c29f83e1086a391c72486170c7a15042eb8e4d0fba4a040c785a28cbf0bc410287c310ee233437386e50c56197c2eb465d84ee3b7231fc5f70bb218fc83c823f0d6203ec2ed85f70bb20e5c820820b05ba19743ef887d25023c1c1f8804319ce025c3e2465d91a21ac4372871921161b9ca7a80fb072e3bdc3e19041041618ac31b85d70cba339a83cc5d9047e090411c907920a620048145079847209042fb907f20f21764115901aa0ff0bbc944819111a21f7c9405079a0360c4c8244f07892e135c1f090769def125c24c84d70a7e0f8421a8539213241fc83c844507e2339a31fc63f047e090411c8f0b1e0a2006189822a8c7f18fc16e82f11e1118fe35880fb072e08e411f8f051e123c7411592a704160c1c14782af1e0e209c416863f119a200431586e487df3dec1f790a7047e3bda1f7c277211901f62ee85d90052003c0058ff707de01f491890a504ee3e3203ec07d2452425c13b8f8280fb03ec2ed85f70bb200a4a9d90a31de63e2c178807d10fe1f840929281014254f203ec6b101f600a4006800b092e126426b853f07c210d48ee91f3008601f4a9c553baa763ddaa9ec06919cd54e617882050d6203ec1cb87bd0012233443f9538aa7709dc8445539892e1b9426b87190a710fbe280848b07de0f8426b927f2a7a54ec7799539246154f67c68e4f2a730574a9c553baa76057413b8e7aaa7754e413b90a4aa7303ec358849710fe1f8409282c905ba0bc4161904487df0fbc7b3907b04ee47721f7d53b07de54e2a9dcb4902ba54e67798e7b04ee393aa4bc715292d54de1ed83e3009a103aa9ac039026e54ce00e80ba843f081c10e821f264954c6a7d88b0aa5f183437a552d8c9619daa95c73b0de154a6158882d1001549e0838130aa4b176ca91c5e90dd954863de87daaa3f003c00e80b6aa3b005405b551b801e007405a528989761ac494455198bba17a433b5517881a496aa8ac6bf25d9217642e87feaa27178c33b55118c1a1bb42f4866eaa1f17642f18672aa1b0414163550b827e523ca84d27502cd541e325924caa0b18343764fb1899e3ec2a81c5e90ddd54060058017026953fe32b809104c953f60078856a813502441c4ad98f86216a566c5150a4e2b32568cad114de143c56c54fb8b5e032c0e954f98c1e215aa7bc04d07c153d638e84c70dc953ce30883c0a9e3119c42b54ef8d7e1bb2a76c1110d960b1aa75c64b0cdd0ef601b83bca9d300ec42b54e788ce0ef2a72c6830512209641288caa9c706c491954e18e3a2a72a6fc6b701fa125aa6ec1070269536e30883bf88060efaa6cc04b044952c628a94b0a9af0e0c3a888aca9ab127427f46c58d921b12a69c7510ee153467e7915b05e24132a67c7b72701533610085cea823032ca08487383ee031c43985c2a99702bc0fc81b8a9930f0c20454c783161d7c2b153598f524d62a62c1f500ca4d12a61c0cd019e009aa5dc7b3297553061018896a97f1ea42b783caa97b15b48f1c41323c552ee0fe85caa9730804938543583ee50d2a5bc1f70b8552d6381814306214ff61c0824d27f952ce2c4819ea96304fc37f84e0a95f) (ReplayFast.packedGroup 6 0x37266e48dc31d7537266e291989b8f0fa483b453f8a7e0b6417891348a7f14fc7fd4dc587ee0fac8e94dc39db60fa47654dbd85ea06da6dac6c5058925162db80d103d1250e4a189450be9209e28688269ac3491c5c792470a1235826d6c68f0be936862c98423281a17340ea81d90aca1e5c9304d998cc61e9c3514d93818e1a0423d4d8b840617222a9c08f0aa610d26c1c08504c536062d994129af707e405792c69a8307ec1c648b98d02551a427c1f1033920ae0fb94be905307c40cf48278f5a523a316c4a10bba53f220ac40308290abe35982ae81ef1eb40fa942f296100b6ac7802d2a7a20ac2e994f301ed18a62b78b6281ef564c71380f71c46150470f40f79c4616d42d984d909523502016c02d0c52174c1e184051b523734ac0862c805b209c31485d31c160f0c4278829080a00b407b485585ee0b0a016d551005a17f401783ad10a2223c2e983c310aa14ac7114855aaa216c43ce8d8081ef174c314884f104e00b470585fd01ee4c3c6bd82d91bcd03de07b8855117135ee2e986291052209c0168e0b0bfa00bc1d6884b10ee36bc07c953d1af53606a4f8b4c9af70b646de84d92ae922e607d80f91bd121562da85b30d7e129a427c84f105320a46e6862929ce36646df82731bfd213e01686290ba6382c1e184050b6216d44274829805a18a42e98e0b078616c42da840b105220ac427ccef0a1e33ca415c6291c4920a631485d30786102c0168e0b1691209eabc8d911b6a3734a73823f1b011f7e36086ee8c531f7c703862929b6361a401d49517f51f7e3ef958e8fc3221446b47df8ba60e846e683c31c22539c20447db8fb636bc1758de08fb70b6416a8db28cd30214147825c882b16d42d992f509421774007925a805b00b4a9e87db082a131425c8e352b3608f46f944158cd2381a016c7db0bfe081433485d3072604942da85b30b6e00b46e38e0f05e212ec704839f2586128497a8de301ee007400b85e50d5e17a421b8e05047e360497b8307254e0abc41485d7051e19146ec402d8fb600b42ff82050cd2044c2e98393024a16d42d985b7099e0fa471b8dd7073e4b0c25092f51bd603dc00e80170bca1abc2f482d9086e388420a82af060e08aa20ac82b1052214c2eb8391060610523edc6690fb636d42678dc08fb71f6ca9e8dbc8fb719a425c8db48f7b102429a46698cd2177497a86111c4612ec71946698c5a0efc71284c7095e388ca9e8e328c5b361c314c23f1b7518662d885b51005174e2db85b51b9a4c1470945d1806603bc03941258c2a186430b81250c5a35ecab587bd0ba219a42e945d18c2a186430b862d1af655ac2e8956b0c5119a61698df68bab1844a8b45d38b6a16dc6e145d19b8a049430b87bd05be37da092c6170c3218540928dd10ba2380c2e98dc90baa35ec316c23f0f79175620180372afd174e2da85b707fa0f6a2e8c6170c3219a42e884cf0972174c70e45d19bde185c30c81251ba2174470e873b25f237422e8c669005e17442ea862c8cd3185c30c81251ba237bc2e885d51b521ef4a9f959b0062360c70e84b70c5b18b4315933a824b19a430b8619024a387438e85010f3a1e4c39f8dcf16ed19a63ce85010f26049439f8dcf2ae518a66e4804b1001049630b8619024a174ea9e8d82824b373c2d885b50c520494642850f1901049631485d31b9e04943de86190c2e08fc6bd41259bde185c30c85d50c2a559c6e492f7009620041838de50f7a03f4157882b0fbe0494abc8da91b164d2498d80af0265049601681248c53174c6e78def0c2e18642ea861505f60bdc3de8da1005a03ec31481250fb6209c11f8d7b2ace37246f28d9325ed18a60ae8d7b2ace00dc6e48df7009609cc03780ef1b15174e70183f31b9e37bc30b86190ba2174c2d885b32596374c3f095791b52376c6c587bd05f636b40188c851906372c22386290ade213c45c86688fc317442ea85b101f600bc98783ad1096215443b87e1092e1264093850f29414b2e2d885b3259603ec01783ad10aa1f84093818f0b3d4b2eabc8da91b160bec70ac1b10265373e30b86191b9e3874a9e8e151b0612ac7014dcf8c2e186425684c71b9e360a70ac6170c3254f46c184a92af2374ca798d8a9b9f54fc6d44dc39bca4c146e14d838b6a16dc6e793051c2935ee2da85b71b064c146bd4def8c32185c6e2823d0f79372e2e885b30b6e0e4421c843d2576372a6e2c5b50b6e37bc9828dc49bb755e471586150c32185c3de8d8b1bb63724965804d2b49376e71585b50b6e4c14ace86171bb6099c6fb4d8b8b6a16dc6c555a785ea553aad2c233047e35eaad1c2f5020a568601c81348f7b16d42db87bcab3f0214130559d8c9a1702acdc73b25f15666acc82cd05be3782acccded05a6377a726c4b108763932aa0d5972a822c6aacbc50d0a4e2c5aa73c04b251f00cc9474c778c1e00eca7344158b6616dc20b841518ed565601d925aab2716cc2db845b2575564632c846a9c170fb41f48e0aab1f55e46cb532183ee4c82ac6c0fd0d6e54a2ac5c01d001a04c2ac4c57d1c3716246a5465b8cb618e2426c84d072136b62da85b70c32185c6d64dd5859204ca158c0fd056136de01a92fb026936b670d93051ba9369e326826290070f9429a47bd8c32185c6d693051b6d12563de8495100536862da85b70c32185c6d093051b4d)))) (q (q (ReplayFast.packedGroup 6 0x5405d4d05a4ba354c28f8d04aca30cecb2856578f4a149c2c285beaaef046c2c787a90a3655da99dc75106ee4ceaaabc51b0b0657ca8cdc6db0f5a466a9a4c5892aae4d22b2ac65104bd542637f813f2a121cb2b28c7a52ca1594e331866518e559460f6852102361b64aff53d383da4f4ab27c40308d5593683d81c726450ae615c923aa647046c9915537aa6e1012b24d6492969592e10d94b4ac935174a49413982725212b23c5e50bd21a62b22c5af248e1d5445955ff827a1c04aff564382e24a8a0a4c329064e052495353d786ce4f5c1b456418f5204642c49576a5bb082c9d3437182e20dc496e563f8a6652e2b1ec3cd09ed58ee3238670ac7305fc1598368ac6f08341088326aaef07b42df889f113a1f9c3f8957702cd466e8cd85beac6b239c3b748b3912622ca6d6c6470ce51a4e3498dacac670ae41b456318f4a1b64394562f8026008405d562d807204c2b15c39f073613dab14c1a90175589e177909aa0f7146c0fa811b268e395a1f5d07b07d641c2b12c15d1f2105b608e86330f56148436f816cac4719e427e472f8d7e1bca395c72f0ef21caab0ec7a92c39588636c876eac3f03740f4561d8b0a16eab0dc21b1f59466e44f889d11b6233c3948781233520a641485bcabb313f4aec84f6ac33343467c86df18c9585e69686df18e558560fa857f099e57cab09d20523520fa48e7561183ea04f4af9484f82e21fc4427560f8db21b6c58a47f98ff20672b06c6e1153940563709014a993016ca64535fa6be534ab05c58b0dc21dd2adcc0a12b7123760a688dcac131ea49f55151a2ae45441f49148ac0f1b64ad2560587461152b01c48d2401580608d81a0abff542439455fd8f5a0df433386db0b0a1dd2afdc7ad0b8557e600e801701b957de10195f58a5a173aaf9d3470b7957c61599286a21744441fb910aabdf053419655ed82861382af5d5ed2bd62ecaaf6c1190236321aaf5c11d17f957a61a48740aaaf4ac42df453f8a7e42347cd82dd208120a695888288347068caab55e79eee1c7c7bd55e58232059aaf1c7af2bad51361c28703289a52d2af0c7a90b0216faaefd5df1a12147c6ab55df8a52148467a4dc79b8e4222aeec1f91289572609f95c9251b4a340b555db827a0cecad69484a89f1eaca2755d9828e12926e3cdc720d1575e09e93eaab9314a409f95c8ab9f02842c395ceabab104c22955d383ba0cb2ae8c13d1bc9573e0f8938786ea4e1aae6c5650abe061497655cb8f5a43eaae4c3c52b8f1bfc27155c5919e236287dc1f521f5570e3d785c2ab8304f40b355bf8f5e16ea72ace550fc5502641a8310a1f7524429394089d8743ec76155bd87ee0fc483255bb9cea41a41fb9088ab7304640d055b78a1e3512adac35d03d156ce380833b0e5956c61e686988fb31f640b355af821a07a293cc701027a49e2ad6d27502d556ae0c58183094956a629387ad2b4b05ac93a8728ab3b053419555938a3a1b64397558d8a4a52daabfc1d709f94fa60eb92709cab20c418841c182e64fa4a2f41a39caa399416c8ea2834306840df81a282db1cbc47087eb02d305b40e08168aaef071c0ce4d659ada2e4c2878d64aaeb014c11545118a2214745b7508188ca0eea78ed0731e3a10fc84055739a2e198c68d54958f5a525207bc48d01ed206640c88c8aadf55245c98d570a3635b2ab5c18b06d9531602b92a6a63f014ca6252778e0249dc98f55579caa39faaa4d549171a14645ba55498a4e14846a855478db6523a766c7011bdd3b0e7738ecd1d85520e92e94829b8b3fa46e29012aa430984a8bc00d002a01d2a85c701027a4c4aa7ec04b00920cb2a7dc7ad03ea149c2e154d58016555aa62c319045552ce28a93baa94320d4a5a486390c6170aa4fd3470b85526e1e284e2a933007405954958a4655bc2e154858e021cb2a32d31d0b85493622f924ca8a755dc396544f8d3a1cb446d88c0a85f2284833c8c30d393c4e7899067088a3c3a789c44b087a3c4aa12c085016d5066a908126a827472c8fb843f1f1d503601980b6a80307e40d953e3809a0f7a157c0f9055d4f7600a8260a7af023413048018bba17641898801002e0b1a9d3c3972b194e8e28a950aa68b07d49a2539b8a1a526a9c9c1f327c54d2e0f7934a9c0b1c347024def8f4a37ba9c2c52529894dde3d39498a69307c4a59533b8f52513a98fc1f328494b2e3af9418a4d70ddc9d14d618a1a49aa344c6891ac14b0e077946481ef143407b4d5daa923572951c38729f54a062b894a0a4bb149ca42524782f24f72821c38127ad3f162bb937691ef16a447b4ecb870e4a8a474c7ad11d13aee38694d49c6f07f49c944298b2e10a271ac1f1280138762cb93a69c231d7498f489783fe225a707c0d125c9382e01d845b2709382630b83aa9c0b17c42f78679004e0f5427e4e0383f24e6a6ffc42701aa120a6fbc04d080249726f9c71528a537be28c92809bcb1c041874de38b2a4eda6edc1810ac517260fe85c88d9b1e6c3cb86cd0d0d126e3ab81810936165c2b14dd98c9e10da6ebc5970949374e30e83de9ba301440f44dcf9b9e145c2928a649b9f297c28d8ab29b9b372c6838d550a3e2e426e5cdcb19f2146c5a94dcb8a2e14945bc4dc99b923f141698f9e9b930bac16a90429b8b1324267900c9b8737246e18dc507e246b26e1cdc31d7d) (ReplayFast.packedGroup 6 0xe1ca72542b870e50aab5bd6b72b854f1e8b0904f046642da872d0e5047a08dc81250e5a12e08bc87250b5a2ae42d4119904ca1fb4f1c87e57018f5a16fab4dcf4521f209a48265027846e08f481350bda17a08cc82a50b9a172458c1199050acbb1a247b5969b1aa53dae7b5965ca2134f1c88456ff947229042468a2ea23f428c88f8f8aadfb03bcb57d3c72d5d474e8e9919907da46b28e9c3f307ce474a9b4d3690491436e84290db04664812886d0851ee609a488656fb900e1fa2b7cc3cd1be55bde47c90cf098a12ac80255b7ab6e3542b7acf5304d2441a861d187218608cc82d50c1a07240bc1368f14a06343048189058a17f44041348f4ea06308cc8be4f3d8096453a79cc57b0b0e352a79acf351e7240c41368f17096e3c7a79cc27304ce3ce425b8f3c9f533ea47d64f5d89763d727d4cfa9217e404c1199170ad9b3c141369016a07309cc1338f2104663cea79acf352071404e91084b920253cde13382731e6d3cd613382731e6942fe25b84cf217e08cc8004fa99f5a5b347d4823326524722b69d0bf22e35b4c7d250bf896e133c7ce5057a17e415c11991709f533e647d482331fd13d867998f1f04663e32794d069219a08cc8d64f0f9e523c3c1198f60adbf0804963557b8f5e55ecadf4e8f9d1e5b7c11f823121cd5bce0fa93708c3f187c11355b7ab6e2dd4b78c50316fd56de28d95b6a6e31ebc9b886a2ad7b1ebca1783caa78f5af413593c6ad7b5af478a50fda0a63d2413490fcaaaf07c408d9556ad7f5afc13882771cd13f467e890eb214608c47794fd19fa239f41198e929fa308fc7e855f383ea57cab77c6370c6a355ab76c4af0982487a7ffc4c7097e12b47ff5039a05a09b47874f2184e6099c7904e4184ce3902818d039205a12dc8184ee5899212c47724e8f9d1e39e41198eecadd73c6c1188f2eadc75b8cb74ce3d2dcf09b47344dad8c1e36b2b6ed0ad2dba09b4b7056e5808a4c92b71ce3f04d25b4271fce3f0466393ab70cf1b04723c12b6fd09d0472409ab6ed6dd21593e868488fa109764282b6ec231047e09a479756db87360e6420456d98956424ab6bc60721493f46814823921453f367e68fd7096e3f42987c0fb09724c3ab6ac3052d460bfa8afc6030bfa428a302c5ff0c0a182c8e3514f8c3e4a9a83ed08b087a41f28a5d14b099e12e48af514ba29e12ec8a5407f808a081c03f93249ccb5b5472c8e5d096e3992b6ad6d5099e12e477256d59d9212ec76056d38972424aa99c00f2a655b4674e82331d011b9e35886e6ad9f5b3c75a8e6f04663a1ab67d6cf20be08e480d56cf846208fc86356cda0d63e6425d9074ad97123408d8ff0ad9314748aa4cfb99f614245a656c79dae08fc84256c59dae421411890daad833a34b6056c3ad86455c11c90b49d1b5b0c7468e74ad8708d411d9020ad83455c85a82391d4d3a361178e8ca55f56ec95750ada15a08e411f9016a15b40dc11890acab7756ec11c823f204156ee844823121b9442eadd910b1d3556eeb6082672b755b06758917d07ee45aab5fce4104d638f2b5ec271205d447e134911ea3e739448f98e7ca3133e7c0ad904ea23344641339188ad7700bc26792ceacff1b2cb3f4e979d2e09ac73656b987065912b5bc7af2a8920a60f88828ad6715c468955ff867657fa692d6b31a495ab63d796acad6b210c410828aad672d742908d14a2133d54884826920c15ac65ef851b15d55abe7bc917f04da444a3cfc79f0943522c250401f8022007c05d56ad8cca4fbab55c24d05155aa6ae186312a89520e31886a49a0b3ffc25b8fe68a3b520c6828b4d16e614745c756a789fa33f2b52d5bf26df4dbc35056a3820a04c2b50c24d05115a7e188968b05115a763d793eea88b07b4a22569b9a8e143c5bb565dacba2dcab4cc0a7015a494ab4bc1d703c603d2b4ac39b0732101a500c797030628041b647f98ff21dc2b49c45310da2272b44c5012d115a4630687deab631874ad854658b0a0f2a9acc56925d1468e3d6850d28ca209a8d0cde5038e0d627acc6d90a3216049ac48a59eb24684452844d0892468a288c5111d8556b609f95ad291d4e662c79398a4fb1e94293927ca1ab43542fa568f879a13fa9dac59527695a361ea84fead17208441b5689a3c233f2b43c2eb1ff55a168ab871d22b55a0e8aa92090e3e4812b40c8cf0ed559fe08884a4acb30accb2c8368aaff55fc9384d05a9063414294852119e50ac635982b0905305c4414535f99fa4552524c58926bd28063cf81092b5d218e29e915487f7218c1fd49fb8a4e14a44fd494f94022924292894eab5307d4ad4567da26a0b4c846567ba0b2449c16d91809acb3594b3e967b171959f629385151abd59ee2868b7eacf3139c20456778c3a0f8ab3ac6c1058559ce068848280b3033c02c566180a659828e7ced7239e0fc490245118a22144c294851f1a8d14462888b770a0a2e02b11c5710b0633c2892ced723520fdc9024fcb85aa44927b1d1471f960b748914cfd99fa3d8a8f0d62b2c4539368f091a923f23934901566f820a59bab38c17302e23362b37d4c30bde0b0ab30c7970f3e1e44b30566d810602040f4566b807602cab34c00b001a0372b33c65104c159961539436acc702340f45661a5e608b2b2fc1a5017559762868b6eacb72bd408f8b1aacb30774194525d8016)) (q (ReplayFast.packedGroup 6 0x4ec41b2824516de1d745b882f5028615e40d9876b25421c74b9a8480861b52d4aa5830ca95f20cc41b88cf10420a34143878304961dc49d8857916e120fe380821b039603141888a65106e0a844618b750d065e7a1adc3770ea2093441f81c903960d6ca578310af9b084c5bc837d20b15e361099058aedb1ebca16566388c25db2a30c25d0112598aa04cb790e325024be685010f72350419787a5053a2c0c1508a65018a07ec2da8719068a2cac380821b107e2ce40bf830d106e20c441088d7051a0a1cba1872d0cf6092c5b2863728f64ec41b28b490f2a59fcafa978c861b05fc1868311054a04ec1b4836528fa1d7499854098f7235041978b790f4a0a7458182a114ca03140fd87192f9e0d1459587010436502459c883f86ee09343a88287103e207441a883f28c20c42a04c0c502fe50243ca947b06d2092c15282872d160c32a04c17f018a16d494b97d104964cc414381e9103e04eca0457d182fe0ae4062947b27620d943a595d9054a20941868b651072173c1e688a316e61474a5b57cf96f25f363788b152c1e084c1be9062af97149c71a8b78af93086c062868311324f7c07357c7868a5672be2c3490e161d1a9f2c33d00c607cc08c93e526955f0e29285c2af831ebcbdfd3ff2e55452e2a6849e9f9b452c7e641498bc617a41628148aea30cf41a18a9cac2f5d44b069616af7b59fca4b493b88064d3249cc93b1272009abddc43907325ed47b44f338f363cf419547cb9e5612dc79940a38f96028a8fac5df0bde284c5048a11142a283431986d90dda47d2b8ec46d2e3a11d2bc9d79305fd44be738912f05b23faab6bc5fd2dad5ee633286671ab15edebdb97b91a3e14245b057b98a0e14845ac57b796ae344428a8d18af6b17ac2ef866eaf6749fc8f2576f9be65314ace55af828a56bcb72c70b06510ad615a8324a9d7509c0d951a1a4ce2ed289bcbdf1a36162468a4fc3840e5b92420c0152edd20be4178fc9096e3f0a417c4cf097244da1abc60f29d50bce19a82a70ea21e9436d91a1105e239c179876d2f6621041358356af671b6c3a887a5054e0cd48d0870111ae1c9c41782f3106a08cc18657b18f721ab28d0c831107a4682bd7c76d0f061a7abd6c18103fa16540db57ab8aea2312bd4c70909ed1de63bc8777091a13842a388939126221a9c5c1f1271506262ca85c8830b06240c257a78f6a1d1abc6c53d0a6e0f34bc68486af4b046464257a38c1a19babd0c3491a815e7e319869eaf3b0d1496c579983164f542519798af37062cbccc75f06d15e5e30686acaf2b075c0d957938bc217c437655c5ab8a1c92bbec39d0c1a5df2b97c7910f1e5cba0c2c185004d5e460fc92c6a4ef0cec93b578f8902120c3cd978d83c613fa9e4c48109061e5c9e453d583164f523adc34b07191d5e3ab875b0be95e2e3459260af1303442435787807a496a23ec79b08fa13fabc2c011004604c2bc1cad925215e0614794c4aeff046c3fc577d8c9617d2bbdc6a90f415de634587b10d595dde3d897758e121cfabafc04d2ebd5dce00b8130aee3100c03b576f801a01babb6c087007202dabb5c4612ed3021c05b5767803a1292bb2c52d25915d8e01a9526911f223c42d57618102021c930575f87fe01d286ac39907624352b2ac7b7255931f6ae18c7d09c553feb2a94ff24c156f638587a0a4ef14a493b48fb83e6018c47d55b38a5256ca1dac091076939ce02b8e72a46b1c243a04f99a46a08b2738cf9905e20b6c7df43eb9ce256f41f5575d961e018c5474e738c4a0f7a738ce7b1ce20fa4739575b80d2019c52c4f999f320b7481f5619ac32583462d86db19ed5d660318ae8aeaf5d5c5198a550dbe26f2babd60d14621b6c4d8560d8db258320d1c06303451b0e36386c30f415d5638687a10d8e13faba9c4b320d5424625b9090aea3346c63486db1a31492e925835a955f2d140318aaeae9f1af435d87a0ae9b07bc1c0809b033d5d2e950875d0cae0daaba4c74f0aea1daaba3c12b025a035a9b5c0cb26d55d163c981db071937d66fa81e8ae871a1410d8898ae83228ca5b573f8f0a1cb2b9ec7070e0a17d2b9dc3c328f15ce63268d82ae6f1ed41a58d40ae6b0f0c27157338dfe145439657318e125cbe1e692a903c6121aae3c13f0a2a571ab8bc0db0d2e5c5c932572da6fa4a92a2bc1f328ad5cae3d794b6ae530f34a3c57278f5652dc44f88a111b6230c39287850d495c9619792d8ae47084c14057218e1213f22e3c7b30a66171ab8fc12d016206eab8ec64b086d5c6e31087a088e311c423697198c1e496a910c4b1099248826e2d01326523712b8bd1d9053147d68fa922d0a82488240dc81b0519520e3d59482ae2b15d4246921e904b16bc1c38685104a0a32a91c60d2a4619c2b89c39d073217ac2ef867108d5404e80991c8ae2317642f18670ae1f428c81b826f20bd5c360268072ae1707bc1c0809b03815c2601e83ba885f194c21757078c9219c2b54c7970f1a1ab2094c7ab2d5100b60168e2a82471ecc938400182520004091469d88261a043d386610af21d3c34e88c7108e21d42a49705839211e2b81c6350d4135862b58d60a2bf182c8af55d1867657429edc68527b558fe3d9963e85731d6415c559d8e2a5672a62c62529893aee0a38eba88531d6c2144495872e1252a94c20b2a514ebe3d293aea9cb) (q (ReplayFast.packedGroup 6 0x143c946c703027e4a349e741118dc6044493f53518f664d426afc51b1abd58ce0a394fea0e71afc25246058f361e443a3442d81aa10b22fcc60522be41cc2fc9070ac1f1ed4be240d381a6023c0f455fb8e121c541a655ef9fd612fc7f3550784c2097432a8368a9ff1c2427d54e588c2541aa44cfa305aa411224ec39b07a6051c27d849d0be910b62169260a683145409f928d2b8d44be345967680fb0eec03e83b890f319942c3937090c3570c44f88612911216e31a87af0a4a5cb23e0c1f72bf51b96968869e80034d0400046e38e2a57ba32dd12f20e9195e1e697888aa35ecc98244978ca6154421a40918122195c13040078d861292002c4d90c2e0e4c38e84ad0d62125c00380050756216c3df8859117622d4454865b0dc5125e35886170c02136438e849710f221dc3e088cd0dc951c630886f4a8db0b6c17682f11f7951aea3582d905d644b2a35cfdf05a63f22a15c5070e5950560b88379033d07062be81c0a813097406a94fe9933176c2f486f496ef06dca7981b296e316d4a0a4b65a8e21fba59cc6c5058d17061b487590de90ede06886a7079a5a5c203845b2ce503a614783b70b81038e07181c301d124fe1c2813d0ff51d6e0ee83688a930f2ca1e8548861b1d6c532830d15de026ca048b7329ca2dd464c8b770f6a07bc49f894116f21ea42c4946d16ca1a2c14e8b03018a51ac5ab86ad0cb219b4335970b11e65cf45b8929516712076409881ca8131d6c53294e516ea32645bb82031dee0c34577809b281202e4a1554098eb62994a728b7519322ddc1018ef71692019c1868aef053a2c0c06286f70f9e1fc4a04554b8a664b22a72c75b14ca0c34577809b19322ddc3da81ef16f2198c8218b7304064bac5a4853324e150c6a18845299331d6c532830d15de32645ba94e516e6410c5bc52ab818e4aaaa72cc9916ea1d6c532830d15de026ca7280b90c663ddaa72cc9916ea1eac3ad8a65061a2bbca6085690b262de45b886632e1532663ad8a65061a2bbc0f7809b29ca0a7458194030f9e21b43e692b5193202e43dc92c9298215a4aa58e4b1eee08fc78a554ba8562d5c2008f772a962d943458481255a104432c8452aa974dac1198f14a85729945a4807700ce392a64cc75b14ca0c34577809b03de32645b280c701ca0c34577875b14ca07bc3e787d30fe22284a04942b16e550263ad8a65061a2bbca6085690b2650245bc4c998eb629941868aef013607bca7294c1053a36842b48b7916062dc41c08c99280553963ad8a65061a2bbc04d81ef16e650ac45087d328060a74581542b8f5a5f2c2e14235846a08e4396540996e205ccba65359847e5baa7b5c7592c6520662b494c08eb70a6c3ad8b771032092c1868aef1606093459c82a127622dd45b887ab0d062de49ac83810cc6517c477863320cd2cae319905e8eb707fc3da875b16f250ac58a8213061a2bbc1bf81ff295e0cbc1a48b2b29ca502410d8f6aa9cb198c3d38b15061a2bbc1bf93591032092ca69945f16724ec45b854af8f6a4f760ff838c9ed7198c47688e711de201495a881504864dac140805b16ca0254963481985362c0c1508b750d062de43d3935927ba07fc1868aef0702198c0e78b39295e0e3496c87b516e62ddc0f886330d3e2064463821311462c54b8095f11ed552be1a28349162a2ddc10986331031052612e825f003a0522a42c3cd2ce5206613d88190d3d50ae1508b74a7bb4f745bc540985362c0a9acc30d15de16249ac87bb16e54f761508b750cc60c3457783810f4e2cac0ff829b1606086c3418289103a4ad440988bd04f61a7c1098633162a2ddc9b7c7b50eb54d662b4858927022dca70ec5d90bca1bd241fc227044a178c9ee483b86fa084c830481b86fa4e42186c30d16ee5cdc5bc8b150ec70df4bc6475d8f6a3502186cb7903f60c3459c83770eba0a6c532829d16ea198c3b18d4125b21e345b993910b0a15bc2b48b5716e2060470e81b916ca0254a19475d861a2ce45818b79107e1d7459583451a821ee49358b748ebb0c3459c8b03049a2de43a887a50e02206c6a092d90f722dcc5ba85a904365392186c83f16f21e940fd817f0ec6350496c878d0f722dcca3d963916ea16a41258b2b0e0220ec581830d0eba2d5c53294cb0b2e086c5b8874f29c920ee5bc883f0ec635043dc8b750cc61e34b1c8b2b247a0a94a3d81fb2e8a0a44a3e83390c6604ec3508de5107623223b1c83f068a2cac3b1829d10351e2e9b792cc8ec720fc5ba863316f2198c1a28b2b0e020cbc3d2838b10360a6c53286a11182231c46188db11461c9ca4285010e020e143d2871926a22dcc7b5851d0b524b34b94876316ca1a043c5483f96f22c541be960f0e321bc4419c21320c50bce1b982f290370cbc5bc87a5061a2d5c581881b16ea0a84a04943b14ca2dbc7b58b73043652d4ba0883890370cbc5bc87a51606198c341821b0c6620fc40d869e8ebb1a0c33180c503ee49ac97f93ff07962ce404a935886b71ed4bd0430d96f2199c58181fb061a4b641c68b730f461ed43dc858516ee2dd434186332d7a5a940e185011ed650acbb78b2a861b2de43338439160607ec19797cd162a0d14b9b8b2b16ee086c38087a506b62ce40bf883f061a20e44198837295e2234467880710424dac765828d050e2d945ba87830cf6092c133940928f6) (ReplayFast.packedGroup 6 0x18c19e83491cd9403678686732602018c109837d1cdd3c36339848907360e7c4ac89af1346525c4d993011e1a0d6c54e4f0d80c607cc1cc839b0a2a0d0cae48409135102ce0598510926704fc28793ea81670a7405947cf928e4f5449940b38bbe17ac33886730136063c0108013016607bc2b48489073a0e7c7868a1f14a6031c07287cf0fe25d34a0a817313ce4f545204f0d8ce6026c0f7856909123c348068a2313de031c0b8837526c5403604d81ef0f4e198c47997eb13bd3c361cf839d27aa19cc04d81ef09120e6478683811446291406380e50f9a21c49d9841308de2852786c67301364424786828f1e4e08c49808e3e9edb4d64b70491793a2525c51b4911a92e2712339c4890042004c48b867312420a7449189110166177c2f58399073a19c46e2846f122937161ce97ba92231a042ef80210bd60e64009839d0b32165448a8677016e249c48f86611e264b4c20982731ed919ce339829d124519ce339890703e215a43d783cb113a1fc480689111b8a0e044934dc5873e0e749ea891f02e607c42b48dc4a01b07c42b4817106ea37160ce891b02362412486c66329a520ee0ea838c8ce7122448b85af0ad20e741cf8673121e0e1441d89250f5a1c0414e89230d02243444d88ad0e960fbc48f874f124d2436a7d890490770a74b9b890d124e248c379c5df0bd619c4331883a8ce719cc1ad89248ce70e6c1cf9497123a122448b850d053a249c49186810cc655ea288c511053a122448b89230d0219cc6e285c712421bcc280890503ea5a7433189268de71bcc487960f1b891bce49186731b8a171c49087af0de63b3e98096948de7171c490850112362414379813d066e57cc767811d2e6e2432767c905120e41ec48d4dc5924a248c31989230912245c6e294c11241371648d89250f561a0428c86f32a8a16ea339c673124a246c49189130c620e641cf91fd235a12c490546739226248c2448917073619cc6c5852f123a4c0448283c500d218d476746739236244c49086730de7160c2b589072e82247a339c399073646ac8e883e924151446288867287d70e641cd89b907d627fa344c68914961ebc52746898f561eb452343eb84260faa288c6f3053a5d040c7801b0bce0e6c1cf8d4113624b643da8dc50456525c2f785df0dda0e641cd93010a6e1a242058511201a28142ba89f89b8b063c4d885ef0bbe1bb4ba093012fe51bce37983490be65fd2379c18f136217bc012801b0bbe0e642f38013073e5fd41158345260204d43798e6525de08fc6e257f5a6024ababf9c5df0bd619c4bfa97f3148a15ac52657f5afea5fde3318fd0afeb2904523856f1d1d542e52989ef1446291452a895313b61a043d5838302f216bc063875503e6542a339c021002602cc33957f387320e7c980895300c63bc28d1ca47149e468c51c57f192ba525c4b74673873a0e642368672afdf0d2c96c4e419c86390471e4e3b8f56259631988fa914b1a04b4e4673914a177c2f5829d0ce522961cc839d08e622944b280250036008400993011272018c0988e3aafdb104c4da57eb818e1a04a0b57e9afd2163c2c48a28afd325b42c089729cb325b472c8960a76f4edc05a57e78a625f96384962aafc7177c2f586770d595f8645087d328695f7ea1d80210732004c1ce80b308d95f6e2ca97408253148c09457cf8e1214bcb1548b98c6622e288dc5972e81441633086a289131a5c1cd839d01b6122281ac1dd03ae06da806c399073e3b12770d21b09724032762d217237612dc9134e5d9cba463c882826b20b9397672e9035213d397e1cc839f242e46ec25c90069cbb099c13a911a9cb324a41f2801b0732004c483807100ca397472c8ec50972397a72cc4b50962396272ec399073e397477084cb1d815d060c0944aa97b162c2b98a44936325b44d88a29276e52f4be78399073a11b4bda49b1a97a26c40c08a272e82246c1cc839d08da28242b6809f1ee95f3e1cc839d08e622945045741a97a0e641ce82a108da177c2f58399073a5d0450454bda98228a404a89b102fe27841cd839d2fb6246ca5e829d131e0934be78a172fbb1a2c24057cfa86a4f7c14554bd9362077cbed891b2f9e530451481f7012a0604513839907360e7451787af0906285ca5e8681141211ac32c92feafb7530451489b10302289c2ef85eb054202bc5178a090ce619942b6920caf9f0e6c1ce80c5018e5f3a4d8c9b1298228a2be6d43b2e2526c6be689b112825f5c0fa97d92e6e5f14518811306861eb4a4f57d78a4e143cbeb8a310e122892becc39b073e04f409f97d0afaf1404287962b1449498e06d9262afab0dac1b2878d1b7a3502be9c2b32dc95f464e4949714495f3e50b9263131d5f361648025002604d4be256358e9e3f143d286d9112258d2be5c17b025606dabbbc5312eed5f160fd81b69e3b07d493e94a92ba13c4e7898f1caf67163c5f257a1a2b6423416f9180af3f1e842ab8006af1b5e34294852316355e3662f8527161d5d163758744ae8319cc452538b82e2161c1ba80a127155cd68d893bf9ff612e490043fb8a4618dc1fd4e718b1207c49df465b811e10da100ce710cb5048e1008122ae5b191c32487a0add7149c09e833b29255af635f86f4ab6b0c7cada5677abd62bdc08f8b1cac731bac3094551a4ca15422e4c1b10b91540e2ed9502a79f))))) (q (q (q (ReplayFast.packedGroup 6 0x280c812852d147612345218de30dda587e0988ffa8383070452a4f7b896e3dea0e0c1c11426293c51885ef0bbe0e641cf86610dda5ed490a91af096e47fa0e0d7cd0872587c52a83812f9a29542c98a432dee10e4b0f8a4f0bbe17ac1cc839d0ce2198c2378095038207b44a857cdae2617bc2ef86ed1426293c5188399073e2954bda858b0cc2470e90e91c3096e48baa4fc1f5293d261e1c18387130d5f263418681125a122449e55b986f656e2be0c1ed03e6241ab40c39b073e1bfcb4057bb83ee5f029b1c39d073e22b4a6b874f26c55db603a8dc2928717bc2ef85eb0bce0e6c1cf86ff0e02250ca4b8930acaf07d4b2b535583ee4d52b82c7b91a81245e1cd839f0dfe1c0448b487590ea211c209970527555bde3d387a5149d5b862d685ab14695a56a6797128f9f0e741cf87ce840310e42ef85eb07320e7433b8200a65b0de499649c787360e7c4e3949714313c4e1cd839f027e04f478948278f5a28941cd839f0e52209cb40c7011e2558be1cd839f1306525c4c855f387360e7c37f87012fe154c63429530ab9328d4a4b89ceaa935a0444e492185422482aa2c3312c954fa6bb688c6932b0e1c0598994a6c728fc9ea89e29d9f1a043418a1d09122652512ca252a923b3c5125055818e03149b14ecf9d9e415449b850512814156284851313e93b3eaf995c90a023b3a812c399073653349f44a25944a1404bf290552a8a58bc81289fd0a4e280ab17c3990736101449b55458a025f94aa285250a52292aaa2c5012fca252c2918950944b551451b8a250a0217bc2ef85eb0bce250c290851f147627dc767d63f1d9d551651285ef0bbe17ac2f39544ac57018cbe4561f92f2166450955f38a2a141c4a055c9946214244a85549aa9228a4beb8940aa93140c284894aaa8b146c4a153e9a602101a87fc0250036008400989290b3224e282ac5012c561e3c1cd839f27d213e2424c41310913d2e82a90ff04d23d2aaa1c2a12c3d397e0f087a08b970e641cf85cb1cbe12d426591b29fdf0bec09a45cb87320e741cf8fe51fde3ff480385410962172aa69cec300360e64009839b2a85519e059898ea87b05fc1b2541dafc25caa337c1a30cdd506e004886b0841172e1ce839f144e512cba0855f146607543c685cb2fd13e161cc839d1f0a46fa805c2ed05d6402a9d9d2c90b3d40961cc839b08093b0e1cc839b1d8640923adc2b3064e0c943ca875aa04b40942f996c4a04b4ecc8128ee7047a39da812d025068a3aa29d9d025068a455411d8241212d40969d9941b01664cbc8128239212d506e73b93b3ad2a084c4d44f859f0a10fc8f653658d061a049b1c98b0912281a8f4c6830d022884244899ca33f0e641ce839f233e12dc8f451d1afb602d28d1c399073e433c8df9171a01612e490c4f1393b6525c51e4f0d870a0e1c4c149b987360e74b3949af8a025bda072c1f701c925860fb88b9a8ce0f2a377c6771ed1073e1bb81ce8ce71664be645118b1207c43d485031f8a50f42df4201ac5e3da20d1c39b073a5f72059c29b0912144433980b30dde22e414e8201034626bc4dc8961118e26e44d786811b3226f24b0c0c70ad2228c43a92cd276626dc2cc85952fda26b20d1c5ef0bbe00841cc8013073a068c2cc86f52f6a02dc1098f131422285450486630dc2429a0d1c3070bde009416186730ad217bc2ef86f50026009498091d1026a068a100c5ef060e009445c82c312b2084c4ac85ef004a177c1cc8013073e25ec4b681370dea1b848b8820091730a7418386730ad2122478681f32346259c4bd89770f4e4c04031896111720d2c4bc51a38ce60c1c244801b0bce5cdc980822b2346177c2f5867103e6018c7e8866314461e8c52a51a380360c1c2f3822b0bbe17ac338813d03e6294c5278063066e3f44b6787010f4a199c3b38a112b4a1664aa44f0d929a254c00d85df0bd6179c338930104565fda3d1c7ab11711bce06394388ddf02cc28886730ad21bbc379839b073e3c34a4b834526020a748d1897714725cdc6a08063027e293c96c87a30a2a0d0c9f58a46a34712248d1936312ce2864b9b896514414d8e8d18960a5a7198cb4e4961818e07cc03180e712c21f4c45083caa3471e8c3d38d4112f525860638681283a22e44b0973725b2292a4b0c399073625cc4b089790a66102a786c1f3091225744e389db2e6e275c3d2806311720a744ea48b9818e1a0431993648de7144405986ef12620d1405985110ce615a424486f312ce25ec14e89770d02366446388a3259a4b644b946f3868a14442ef80210bd65cdc6a0829d0f1e1e34338965904c61bcc2f785df07320e7c88486ed1e6a0c32379c5ef0bbe06c437683048ddf3c3437986ef117120ce18d822a8ddf17bc2ef89310692254c49789510dde0df436d8832917319cc2b484890bbe17ac14e86711a824b643da88b907360e7c52989b9148e293c4ea81f70db60cfca4b91a2917317bc2ef86ef1172198c969837d135e26dc340935983ee4dc245cca23149a22e452a52d38cc64e448309197228a0b9c4db51d192a624bc4a6881b12951bce4ac829d12ee1bcc4bd500d92520d6c4984f0d8ce617bc2ef8f0d201a1c6437791d12602018c36d837d1d7147461a081f309120e6c1cf8a2313b6031ca4b8a3d027e1454031941b02d540367868673260240344ed8a550426) (ReplayFast.packedGroup 6 0x16b41a981c12d020e0c51297db06e2293451187ad0ef11d562b497412979157e0c6897b14661d5452697db11662854a5e818d12f61d5452697db148a07041c18a3306a6276c2af8a231166285420981fd2d0228941cc839d248e22544448925147a232c52995f527ea2812465c3830f56284a459c1c1070628cc0c6897b06a6276c3aa8a4d2fb629142af834f0b3250ecb4a950b124d157e2d59681144a0e6c1ce839f0912068c4d08a530abe1eac458888d124a5e3c51e4755831a25ec1a981c12d0228cc1c1839b073a16a43d688b3148a15ac1aa889b115a19ec3aa8481144522ce0e087ad0b5206344bd83532d020e0c512974106e215a451187798b76226c45687558d0a44121b8c18d12f60e741cf83ef0f2e0e6c240435591ee07d44a94353873a0e7c3a5875507de29120c6c5ef0bbe1bb41a781c1144a009400d80210bd60e642f3839f02e2292c5198a55031a29343d681f10b7e226c44e87f10ef202cc13289a106e20b1c4ed822d06a60674089961a86a70e641cf835506a643bc87984b721e10dc652580b3134207040c68a4d03e228943d68a3314aa16fc44d87790e960e741cf8755148a159c0ef81d5113a1fc41b889bd256a0d144598355071a48e41458a229167292c0e08a33031a29340b8932312a51de63d685a92d020e0c45691050abf1a143418a230346294a0c6c1c10706262c5258a3314aa05c40c7834f144a0094010839b073e16c42af88b30efa1eac52980b30346280c4d082031446164c065818d148a1de451e949713b6254c19d8f1303da046c3ec4779944a006c01087790276550a2afc39d073e1d2c3aa8a450b26157a459c1c10706262c5258a3314aa5a041cd839d073e232c5118489034636844d08a532f1e5b845228683116628f2465c1c11316292c5198a552d023dec5298a030b262914465910581662682465c5af02e20e0c1cd839f0d0a032c46588b1108e231451e949713b6254c0f6893e9ef716bc0e083831316292c5198a552d0228941cd839f0d02232c45887ed108e3dec49396950b2629144628a3d292e276c4a9833b1e264f4a7bdc5af0382292cb4083830d0205c40f780c726263c4c4a94a55873a0e7c2b485770b06291452a8a4c9497063c1ce839f149615a4bf4857d0b1e289c52ad44b0abe07543c685cc9497292c52a89409eb728941cd839d073e49cc5148da12f1e1204b70867b26253c862d7953094ab292ca3397d903da05c49fe88450fee4a8cba68a171372246a525c3790382063c2f785df0dda00941cc8013073e1b6409891829317262c3a88a4b1429262e4c58a4f949e16442c68a32949f28542c78a08931707045258a1514121e941bc86d90ede239c41e80b327fa262a525c18f040125fe4bf821b134522ce45988c494931eac3189276905707041cd839f1055290e1cd839d0cf61a04240896694633d6c7bd8f7094431eac1cd839f26ca22c437f8701122324445054a138d0259124f5c79b09fd25e651282a1123e25e44ebc0b31325267679096cc92f307dc3e0809f2881249624695ec90571bfc38097d08d470e6c1cf86ff0e0257220e0ca55144a070452586a3142620ac5278a310afe56fc45088c323d21a24882482b854224940e08a4b0d46284c518857f144a07dc2de88a10fa6027ca01899d091250d4510465f873a0e7c2b3865f0abd1a8e4bc88a1118620ac52791e903821a24351866314a925e60e08a4b146225e4521856b10561a2451285ba92f3275c88d897893af07045258a55073e0e749ea89eb10561a24512839913ad20ae0e08a4b144a0e641ce839f10564f544f58a550f52469c2cb897913af07c41bc817114924d2432c89d6a34f0704525882b14aa1ea41cf839d27aa27ac51283992e8225e40f883792b222922415c1a30382292c5188a2500420e641ce8a430ad620ac52a87a90e9e02ccb8e846b0cb251d48d388f11146395ca5b8979015e24928d3c1c114961ea451887710ed60e041bb960d12f227ac51dc1fb02fe5f524ebc09508dd20ae0e08a31148628942f785df073e1bb452a859f054220ac51d848d0a6e47e24a8c399073e469c267920090570e6c1cf949713ae1d3c0e08a4b146215ac51289251056227c44d87e7112253342a381c712a2468c90081c114621b54370853d07320e7c1f28ff12d76469a4a8c1c1149624940fb8a25022625449858164a99b068c51081c1149620ac44e88cf114e07dc063874f0f5228c42b585a907320e74a6681b108de19643b584b7233a25442a2893ea99b28c41cc94cd097612e48d854cd94620e649cc41c18bde177c37681c09407533cbef41c18382280c509943b12f228c40128399002625449dcc1310236378c9cccfe123a312dc7fd4de3873e3fc2501c1c103462884518839d073e378ca6691d10746280c2968a3b27325f6c5218413091a477a9ccc1c1146247441d18a0312a225e40f68de3299e10e41ce839f14aa168c9ea89eb06f205c49cc51d1a3a2290cbed8200a73307040d18a21053e26740658387299a16bc518852d12a228ec9dc9398a3a307040d18a2107320e74209919c9bc707040d18a2108720084009839d073e5bdc6f191df082610fc52191d11ee15bde0e081a31442249421c80210732004c1ce919d0826290cbed8979016a02747ad4de3838228c42f780250bbe004c1d184b70972)) (q (ReplayFast.packedGroup 6 0x29146e281b106a6288cb3980b686a70e741cf841323ce3fb425d91de831b04dc21c85ef0bbe1bb4bda82f30cca0632179c439149e162c3aa897a831b0e641cf91c2826f28cc1cf839d00fe27849ea8a27105610e40e080210732004c3d28667026e0a841b880b71ed104de517874f0b5602cc4c78387074901fe1a981370cce04dc1a9807f031a0bcc41581c10f4a25b4bed8a270af21d441d393c31122239c1bb945e874f25b4bed8a270b561d441c18413142e12240d1898f145e0e96341941e85e701fc0c6896d026e10e40e083530f4a17bc2ef86ed14520bccbab80b3131e26c42cd865f0f1a35041a289411392086c87d42f3945210e41cc82f30cce0dc48e542f388721d4451282010cce0e741b891f68403161421e95492c3901fe09b83530bde177c376834f0382009400d80210bd60e3c1cc85e707360e741cf86d90b160bcc16380b304ca08b403f81c106a604dc179820101660d3c01285ef058e1b6421c85df0dda16941d3843907320e741b883a503620c0a1d3c13705e60d4c0e086d90bde177c37685c4874b504c7b791a5088a3d921b8c5df0bd619da100c1c106a604dc17982012fb60d3c01285ef058e162c36c85df0dda006c01085eb071e0e642f3839b073a0e7c1b884d50166099411685c500ff47c490f91c523b644e488e90e90d6e03f41d283a70c36191403f45c58872177c2f58399073a1bbc00d85e7045a00941cc839f29c6460c7d6837312fd0dc636c83990dfe1c041b844d5869e00942f782c70b161b643d28751144a0e641ce87bb1a820cbcb1888e111b2220c467876b0cb23da418181130362135421e91f085e704dc1a9858b03821b642f785df0dda00941cc8013073e0bcc2e2974102624c422e2c66f05e60e6c1cf9497026e0d4c0e086d908721e943a8818d0bde177c3768383144a008400986a32fb625bc2d68779115a171405d8f848b8b19ec21c85c514865f8c4bb46a387360e7ca4b813706a6070436c84390bde177c37685a50a6e28947c281b1234519be179835303821b640c695f32fb6246c48b42f3860e04dc1a981c10db217bc2ef86ed07320bcc37f83718d4646c41ce91e70872177c2f58413087a271c337921485e704dc1a9858b03821b6421c85ef0bbe1bb42f58399073a0bcc8f891c5087a19dc91742f387360e7ca4b835303821b6409b84390f4a17bc2ef86ed144a0e642d1859b06e237140d891a3230617141b98d41068a26cc17989b486e35b843d287510706068c1b88a1b146a1de4456868513ad1de636c87a5144a235cb92948e86e3162c36c87a507060bcc50c96450d0a02cc4c842f38b161d441cc839d073e1234bd591b923d6224421e88e70ed504de0e083530f4a1d442f785df0dda0e0c512839b073e0dc409b97db0ef2282450686d90b5615d4179949714161bfcb8a848d2f56486444888470b8a239c51088b10ed6284433d86590d590bce3bc8a0906a60dc409b97db0bde17ac1a78761031a177c37681c1073a0e7c4e288af122a0bcca6791f485e72894bed8a0d138a1c044498a0b115e245417989ad069e00942f782c70b561e943a88383073a43fc19d963111ae22b433d9365090a232c50848afafb628340bc85750b561b643d28a2507320e7c82a88af262243fc38081f3067624fc4719630915f2894012801b0042004c089893903e657fa3bcc3710ce604de012801302620634059895712da17bc2ef86ed00360e642f3839f026e2574116961a826f063449485ef0bbe1bb44b6813703820e641cf834506863f3209bc353038206344b686d90bde177c37680250732004c1cf813712b20dcc8c1437186e206340e0835312e625b436c97e90f4a1d443bc83771eb21dbc0df924a8ef30634059824d12ad0dc61a987792e820dc45148a3f0aea22ba1b8c779031a26c4ba081c106a617bc2ef86ed069e009401085eb0db216041b880b3058e099489c911d06a246423bcc77906a6070450486d9141e009400d802100264cec49c47798ad207041a987a50ea20e0c5128779105628a42d488b28ef315a42cb81c106a61de4457491ba676250a3bcc5690ea20ddc36c87a5144a1dbc3bc88f0919716d4512801b004202cc3dc82a10f424c0406e8ec3060613b491b48af86a6070436c83710ea217bc2ef86ed07060e6c48b8a3f13a216ac0bc88cb2756246c52381a3143a22bc23b91d4915f1e943a88383144a22bc46d9631065e5c1248dc9170f4a289476788af11b658c419d894a91971b643d287511122239c1bb876e9127249444997aa86e307041a987a50ea20e0c512839b073e525cb708371105628a4459c55f142e1de445888958d0a519a3bcc8a30b75157e51284891372068c4c7891b145e5cac341934e86e30e6c1cf94972dc207041a987a50ea217bc2ef86ed07060e7436c8371146e245c51f97ab091a211c8f591d7116211dc7678a1d0346291a1b8c35303821b641cd839f292e0c1c3d2875106e228d40bc83770ede239c059883d27e658ba1b8d6e106a607041bb8d610dfe1b643d287511eb21dbc0fb88e7123e02cca6b89b913261a1450d4353831a07041cd839f146625ec2af9497147a0d4c50a8673149a358488d8a4486a70e6c1cf855f292e28f40c6897b038228cc3aa8353148a23142468895111252c44a94353946606344bd875507360e7c2af9497147a) (q (ReplayFast.packedGroup 6 0x3dc1d282f3028202fc2c7867312e1050607b82f3017e070436c820081ef050405f81c10db21e940d185af0bde177c376802107360e7c3a7974901ee05dc71888e708ee22b437f8701122207042f785df0dda02fc36c8575241e07042f785df0dda02fc36c82f3004a0e64009839f03190bce0a080bf03821b643d28137034616bc2f785df0dda01fc1cd839d073e278c4ca891727aa28fcba491d511ce4d8c23b91e6840f0e741cf93d52fb6257a100c3a5017e17bc2ef86ed004a0e64009839f241e06368d892010b3212e409891d082ef0e6c8ea4141817e070436c87a5026e068c2d785ef0bbe1bb4512839b073a05040bb8995122e27444a5833b2c62235c8f391d508ee4d8a0bbc0bf03821b640a0801b0bce02cc11692d90bde177c37680f70c7a02fc03f80250732004c1cd839f2362475490092c521c212e4103861b1ff604d417a82c9274e44d20a0c14107360e7ca4b820082830e6c1cf9497017e070436c81370bde177c376807f073a278c51b93d52c0628fa09bc0b302ee28940e080bf031a160409b889d119e227c46d81410f5a16e42f785df0dda0e3c1799630871f05dc51281c1017e06342c08137113a233c44f88db02821eb42dc85ef0bbe1bb41798725265e0dc611b90e085e70e6c1cf94970f021dbc3b5853706e105de51281c1017e06342c08137113e236c03f817705e627020bbca25038202fc0c68581026e227c46d817705e71c0419c963082ef0e7c1ce93d5139e02cc2f785df0dda05040e087ad031a02fc5128581026e227446797490e9e226c438889f1102228c45381a30b5e006c1c785e707360e7c786822d13061a14065941127b622c420f841d0df21bfc37d86fd139613fc498813b03ea1fec2a2817709a2134c8718603005e3f0a0c6c1410382289405f839f073a01fc4f793d5148a15ac09b889f11b6209c2f785df0dda0e6c19c89db292e580c51e414183821eb42dc81a30b5e02fc03f8a2507320e6c1ce839f0db21b7c36e86d32eae27bcb4093d5148a15ac09b889f114622240c6841d0282276c1c28925147a0bcc25b8543233211dc45842f3873e0e7403f89ef27aa008450a80bf0bde177c37681c123f62544179859e82830e7c1ce89ef27aa2914512838f0736525c1598a3d091a47342709131078e0504a9443a5804201fc1ce839f13ba4f545064371944a09d484d4355891a13840e3936083470d5405f85ef0bbe1bb403f81c1144a0e641ce839f06e2068c8d89201241212c425c920f27320e943d283a713be28749ea81371436167c44e81b1119e11bc32c9748874f0e6c1ce839f2f1e14da1d2c39b073a0e7c4f78a2327aa5e3c522848d1479068e1aa80bf0382289436c8a23149a12244dc81a31342249cbdd8a5286e302fc2f785df0dda008403f81c1073a0e7c4ee8a15141e4f5436c85810b36483a1aac0bf004207041cd839d073e0804bc78355140e50ec2cc8370840302fc010807f03820094009839d073e080436c89ef142a28f44a993d50ce6291409896cb12f5080605f85ef0bbe1bb401080250732004c1cf91b1240212e42589399241e04c41008599247d02fe010807f03820e741cf8a091056278451993d50f4a289c2d5874f074e0e9450b855f017e28a21d2ca33073e0e7403f89e127aa289c2d580211412135405fc0bf074913565148a25038228cc1cf839d00fe27849ea8a270ade04dc2d587a511361d3c41583a7112a22b21d3c38728cd0e96339896c817f0e7c1ce807f13c24f5451381730afa1d3c0e087a51056008450489412fb207b405f8a1728ce0e1ca9840bf83da5f641cd839d0912120c4c780bf070e3d6a1b8c0212e26281a100c02100fe0e741cf820086ab0e6c1ce839f09ae5e3c4e38a2312ce594449e42f387360e7ca4b89db144a1664526895306aa07d4789833b268d08062cb93d513b904de3d685ba8043008409b85ef0bbe0e740c686ed23cd06361cc839d073e467425b91de81ef0e748f34021826e01fc0e085ef004a177c1cc8013073a0e7c07b802127aa5f6c37689ef0db246c490084b92c3d008607b818d034604dc21c81c10bde177c37682010db20bcc010801306e2533c9db437187320e7c2d181b12e690bce1cc83a506e108065228413144503de09b82f3038201fc1cf839d01ee4f544f187ad144a04dc21c85ef0bbe0e64376865f13de1d2c36c8201236103de0c6807f034603dc49e84130f9d03de0e0818d0346135409b83a70b8a104c07b89c68b8b07044bc818c89ab28fc2098a1c874f07043808a250f5a16eca4690fb113e236c11a418d826e01fc0e0839d073e06344f393d514820e9c3448a4709aa5bfc2b98a2507320e6c1ce839f2f1e287c209919d0b764c741cd839f292e27543808a25129a04f419d96150e5113560e08137031a17142f785df0dda13522e2c6d914a513561cf9200874f0e7c1ce807f031a279c9ea8137038217bc2ef83a72dfe1bb452986d924010e9e0c684d5074e287a26ac18d073e0e7403f89e727aa290409b8a250bde177c20984d52dfe17148cf86ed23d917162098399073a14b49fa89fe89ab0e7c1ce91de874f0e6c1ce839f2f1d0e9621f91b086e30e641cf8a30831b04dc21c81c10bde177c37697b5031a1b641a9c661242906362f785df0dda063409b843900fe0084009839b073a0e7c4f793d50b46) (ReplayFast.packedGroup 6 0xdfc09784890dea0844a359062891300449374477a196418c1188eb8825f25544be837f0422008c008892b025e0464a368f9680e7062c039441f8d220a6220ec1f50a36170a1f5c7750eee1dca1f4c52723350f1e1a28d40878b0934341937b0d3d0eae3ca878f10760da21d2c3c510e2221423d878529350e7e08d811d174d0e6e0098ad10156509a1ccc36906ca0e3e32a959e86db5ccc3f095c686672c743318b2085e71cc439b87a0859b341c5ea857d1a010a7e3cd87910e7d08063838626824300bc07d8121075907ae86788f9135e45c20e1c4c3095a46d20e0c4bf097a12a48dc40b38aee163c2c18d6880ff3d3c8bd81931fb101ce108820f0ebe0db2012c5890ee100862d2856080372b440d9401380360eac009401b8026070c012802100360d2c03489a8803702cc99796c30027006c00980b3265e01cc03f80752d8101fe059932f038607ac0e0829e80e7070c0f580730f5e009403f8021144a0d2c1a495d7134507ae1668025004207ac29989b706960804166802103d614cc0e08a370b5a28a40398ecf132a070c34d807f144a177c2f5839907360e7c3388a4d0f4e198c8ae9153229a136c25c93630fc605a2100c3ab03d70b34012802100360e642f3839f03d626a44fe85b10f6627d41998201047208fc179873b068e08ac80e9023096e40aa179c07f20990806009801b00ea177c039869b00fe008410096c10be64cbc14b828f2b7a5c1c1794201804a08044d44333804a26a403f915704030d2c01041c3859a008400d839900260e6c0e1894b0a6601d41c741c3804a24bc03997c900422894b9b892912a607c496940718c0e0eb2012c073144a01c4012894b0f5e08040f88929038616ec2b49741128e15ac4a041c380e200944a5820103e2070c0108073016624b444d92b51d964032100c02500e601c44a58a250f5e5f249f7866312a500960398a25016600940fa95c31142230c3d78201027a04fcb1788f51e250806512807f27d64cbcadd402580e208041648025002604d41e3429f80e601fc0108a250f5e575c9f5813b027e272c1a480f684032894109908480e3008451280710a6658fc9808ec280e3006c00983a5053e01c40098025059204d41008937066627d214fc013074a006c1f4829e874b0084512801b00263b0c0918070853f0b24010802500261eccbe78533270227dc49b89f5026a0a7c08e83a513f10f1e5148333823a01fc0108399073e3fc47e7873b27310a7e29a82c900e61a6c2f780250bbe004c2c98135126e27d450286f52f6a27c408e8661202904de11592ae80e70f1c14f813700fe28941998073038202cc1f582a1121e247448589050286086cb2443eb92420084299902480e70ccc1e3829f026e01ca1f4c075040101ce03982a1122501ce059801b0bce08ac1cc801307360a8448780731216086c7458e9107d23a22199c41d0036004c03a833300420d2c1f5441d878e248c09b89d5053e01fc0108a25038258fc51c894d148e1c0c0a194930fc620c420e8310878f037c98083c6883b086c0598998878f5b6c06f801b026e004c03983c70402270a1e3c0130036037c039829f026e179c11583c72d822894009801b01be01cc76185e7045600842f780250e7602cc4c4834b04360b0c4d48e951cce0b6c74143c78026006c06f807304010a7e02d96db053d0eae02d96da873b52a4a5a4309a71216f214fc309003604dc2f3822b07360e744ff893713860a7c02e898904360eac86b823f203d0eae09b89c313fe0a7c4c4821b0736383c4f983c721ba17f41d543c7873243321d5c21b00fe008438c86170c7222d49b587bf103e52841d5439d80b60802184c39d061224da1d3c7b10e7d0e962468de2826f00841a48136873b01a40318912871f370c49b4333929a01fc00d801313fe01d40348ea68613019c48242f39d2e3aba166ca2529a5081e381892480ff01fc1f281eb80360e64009839b2ed901fe0f5807f126e0e641cd9301081107ae19781ea80ff0cbc0f5807e84030e641cd8dc283d752bc010407fa60201fa0e0d7e7004101fe5128ec3065e01fc09bc0210f6a02cc09b418d83ae0e3203fc32f004202cc3ae807f130e06340108531144a5f0419b89c11396243c4e4898312ba16b409f8063018a05c408d95828347031c70b418d81664cbc00d801300e23a320bbd6bf23e5050610c828c826f0e340eb932f01ed01fe19780b300421ed46a0807f071a075c19b932f139203de385832a817f1ea42df407f865e00843da80b3073e0e749ea802500360e642f38013026203dc96c838d017e167c0eb807f02363f9c77097d3045a08dc7d7407f944a00940098131073e0e749ea92d90b3e172c01087b5071a07fc0f580b312f6255c4b8897300fe241caf08531113e226c4b78889256a123409f84e10f0a1c0c44c895d04321d6a07bc32f073e0e749ea839b01ee525c19e89bd12b226d44d9851125b226da07bc5ef0bbe1bd40128013026202cc00d83990bce0e7c161822d1f5a03dc199830912b220bc08d8fbe81ef17bc01282c30bbe1bd4009813113b625744d186e102363f241668fa4817f02fc2b5858312e102fe4b98577147d01fe012801302623962010c07f004225ec05f85ef0bbe1bb4012839900264ee44a94021826e01fc52680210ce6285203fc0bf00fe0bcc0a0858f040e)))) (q (q (ReplayFast.packedGroup 6 0x34e431481f7018e1dfc3cc85a70b851e663d697371ad51dfe3cc81e10b66326c1b7877f19b505e60f0856903b606e40db843b016215046ae8dfd29961e6449e856f159605e4645836f19aa1dfeaa7836882f316dc69a80c703ee1e4c0bc8d408b4f22843e980e482f307845bc813f257a076c0db81130f32169c1978dbd089a0da43bf8cd502f21f6249ec7990f2607842d98d4f06fa0ddc6418943199d15066fe8941127a15a40ed81e1036e1e642d8837d06ee251c2a08575127e3344aae947a928f1e643c985b103c216cc64a8cd712870f1c6a082b924920da24a0c56903b60784ac281b6927f16c40f0856903b606dc3c98df90ed20df47108c8505f6350249ec5b10b6a16cc6b18d69091a3552314cac30b022b5221dc43b0b6216cc221c4430c52348249cd2c116b2146c68846299a4e15d468a4443888616042b58d22889b04fca4f44478c522d6a221cd1b0ade344a220c4410b065aca220cbe30ad62f7a21dc4471c3e10ec7038441088e387c22194f11b2d111ea7a84468893002ca8e4441888e38bc2208e1e888f16cc2db92bb2aa6111c706844d1b21111e22384491b3524de2cc94ba926326748548f2704d2406a497c7a927d90eae478884711da22241aa40258f4e0e043318024831b0d141d5965906521e340c6492d8f6a0634b72492b8a2e147c5ae49298d565dea493c66b0cda17d2492c03326cd1bae37586e90be9248ea628df29243041417c8134923f4ec4163485d90ba051c27c491d976215f464a491b813651a248bc3e11b8524563f8974c92270934b5a93fc92231eec9d049098b2e0604484490faa5e1cfa486c0551ba1242e2be970a921307e49a9490781b2009a482c1f71eb1240e055940091f353149328e7291d307dc9ab485d89ee37cc38682c2879321741e448df81f6126246cc0832cbd232ea63924d27a921d62bc868110e921e60f88878916b1e6c3c887409167029c07a4757807a537230ec61d2e35004e0098756830b004c0c248b1802653aa457c013256d22660099426912b004cb9e489380265d1a441c0132d311a4e00986928d9b004c366485b8026380a424c013298520ee00994a48d2b004c34a482f80264e0a343c0130d0d06f600981bc9057004c9294679802619e2013c013004d17d600985f48e4b1e14392437386e64a62413c2130a9b550454e40238d8e153425340118046004409a47fb8846150a3f0c593112d1f3e11992108edf1b842c0876e8ef33c148148271202d1dd607c86b32a511dce85696d11cd115162a2846e8eb7158cb8e43a980560ea23aac7090a6248c2381cf2504663d1a37dc537081912261bb8488838712fc0e146f98af22122377c0351fdd1b960fa97c28dbb07d442d46d38a625cc235bc6c722951a9630596d6856b051415a435788b20d5a216c68f0859035e0098283025e035a351c1f5275d1a26108966e8ce71eb4b26466f86fe59022d6c5ad289905b61a1816c8cbf1e94ac946458f5a4e6a301c58d1e7117be26396ec8bd707b493e455f9dde0574807454588ea165c21b454381a24982185d68b06150aae34187af28524b52107c7a70c0501ce03985e10bda0aac1508671025e0834107821b0cbe04bc03982ab0bc217b415086710436083c106899d01de17ac7e8826f215901ce09786450d0617842f682ab054219c4108820d041e150c039943d0cde27344ad89d90afa0e043d386632192418411986028a8719142f085ed05560a84338854313b217bc33186728a8717842f682ab054219c4107855f0422150c2a283452f2519ce106820f2212432483080ef04623ada322c5e10bda0aac1508671025e083c52886450436274c33789e506ee157e88480ef0abd19be108820d041e0d9c1b287952ba51916108820d041e19144f2943d12ea0e0432fd0a9203609ac8644645825e0834107824d06ee42a230dc21b0c6623a2301c6e528bd17ce0fd94228bdf27641bb89be8bd708341078e6704ce3a022f3d0e5278d1516b9b85448bbf18cc352455f841a5b3a0d1c1f700c6068a2a2c21106965e1417e45438a8626941bb89ba8a870df41b789ec8a231464af044db81de4aba097c12f0555135685d91670466414a097c29b025d12a6a2388de85570064106801100de4aba154cf6d1c7e38f2129c6632429094608c821f80c605a2097c92b0a2226042a2812f130a240c19b855f043e15141a5854312f9087e49585450032004410f84a90542136c484421f8a8a0064106820f0022087c85482311d321354037421f842a085c481812f130a1514288898104a609442ef82330bce0aac154821e8bcf084489545df9256151400c820d00221354484806f00c63a1a2afc211041a083c824912321ea157c85945118bbe0d144be82130bbe0d242a284d50a21177e108820d0b970c9c192878f031917163d386630ed9157e129825105560aa410b8215043d15164cf812f06ee26120b1c1f300c6058a2a1c213025e2614108834913020a9c81e451192120064008892b09b701bc0318e6e89ab266c106820f0542265c25486332d9e441c13480ef1ea506663f287e90fe21f4c0cc44a993362cac4cb44898f4e2432097c211041e50f44aa812f06ca07541b3878d071a24ac10681dd0f2a0cb44c0899f0696266cb28898c825f0844107943d12aa17c42f0897d06ca267c0ea81df03c2) (ReplayFast.packedGroup 6 0x22543a049c9abce3d124e3ce731b8527168a391430e3a44fa4e1c9550ced270620484eb081d26fe9368f68873302141cc825c855f1c5c4aa40719df23d347ab8f3f055e133c98a80709067188c41949bd82c24c5a0adc16102b640224ddc6c5064225542fa49b9810658a24dbc4e9004216723cec1e910561e724dac1df03b206da4d9c7950f1a1d024d8c1af035207a24d7c2e51f3526b63068676931f263c8c049a98076119c05b49a594ea0e0455c49a3905e02da4d0d2310e8a183444a499f820a009a4cec0f101d607a226fc89f1136222444884dd09be1e040e3854693371844b5e49999332266c52c811f14ad266e08d811d14e526665328a95023229ea12dc25b004d265ebc68a9c932b19e427f4563830a158a4c9c109029d0b9617282e92119264633c84f885b7421490482db2265263e1788fd8931b0bc48c5455d8d8a0b0a21bc55d0ca610da2adc55b1cbd262e009856488570d8c13240a79092009c25380a7030a10ac04949898b1215bc5e945ad843616b20c3c1870306009a4c3d1d32c25261642480f493071a0cb504981a76259fa430c1f500d221821fdc7ad03ee019c1fd418d856606324bfd3090c9a11ba4bed45f27524d82165c58f05951d963d287810eca1c9a4bdc0d70531014e029804f03d125e60ef92b924821a3c2434977809201ac02385b292eb0d740f449738c0e4d0a4b8c4fb028e04d24b7c96f12e240142648fe292e312c42598fea92df3414808496d811a07a24b3c70b2bd1257e31983430e5525760fd933c886310cc21886530ac51aee306952f19321aec35e89290ce1256e38485310e8d2436486895992b205840ae8f9492b339b40af8e52921b462473b4005800a24324abc00526cd249600289248c3b001430e4929800a24a2179c00505e5034e00280d292ab0014b964953800a5e7a003c005000d254600295b4929b00149ca494b800a51824a0c005167124fe00291a0927b0014ad744a1800a1282480c0052ea923560028db4905f0014b3646c3800a1b0a3d0c0052e9d1e760028f988f2700149bc46ef800a56f2362c0050d891ac6002947c8c7b0014a454619800a20ba300c00526d9174e00294208b6f0014a0745b5800a4c9a2d9c00511a916c600292f28a83001448044d9800a4a5a220c00524dd1056002926687cf001493442e1800a1e820f4c00503d10b2e3d2962083cb49948c941db800a24341ef4179a90e1102016c7b30a5e5dd2002c02d0c320012016c1791c4900160bc8e25000a079497c8719005a388ca9e953f2aa238cc49f8da8805b38ac0ed8e332b3600b411b8df083b74be438c800503ca12dc35892cf006236ea0bcc1db02f2136471181db02f200141f381e52a7a54fcaa88e331bce36a435982e10a2a5aea0edce2b0b6e174a0bcc5b10b6a59740ed85b102f2389c2d997370b3d076e0f285b10b6a0b2c49e81258a363232002c6ef02f2389c7038037116e381c0bc8e27000a115c20a89411c6638bc70f8e250c0218f40ed81251c45105670395710ddd076e4a08e071c661bbcab38e1309b212b47158501128238cc3c985b50f3a1c7439f8d46824b1bbcab38e1307260794a9f9551082a36a42a08de71c4a082c7158125256648a2002ce070dde559c4a087930b6a1e74715894b0e7e25347198e131c5e076c71183ed0e3a17ec26c80051a3d076e70381791c4e54fcab481da929b381c712894b92761bba4a3c03301de250e96b80b69283381c0bc8e2729e6563a49fc5412d751bbe6dd86ef1b0d24f60f285b10b6a3214640850f05951f6e67d87d98a06146c5a5474399e633bc2878b488ddf08fc71542e18c0e1f62165c1e50b6216d458a8b1b0a062c5a0f0c0631529076e0ed81e1036605e471385b10b66167a0f2c1e50e860b240bc8e2705960b846dd8dfd05d636a4abc86ef020a04cc0d88d8c85c31d0c16481791c4e0b846bf8d791afa0bac6bb810529c655e46ba42e19c560b2c11c802c85970b2c6e08e0105d61d0c6f58dab020a0b240bc8e2729c655e46ce42cb85961d0c6f08db305e2369408282c902f2389cabc94e31b1d0b2e3a182c902f2389c17682ef1b5e367c082957929c636220f3c01d04c50796170879d0f261d0416585b503ce07942d881db03c2597429b8df485c30b2c3a18ddf03ca1e74016821906564914170474385921d0c16a82d302f2389c6d495791c2a36223a1c2a50fb61d0a3bfc4af07da1dfa447ca6b14ce14345374743859236940bc8e272af238546c742cb85961d0c6e082e31b651d0e16582e705be3802165c02d05960cbc17042cb865e1e740f2821906561e4c165874125f20cbc3ce81e504320cac1658793127a1d0c49f452b911e14aa49fc5b10b6a5972165c32f248a56646d782cb1b6524f671c82e71b7d2476999822a8fb30b747d84799923a16242b78bae85c30b843cc8da305be36923ccc2e505d637b2170cdb11b3e0b846d9477f89b218a456c94de8d5f558421b4001805e0002314c4d9252116de1198dba82f305e431485b72abd18a62d885b3016618a42b58575181d18a62d985b1016630242c08c068b6f05e42d885b30b6e2fe45fd45b78b6216ccac445a7818e1a0433192fe8a831abc35886b325ea37a221dc00d003a04d20bcc1e10ad2076c0dc81b7087602c42a08d5d1bfa0254a6585b30b6e05e42c0856b0a06)) (q (ReplayFast.packedGroup 6 0x2a7431b863318c110d6327843493b70cc4599464f8c9e276a329c64f0ca6273272cc2d705da4102724c6ef140d049628481249c7f0cf41864b0b86722c2a718ce31012106468bd8f7503223fd271cc343066e32da719c70b107525fe2f185db0bd225fa6f5cb8f066e32fa495c92b1bd6149468a4e31a8f249b26afcd5f2de22e326afc5091abd38be2c1858117b538ae3ca878d0e7d389e380813d2b51389625892188e732fec5fb850f15dd1cce39c87329c4717743384e218c6a18dc6084e1f8d26121a70bc797090d38565f3863317d1384e97085b09c1f34643198d169c1b003c97d4e07ab2e2a726f1cde305d60b4c7e34de3a2560b647ee4977802a25da226c50f08990eae2ba83aa824312e4090476f8f521dba458c0731161278e2c38de2898f131c4f148618a4a2182702c2a12c7522ce360891e819b03344594e038076420251ac7ab146938060f8929c90ab1b0442a492d869224b2018c0312959249e03989269b1f1b246c74dfd872a506a291c5232d1137e61c38f209beb1eaca5545c182fe17026f8c7ab26e515de2bb963490b701cc42d483bac6e20ea6f7c6870c4d280e2c58c0e93f737046f18bfa93f303740f449bf887226fa4a7c4bd129d13064fc84c12bdd27e68dd91bf099a3f924a7c4c313f10b9617294d08fb346048b584cf1fb1145e8a48fcf099e456a194c5170fb10c96194820d0649252625a8a03237124d62f18015254d1b2e36595ab24f5148e4a789fb1292148c49a4ded8a025a9a6f5c92b16ad37a603988489bcf1ec43a04de38b1a16446aa4de1856e0d926e4cdc91fb6416c16c91289bbf2bd45ea851f17f536fe2c28dbe887f10fc724843d1ca110fe225843f1da5374637f942a93ff4c444ff932b12dd37062dc94811b81371631e80069b8344dc2c0858317d536fe3d4935b2c3936f63d49549079536ee76c91ab07ee482a4fbc9f705c1288e02992a68d7f1afc18148af8302288a0a5c14b115d36d6a6284089b6704ac09680269447397c0bf8a229b5f04fc6d74db183f202bc07a4daf82d60e943f14dab9b5636bc82f823b1d6936be11e82411cdd36ae8a19049047e3a926d1cda32092406c11b905e9b47368c11e822f218d36a68279161047e3aa2512d4c709462892508c5b1044d187630e8a109b4b1ab49568dd89247248c371445988b254b2441c0f1133a220c5074da3a16608cc8a14d9f80e606e40dd8035113136761e983d513bd366e0c285609b2f390c1d4c2691d31028e0ee8093105500ae01580a3075136461398f8304663cb21cdc073073606da6bbd6cf2dba5b8a399c7331aed363e1b0810d058d3636b2e910c9b1320ac01381e9021a0cb2100c4010401361e11996f49a8f18346a34825819620926bfc303267a0b1a6bec58917a135e67559163047e4142426c7a926b918e62fe884d0c7135de4aa86ea9aeb2b449638a1a9ad710540984d6984364daa690c1791a4234542bb8be49ac3220cb4b4d5d802a0f8a6a3c7a10dd934e64e0853693e700dcbaf47118e2227ca691c22f21d91c0e3818f0a9a3f43dc7a18269209526262cf971c859b0b344c4962317b530262b58c089a2744bcbb04b4b969640a25fccbf91cf92dc65b8826b04ea42a25f1cbe3211521ee43d826b04ea4402682c78f1e0d1f763ee8d189a030244b574cfb84d609dc79d4bf997f23a7a66dd11104d6422266bc4152c5933467bc908b04e645fa667ccd1199e3c52668c27704f24162667c2751e9d2fe61338eb697c7444c133917e97a702b40134b71a02e09bc80d4b4ba15e099c8644b399d3609ac73a4b2b8caa097a56cd76f2cb92b566f9965c959b19541704ac9a10a481c13b8f72958741347a2827722b1289e1ae8a2694ab090411d911f04e33c6c138903694a709744eb894a9497053438a8a4b03d129463718e731be5293e84b82411ced293641586b094970d8c72f4a478f421b141814a458d920bfa4d7c709029d0b964d782e505ce3fea521c1f314f90ca63878328948300f4b8c4a3f8a4e321251ec70f065928e60468262893b381424e8eba946f1eac3964a358f5a1e946b74a3383d60c324fcc4c12021236601c88d889b30b8426c89f890fb0ac443e94de9463225439f4a2f8c96024a514c9550ce108b699a87410e1608b2457c0a5115d289e0f481090ab928963af956a944725543b04a21908251ca50fc60d2a0619c250ec7a128c517b62f685e10ce1275e00a89d6943700141f14a1981362e7a50bc6c325d92856213926087d307d41f44a13abd659dc5ba49678f6a259a508c00507c1283e0298224941b1c3c1704a0b92723452504c5892ad9281e2d8822a940b0c6c170485da5262172501c4cb12dd27fe4b784cf262127f632489f98eb217d24fbcb710e2217d24fac53d246a14d24f9c3d30c4d24160fb89050f0237ba0adc15b1cc6057c77449f18972133c7c049ef8c7a4bb24f6cefb1e0612dc77f49e79aa6356c2c48bfe93cb30542c08c0c93c7133c26691ba93c32b242938ac48983131426384c123891c3e389870f0be9223e566888e93bf004c2b2c1850ac9277613185e9058d276e32982e093b31ccc39c82e093af00740a749d5a0da3e7c265909493a7530429b49d18d8a49224e7c4ed029d273639a873d05c127164e289cd232a1c848c349cd8e3e1c8c8c549c798ee11842a189c69397) (q (ReplayFast.packedGroup 6 0x209c02b96c1165a01cc085976f250e57c438a8df304421a3415986ab137624a420788f90aae4b7a159c15f2d82042cbb7828f02ef05dc87e415f80ae057cb82810082bf015c0af96c1111e209c01d91e50baa0c120afc0ad1649042eb6080ad23ca381a056ca1100af042cb2e851d0566015c4ac80ad104e5b040af8b2d06ce57c46d5830d0a322e5c1bb8b4086cf479420582fd8c2253ba085d60f12b20acc0af96c100ae209c37480ad107e47941b38709165a5c84aec810b11660bf21b3d7371eea2bc2159c057104e0be415992872c1e5972159c0572d82209c17c82b3169a597430894ef16590ace41380572d8247944ac883f1b560be405692e706ce0acc2058dcb07020ddc62583292e6e2f1a159d7452d8201cc01e925b2e6e277c6cb4057904e0c14b608dcd00e61d144ac88271b560bfc1598ddf2cba37cc596976f00ae5e04114967f052a174c01c812d137a307a2e9d6a3030a07ec2e94c1f983e5ba26efc7210e46377a6e6d6c1104e0c148f287451b9a381e205851c9b9b20fc41382ff0e8a00f4b2e96d5165a3504a76878d28f520fe147883e9b2f04040bb470f80165dca193c70f064d2bc6186850315e1335ea3c82a2983f08ec72082731b2d2bc65788a6716fe410c5c1490d969e18cc5a845058aa21032080d62d2b16040c080899d279501e601c850500f1058608482c682b7021405d40ad82b624344ac8161171a2e3c31980ad1de608ec8514161868605846b68d710cc63bcc11e8e7c921b056c413895919ae057c5c68b8f0e4218cca918dde82bf05840af8c1f1219335e6e68b8d171e0ce43908633165e377c17c8cd69bbf429411d8ef49b9b0d0c19b8cbf031a33746b883771b55358e03181f30f45335e943965c969b1474b2e840b250e4792592c40f0a392c2e19c8b2e815b2e343318b90807f0ecc056803e94ab35c428a8d628a0b03c40758cd682b7056c5b98a55169a14146258b7c82b7056c6258b0a82b72c94413815b1b560e04b9b8dde983f08f4730415b881e2c9403988272d82277c60f815b1fa9307eb608827007a36acb9b83812a4e2fec5968f0293bf1d1437497450cea19c4b88864b08c60ecc20680570aa247944ef97671c652c966e68d550a12358c3da895a9617357c3318d550a12358a527c50516e502f6a5180bd1b25242e33187a71215209e5278b25104e103456c96c4904f293c60f8959104e0a7419f8b0b2ede153256cc29d2989209e60f882712b22a741988b33149e0a7456c4959a2ae3a9c11f904c904f307cba89155183e5d4452782a1183e2c94207840d104e5b0459697810eae3ecc7bc895896270bb489e488f853a5dba413c88f104e4cfa527cc1f149e2a747df8b1d0c662c6c5928fc31d162c4c7038f57212d2c4ebb796f91be60a6c58983c3255629627e1cc1f149e2a747df8b1d0c662c6c8b0851916293efe60f8a4f153a5d447df8c9d0a4e45527dfcc1f149e2a743199751164a4584b608ead0a9a2cb40ae8fd30eae103a527cc1f149e3efcba8833f1725293e7df8213149e307c7df9751067e2e3c1988b331f860a6c56c4fc3aea20cfc5cb837d14de514471f4fbf842641321f3c0eb07cd3ec670c903a9f5f233c4618f6e9f5b02147ccc2932ccd3e569f486a09f0b43e48ac826b20993dee819826f20b5307e5928a55ac1e307a0bbca5502ed3de61338daa983f307cb604c4b8e125e9a592cb25189614747734c4b964a5b22596d27f23ca13dc27c86232ae92c965928da9165a3de41098c4a9ef32c948264f5b8e1248c2596cb2522aa2c9475383f922ad2c965928ee694231ec4b6092e72c1e0a745084b25965a583c5928f5a965b2c943da960f0e8e1c245964b258f6a583c3a3870916493b9e527823b047a3b9a7bad6c125ce1ed4b07829b14213dbe1be8f6f1b313dce33186a09edf1e0c2e24f6d8d065a72625cc5f161e146c62d4b2d965a555458b4b2d8a260cdc6254b25867a0cc45928b2d0a162cba7adcc45066e2c3a7abc23b1dcd3d4e08482c49e9f52bc3ae80b89e9b0b0c949963293b75d4419f89da9e8f42147b9827322f13d0e3498480981302cc2c08c08929f253c2604f3fa1a241b411991bc9e7708cc8454e238bd2388a16cd12705b23f623e7c7cf21bd21361bb884c9e730bb4b43498f931e416258fcb1f1ee93cb6281851b17053c966b18509172132c609e8cb09e434bf4789c035035a069c4ab46038c062fea786d0891e0f3ddc13b92109e07300c2848af49df714c4b904cd181de333e6678cd0883f178c97b841e9df35b4c8344eefa10612dc8464ee99f563fdc1198f9a9dc308cc8c64ecf823e04745754a0ba25e1ab249cc9391415347611990d2895b41d483684ad20d524e649c8d1d0a122d72761c8af03653aee6aa92bd1a913ae66f1905e9d571ebc3d38d549d530ed49324ea59ee209cc8414e9f851e5aba74ccf75210e09a4887427f814209fa74bd79b0b3d3a460ee97948d1f4afc20f455389065e2434785529d1b06142b349438066250a2a8c55129893a2e5858a9c9d135ef429b4e878212009a741c67909f6100427f4e8189e213a420249ff854219d24b7c337198525264ff896f099a252273bc70b0e7d2c2e1a18b0a9cdb18345144d5f9abe56da734c30d190a3124af18c868ab7156c6e24e67a73e49ea086d6750213043408481e88c9f) (ReplayFast.packedGroup 6 0x8fc7324c6bacfe127c25286e3052a18f23d1cbab152a2c546438c7503de1e8a596c1f5165909b61368f37217d2d265a48c6b1909409601c951f026914862908a3f947e2c52811c4bb22ed09b678a902f04da4162373c4b70dcd407eb9485368adb15b45c55019a0ba0b9c8c847238e465e8417182e720b1405e6da96c0a02b558c589c405081e013498c49df8656277a390d6830e425a12391d7a116264132390c7210e46484a7b1d047228125b64b68f62a017042415f4f9f80c64faa4c6c98d2016589c7cf50138c66513a2a7c54f2d9d3fbe29993509fb7120424187911fdd024e0be8092931b3f6c4c6905aa01b403426684b31fe13ef68f292ae9db34994a628fbc832f482c76c823f210d01fe0cb807ea0233e6c84184bb21193fd680691fb09763fd2806cffb240212d49074ef5a00e489c25d92168d4b54ec0c08ef48c13182435290750bf641c2804c0d5090d0616380813d2b49004e0c28012a00b556c2364a15804e035450a4cf799ea18cc67b500183b249c27f0cfe11fee0fdc72d4fef83b217327e6c6ff289d3f067e6834c9dfb014406e42d98a1a323a0cbc195032e3bf2169c2d905d60b4c7e04fed9642329463f87a380c61e8a7f5caf514fa302c6b18bee9fd307dc5f988a518213a263c1937093cf279c54e41938326065c7ee49e7953637d44f34e67a92e399c74449e794e62a640f885c293cb279c4f285830b1e35c251fca3f15391ca63d687288c070bd4bcd4573835a1c3a0bcc1790ae6180a7dec483090203648a74ef5a5e254ec2f2898a93f3014c18c89f885af0b5416b8ffa9d7f143c9e843f983be07640d9432d887604d4415810506590fce8928ef507e60fe475f4ef5a35a0fd476d4361862a0c5c1b08e5f03d112a63d5863309521c9a751cef5046243b274ac23f04663a522a7c54f1d460b5c7de9019047241127e1c2d51f350f5e1eb8df29e0701cc2118e1f1e064b82483cfc305c1035606a89069fcf18cc6524fe5a42646c41fb8ede9c33263c70c8e589eaf04244a0461d83e658aa2a7d6cf1d463efa250c6b71eae18742a784a09fc7423c25b909a9cb33964b3d4fdfa08a406411c8e6a835b06b40d381e89fab0d2429e4fd38dc639a493f4fcd8a6e1b8c73494969f8716c434c4f7b82e637e27a9c0930cf12606181898103d528368d691fd096e484a114d1e504522832778d203241213248d444bd897a3f32772c6c928f50d860f483611ea53b26415832c8af72eac634857b1905182635286090bfe4722709ce13254d12c62588ec89d470b4c1768ea3047e44ea258c4b11ef5389611f8e249d833bc4764823f1d81070e9108ee4838307040e14f7baea641d2772d1b709664722764d0a1212241ba760d22d238212dc90d4e259dca3b042598ec89a43322c2b78c8298d7320c2b68c688383070463584c91ef531ae0e08e25237d15ae2b5858119352d267e18c6b0ad631b2301c1790c06348225fcb4900c62aca25ecfd3097a12fc8b94fd3a31613248b64fb78f1e3eda762d27f2cb9070e76281c3238a12ac90f4fcda30a4644261916e980f18cc350458d8c664a922b9cd210ae616346034fc9830215827e3cc0f0aea301a6fac6331be927ee4fd91368ab753141138a0f0c3e188c0ee81df0ab613fa7e1c57f0ae63252734d67f276249ea6c7c227141e363c2d841e19cd207841864fbf9cfe429411c902a8963132425890929f7b39fc16b8e6a92cb2594186409d813a038a7ddcfa305de42924b2cbff17ee2ff453d8c010f4a259272cce592cf93ede3ca879b13ed3ecea3c91e502ed3dee25991b293032604a7646bfacfe1afc252498f9ef6263a7c1c29f0aba14fa7bdcf39211a0bbc7cd4f79a3ca10122eac14d0e2a1754a4b4f758356268a7b2c3750702331a7aed0132652400425b8fe893e32fec04d8ac483cf19541af81e71281004e009856693db27b44f88f5d1ec93d5e0ef861c87570eacba44f0383be0d9248dc1f71235349e6e097b31a4d38cea8a8566893710a424d85f492db25b417482d11f7925b67ef82cf2259076e00281e903b603540134089811225b26aec26b1f6d207e0079498885b10b46ae41b5903e208c3f381d302ce05bc0da44b9a3fe12e47fc4e07a4c23d0c06c83e09bbf1ea4aa480be97f35e6c2cd4b3996722fe26e6d16b22ea10f48bf4dbf83ee02fa522ca4513bd2b365668d828147078c0514da9aea22c4419f8b60885f51ec9d8842e9b2f018c692c7ad27c1136631384d89897264c4ba4c1f85ae0bbc7dd4b4d83de29aa596c1f703e2295a592c37519c92bc61c083771795276e4ed8e8a9447199c3a88dbe94232e0c5c8850d172d1f763ee8d250a3614645b040b5905e02d24efc2ff2a1a0c123edc00b07c11d0e3ed87428a432a7428c8521163526f606e8414926b24d4050809f14f524d65ef809b157522ce2d88a22911f13cc4f7482782120b0a389c4690171015e96c80568dd31ee495645d58ab607a22e9cf83230e09b488b42b3a8e6443202bc057056505de34b817686cf0a74a3942b39dce36a2110c221223209d4135910284433dec84c417781b60a620afd59d03c64afc389832a815b38e41864057815a015cb2e410b851e20fc0c6825f126a097202bc0ad00ae01cc0af810b2d8208840bb86a90d56183c28e840d07a647944dd928684430a3cbb7883e8217)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3214650858b18d926064c08c690b0231ca4c0c57f0b0a322a4acc8951bcd253e8628ee120b9247611b9088911f1eac3d38c1491072564401c8031db608f473a4803848208ec84442e3a87e3bb411e8e7885bf3d8c80c82e305be42823d1c3cf1c3d04c6ac589bd02611cdea8897a30e6e1cc44aa4575939215ac650857519291e7601e96d48eeb3ec417245a78f4e169a1f4c34107d110be280894e87a349b421740d981b20f4221bc08f086d0846108899e8eb7144c6d7449d8bba127238bc1dd136d1a961f289c687930e4c1e4439b83f20e6a290c20d110513b6106879c88fb08444dd42dd8a2a56b212bc2dd0ee9064e4018c091f8d01fe03f860f2afa19d403f811188ce09b203fc7a307121a9403f819302225ce4589840f28924b6a088c6a503261e8c1c4807f12ca044497e840e82231a943d1838903260a8c149864d266204441a2838b0cea0c0c52381e720563d5c12b835d2e2207a438b888f2e521d6a0c9c07f08fa2704276847d03264bf46bb4193854613b40bb847d0f4604441a2807f25921a944c0830d221a55bc74c8eab13ca149c3198bfb1a5e2b146aa819303da169a276c7a302220d1403f9711123911f63d18111068a0e2403f86a52f9628ec23e8b13060504463d18389071601fc96482a3069a13b4290864d26620a3c14981112cba27044ea41118222292c46a86e293ab0a8c290828f09da04cc352807f131a430c8248d9113a9148627681330f4601fc964852113834b6c2074521869a14847e98d8c8a430d34189853f0a424432276c7a3069a0e24352867500e62704326933109da02c40548a4d2e7127063d1834d071201fc96482a30d4a27047e9965d16264b244c681b70302480c77889c99a4232124e0c38907160a5418d8319052e07a471188ae92cb502c0dc817d1b4d1e8e03f80570d4a1e8c182931b006a01bc024897725fa3504a058e230f1e277a3d1c07f12ca1c8454e46a58cea118c03f8b130f4601fc4e0834507120e2c33a845d2592118c18189c905464994b888e230b3e103c20295371082383448f82c70d4a13bc9ea49c988d2388c81949c180ae3c8418247a38cea01fc964846908c61e8c589898e92cb015c6db82e48f4714847a346a59f3240aa276c1bb281610ec6d3417b8d4a1774978407f80fe19d40bd97111c460a8cbce87bb25b253049d0845d08c611a493287a325fa13b23d1c52d2f3a4b643dd840907c61c3c276c30309da09b203fc67500fe183c23380d3aafa09b203fc2a301a605ec28086750cb2407c3d18965065e0c144e0810100fd2706234826d25fa042c95749658cb21404069867502f60a8c80f87a3138201fc96d903d068a256203fc26d08da01fc4b2810b23b2531cbb192ae9383388cb88846904da042c95790b510820d141c58da709da3a5a4b2d00504d91e8e3d18feb165a1eb42e1896515ee229457649658f5a0d0c6fa8a7f03462fc210fc343043d1e8e6068fe91501196e0ee81e31ea512067808f8909763df223ece23058d034e0fd853702f619d403980d308d2119c05880a92f9619e401383d508fa10241a283d503f65f2c4bb892507160c0ca248181128259fc4f5447d860a120415140d383f619d403980d308c60ecca059047002a12c2069c17b0a6e034c1a281fb0cea01cc3d1971f0be606ec8b2924308da411c0dc89c90c960f5423e865a8f4701cc71190331382224c151449badce39ba069c17b0cea01cc6a083052e220a8c3c7889301a6183c23183fd09361e8a069d72903f627042f9924308da034cb8e47a3a486272427f448180e6224c2d9417b8cea05ec1a684810a5a1eeca608203274211742c9846308d204cc1518e2324ca31ac4b28a9d0f4627b477c8f5d04e6460cb068fe692cb14fc1898fa9061a259408c837b1f4e3e5c1198fdc890314dc4f38481103e48cc96d867508ce11a420483cd09ce25244c787a31539279e33a848108c205ec1a68073016202a40fd882b0a6e1c544f381a5065a16cc76c829513f1279e29b80b108ce11a40db817f11325ce41ea8fc100963b02240c9e70902196409985370a023a2c15197292071279e0bd84810a0219d422e832f0cb23a2c54e8a350546412c9328f1313ce07bc7124e8b8266263a712c3811fd912060bd834d0cea07ec29b814d0e2a12040dd91650be610ec20a947713925a3cb8e49c99c464c0a240c715029a19d42cb8e23090210ec98181ad2d1e525c02880dd052209b2240c1fb12ba06cc0be84b082f719d496c89c908d2119c230817b103e48cc1728a9d0a6e12043d189490a2e139c7128e8a82f719d44e4846925b201cc05880a9054614dc0bd86791b6e16cc14a96c093934b6429b82a30e462a74825826d13920a3c139959d13b64132825c2a304da0a3c818504997560e046455047913206e223ec47d090d411640f92329c4b14dc7129286a07301fc789cbb117662ea459688a49d8306ec05881b711320f54204417b837602c481a81fb1a82388c0db878f02f6060444c84a52d19399e04d819187023d4203fc07f032112069ce83cd03b212043c8838c9c4b399c29b49c19e2627040d644b19b4e09b20e1c4b11d8238940e144c389865b626c3d0391b0d25d627a81e889db0a8c1c48293052240ac7ab871709da25d281ecfbd081140ce8f78d7ea057079c1704ea99d5205da79bcf5d1df2) (ReplayFast.packedGroup 6 0x1dc0dcc6351db5069e29792c881fb0d24bb740938a5a0f34b979001090d01ee76f84cf1cb50116063929f074a1f32018c7af26fa37c2015c3cd0f221e6c296957e80070e2c0398e471d7a3b040778ec30696000c0d3889902fa0604a60885b009a14f48f089910f36001a001c29b1d823b0c1a294d905f60bd416480ef1c8e01cc75e884909ae063c0ff861903d201eca8b83e5012613a42018df7000600ac78780311e223c5c78480451e0900c6018884b0f7e21dc07e8f2b29be3c8a07ec23325223d9a015c0df01fa00ac21c89ff199d03f682b8273207e4194835901d008b5e0ca6f40038c1206e4237905704e640fc832907520d641c480e820b0d6603f41c98617008a4a4442f8859105a002445482b1000618ec1a7825f205911be81882731ddd06e67b08f0f0f9612dc7bf82331e2d024e7608ebd00e607fc30c951701de06e4723884903d20a6c761834529b20bec17a834b07164b2476389f309ea13c41e683e500f60b2426b818f0542037c237895513fe56c421c845d05c2024c595834f0956430c79f8d91095a00ac78c44ab81be3ca48188ea5095600ac7a0887d1ec111be56496af012226fc23787dc9d8f391c20288b7199d3b0e75e8e4702693b0672380731d7a07fc76080a513093b0672380731d7a21241c5829b03fe19e40f481a5026a0d142ad8e5e9d7b0a6c0ff801d082a040c082950701d609b275cd4dd24fe0d34b1981349d2f06c408046519c8e10ae0ff894c86c7252c1b1842b0ca24f5a745c1ff00e62612159c2b31591391e01a8039053600347238e5f85525b3c6bb827928e63f42723c38b00720a6c006800b054220cc2fb92a72d5e17645144e459256339a720c33d2925265638489949c4b01dc02b4e218046515202ac4eb00a9126e18d82268753390424d82730751387e0f685a69beb08e4b124de9a3ca283c0ee97209bc702bc0804daf84c2097432a923a9b4f1954130412d83f206e4095812d1811361e3c29494962f402c413817f0eb22c5c1b54d7f8a6e0f5429e4d79810a464a67dcf9b1fee08fc72d4cf7815e006e0fc801a992b40347fa405580aa053a636d7b92ae5262eb88898a989314dcb3c853c982b13a44f74c099bd206b2261c5751d1d12b62618fe309592f663c087268987130c2564445a0fa41a221fc43f088905e60bc8196978309dc826442b811a397c32a842a969b38845ec863317ad1de6318872a84e343f41388237047a1de2592d6ef19ed2c66bde9286962f567c1cc85e9104d2bc60428f9905360e2c1c78e5e949b4ec42cf4a4b9dba422c11f921084d74454135908c946b382c2414a21a2b23b741209210940b1844bc349eb84f239ba171c2e31af12776046810906ba27724f3c297140927567db84fe85b30b6454e49899eca2f6c1bb8bc08d5f378ca448eb8811f043c04745598f2a1e34736408f811e1564357491f923e42e2491d225244e1d9c8c24271a23e248c13849318c1e391a13fc66704fd248e67d911e923f427411790e685a70b4c8208fc320b121763f3888927765324ae3477383da2d3235bd295062e5e6a2e1caf1164a30522d0c7a90b8515de0e580e08aab3f443b9826f2d9d11167638ebd088a3912218cdf310b90f3e05c81af13450e7605c80391ee9078621885608047008c0f0830786961aea0f0c0230f6a0784298977483c3008c1e7954b0f6a0d241838db71c1a016c19781e1080a0a7c7c18f790786285c7d48a331892320454a8c8503e64f3a0f0c7b5069236dc706805b065e140439a81e1053a1aa41ce8a170aba252429f830d1892306c6408a9503e6086ca5a945d277507866db8e0d1c465c4497682c325ee14fc7d481e0873b15a414e89290d52536435b855d1f5214fc6248c1b1916320454a8c8504360e746df43cf8812008c1a48fbc860f0d2c011c0232a4601fc011c6a900461aac6a340719b0e24c2011c9d5004610140268071006601ba038c9d5053a28841c4802325921aa43558b13079e2104706834d0aaa0c5c49483070d8a3b0c9418070860f54641628ec327620c1a2aac53f1246153488643cf93aa0c0c1a280230f724b244208e0d07121aa414e947312821b1420293b1009a01bc0198d7f00e20c1e2d089ea80e3101449383cf1311008e4ea8e0d123e2ed44ea829d108251cc0118071298211a4136407193aa210414e9473251609b2011c02313aa247c14e884128e610047e0402393aa247c1a68307053a2104a3986a90d560e2470684010a0219641f293c106360c4c02594e70bca544c2d88ec30a7e01bc54e802913ce27e406e84370baa11b42aa802313be01c451a8f3516422c642bb8b1693bf2a745db8bad175e277c5d54a358a7e01c477c8f3513da046c1348fb480e3412454a809b00e1279e2f285d91e065f7248fc9d5053a2104a39891f263225dc136491f93aa0a741a2884128e61aa435583891c1a291c181891f13ce249c94590330b4653044f5c1791d31279e3548e0d0d560c0c4a0829d29b22104a3984010c4e1e54a3d89e5a5b609b2157c345055d277e3d2960d07571bfc1d549d588120a744e4d4c5255d21363a8884c938f10241a28fbc938302e413649bd9926143c65049bb89c205945f0811b1a21241e4aa8906933f516c4cf8d2c89070ff424149b78f4a1daa4cfd45b182a161c6b849818e421c8c54e458b9302)) (q (ReplayFast.packedGroup 6 0x3cc07680ef030f061c136419d86922b520a4c071033a052482c419d80e203bc78a414981460d2c1e2807101de09e4136908b054255f2038c19d01de0a840a48f0700e2183cabe41cf8d8a0d820a4c19d01de0524783419d8146100c07789f3053603cc076806b00da06740e7825f056a0f141918df304b6089470285958466055e0ab827704ea3c9a191d2c901de0a84b2e957d1591096e0ce806d00d603b407980a30536100c0e7825f056a0f144f98073071637cc1a6822506461c4418185f50212096c7ab43c588064b24077860f07621f74564432380da01ac07680f301460a6c12f8187063f000c6b5418780e6294c76081871896541a15ac07307160d2c1a4829f1c561cfc1b095fb14a6061c1b4425f833a01c60518403259203bc4f9838b053601ac038883329b21cfc6f98d8c839f03bc05185e9053601b4035838b054227cc0ce840300e6177451881cf2ce6591c15a825f25921b0c5958d8c856b01cc0c385b6839f03bc14d82a106ae34020cec14919a1055e86482731e61052630880a3071601ac15081492afa01c60778070829320cc73640a38292028c85a4153978245620a4c0f300d6367c147810b0bee022441f838d27820c7c191878d0bc64f5c0a440a3865e52bc05141458afe55ea051c0a305360cbc079806b00da0a84039814517262c1c5cb868302a62d040c381571666086c1c6878d06d6092c14492b5117a23d20abc0f301da01cc1508b9305362c1c5cb815316820cbc0c68a9d06fa073a0a9c7a70cc60ddc3a8824d1039051603980a301de0a6c19780f301da01ac03682a1067e0ce40a98b95166a2c840c68145004e06745c18b091686093431992d9071a2e443c8850d02ae2db414592b5117a37c20abd409090e10042e9415381e60cbc1c687910f1a4b643d2833900e6028c14d806b00da0a840ab8aff165e2cc434185a90cc618cc0a9869f164622f40c3836b256a092c048828b0a862ca20abc073065e03cc076806b00da0ad41c0837702ae4a1c0ce8e8682af03cc19f8073014603bc076806b00da055c0c3818d03d22b94415843b12b9055e19792d9014603bc14d80f300d601b41508157167e2b9c59e8b3b0c6622c4604850d0b960c3429b89210db248aa15ac07301460a6c19780f301da01ac03681cf02ae30246d141cf871a1e340c3836b06d225446d1419d85360cbc079976f080223720abc33f05422bf458e8b0d0c6638a40a9c6630f561a0c1bb875111ce1c6c1e240a38686028a056c5952981028eba8832f1306054c0b8834f03da03bc14d80f301da01ac03682a100e60cdc15a80ad1986310c0a28375049a1a0c0ce8d7110f234b40518d3f0516208c4518edf02ae570a0cec1ed00b64b24a608d5b0a0214b42b4811b1ace067409f937e815b0a84036806b01da03cc077832f0536260c0a98073066e0ad43d3837900e607b419786631d8e02b40e7834f028a1fe20e7c6630f4e063c42181cf11e6028461848438ad253044cf47f9869e028c699891318790ad61a78c411ae633041ba93fd049a05144218815104209fc1458d29014634f20a9c2a102a65d4419b8bca82a75d4419b832f13060a6c0358ce502a608941c08da282a733944c1818f01de01ac03682a1031a170c3318153193e332a0a9c0ed01e60cbc14d818d028a33940778663031e170c4f487a7184a1a0c0f680a3199a054c3f08cbf0b124dc20a9c1ed19b24fe4b38857d28be1fe447881532545028ea0480a2828b007415a81451b0220ec3c78e128147009c50a842701463cca4c1c2a113065d4419b8bbf179733840c68cc0977f0a6c4c180f301de0cbcba88337184a3394039806b00da198c3418bcb177e411c96c85692de632fa5e5c29b130603cc077832f2ea20cdc612868319ca01cc035806d031a2f2c82392d90ad23b0c65f4c25984e06346124ce599ca06346614ec38cc65bca65fccbf031a33724c1d75118120cbc4c183771b45260e19792d9066e330c6ad8d712b3a146c29b90e4839f1a0c33181ce903b0f1411e823704f620744c14c09865e01b414d94d900d64f04311883b003a03bc08580f31d86302276fc1ed2c85237646e8b189d8f1d440f681710b1e5dfa473c7510f56535c45e88e70d3e1c7c3b64d9f81de09b2100c79704024b9a604c2ff060a5b5418f8c091b3d3b0e19780ef054252bca9196ae9d83275c044449b8f2a1e3c2d8849a9d7b1e3c18b855c9d4b1ed473b4d9188d226b64d695190c8e541460fc60d143e0bca256c4ad130d2cae7db84f6943f192433b49bf85d645e24b9c4cf12e526be30697072c76276450f43bf8c1e0efa262c2c90a7e0f9e1f3904487eb057426283f5000124fe164893f0a7d25b621a801d000d24be4b68c1f1f963f5a48fc1f900da01ac45848a9a60613ea43ec9f9141d21de28e88628fb70ee41dd85d90fb5217e1868d171a1e34646b18aba90b725ec1514859982a07a20a5c0730296490a416c38903d1209e85c9027123d1f2e97681c08883391c220474183ee49421b0c361104d1ace62f8c6518b22c3c54782c18f52161499b4093a526531c160402b8056024a31dc0ef124913d637789ae895b4f8c1f944ab8c665c9a0e6c7a9125e07349c2446f8a4e018c1a19608874b4d140e6c1cb038e07340aa4393aa264ab217ac13f0a26515a158c7410d5a1c1438389268417) (q (ReplayFast.packedGroup 6 0xe2c1c4803329ce249405b92db03be06040bf81a92c9e36948ec82a31f66376414c431f816a2c1a047c08f016b01ac077826f2a2e0a6c068919304d9023e1c580770802100c011808f28f2024e95682a2811f0e245838033124a01bc0ee81df16122c1c04794c1071224940ef807708020e2c04983490baa14da049c389124a01dc2018023069a273421b964f1285023e1c48b07124a077c0ee803300de01dc201802310823834039879b161a530404994fd069a14c418f879f011e060405a431f806601bc03b88411286593c18f94d481271e6c0ee80330806008c3658e830a6e0d2415f809302fe376405ad64f01692c361c48b07124a077c0ee803300de2c264d894d4960f01dc2018023199d293e14b8f3c8a3f29dc5f48bdd1a4a2f92289c743149e147c2898d42949f293c5be4aff9566026c5e84afd834a36cc0d5800488d71034aca419387fa11aa059c193250202cc70d8d4e8997044c18144c989961322578c63118b52b9e1bd811f1fb12b560f993f0955f540406e894c94eb1c045299275146d294e0f695c0944707d40f68be4825304a43188d86942b04cc505c37b13df04647ec49eba462307c6f349e982663f6248bc18f0266245cb0b86f11ff5245e0c7891716ae3b3c58849178232046c63447c587ca245a22dc45b2ed113262648ffa8edb01ac1ff80228aef15dc3b6906304ee465a3b6c27304f2429a2bbcf1f0f8a3e3a0d0c1ef03421fcc3fa87e70fa615dc0b240d581aa1db24efc34320250ede03592c701a20f341db8a35081126fe035969693131fec211907e93070d04aa347298e021ca2343c60d13421a1c179497580965604035931892df0d2411247598eb251c24b2c6c128e1255e1c48956872f0e5c07d941892a32abc033806914c10f3e0f183ce927f1434b804921827e32c22f7c1fb0365109e21385ef099a12d490c44c78982131c21784cb244d241e0778840916701ac037487baeb229d21e7c9b9133a0f3a290c389258e065226dc389258e09ba1c7c19519a109be0ca829b09b6126c1c781950536333c26d826f0a422bc45f144db89b6333a1c7c19510f6333c137c0ef07160a6c0ff8c91255e09d4137849b205e2bc41c788b290f7065414d81ff10f6003400e95171d16020c483487b90f6065414d81ff199e241e077899d1fa223ce18c8a0e90f7065466788f3032a0a6c077925d10f617dc7e848f383be07740ca829b03fe1ac44a58be290f706545f14849838e22743f894448d4b21ec5f142cd9ff235747cd41958bfe06541364197832e4b2c4c44197a2160b320cac0eb01de4abc07782a1192219d4150829b0716126c48385590f2e53140778469015e119c3528409032a0d14479419583fe2124220819719f606545d2491f85423b642308674909339644c78073020a391c4248650846b53ec44f88db0a4e1eb4ae58701046a523247ed2b5106223f2479d711044d239e71e89eb1cf92376655818d198921e6b2e8dc890b702940d2882b90562672421c13d0436031403186f70fa21f3441a92b506221e1414645df8f56177a06ac77717b1022e04580d50865207613a917c8ff306bc60a89b0893b17a424e427f870209fa0f3c78d03cd0ede03583b68f23369c64440bf8b0202fa3b9c79b1d79060e0c18de08ea707c43b9471b80d636c2066c06b01991a4e1648f828be31a4c703432d83f62592114c20d04510046008832c89730b2470c444b889612e224ec5f109391c5e296871684a30cf4128456b8ad63482371c3771445079e3cb81e68aa7077c2a940bf83ea146c05f42618112098234cc7ab0f4e3432240c4810d323fec25a8f808d3312cc2668efe8c8f3e843238fa5096a424a323c4b3099a3e722ffc5ff0c9a01ac14d95208bff193499885ff03fe03d22ffc29b28e904e609c95d08ba714e49af44598c1e1162046d33111a220fc04683191059172e7f989bf210916de2db90890bfa41a22dbc5ff0c1646b22b6cd2713f5150e3db8a0a888f183433844278bde3bd21e2c03301de5daa1d7c0ef00ed0d868908f8d04d24292191c66d1bde249a18fc7971bb6376211dc24104765c3a15ac3f71da908b63d8822c84bf111c2c2856c84b7096c4b78b9684b70d0c19c8b34830f53c401141759a825c143c8885a824f1d4c156817481e703e40ca802f899600bc09392e3075d028e23f840480e325d4170406d8c1e103a035ccd100e2028c039838b01de0a6c07980ed00d601b41508187068a0d244a6891f1c465c4433a93c104be073c371825b08ba0244a6089d31b19096e07980a319a203bc1508e2301da061c14d971127820e2c1a2806d00d601cc038894d123e19d412f81cf0dc627bc1a4825b127e2a7432c846d0a8654dc28085370b26277c7d48c8119160c346438c1b190631d409f86ff0f4e07b43a78f7a84bf1e6c3cb86470d3236246ff842708020f3423689ef1d1a4eca12dc0a3030e0d14668819d854226ba0c3c0ef00da01ac07680f30536061c05180ef00da03b4079831f123e096c0ce826c84b727fc66840a78c7a029a0ceccd101de0a6c9fb809100e203cca3980891d024f5423681498b3e14b49d9407180e210e403694f92dfa01c421c82a112623342038c0a308064b244f9838b00e20524842819d069a096c38497a913361cfa12dc0a3080627cc964806d00d601c4842819d0536) (ReplayFast.packedGroup 6 0x65c01994e7124e0a84039832304025c320cbc2a1044e0ac414e94750f62070c39889550c1a19dc493846129e23644b609017032e0894b8294d4832f18946e18ed92982088c18382e3032e36aa183c073016202a40fd802701ba24f2158c1c30e621af44944227860e070ea7887b1054201cc35483c507b211a433582b10cda008c44a892900ee089c262892713fa1b1cb9c834b0386442c2a78c5a898b179415086a90f620f6415880230cd601cc3368077112a24a4197846108d20f144b3838906960a74a3a84c5016222bca1e81b70ec253747e444c5898a442c6228a8f174a2c3c4218c16844f0a8435487b107b20ac433580730cda22544b38389053a089c507896f0bca22bca6a43d987b20d2c27a864907b2251c150802301720f1414e902528ea14fca1e867705424b7cbd6910b0d6513d61ec89470542008ca8f844901721aa43d889290dde27349a883f3069613d4359839d0d250f6615084490d521ec42d443c58d521ec415083c508920f642d4c9b31c92251cb6043d985420f14a8f86a90f620d2c1ec43c58d521ec4158834b05421aa43d882b1078a207c1ecc3490ab90f1615080730cd619b444a89290f6228c435482b100461b14493846108d202c4a1d80a9115e0f1418986270a6a139c1ec8d9b004e0aec97043c593a25f12179c1cf0a7d09c6b1d82f32a4509761799504838b07147168db904ea37ea0e8c02b1a2107160e28d951b7209cc6fd41c59b7207146ee82671bf50716a3a829d0cb202542ff825d038a0214326933103ca0f146c28db9047e38a20e2c7870b5e07140e8877d0b522afc97f8d3a84bb51d42ff80950cb21e1c2d785ab038a07443be82710cea1184932825d157a4bfc69b4271853a51d212ed7390ebe17fc9cf93b50e2508be49c87550fb903b61978803045e0a6c44c80ed00d603bc0fc825d00ea0124358894b2d5d09760359517006a257412e8270913301aca8b80ef009617dcb57422f90060a6c1509711278208ba3f4cf77222209a484445ef9292006a096c12d0bdd142e292850b16dd1e4eb298c6f0cce3292258c4b1199d18b6316849e8eb73fec7f09618874b00cc0d48792813b30fc04e83a50eb62e7a1d2cb03074a5cdc19e8c1a8eb70274b928c391606006c5448e350d1322843e9934a813b1a2400d8c29013a30e45448b0300ca073461f416b80ca07cc44f88a10fce1f4c0b581cb15a91a2600d8a89160607cc04e8c390d121fa41e588a10fa61d6c47547e98eb62e7c04e8c390b1230fa3adc09d18721a241d287b51606006c544973703f6306c1ad8063126630d42ad82a32eee4abc7068bb52cea0b4a344c7a9187d173e3f895b8813b02742e783a51606006c54481f3018e30a4032875b034e30d22e7d54b0749027610183a50f6a2c0c00d8a891866552c614809d185e368461f92712742530461b852f173e15a40b98c3505ea24543f2409d9606006c54483a52a9630a4032809d0a5e30d417a87e90fa61a2204ec01b15120e94aa58c291606080c2e78c3b187e198404e8c3505ea1fa40c4c8c32e0502766c5856900362a245818065074a1e9c3308189173e02743ea88c7271e247a0c4c6611b1615a41d28189186e1d3c44c891f8f4e23c43b586cf0059226600d8a89160601943ea8689813e038a1d2c01b15120e940f98b02874b2c0c48f8c3d00362a241d28c350d1230e4964806329661f8c3f487eb10621f4c4708c3f00362a240318c3d0a2a22643dc87a51306306c492808f1a822864071492580362a24031891f187a3a9c1a28c23255e0864a484689874a30d409f8c3d123e006c544806328fd11ae235840a874b006c5448689113e1f9c03183a48d1330f434488992bee53ec61c43a58d122264afb8c39123e30f400d8a890f5a149c1d29492923f2c0c1a18c3c920718cc2ef8785146d23ae9a58b9e9133006c1514689985230f400d8a8900ee019c31b8eda8ca32dccbd28bfa807f01ac01f40b583f236cc4818e870605006e05a829b1836084c00d8c3d054230ec319905f016a0a6c60d837d187d006e05a829b18360a8461d801b00d630a431a82132111006e3288113053623ac05a8c1b03fe52bc1ad801b19ee03ac05280ab162e14fc6d7873b10d2442c2078c288ca323aca57835b016a0a6c60d8213025e247c7cd950108761944723889901d61a24a8396ae923f02d40ca852101a2247c3288ee891d702d414d8c1b061a28545cf473780a6281a32bc37b1fb102d605a83b7124912163319370876f0d2ca5740b5861a0a6c05a85290a2a149c6148c35187204e63dd891c816b0a6c1a182a1187618cc0ff80b5187207d40188129186630a4068806b01ea35e466d81390cf63f34b568c35185e1c6c1db413981a20a8461d87ab090e195c1e1836d186902d614d82a1187602d43318c3e816b1eec9ee94c125920a6c1a182a1187618cc3d58345016a308c380813911d6513c15282190cf61a0461996df090a3a5c22f83030e6e3f42492c29b1879247629694b88f3f1c2434b92a9079a498c0a389532f511c0e0ab8f04884f1c0c2138fff1ff51c0e2138ef51ff612cc7fe431f863e1c0a365c08f086f42d4117c437045e08f486e4437923a408211bc237045e08f4875431f863e08bc11e8f2e846f428c11b9028863f3c6c11b8f04811f02d40478345063e01dc20180231082)))) (q (q (ReplayFast.packedGroup 6 0x51e40b081092cc214fc3c98fd08177007c01d83cf01750426182830302120c5416340bb88b6007c94280210ff200eca1293b1035e06c49cb886907de1e34b5484b901760c0c1e38160817750943c98be2804302e401d801f1372007c01d83c12a6603c407585e1250a4f9c4ce88590176014c013808700421c5c0a7831925b102ee00f803b02b64e5c2aa401f803e060401d83e129d217742f080bb08b602dc2248d9b010207ec42c40bb830203ac07880a510b2376c70b81e0803f00ec00f80b90176497470580eb01e2020c2b28d9b0d8e21622abcc5522f5149ea628e8e87c30ff49de852707c247fc1fe807c8a4f0ff427387da87c30ff403e83b90bb20eec00583e109ce45dc1fe807d077217641dd800b07c2139c13a9082877b0ef42ec94f68a43008c23194c08a3f01ac290445b8076116a284c1fb28910f163708ffa873f0b24099853e86470c8cac3428d8be21814574428784da17fc6674269a3f2482425d8ff2848f173429a4243835202ac052882a84330f3406d86970ba9069e2c08b56827307b41a095e4825331c41e24045808a04e40d382a114ee2bac0f9812917c2145403193bb0fd6238437f8bdf2c622faa070c0c5043652d441c88370faa201c41080e1048609a414341a782522f8402281a7008a2f9c0948be1043229dc71d8aea84332f9c022813902522f8437f829b173a1a0c809866317d5069e2838bde8273189c0224129834e2ee409c8bcd008a0a3453b82a117ce189c57586310252238c40580690492091c10c97c704262e9a146c0450c4e037c09c8bcd15d6019409c8bcd008a2bac0d38bb900ee18dc5ef8ead068a04cc1cf8e60834f04e45758045179a0a345f38a4914ee069c5e6804506760a345f385290e0218c451b88fd11ad0a36022828d0f4a2faa146c045054229dc31b927682730a343dc976517ca04e453b80450e322bac29380630a3e1a2c1e697292fba2e741958bb90e2a525c17083938aae25b2195c3430e025bac09e821b1ca90a365758be72eca2f9409c8a77008a1c6470a8154827301141508be715d61c64146813917ca53ec44f88db0d0e177a146caeb008a231c45194fb02722f920d3c29b17390116022828d034e2f9c2dc8aeb1446570c45088c3065629dc14d8b9d11ea2faa195c045051a069c2dc863f17d50a36b588044834f2bac5f4839306560a345ee868b0f6201140d3895b2ef2318c5f095130a1e27ac14e870b173a4a9c5dc8337043642dc3658e84834f01141508a7703ee2f3429281a706560a8453b88a10fa61684073428d851a0cae1508a7700c62baa146caeb17d20e4c1508a77008a07dc94f87cd256a14245dc870b0fa21f9c063829d173a1a14146828b04320934ace832b17862f8409d818d0a1e39045d345098542142453b4393808a0a8453b8be906922bac5dc806307260a8453b81f70d1a1a2c5ce8bdd2e864f7c94f4393854229dc5f48aeb00c60d245dc804503ee0e4c287852517c22f343698bdd253e0a8453b87cd256a1426ba185088b430314284c29d17390e4e1508a7717d22bac0318349177204f4197804529261f9c44f81f7034f16845f5404597d22f940d392c9054229dc57581f30a122f3403285010a5e2f8409f804517ba1a2c3d992ad07261cc4bcb89c2872714243d98aeb054229dc0f98bcd00ca14042978be1027e01145ee92ad277a1a2c5ef896307261a5403b87c48d2b002c00b870f2012285ca7b8e6487270a8453b81f3179a0194280813f008a0e4c5ee450984063bda0d3cbe917ca2f9c28481a717c11426575820326de2e9c19e8bdf073e142434a963f179a084c31a806904925bec0b4469584062f7c575936f073e04cc53b80632a9601dc72d46878f0a1a6c70a8be9068628dc280852725922f9206ac7a70d0e236c06a872711de1e1483346878f4e230447697ae8c9336641be92d126ed18fe5f38be52e5622844618f730c9218fc575464997ce1e9c70a832f06922bac5dc80632bad18fe5f38be52e5622844618f730fa6227c44487e70cc607ccb4e87851c2a18d403194390f6a2f340e5895b02ca26ec5ef84bb1b82377c3c19358825304a429486310f5656cc3bc8bb917be1b7cbce8ba682532f9451181288c4f0d0c5754623a17a45a2302c11b023e2c3a2f8c11b023a2e922d8c5b10e321a6c06f952300fd16c631980df00ee1a6c1518c9121124abc133828f222116be03b8eda8b570f0c93145a9ae520a8a27ac047009215ca264cc650cc63182235c40b0c2211aa25ace511c7a09d472144b3896612d47fd415583ee1eb4031852706865adca3f93450f12072c0e38154898f2dc45a544c58b624a9a260c5011d890c8619086230456005c4a044ada4aa5caa253c283025e1a52217c077255d07160e29452836b07140da43d9838a535a1e2c1c50ff9074e0e281d2864707143e44307838a22b2158c4032e11089e029822a844701fc29e4201885e130426384c9200d070e0e18d0717aa163c67941c39c5e35f467c4197844e070c30682a100e6065c91892e71342181438287070e12192c33580b92a3e0804253822329e20ac4bb085f12516103a158d3512a6e12b43a18e4c8447089c0cb92310e121c141508073134219aca8f81c325ce192c05c8201094e4d4431f4201830238ca0cbc22700e61ec40e1873112aa0ac4343860d0cee) (ReplayFast.packedGroup 6 0x2d7c31a836716c212cc46088db2e4a197a1b3cb6316ae1294022858f070206445af8663096622fc46783eb0dc20d9a259c19116be18d47b98b62894b06445af863516c62d5cb9b8b110dc2129445f8f72894b2d8c1be819116be198c40988cf2e460fac2e280950ad21d44a058b3689075d945a2447fae56227c45088db1186240a1b3d7ef162106460c88b110ec62d8a0c8cb5706ce2d741508a6108fe2d84b9b834b008a3d3c2c1809b16c616940c8447f854229841b38b5d03ee1ee45b1858108fe350402280b90b4a399a23fc32f068a3b34593436786ce0a74580847f2a9657dc5b08b5916ae1bfc96c979d065e2c9c0a1821b062220c446b963116c511febf782a1168a2d8431b89510b5d0d9e2808367168a11fc9648b5c88ff16e449543678a024b245ae87b90b720d9c5aa847f06961f7223fc2a114c2031c3dc8d41008a246c5b1436785424ab41b38023045d11067b8908304ee47fa219d4c523ca287c4f34425803e09b21b3c6750c1e215ca74800d06ce09b21f7c0852cd50f3e25a865d11cd0a361e18d9316d90a260fe859925d10a1636c8b5684df278c50189fa849f376c3878562848b11fc3d086f48463003400a843b1161085e03592c683cb065c29e41d394260a344cc8cf117a2242c67c416f87be14c41f1416b8d1a1a2cafc415d8a4a05acac6415983fa16640db409381260a6c137809101a235e40f2951709b5024e6cf829b04de034404992af02a3531430f8486812709bc068829b05420d141a48d9f0126136c63b910b02b20544327815d169a0dec4f7890c82bb0a8467b867482b30d1403981ff1c8e216c22041518cb2054435783132d9e0f3c7d182ef2d2242920a8c2a1065e2a7460b8b0f134e318434187ab0d3e230446388bd100a236c95a973318ba05344ce816f02a2085c1188eb52d9e3f64883815d0626093c126901312be44ac37e825682a30e1c73d90371f4609140a88159050a074a118c2671d3a08c414443cf84ce0bac7dc4093ad5e0a6c13783cf29821554a6280931db2117c2a943cf853615541a48319063653146f68fd50441024e1c58389063220bc4ce809310f90e9e3278a9d18c22c3c547815518bd0d8e04483632a0d0e6e3b6840485e7025466742cda84a0882163c84123c25972159c2b3009640c2159c03704d50ac6025826a855f10947a1426b916601d200cc00b0032005c92e898482630b3413582c705e60abc35482b1081a04c4a1d83cf0f2a0e9a158c26b058e0b3417982af0d5619ac011839b0562183c03983bf259228c415942af8046183c71197112c7619c4b838521079e10341c582af1b6d0f3e4e68536874f09ac01182c707360b34158803d0c1e116403983a702665374aa7843b1f920fbc335943b079e1aac35488d109b2098a1e7ce991cb215d21d3c26b00460e6c166860f074e04c451487b500fd04c6011803d08b25f74387829d071204c21d3c2f304d6008c163839b059a0ac430783cf25920fbc1d3840d05675974420829d05650fbe1c58a28879f008c30783cf2c765c1c4e6807e879f008c201943b06961bea179c26b00460b1c16682b1007a183c03982f30cd61aa435583cf13aa240498185f32a4d0f3e0eb81e3248635aa179c023073600f4307845900e655f432d8efb00fd0b361358023058e0ac401e860f08b201cc1fe839b059a36741e982f32eee1c24abe8e230cb622a2179c38b00460e6c01e860f00e60bcc335807e85e719c47db85f50d521b0c24e84fb2486562a166c26b00460b1c1cd83fd25921db43078073059a19ac35582f32f0228c41e0d65d2d890e6e17d86ba85e70b343b682b115b235da166c26b00460ff430784592afa388cb88867125e2154434782a2855f0d2c15742c784d6558c01142b1830e09ae15086751bc6147a0bcc7af285e16fa087cea9051e3eca06ec6f12c1a3fea05acc81190a2c546438a950f5e143c7cf40598a5e24da01dd5eb13d100863279204803f007c08780592ee202d401d903526721764010403b8076016400f81fb1345016607780b5021e00ec434801f014a03c4075807307c253a406e97cb004e05e44ce80590d622364400830282f353a42ec80ef0042043e01d8869021e24ec06e410f860a0ac44414109857e3b94161401f817203bc00f80b52981007e05a801f02f1037605a801f00760f84a7494f10bb64a84084810f0356090c06e8e592b4e1c8a06ec1ab1cba2d24a808fdb0876253407580dd052a4aba121d3311299043e084801f29d2177405a803b021e129400e8017073602da087c01f29d2176c95093e7016a04244da8483131e32546348c8318ea043c8f141e18966488c2669002821f320c63485791915042609980b529e2007c084810e82b7046c590410f931e32542bd855724190426a7485dd0c5a1294274951b021e267205ac01f016a168a05dc2c905e60b9205ac03b079e00ec9f3801f10d24e5c94283c10bc202d42cd87f9284a06c44c7852d0a6602ec5f182cd04d6585c0848667191504268088275204502ee4d881b1060a0c0c18a8449132502d60d8898f035206bc15080eb014a292c3c980b500a64aba010d31f255d007e01d83e1003e21a41e09397250a176c2f08021036206bc0d480bb054203ac121899d0ff2056c9ea810909721e4c525415b814a0a840d781b1092e38c4219947b090e)) (q (ReplayFast.packedGroup 6 0x5b120a5c0a9010e0eec72641478042022c0d581a50c76007c0398187081a2bf404286a4811706ac0d2863b003e01cc052809315fa1032010c021003e17241a684c10072569c0d881468043007c2e4834d098206ac0d2863b0072253421d808b2b4e01cc0d894590de23b2416d8295298a103401041478de20b6c2ba92028117007c01c808b1d72051c15080392b4e06940d5829d068a0e6450786010aa9051e095808b054200e4ad3801f0b9201cc0d281ab29e2065c0c381750a3a051c14e8a0f2d89051e6f9814d14a20f5c0ed408b8542022c81281ab034a00e4ad3808b087625340f18147026a05acbd84147854201cc0cb866b0cda11841a68a3d1db20a744fc408b854206940d5801f00e60bec09581470296061c0458afd000a344c1ee408b8b92065cb2e94f100e606c401c81930c96539404592e4832705ec26d8e4c829717240a590792cb9052e15080390599051e15081a50356180400f85c900e602a46d980532e6e0f0200fc01f028e06c44e9401f829603ac0a58073014a03bc0d881a52996007c39e8147035600e42158afd0b9a1ef20a5c14b0e6a1cf401c95a7028e01cc0d881ab048e02a412185db0bd2194c1a3853503260abc1a58aaf0d22384456686a4868f06ac39e81b10b99090e0a5803903565cdc12186a4848f00e481280b7073a0d1c4eb414b828e06c40d281ab02961cf427f8187048d13fe01c80eb069610aa0a5c14b0a72061ca65867482970a840cb81870a71051e01c81b109fe052c0398679010a051cad0850d0a42154227fc50d007213fca6e85410aa35cdc29e4541834a267401c84ff035607a408380d72b4e0e64290c1870d4913fe01c81a5133a06ac41781e90a1a01cc290899509fe14f40c385411126341415145418a4257ec27f4521834a26740d58005263207a4957851f852a5312286c1b1298113ee45b802289eb1434a47931d127d13a681d8575104d136e0bd8fc88987153c26144278382290421344d98162035a26ac33b1c4d133628f809282ab18cc0aa43218f1e0c82262c7ab0b1912e60ee88f2811b1934046414b83ae052a252c0ef25b509762ec825c893b1c3424e43bd87fe0ef2201c6110e5d08b60ef822c82d70a840b5437185f654aa1b4d47b02fe1b241b243618a2a2172196ce770d250c963a28980863f08fc6fa42e9944e3d5a11bc23709a9052e0f1814a84bb17943d1422d83aa27720bace21008e012400a85b2805300a412e8403041900a6014806f80ee17fc1d7826c805300a4201806b10823834116806f060a0ba418f878d0f2e26cc6a0855d00fe276c96d829d28e653640ba431f805201bc174830500d63834420831f0f6a1d7445a838d25b615740ea836909610c7e0148403045a01bc174830500d63834420807f13b61ee414e86a92e0a1504a39855d25b605d2174c06b1082259c03f829d2e0a51cc4f242d185a20ba47c9417586023f3c49789991a3e133c5d5809b063d01be035803500de13d44bb89751c1a05d2116c06b1c1a08b401a897500de25dc27a81758e1e0cb40ba422d80d600a41b8822d2e224bdc4b3807e845b00a41b8804b00d6210446894e71c1a100c20083e50f720a741168225278213142ec85e305ca12940eb8325060a4a0c58c95391e965d441b044a58f720e321b0c6091ff60d847a5823d21264c3c83a43718c460dc425244b59ff644d4167892e84bb08340358022841b024c03b40298d96012c135800d11a200a4a738a4f041a536c4d686bb0872097434d82a10d5619ac03b80231a8e1bac1f287190c2a12d484494db29ce012c1358029001a234410689ad08721aec527825d0d360a8403b80230d56351c33583e50e321bac30a84b50c7241a225ac4b50fd10976711855904b912d611e86391a3d05860b0830289671e84bbe44a59a464292241c09325b1101e48d8e350392245444e43eb8f5251920cdc89f113a1f9c3f88167038e066a1b3c5832aae21242de42ab8b265302142d75b2eb9097e068806b079a4e7435384071c165a5a0d3c5b504d506461b38b5d16c606445af83eb14c2069c59b837728a22d5a0d3c36716ba2d8c0d3836716ba2d8c0c88b5f07d62984821804504be5e6c15282ab160207ec0fb8663259a206c3c58485113e2c443c18681106a5cdc0c68dbd16aa2d8459380db0e3e379409d86b084bf0d9c5ae8b6303222d7c1f58a61208601140fb866316b6097c3a7881b1b7a2c44b9b828516c10aae1b38b5d16c606445af83eb14c2198c34182ab24d64d641258b372762097a1f5c29b07d601145b1819116be198c1b38b5d160223d493588bd117e2cdc95a88cf02fe120c5aa80cb05163b2c1258b2727620dac1ad818d04be1d2c5b08b110db626da241c3eb008a2d8c0c88b5f160249ac59b817f2bba0fac0228b6303222d7c580926b166e05fc07681ff0cc619d48ac809311e601ac7e843eb96c606445af836716ba0eae1c081f10b12198c24287831ce10d9eb9283ab06ce552c5a243ab96ae0eac022891716c20fac5ac86ff16c61b640c88b5f0f4e5edca4788d711c2211c7e28b5b090620c495a888d2f3a2c9c94d93d12e762c02241c19116be2d8c3d38b550d020f6459b93b124da5e621f5c36709050eae5b1819116be198c1b38b450f762d5c3d38fef25925d9471b8b610a022d645ad86d907550d9e5ab8b630322) (q (ReplayFast.packedGroup 6 0x65c069800b004602340888674801708bc03b80d3011a002c13680d3032e08bc151829508d21c4ca87931f1361002e00580d3032e08bc1518295071202340f2910b01e60d1418c8313069220bc2d982d3074d03ce0cb80d3011a08bc13b800b03ca16dc1518297052a0e241c586752e22388c21c931f0456089c41785b329aa22bc157832105a632441339069210e41040798f9a84cf099c11f8e9a84ef4224888826722f9079619580d28017065c1c580d30c1e31dc1ab86751452118c419800b08e1034e0cb822f255e0a8c0f2802301a624c46d680371c1a25ea0f2c22f085d034e0118467032e008c30780d2832f08bc1738197255e00a403b839b10820acc233829d28e643020cbc2e70d521aac0f2831b00b6065c0118459081a14143128276832f023413681e50636016c1c981970a390c6e04682e7045e0c6c01180771cea3a6c1338c90863701cc23380270751079618d808d03ca09b218dc08d05ce044401142e785ce023c957808d06361094011431b85ce023c957808d06360ebc29d431b853a0b9c04792af0d5614f41c483490ab50b9e35582e7255e02341d9831b07260a7424d8389097213f41d78cfc87275b1c902431b8d560b9c95783b30d52531494491e511f249fc18d839313cd0ece036843308190b9e1178077073600dc17343af832e09b2195c08d04d909de3618926848b007c099422f807e024a0e8cb1b066e31320a0cb1d066e313a070c37f13dd037e3a98b2d1485025e3238277090100960708ce701be0cbc01282a1053a4b6455d809d1a2a019c06287410f9a1f4c95a88a1032201dc37296c10ef60502012cd1701c2339c0e88d150f5e18d406f81911c7e391404b81f50dca31a4b5b889d2e6e1e0c4678045004a346a0e8d72501bf037c0c8417980ee4d34106829b033a531485a40df81c2339c06f8abb0542024c68b863522ad037e0708ce700d2037c03b81791d6209cc73a417981c2037c03b8ce700d2038c3ea88c71c964f9c75881792e06345c957829d298a06720bcc2751ce90386070821320b20df468d40e198d2064468d80e11a2e31b40e88d1502f22aec0aa90431a325cdc0224179876e345c00d8683032234540fa8d190fba383c1a1861b1f9a00c40bc8caf1a22343c0bd814d0489074668b8c6d03221eec0e88abb2c7e006c48e8d191c1e0d0c3418d112f6e3f320e8d54b01be345c0c88d1910be38ec0e840e198d20644150829d1576027403181f3045e4b64afb832f068a34440708cae845f0a8455d80c50322018c3dc8d1b18d234541178d190fba0cac657818d078e33240528044845f5cdc1a5804502f608bc37b92551b7d0e7609d84e2812f345468c81910fba05540fa96b7012e2aea1ccc4bf02a301a40338a64809f08940278150868f3e64356434186fa303a173d4f900450b6e1a0915485a32d4452f85b1169d0b36b6782751fa10af61c481ce855f07ec284801f25d102960f78e0125620292128c589080d0666031837b04a204640cc426f8d021ebc439419d87ca067403b8dc284cb25d421b419d9b8e370c1f28093033a4544077823d1e1906766e18029130d06562f482bd04c9008e01f802282632b246c18220822f4bf402b40a7806a09ac4bb83ae807f01ac053803f0536405a053c2a100d600fc02b81170bda5c444ff846308ce0ff405394c100d62b4402b853716320b8cb6080b303f2089a08bc03f295d03c61d9849d21a900fe03582a10cea00fc6bd8194807f0a84711806b022e00fc13782af02620674a7884091d1e149c07891e5050631ac2f7419d833a0abe15082af0ce909be150867504de0abe23484cc84df0a8433a806b0bda029c204803f0536149a0cec03f0bfe3a62053c2a10c1e53c41ab846315a2262a01fc19d054219d42b48131007e17b471185ff03fe1334230819501d64e7406c80a7131106762b494c10165045e30682a100e60674b888e230e661bb204bc6830035010e0f6850f1c02227c3f393bb113a21b444d889111b622245048115022e1ea42c386ff0d461b4436b94b12b8e5ccc02183f10c2e09bc46f887f0f86002442885d7012e0eb420d844e84df4eb437c84170791093e1978d40848f000c1fc424580d635eca4283cd12f257720c2c33b0309090e19d8a5284831c24b1e41db848208e418841b7887219d44724193832610120d0c92f096a0b9c1684193805210220bdcdc104de15b20bacea31f7d05ae71193750ce9052e5e88ab319ea2bfc6758e1f19f1051e03181a0826b07ec0c085f3003e06da013ce0d108200dc02580268157108ca4240a58b12026ca0a408b8de244d2043c0ab014a06a42768fd08043178c216401f803e17240d281ab0072569c0109737125a1ed4a6e894d026a540431d9633010e3874115808b081e0fcc3a196c481172814308846b048a0f8a043c1ab00720084b9b87b5003e53740d2863b2b4e24b42e481b11c561cdc6ed84c2804300e400f85c900e606c40d281ab0042537417d808b014a02a4043882f02f613c431d840d0a3a0eec8e78ed71de212fa045c03900425374083801f0b9201cc0d281ab1b662bf430c8053081a1474b6240218072007c2e48073036206940d580210c76022c0a386030ac2093c04391d90f2a2bf420685232cc608820a3c0210356069431d801f0b9201cc0d88039028e14740a58db300a6) (ReplayFast.packedGroup 6 0x13c6ab87b51ab2010c67a8019158e019412781cc809f35640218cf500322b1c5ba806506860732021cb750036010c69885b900322b1c0f98063253e1f343e9883d114253ec6ab87b5010e357c02783cb0ad2256cb9b8c8706920abc09a8cb519a635641b98d4c810f00645638063009e4f82021cd5900322b1c0438c872e6e355c02197291a8a04fc23740879ab21ea400c82a300322b1cb948d4500c638fc499401b9aa2244400d406996ea355c00c8ac71aa255bc05285eb19a6227c0c687e7196a3c7419d8a53054a132a030c58524ad013e3d48d5880870064151403b8f52161445c401b8036321c00c8ac7004a027c6ac8c6d06fa5c8c40b87d500322b1c5ba806301c5006e33a8019158e009404f8d5918da006c7aa837719a62574a058f2116ea018c728401b8032250c6368ac7003639f40318b748037085400c951f18da356416482a3004a063c5638a2b145a006c6a892d92f3a2dd400f8cb500c65eb47318b391a9a1afc1da828f1dc63b4c74980fb08320874a0c401bae6e355c3d28019158e027c2c2925916e9006600c80ed003207e4034803f00d600ec00d828300e6010ca608c6d009e0344b6f825d010d013e00c80431ab21eec71b8d4d0e9e01a401f806b2a96355cbb28d450dfe1e949648501298215a401d8c6d004a006c1c38d310d0a104cb5c8825038a334c11c83d11da5010e6a88b750086355cab7804f046a32d2027cb7503ea00ec0128d5918da1614b2b884d113a334c467818d2bfa321a021c0192e6e321c1098069007e00ec6ac8c6d06fa418200cc019065e2ff4034803f007600946ac8c6d0b220e0496c85a5231d00665fe803b004a00646a8858700861404034803f00360184669804f04964ec42ce8e5c809f006c01d802517fa010c28080191aa20184669858716ea07b403480ab2b72321c0c68cb5009e34c4184828a809f07fc14180d1042e013c6bc821b2762167485540ab807600943fa881504fe3562030c24d2716573c0b883750eee2d9200cc0430a0207fc5ba8bfd03da01a4035803b004a006c1c38a2b145a5304296954b0ad235146ab813f0dfe02ac6438019014202bc9dd816700c2017408a80cb19a609340b88375270e04a43f987ef0192222441e800929624f1443f86b50931032e034803f00360a0c0c68cb5044a086c38184c701d6092c6bc969f0d0a34c2057c7e30fca20c43f8938719a60634b258cb4815701a4aa58d57298215a401d802516ea04e42e787e480871d240ff801b0506010cab78d5f01fa52bc6f48cb50696086c50981331f55010e5fe803b004a35442c38b7503da01a400d91550086351412f8d310d0a032c2de889b10e211ec1e18df3196a5844509834b046a355a021cb7517fa07b400d813f0086355c1a58349190e284c65a816728ba5512021cb7517fa00ec0128d51145628b40218d5880d302ac67a803b16ea024c034867518da05e475740ab865e2dd41a194af1aad02360998a131f9d019e64381331426195a01dc1ff16ea006c6ac803b1aa224443f0889725922ff46a6856903da0e043a7817300ce14b42998d451aae04fc37f87a51bf20d0c69880d1042e28d404a819f06c21fca033c03b0906354201dc03b012652bc049808d0b722dd46ab853d0686455201dcd590076321c5ba81f50b7201ac01f80671a9a15bc0558d572ade5c0444d8891019a02bc4df8ad1025903366a68d590f5216e45fe859f070252749d68095279902ae01d83b7190d00ee3d48b7505920df405580671a9a1d3c2b783e91c7e355c01d806b003602bc38d8d7b1a621a143ae8349048e32d42d68d44815716e45ba808d012602ac5fe875d1aae14f416d40ab819a2dd2046c50116ea33d4aef852502463542033c06716ea006c03981ff0fc235446af808d0b2e2ff46ac8e01113620f49fe8cd3015634c40678c87019b38fc33740ab8316033403587fb084603444a28f99140203646b0814e811b07fc5ba87e11aa207d40338d5f019a351409f801b050601ac0398791144a334c0468d311312108c06892c70c7a03645e9408d80360e1c5ba80cb2d56208c76f8bfd015e03b40da4067815634c4033859717fa356404680cf96ea006c4898cd3031a5e6c65a82a5027a0cdc6b4821b061502366ac8bfd16ea321c09980e080cf01cc0468bfd00ce34c46ac801b05064b2c4898cd2811b00fc0fc871b015e242421480cd03c6033c23a80f11b661d5c1d883fd13a9019e1e68423279100b600580568047118405c400b811a01cc033971100161ccc4d7400b80165304046800b00ce1ecc33a80d30e6a28a4307802d2e2208bc011807702d611742cc834b02660a8c93283db033a3cdc0a5830c81a74b24005406780ce0234a914067845e008c046800b0cea530448884630b26019c1a2971100ee034c387813681a7002c04680230cea2444a608593045e118c033845d00ee034c16882a306064994b3f8f370295034e0ce88f9255d019e03b81330eb6074c50989990c6a019c76d408d845e008c217800b0f6e080c14e81110936255425c826101a6023471b943d2a3203ca088c3131b1d023604680d3045e2702079c7611251034e00592c900524abc06984690655034ea60800a804708bc00592c9030e008c014860f01a61edca60829d08c613ec00689c30936397a069c00b0046530423186748017))))) (q (q (q (ReplayFast.packedGroup 6 0x39c08ac125000d04460058345045a1a92075c02720b2023c842800b21164224075834b05ee423438e8767172d03ae84489f320ee023c84283ed1f36039c38c83492526420c31484af0a55039e84480e70c221f7a068c0d1086e0b2401b898f05a6184436084a7071609ac1c48047039d009e075800b004e041c3e7402793e651e41c78283025e009a083c275056503ae01b80ea81f7220c06992af051e03b2069c0d301f64abc441849b07120e2c07884b906c503f67d68da707160b8207dc0d301e703b444140f186260e241c58d8e81a7033c01b80d301d603b600586a481d70ac421b40d381a6033a073d08d131e5382070ca9d08061c7484640d380e6034c1508027054210dc005884101b31ee41a340d381a210dc106806b0545034601b82b0819f45ac83480cf04ea46ba067d1ad20d2002c11e9148807f00fc03f40cd809a09aa065d4ed2c660afa064c5590c1a09c205ac11d078902be3a2872120762a72055c2932055029605280ab1ff60bb472940ab85d60bbc73f40a59fb211dc1788e6e801b0054006826a81332e440318ada80d30ca42894067acb6046c08e8bb080b32dac08d8bf2809f1f2c0e08107040100961a28160800f001c02c809c800f006c003804f17f6009400c8d55018a1a0ca0b40598036001c02789f117f6009418680df0032355448586631a9601642d393a51a5d016605c817b0b4a19d47c3404f809e0d2c3da80590e1201a4027834b00b20064003802501321ebcb9588a10fa64f84071809b00ce2fb204cc05b073214c402b406780320094b9588a10fa61ed4186801b000e013c1a5805900ce0274071809b2e522f44b9d886080cf1c2406f806700d314043a34067818a5cac45087d312b6019a02cc02500360c3400380df003201a404e80590f5e1ce4bdf4069809e009400c87af0592006c186800701be1ed402c896912d62fdc39c8063027e5cac49993e1113e226c450833717da1f9c444883d0fa62eec34b816501ce038c0c686ef039203040618099178e1d2c1cb941909c203e43c2835904f25a7202cc02500360c3400c90431d760292027c02500360c340038019009e01640348bab17ee1ce409f972b113e1f9c0318e4080d3006c003830d01be00940278059003204cc03481191902143c052c6892e5501a600c87af061a01a41978349089a24849f28c8080d30c347e780690a1e38fc6404069861a5cac44f88a10fce1f4c034809b01c901a60e5806302c9016609980590619013e003813300360c34027805997f6282c642404f8e12009400d830d000e037c3da80190f5e013c5d580631c7e05745e8853100b202743cf8bed0d02031c94f88e90f9a15a4438895b0e7e364c23c800b0786104427b899b1b82102c252847280b31ed402c86dd12b62f4202cc3492c562eea027c0070266009418680192086013c32b8c8a804b001c53d801b158a2b2c1d58018800f001c00c9737152a084c3ae8acb06fa198c02c400783f65cdc00d830d003207cc01280690f5e018c3ae835b065e24cc00380a50ad20abc09a8c8b1972352466a8d4f0b520dbc94c8d35108a1f5494f40a580c64b344749321113e072c04a87e702c6044c99e8c8b014a0dbc66a400780320c34012806900361d7419780630f5e07ecb9b80ab259a23a4990889f039602543f393eb02c6140408981b323de3a440c080a50cc6006418681f300361ed49ac87830cf636f400382ef29fe02d2055c75d2e6e15a409a856b0cc60df41098058814b018c3d781f3259a23a444f93ff0396031c3f3809d2722322c69a8e410d2e1b4c75d406980365cdc642801904263554331837d0eba01660059060804b006400d8eab2e6e0c340318077004a016418680191d5633ccb9b8c5b1c7e24cc67787090f6a198c034800b0d76388c4fa890e80b30c34b9b8eab004a018c3da863500b2093c0ae4059990a38fc7b9821326d100966458d5519f238fc0ae401b861a006400d9737004a322c56582131c7e018caa58cf90c6a092440488050fd6230417a97031a920164636402580361ed49d0802480cf0e64073402580ce006400d867518da0092043c875118e528a012c025061a07ccb9b809f2a9601dc1cc92eb00d3316c1be8eb680cf006cb9b8a950032244433a837d0cc6019caa58ab280cf0f940a880771d6d006ebf780670036552c5e8401b861a006c4cc806507ca082c00c406780320c3400d804f133207cc08c809b0cc64bacaa58c5a809f300408c8c8a803704cc7ec801b18020dec645401b9fb20df4824401980362ff400c8066808714cc9d985c68033021c0348d450286010c6ab83390e020e146ac87a505920064563801b17fa07bc5158b7500c6145494688fb009e52cc30b862f19a61f8c4188885112250dc27082a525ba5e6c3a68d4d060e19049d6406996ea01a405292c880d300645638063010e35640218d5700362ff46a880690d9e1352052c019158e018c0218d57010e0ce46ac87a500362ff40f785010a5a2c9493c40879ab2010c6ab801b17fa00645638a2b196a2dd41a2818d19a60de40b88751009e351494382a506b2211445185eb25b23542027c17107060d0c03187a503de1bfc09f8515296623ec9a082dd06461f8c31b862b0c5e1b4406180c7107a0f641e4864327f5010e6ac97ef1aa20064563801b04a22ff200dc01b16ea) (ReplayFast.packedGroup 6 0x49454841ad824a29ca0d5c12514d506860928a66833f049452d4197824a29ba0c3c12515c106160928a7e82fb049452b417b824a2a020bcc12514f905c60928aa682df049456e416b824a2a920b3c12515bd05860928a7882bf0494541415d824a2b6a0a8c12515a5052e0928a68828714d402b4129a47a3502077c5951e1901de0778076823f129402b40bf85d60b5473540b59c9e09e47794093813e00ea046c11f1a16024c05f8d03169e02d40468bd700321ea4abb907b06f204f446e40bf9a06342c5a78019016a2f5c08d858303ea02fc44e87f1265a33140948c61031a0cdc6554129867a2d3a05ac0b501261d7205ac1291a12024c00c80b5023f024c96c40b59a06146443140939a162d3c05a8019023e340c28d81f52bc2227c3f3809306960d1455b8d091956018cb75411f969e02d4bf795df169e02d400c97ef01260d146848ab719561e9436c81f300c6061205ac11f17ae006400581431a162d3c630952b016a007c37085768287050c00c8c61169e047c5eb809302965404a2a8d0b0dc205441ad8e2b053e1ed472489d10a9d05460498ab72bbe018c775414b803202d46854143828631841be8d0a82872d3c0498077023e2f5c00c8c61023a3f64a8086f11c3a0d6c11596ce823f31841bd801918c2047c0c789e8827302cc2cf8e8e826f1e74182412f83623fe2096c275227904a66848343169d03be0778286824b00541d0829b050e03bc44192af1b6a024a091c0150742271a066c03301990466189883e80a7014c07440d1851e126c06841158c16084c1fa40698a2601a42858742810302049df410d848a263a06cc10d009e1a9404280d882230f941fb820d1db904360278cce8217042c7bb8f45047a3c52085c00b199d03f6027867481d71614b4983ea809f03d402780fb080a0a8407580f5805203f2027c04f00522b64073c00b2d81013e02780f50542039c354810b021a0444a89800b00e61aac08a83f92f1612cc1828324822b043407a82a10216318c98c4111aec25032086c0f50216013c08680e7054201b4207867708b20084bc589a907f255948b2410b81ea039ca89800b021a042a027c10d01ea039c0059513009e042e1f1804d00ad013e005805701ea039c08683bd2a324b24039800b022a176c30689a1022216940bd804f05be412408583048223039c15080b92592002c4e2899f0b4a044208ac0f501ce1aac00586770c965e2c0ec838c822312f449a8f50821b03d4073951900163d6ca82810d060a0a8480a410d801603d407395191eb6541419240e781f6064c56c866b0cda01cc08680e70d561aa407d819300165b0420092c902221b1449387112cba179a088c0fb0326002cb608401259219ac33682a100e6043407386ab0d522874193811107a627dc2fa86c71626276c0d081eb147e4552088c0fb0326002cb608401259219ac3368073021a039c35586a9143a04440d0854d0bcd0446150800b01f6064cb6084011625043607d81930d561aa4150800b021a5b0420081110d8a1e84589830082230a8433580fb021a002cb608073032610044d0950516260c12086c0fb03261aac354866b0cda01cc0058625045247942fa847d0d7a0bfa085c2a12e0a4bf207ec00b110503ee1d0801481eb0a84075c00b1c49039e00586bb12b1034e4bf85448103133c25b8ff080ff023c03d40759d1236f2035c3150219019e0998fcf00ce194202ad60b16e5011e3328f9480232844a538a54800b3aec7968f248007000c6fb829b1391000e0398003008e007c0d881ab034a00e4008800501022bf410894dd2e0a0a8c3ae8d41052a1bc43c6856309d1014617c86f0808f011cb82801100a2011c03982a3052a036c449829102be5a6cb5789db2e2205ba023c00300160dc400880750716002c14e80472e6e10ec9568efc808f002c03985370a7a139c1fe86e90c261ab4b3495a70d99004600181fb008e007c0d2875d002207a2023c1fb082a000c6fb80f500e601543da87b9071600440f486b1035a05f40238d7f1b65011ea3b86f1036e01ac023807f1c461dd41d3406b88ea36a4561405583f61054035973701a60d2421d80550d6212c2069c75d00d735040fd80730006002c1b8801103d206b40be81810a7a14dc1fe83d511ca11d46d984432c2e483a008c4eb0a6d000e0fe87bb0a1a000c20a92d92982244471b800b06e206b41f08055063a0d141a4843b086a3da4b0b85768007078c0ef81fd1bee4b6400f806b0126000cbc8963f1aea04b47239305069a1884008406ba5b2007c005806b00eb0a8c14896ae80d74b6400587bb00a201acb2a8dd30d5901ae2968542808f0f94520804725b214f2023c3e500ae00d403a804d033900de1ff8056804f26f45904015804e033c01b803d00e6034c4ba89f3011e436c1c4838b2592039c1a5826b0092011c00a820d00d64bf42b982c72cba04d43cd8dc51321039e069803701c308340358db681a700dc957800b0d4a333c085824481a3021407e403784ca220a013c0cf01f600dc15880cf01a603ec0688027211227cc83b8f9b086e4084047908501ce41043bf908301c2002c845829d01d60cca070c9f328f20e3c01b826b053a012407080eb86960bf418140e1a592421484480e12e420452073c027011e42144f99479071e034401b80eb12ae0a7496481110862)) (q (ReplayFast.packedGroup 6 0x36418c408d81b202320a0c0d90281006e06c801a8033036400c438f81b2284a1c3c0d909910e1606c879285b3036416c438381b2193a151c0d905450de606c8d5e86e703646b2426b81b209aa1b7c0d917650d9e06c8b3e86c70364582436181b231ea1acc0d916d10d5e06c8b92868f0364605433b81b232f2199c0d91719076606c81d883a703640e941c581b207120c2c0d903090cae06c8b1c86530364647432781b23272191c0d916fd0c8606c8b30863b036457b416f81b205ba0b5c0d902d5059e06c816686170364652430181b22fc2178c0d9170d0bb606c8d6c85c7036466042d781b2301215ac0d918250a8606c8c10851f0364637427181b22e52117c0d91a55088e06c8d6e84170364671420181b2325a0ffc0cf189202020f8c43d23cd045608a818f017105d67df8e9502e907861be8c6683bb291c01241cd8dbe0b5c89a41c39642018c12f41af93b2540a066c0cd0809041e03b8ea68097012c147800d0bed02760678ea7013a041c826409d9d4e02748ac419b8c621eac294819b1192238cb9f948283371f5c3f68ad50396515a0c9c0b9013e042a04bc09703c2403c90e84bb245d050e04d87af0625001e06c8006822f1eb427a406f8a3601ba073c6070dcd01863d4806081cb036413840c9803e54d205ed2d90025027600983bf259101ce0f6819a80df07c41b3406d867629d2027c5152a1100fe07e91fe806f14c43cf403580ca0732016c1af05d90006267800080474b24009c01300e600b2009c02d015e002c06480130c1e5e1c1824013805a03240378501006e004c07e804f0cb200d46e183c309ce00fc00c8eab00462fec0fe97bb017a02745f693a50b3e02cc6dd4023809e01bc01680c9006a004c6e184e7007e006401181f9075606da01fc0cf1fca283425b82b48047033c016801300de00d46e184e70192013cb8880370cb2026c0f7810b00460afc08083df0102499400c8eab280a027201ac0370386013c046802d0a0203f432c803508ba11a4085803f2af61a0c340820124ca33b41058251179d00fe5ea809b03fd00d601b81c300de002c171402d864600dc005811f009e004c016814d03c602bc005803f04ee00d4abe86710642015a01ac00b0c1a01b401a8304807f013c01680af001603943069745007d03960f181dd009e55f45178670805b00dc00581170026013c057800b005a53fca918304805b004c01684ef0646013c00580e50e8a00fa072c04f1c46183418e86ec805b013c1918013006e02bc0058efb09f2548c0169763060900de0278e23015e5cdca8280e5006e01ba072c04f0016088c02b4073809e004c29880c90445004e00980ae80432e541bb8b3e802f12b40724013809e388c01085372e6e005c0808012802f032400b4013801601cc01080c90a6e013c4d980132e6e167c45a80fd0e1e562c07383bf08020bc4b8e40e78f6a39240734021804201cc0058745006f013c01f4021809e01ccb88801301fa002c30684470dda0a84abe97370b3e02cc0168143006e00841854143880a119c74c40738026127c005806f064e14d40398cfd00de002c77385d280e7004c0279737000e167c21340138016004c03781428027013c138801301fa4e94039804f2e2254dc0c98029260a039a039c04f1c460d5c30797072b9900765e4809b045d004e039804f1c46007400992f10946002c18083278192015a180c00b060202ba039c2b3003b03f4027971108c60074039806f04e24e94a9b4073805a007607e804f1c464bb422e800b0a6e03244d9856703aa1ed41c6401780160c12009c0fd08ba4f5402797110016003c00e8017002601cc3068795015e20ec522432588ba530207ac24900ca2c6a057c0f5015d0b0e3d5869e815f1aec00580af064e0ca419282c28653002c1598056864f0c8c19283272c1e518a193c04f1d4a00fa192c04f1c450c8e005806f00ad0c8620f8270863b1ed45144201985a30ac100904317350c6e9aa972a8633322c00c8bab190a410c13240c9809e0322189c8ff03922582185d2c308d90a9609982a501b90bfe04080ce81a70bfc1364089852202244d880d286132d4c183c063043504960fc8e3b1a91008e09280228133049404c42ff824a2782142c1250509006e092801a81bf049406f4007824a001a08bc125022d0bf609289a485f304941f742f5824a116a178c12519ad0bb609283a48447049411142eb824a255a173c12510f50b7e092875280e701cc746401380e6004a16ec125103d0b6e0928b2c85a3049422442c7824a254215fc12529a90ace0928e0c856301cc4e542a5824a2662151c12524bd0a86039977c853f0494a8f429d824a59a214dc1251b9d0a2e092930c850f0494983427f824a3d7a0dec073037909de0398678816f049405b40b9824a02e2138c125054509b60928a6484d704945364267824a2462132c125152909860928a8c84bf049454f425d824a2a3a127c125151509360928a968493049454c4247824a2962117c125155508b60928aac8457049452e4229824a2a12113c125155108960928a62843b0494538421b824a2ae210bc12514bd082e0928ab08403049454341ff824a2ad20fec12514f507e60928aca83cb049455041df824a2b020ecc125159d074e0928ad6839f049454941c5824a2a6a0e0c125154506de0928ac4836b) (q (ReplayFast.packedGroup 6 0x31fc183826f012a1044065400980ce010c12f81f70012009cbdd88a5184231fc2c593a50ae9009e0218b2100ce146c64540098086019c022878b001218d408e400980ce011496693590d0219ec3c1878503ee1ebc9ff80090086009c3d78c2118fe31cc9d2972928f2036c64d8c930786498463e8411038e1522013c067008a4d6434081f70f5e4b349ff8043184231fcb948026808b010c12f400980ce010c12f87af03ee4b349ac878b013e495c44f889b113a229c9ff87850f061a0433f867d12c220f4448881310da07240e580c10186017c2298455072a0fdc2fe809300c2151c2108dfd10d61f1c02287ff055a049c00486b880c30e5403084211bfa21943e3884b0ffe124c1d64093840a082413e4061892a212c1d68491091e4c92004c5fd07ee0e540308045047e09f410483510012024c210886710ca22ec42580e712e603fa049c547092a2334073406190d6234c21080e70a8d011640882550275010e03387af0756198c02180f503ee162c966939126b21e2c03a889f113a22849ff83770f0a1a0433f867d0bf61f9c41a881310da230c022809f00c2024c92784550182017c1ca83f7025a04ee11f827c825b082412a880f101a214c45586d50759011602289ab183231440f081fb01b61ac4603813b153a1d741ad8191065e311c0b18257061d03d61238067008606d40968585075606b4331961d0dc655ecb52889f114209843c286810d0620d446181cf0452036c0fd86b10276301c54e875d06b6091c197824f03b65822021c66300ce0eac009804322fe0ddc07a81ad04c207ec09e815b03ea091a0add5c3114a3db4b4e889f039e08a43c2888928f2036cb9483c30d620e74126413d80ce091c096c51b04c9010e033804304ba091c33187af0dca062445040f58cc6037403381f7002645fc1bb80f50eba04b42b4856f026a0abc629412d8f6a198c0338013090a01d4906867b0b2e001c00a84b7099e47fc7fc86c3260503d600980f50c662a7207ac6632421010e33180dd00ce004c8bf8043153a265c07a83830ed25c9a021c75d041a010a07aca9d00ce07dc03a878b2c1a2bc2065c5970302032c0dd40dd80ce03745db80f5025a160418c412d976e1ebc0fb92cd090a4ffc3408b99274a2ea207ac0dd176e198c03387af03ee2ebc3cc94bf090a01d43c5889f11424ffc34086cf1112230c5cc8ba90c6a301c5d28a9d2e5251e44b38bad07862b9475f8ba281bb019c04d904301ba326c2b881c32641037607a80672086026c3d7842301ba315c9cf85690626056c18c40dd80ce410c1ba80dd271903d6033904301361ebc63f80c712c203762c18c8a803704cc00d40cb8ac21d5c23940818b021074590406781960204033832f03a21c2cbd3408180520c9c65080810cc6004c76e40cb80ce5d4458d406780ce004c064c6a505464aba033c067064e092458d80c9183a031430e9439189a1f541a488c7098a2a72064cb1b00ce0e241c5805b01920c9c12480cb18f2037454e834d1c76086464640dd80ce016c58d83270492004c1a48c4d194204f406e87d505e6038a06ec6631072231c6cc8f730f0a3cec18840cb849207cc1938681253e1f544638d991941032603380c918be0c9c31a801322fa083477982751cf5032607a8c5e80cf019c75380818492018c58d406780ce027443b40678eba019a03ec09d1d4d01ee71d8c8080870a1476e401b871e0374185400fa5b25304964807b001e164c2cc8043069604cc00d82030f7654ac29784a10102005203dc00f0b261664021834b0266006c964952b01f601dc067819d0fb206e403d400faa96002c96494c10a5e032470183bb00fa0ee400785dd25da1102064d2c90e6a0d2ca9594c100ee032c00d800b04061eec09680ad03c603241178dcd1da2111479c8284845f194c95041e39ed208c421a412d801604cc2d180b91ed2152c09641b9850a0b9c1bf811c82ef05dc07240cb858e064403b834b1d62032c147837d045d032e0dc80cb06fa31620a9c6d90aed04b64f6844b019d01ae0f1806a813b027409680290046539c11b409d825a027401480231e9209cc8a2412d825a027602d809d00520e840a980cd1e15054e014802302a50c6e1a18b0a85c70b8c19b8356811f065c19b817080970a8404d816e8053023c21b802929ce012cb574309864a004a141c28301c902f600580bc860f0c1c1854005800a198c1bc41f9803234d46aa941d03f10c1e12f8ca1283a31fa153c1850cc6057a144cafb0cc60c7210dc21d02d3198c1354165823a198c046411d81962d4a083c0c727b237c2065c1651a0e5c94065850102ca4b2468340cb860e041c0658cc7060e0594683800b023a08340b4817f015a086c286815919d25d2c9f38ed08437059468380ad0406257497482892e1233a4118843f076a125ca3d4169860e04741068eb118ca0dec5ed40cb860e0c2408e820d01950476046834b0d32086a065ccf918ca0c24183808d023a05a43f1883101960d240b68d0c819731941a7830702ca341c65682a72cca574467f8d0d0a5e032c750421b843607cc046834b068a343465686332bb50c26183810682cb0c245a98393011a086c0fb8dcb2b860c6c44f81cb0fce059467c811b023a2f6cb9b8c648727086c0468d0d02aa2d4a06cc271023a006200ec0d90039008606c80208633) (ReplayFast.packedGroup 6 0xd43d38665002a027c00797370012084c1be8281102a23bc02a4035972e003c5c84001802a027c0728035002a07dc01f804307ca011400083ea808b00fc00a866528662db2021c665002a50cc0fb92eb168d000633288a111861a8444e886d0216063c2dc801303ee161440d8075241a11542fd8001025d00fe3328035031e00540fb8439008600fc1e69263082203ac00a8047008a4b32023c89d10da0114229403f8d2e16e4009801502164994a3c82d10ba25d8417a80b71dba033c01c915f21163fe408a972b240e228427388c3007e288435081110241010e01a80431706199400a81f707d6161440d88a10012230cb9b8c071701010e33280150872011c02188871116221443687d31136038cb95805b24ca1404207841107421142023c10b28f20b442e89289255d010e00a83e500861614022c57f16f1010e332943303ee1ebc966804724ae25849ac889d03960304061805f0f0a19fc33e881310da024c22a84530bfa018420885ab09c900d600a801b8872064a00ac26b006a06ac00a801b02f900deb9480e4806b00540be8035029605cc135800f043a086c0cb87a7070215f44be945f11da236c96494c10a0209b424686d90342052410b86310e4a083a01ac035055600d400a817d032202e410d80fd014209ac00781970c663e2a01ac01502fa06ac135801b8756087200ac043008a005410e80350356004c00d800904d6086c3da80e500ca2274109826d0dc2160484f85970322587432485030d02068401b822480cb233c40980150436087400d800906fa00d40d5821304f6092c9d8822b0ea21dbc1364015843a05a40a5801b00120054370826c802b00d40d5856f0e9e0114021826b0f5e1dac6de88f111de06fc4518847118616ec9b08501091601940d082410029019601a81ab0a0609b2022c01b001200d402281aa8087010c10e4045832e000c13640438086231c451803504d606ac3d780450b7616041364045806a0a6c0d54043842e09ac10d9702806b003c00d86f1001208740cb86db04d602bca60859906a6064200dc21b043a5cdc0cb826b0c66006c96c81ab032e09ac13685190b025a9200dc21d2e6e065c005801b003e0bec0a9826c8037002cb9b819704360874021801b04560ddc01a919680370c0c00d82b9056e0abc4ae8dd708ca0bfc1364043ae6e065c1a2819f0e020cbc135821b0d9e12a200dc19104d6006c10e80ad2e6e5e740a5819701ca18cc34e810f044900d636c826c803709ac0c881ab0f5e1994136857f043a5cdc0cb86d90a3205142dd8783113a233c4db4015a9460892001c6df0e3214640018015006a122c2518043008a0194191972b113e236c00d40658dbe005401a848b0e32000c25180430c89011632281a080870b24167808a806b005400185190b721c6429b811305921bc4134401b8c661caa00ac01b0dbe0054022889d1142233c461803515f63dbc18e4035806a010cb3f82c924f60054022889f1102122c38c86f10006044c28c85b90dbe14242b4859709a2004c0c8920f242a152c0f840438dbe146400a8045113e236c38c82c90de2000c0899135039a0b3c482872b0c66036201ac71905921bc400181130a321eb42dc86df006a010c19a872911c2228c022821d0b0216ea022c51903ee5cac28882708087067c1908b350b02206a01ad49724fe14f401483fd03fd000e0018015843a00d436f85190f5a09ac2dd889d1f5e2282001c6df0a3200d40fb88f7113e236c00a804306422204269848b05921c643788ffb0266011493f8003292d011602181f7006a1b7c0228322808700d440d86df0a3200d40fb88f7113e2204269848b11b6005444d88710e3216e459a80431706011619f8116808749fc38a814d292e14f4b47828c806b1b7c28c8581043a12ac138401b8592063c0998ae6802b0cd439440098012003c54e8035017a006c0218015061a0064022976500f50056004800f1222585c54e86d916420024185800f153a00d400a8d631c760e8c63f8c9300560472021c0091222003c37883852429006e05e8009001e010c00d8009001e1bc4032960d04a5019600a83a100124b2400786f1164204cc0e1975100fe145a021cb1500860116004800f153a00d462d80190686066a021c0350012003c54e9765190238ec00c40358012003c01a85692982002201aca9d038a18cc01a800904be1e9c3318f73048e22fc46792c90ee214043c0878313bd00d654e81c50c6600243dd8a9d04be00d40da93a1054a099201ac1c50012097c33092d9065e1a8446088bf11b6233c3b289b70db20992013c701067218cc51b400981ca00240e28067004e0a3c18582c10655009e0048067004e0d840e2830b06561ea403193e10a360062013c009038a019c0138a9d06160cac3d4825100c60dbc1ad8141006a24cc04697290651009e00481c500ce1c64013972928f24e9419482d90786080437f87c1113e222426e848d0031009e00481c500ce0234b9d83fa801300240218067004e0e1c12f87af16424e4c032827900ee3ac2013c04300ce097c0fb87af008a4b349ff8c2119162c8428d80271936020463f972928f2324c1e1848d09bd020612f81c327c1009e021825f0012594c06e80670026009a022c0431916097c004965301ba019c0fb87af002615d459080810a364ffc6108027a74a)))) (q (q (ReplayFast.packedGroup 6 0xa841808d97030900ae0158bf302aa0582015d5c311421f4c01886f302f5009e001805315ea2be4b9482db00622bb200bc52d0a6200b428082df004e0054186809b002e2e3c001801501ca5ca40838b66802f005404d8003007201943d78583002e0c4c1bd80c700125f1c072972900c2016419c8b28804f14b416f8531005a140401380690056012c00c8155046a0792025c7ad0236160c47b889f11421f9c46d88c30486012c1a186330ce601cc39682790f0a0b0a025c21f02d500ae01582e30032012c037406980725f1c50a800880571ebc0158cb7051638e4aeb402b8f5e046c2c18e57113e1f9c0a1808f14a605c2013c52d0a6200a42808069023600ac1ba80bd004e0a1c66e805580360f3a013c03906f60024be3838106ea0c6c02a8a530fd62384013822280ab0704654833b00c618cc00d805480d30b7c01c80191aa606dc3d5819900c618cc00495db2f8e32ca015c52d0a6200a408d80691d620a1c0388fcf005602f45614071817a3f6401583710aee1b6404c40698a5a14c401c832f2b3a0c6c6f540658b060192029cae3063a0054bdd8af4805b014c03880690012039400d802b03f600b403a82910526021413180bb0caa06ba03ac02901e501c6038973701ca006c0158291052602141319525006901c605e86a480d30e2c016406780725c5a032c003271a0052030c01500062d9c23f8b6a80bf08e405e803902ae406a02ac0bd0169014e05e8cce80a302f401c8236808b00e403b92ae808702f4510403f8f561b64ae29376807300fc96c803900163a7c072403f8026333c01cc03901a203b201cc01b0cd2539c96c80131f0a08ec59c403580760e2c1c480bb03ba0022000c001032100b6015875d007d00ae015824500120f9c3ae802d020a1bc481d402dab4200ae080801f0eba04ac07281a50a1a007c0fd803901ae029c0f4805701f634e429e401b806a006c080803903f6007c3ae81290a1a06c429b80e5020a553c51d80d7010a09dc358401b808a07ec021800b005600b400d829f05a201440c6814f0d6201543524051801e0024378810c805b010c01a802d06961cec0868008805b00ac29b80348057010c022850902fe00b401a852d0a620144004834d0de214fc02f82bb01ca13640154051806a00b429680430016011428481fb01f603940159729016202a413b86b10112060c06b402b81ca00d414f82d10056166a021c0450a1200d407d802d00521d7496c8d4100861e34a378d39136100ae1c4838b0055011601a80290172011415f8060805b0394028850900a600b407e82d100c31a9407492ae80a700d40fd80fb016202a400d846908be499429a827701121a92028c0b900a24994184803500520322028c03500a239cc01492ae80a300d401480fb012a51e40ce8165023a023402382fd07022f3c2d381f315d1011e7588047002645fa023d2d90016329a01ac047006a062c0bf808325864b2409c4047806a05fc02382bf01d100d601a805700a207ec31d4051823e00d601a805500a24b249d88023149a02cc72e403580a200d403c95a306c900d602892c9006a01841c481e900a6063418a814d10f20022029c4a505ba2154bcd836500a604e2030c03500be00247b5834500a20afc16e80e5071207a40a7806127620dac3ca879705324794aec406180a20b7415f803500be00241a2838903d2053c1c580e506064b242528023012a0be408c81e71f5a02ac12c807109e6121c51981eb1196167c0598061124607e2030c0d30abe3acc03182751cf1017e164853f069a0c54416405585220392028c1fb0c76011c02992ae808f008c3524035801e1ed4023834906960024122803503f60abc31d8051287a51ec1b48e2b0eb23d3420780690b950146072863b048a00240428fad05220ba44d880bb1b922ddc5fc80b104ee103c0344035808e0d2c122800906921ed4007802305ba129402880e507123eb4151829105d25e6c6e480350d5e5b3c18f8213017e394a01ac003006a3f42028c34b00120d243da836510aa0cb2023c7b51a82047a022d443002500d61448af30069010ea92803a807f1bc401dc2e5060a002201ac01506f64e345c8890b170900ae9d8875f03163eb414882e10d6e273c0f44021831a002200dc17f0a1a0562001c015003209c400d8003063a0e04010802b05e21d3c0b9974d001e1fdc1ab88f1059500ae0008191055600861388003063a00541288332800700ac13880010322000c3da9737001200843a782f10b2e04d46a04021803209c41be83330f5200540fb801b0ede50b4478400384e200ac199801503ee006c00c800103220d5c0018009006a00840c6832106723b3201ac01906ae1b6400a81f71eb21d3c3a882f106ce165cbcd850900a24642015c0011222064200dc2710032160440c83328003000413880150002006c19981f7013e0fac2c286670076227406280c710da0d8ca18835880370054000809f087203f4138866700360c7405c940680370004007835704e2199c00a809f015a0bc42bc874f061a1b644db88ed11e22224423886f00360c8cb02808d005657541ac401b8dfe141c1aa4001802a006c21c80fd0002199431992108003000421c80e5006a00fc5c780ad1712010c1bb837d168200240c68045021e2daa022c7a70cca021a021c43901fa19948bf403f8002) (ReplayFast.packedGroup 5 0x4ca00ccf391f75005e1c582bc802b005c00085b90a6e006400387b5000216e400b802d017a00844b3802b0b4a167c52680152f365e6400e82590946115c39a82b1004e0bfa015c0210032001c00d8017005a00ac1a58133001200c4251839e806302f404b402b8032008401680e50f6a0e340ea89b306d602f412c82b10076009e09981372c71008600c87b5003600042dc8017005a02f401c80290e761cc41c681d701ee00742cf80b3079e3c3458f805e803b4ec4bcd97990156024200cc0010b72005c01685010a6e0b6c00380e500ce0074af085810f5222743f888cf0042000c00c8185060200ac9f0401987020062010c6630912229411390431789007616d80210f5e570c45087d3004e00741ba8b43269608b2013c15f15f6068c5fa4021856a059c105858301360dd4414401d8f5e160c72b938d00ca2274116811b109d0066b00811b265a007200ac59f149a0244bcc40018a02009c000801500420bb40e9800701360064001858f0702046c0a34021804e00a400c83810cc6011a00cc019002a009c01480210012220c1a58b96804300e4014837b2d9d00660138001017a00a40ae806300aa018c758837519bd005638c80270002005c29b4001802e00a42808031000200541c080190cc61e941f286330686035475886d70db21b44031805d03be099c1b68fcd0d0219f433f83c880331e940f6801902361b641a18eb12746018c0ec4015800202f4014801502ce018c758837500aa082a00ac0010062005c28087ab03da18cc1a181250236005402781510332018c004834500f900561a186330f5607b4036804f197500060188017007200a4280801500060c34000809b03de1eaca6085690b2600dc5c18b8b0c6600849c38b4300360aa2010c7f30fde222446d8891040e37444628b35067e00845a14037800600541c0890b16f618cc37f803e8063003c072802d006200540018b97000209fc0f7890b0b4e2e249d28b6a8063003c05e8039005200c40b781870702198c6514031805a00a4031800f017a00da013c017005a02f40148501004e003cb92803102f62be403180379d6201542e14031801e00c405e8039008600dc1448fd0808702f401c82a71fa100de03181f3006e0b5c15a86ff027e1e94b03403783e6018c007888f0c6638ec0b695db00125e745de403197fe2bbc0fe80191c762fda015c00300c60612013c02d15ea00b40bc8347002e300c01480631c763034013807d1d620d2c1a08008804f00b41a3832f181e198c0214017805a1404298852d002e009c015834702f230341418ba11ac65ca45f7402b8a0200b4298852d002e009c01b80df0056)) (q (ReplayFast.packedGroup 4 0x7c308954d05a500660158027003e008c164853f002e0062013c027081d003e00786f0804f00ac01182c9071208c41c5802f1932266c30881bd2a9a170413186f50bca1e84018802728ee00f44b88103081a05dc50d4027859255340134031852e0392017c2c9071208c401780192a0200f4108854e805f0e2416480170a7e00f44a6851f081900ae00a802a805b0b2400e8018805700ac6ea8022805700e401182c9004e00644b2840e8033006cb678019014a05d411c82ef1f21009e00d96cf0d5e3f7c16a8026802f03c414a8297002d008e0118044804f394c11c8f908047008c00480290245008e011820d01f60334667402381f6103c022401b817a00e416680290046006c01c80ee804b00a403b835f06ba0b840f480a305260a740d3401b804e016c03b807d120e002c01483e50066039405384a5128e4b241c4801b031e0acc94782eb29ce035c020804d035200ac1a5802d006a0094149849d2cba0882016c34b059210e400d92c900160bdc07d85f9042a00bc13a802d09ae5974a928130805f45f47ec9057129e08cc01780f9216100b62fc802d0722212c3df803121d6382486c403184664a448ee402d9a3a471a015c2130011009e11e832f0052008ca73881d046d00062dc804500024b22010c2e306860ce4190401d805a) (q (ReplayFast.packedGroup 3 0x5674010400984b6002400840058f6a256c0024009af8e0022003c0450036008c16480170052038400c8389056603ec006800f003a4a3c31d8049009a05fc0c081a92ab241cc9778dc909f2001cb2e401d859232644ae81b314725aba006c023002e0b240708019071603ec1598029131a14fc196800d1cd2042496484c08033005c252838b0712008c164801701c200a407d96af001a006416480e105a50036159800d07160e24164853f065a1dcc1a68315004a0b1446a829303290066159806b2cea0c5c0129558802f006401182c9002e54ac016401780460b2400c801d002e0b4a00cc0230056009c00c840f0592) (ReplayFast.packedGroup 2 0x1402280150002000c02b833f0139000e0018045002a000402b809d06620cf45cb8003008a0054b078b348007001c02280150002000c02b833d0139001e331805080030004002c00b000d00060008045002a015c04e80390026179c11b8005001a198c004400d86e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33706 : (runProg 6 (evenMask 217) (s33706,get4 s33706 0) p33706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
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
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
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
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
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
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h40 h76 h82 h84 h86 h88 h94 h96 h104 h106 h116 h126
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s33706 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,(R Z7160 u116 116),(R u1 Z5 1)⟩,⟨(R u79 Z793 79),Z4582,(R (R Z7822 u40 40) u104 104),(R u79 Z793 79)⟩,⟨Z1853,(R (R Z5177 u106 106) u126 126),Z1853,Z1853⟩,⟨(R u49 Z2546 49),(R Z6532 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3710,(R Z7270 u82 82),(R u65 Z221 65)⟩,⟨(R (R u22 Z1102 22) u24 24),Z4766,(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R Z2024 u104 104),(R Z5566 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2814 63),Z6764,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3886,(R (R (R Z7437 u40 40) u94 94) u104 104),(R u65 Z434 65)⟩,⟨(R Z1338 u82 82),(R Z4957 u76 76),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2242,Z5779,Z2242,Z2242⟩,⟨(R u63 Z3025 63),Z6897,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4318,(R (R (R Z7717 u40 40) u94 94) u104 104),(R u79 Z648 79)⟩,⟨(R u22 Z1520 22),(R Z5045 u76 76),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2360,Z5992,Z2360,Z2360⟩,⟨(R u63 Z3237 63),Z7026,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3540,(R (R (R Z7181 u40 40) u82 82) u104 104),(R u65 Z30 65)⟩,⟨Z961,Z4644,(R Z7841 u116 116),Z961⟩,⟨Z1897,(R Z5430 u126 126),Z1897,Z1897⟩,⟨(R u113 Z2634 113),Z6628,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3761,(R Z7289 u82 82),(R u22 Z267 22)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z4831 u106 106),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R Z2131 u106 106),(R Z5583 u126 126),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6813,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z481,Z4036,(R Z7487 u116 116),Z481⟩,⟨Z1382,(R (R Z4978 u76 76) u126 126),Z1382,Z1382⟩,⟨Z2258,Z5807,Z2258,Z2258⟩,⟨Z3087,Z6917,Z3087,Z3087⟩⟩,⟨⟨Z696,(R Z4368 u126 126),Z7744,Z696⟩,⟨Z1712,Z5098,Z1712,Z1712⟩,⟨(R Z2398 u126 126),Z6108,(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7049 u82 82),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3593,(R (R (R Z7220 u40 40) u82 82) u104 104),Z88⟩,⟨(R u20 Z990 20),Z4700,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1932,Z5506,Z1932,Z1932⟩,⟨(R u49 Z2712 49),Z6716,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3828,(R (R (R Z7346 u40 40) u94 94) u104 104),(R u15 Z302 15)⟩,⟨Z1283,(R Z4883 u106 106),Z1283,Z1283⟩,⟨Z2149,Z5650,Z2149,Z2149⟩,⟨(R u113 Z2947 113),Z6842,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4096 u76 76) u106 106),(R Z7639 u94 94),(R u15 Z525 15)⟩,⟨Z1410,(R Z5000 u76 76),Z1410,Z1410⟩,⟨Z2300,(R Z5838 u106 106),Z2300,Z2300⟩,⟨(R Z3119 u116 116),(R (R Z6964 u40 40) u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z727 15),Z4424,(R Z7763 u116 116),(R u15 Z727 15)⟩,⟨(R Z1763 u106 106),Z5128,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2478 u40 40),(R Z6232 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3320,(R (R Z7100 u40 40) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3654,(R (R Z7246 u82 82) u94 94),(R u20 Z155 20)⟩,⟨(R Z1072 u86 86),(R Z4742 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1960,Z5548,Z1960,Z1960⟩,⟨Z2767,(R Z6745 u116 116),Z2767,Z2767⟩⟩,⟨⟨(R Z374 u24 24),Z3863,(R (R Z7382 u40 40) u104 104),(R Z374 u24 24)⟩,⟨Z1300,(R Z4903 u126 126),Z1300,Z1300⟩,⟨Z2212,Z5705,Z2212,Z2212⟩,⟨Z2984,Z6870,Z2984,Z2984⟩⟩,⟨⟨Z585,Z4152,(R Z7679 u116 116),Z585⟩,⟨Z1492,(R Z5027 u76 76),Z1492,Z1492⟩,⟨Z2343,Z5858,Z2343,Z2343⟩,⟨(R Z3175 u126 126),(R Z6998 u116 116),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4488 u106 106),(R (R Z7798 u40 40) u104 104),(R u79 Z750 79)⟩,⟨Z1815,Z5159,Z1815,Z1815⟩,⟨(R u113 Z2529 113),(R Z6408 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3420,(R (R Z7130 u40 40) u104 104),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3514,Z7165,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4596 u106 106),(R (R Z7826 u40 40) u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5186 u126 126),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u49 Z2550 49),Z6548,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3719,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R u65 Z232 65)⟩,⟨(R Z1151 u24 24),(R Z4806 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2029,(R Z5570 u106 106),Z2029,Z2029⟩,⟨(R u127 Z2837 127),Z6769,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3990,(R Z7442 u94 94),(R u65 Z446 65)⟩,⟨Z1343,(R (R Z4965 u76 76) u126 126),Z1343,Z1343⟩,⟨Z2246,Z5786,Z2246,Z2246⟩,⟨(R u127 Z3050 127),(R Z6904 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4332,(R Z7725 u94 94),(R u79 Z659 79)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5049 u76 76),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨Z2364,(R Z6036 u82 82),Z2364,Z2364⟩,⟨(R u63 Z3245 63),Z7033,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨Z35,Z3559,(R Z7186 u82 82),Z35⟩,⟨(R Z966 u84 84),(R Z4660 u106 106),(R Z7846 u116 116),(R Z966 u84 84)⟩,⟨Z1905,(R Z5466 u106 106),Z1905,Z1905⟩,⟨(R u20 Z2654 20),(R (R (R Z6643 u40 40) u104 104) u116 116),(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨Z282,Z3765,(R Z7296 u94 94),Z282⟩,⟨Z1247,Z4841,Z1247,Z1247⟩,⟨Z2137,Z5594,Z2137,Z2137⟩,⟨(R u88 Z2889 88),Z6824,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z485,(R Z4052 u76 76),(R Z7583 u94 94),Z485⟩,⟨(R Z1390 u95 95),(R Z4983 u76 76),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2262,Z5814,Z2262,Z2262⟩,⟨Z3094,Z6922,Z3094,Z3094⟩⟩,⟨⟨Z706,Z4384,(R (R Z7749 u40 40) u104 104),Z706⟩,⟨Z1734,Z5107,Z1734,Z1734⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6144 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3267 63),Z7058,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R (R Z7227 u82 82) u94 94),(R u65 Z116 65)⟩,⟨(R (R u20 Z996 20) u24 24),Z4714,(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1942,(R Z5514 u106 106),Z1942,Z1942⟩,⟨(R u113 Z2731 113),Z6723,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3832,(R Z7351 u94 94),(R u15 Z314 15)⟩,⟨Z1288,(R Z4887 u106 106),Z1288,Z1288⟩,⟨Z2153,(R Z5673 u106 106),Z2153,Z2153⟩,⟨(R u113 Z2956 113),Z6847,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4106 u76 76),(R (R Z7645 u40 40) u104 104),(R u79 Z555 79)⟩,⟨(R u96 Z1427 96),(R (R Z5014 u76 76) u106 106),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2319,(R (R Z5842 u106 106) u126 126),Z2319,Z2319⟩,⟨(R Z3123 u116 116),Z6980,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4444 u106 106),(R Z7767 u116 116),(R u15 Z732 15)⟩,⟨Z1788,Z5135,Z1788,Z1788⟩,⟨(R Z2502 u104 104),Z6260,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3327,Z7106,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3668,(R (R (R Z7250 u40 40) u82 82) u104 104),(R u20 Z161 20)⟩,⟨(R u22 Z1082 22),(R Z4746 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1970,(R Z5552 u106 106),Z1970,Z1970⟩,⟨Z2774,(R Z6749 u82 82),Z2774,Z2774⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3874,Z7394,(R (R Z379 u24 24) u40 40)⟩,⟨Z1304,(R Z4911 u76 76),Z1304,Z1304⟩,⟨Z2219,(R Z5760 u126 126),Z2219,Z2219⟩,⟨Z2995,Z6876,Z2995,Z2995⟩⟩,⟨⟨Z589,(R Z4161 u106 106),(R Z7686 u116 116),Z589⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5033 u76 76),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2348,(R Z5865 u126 126),Z2348,Z2348⟩,⟨Z3196,(R (R Z7009 u40 40) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4506,Z7803,(R (R u79 Z757 79) u95 95)⟩,⟨Z1821,Z5163,Z1821,Z1821⟩,⟨(R u113 Z2534 113),Z6428,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3436,(R Z7134 u116 116),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3525,Z7169,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4612,(R (R (R Z7830 u40 40) u104 104) u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,Z5190,Z1871,Z1871⟩,⟨(R u113 Z2575 113),Z6572,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3733,(R Z7279 u82 82),(R u65 Z239 65)⟩,⟨(R u88 Z1158 88),Z4817,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2090,Z5575,Z2090,Z2090⟩,⟨(R u127 Z2847 127),(R Z6776 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4004,(R (R (R Z7471 u40 40) u104 104) u116 116),(R u65 Z452 65)⟩,⟨Z1366,(R Z4970 u76 76),Z1366,Z1366⟩,⟨Z2250,(R Z5796 u106 106),Z2250,Z2250⟩,⟨(R u127 Z3061 127),(R Z6908 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z688,Z4348,(R Z7729 u94 94),Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5053 u76 76) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2368,Z6064,Z2368,Z2368⟩,⟨(R u127 Z3250 127),(R Z7037 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,(R Z7196 u82 82),(R u1 Z45 1)⟩,⟨(R u20 Z973 20),(R Z4668 u106 106),(R Z7852 u116 116),(R u20 Z973 20)⟩,⟨Z1919,Z5479,Z1919,Z1919⟩,⟨Z2664,(R (R Z6649 u40 40) u104 104),Z2664,Z2664⟩⟩,⟨⟨Z291,Z3773,(R Z7321 u94 94),Z291⟩,⟨Z1260,Z4860,Z1260,Z1260⟩,⟨Z2141,(R Z5632 u106 106),Z2141,Z2141⟩,⟨(R u49 Z2920 49),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4072 u76 76),(R (R Z7612 u40 40) u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨(R u20 Z1396 20),(R Z4988 u76 76),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2276,(R Z5820 u106 106),Z2276,Z2276⟩,⟨Z3100,Z6930,Z3100,Z3100⟩⟩,⟨⟨Z715,(R Z4396 u106 106),(R (R Z7753 u40 40) u104 104),Z715⟩,⟨Z1750,Z5111,Z1750,Z1750⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6188 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3295 127),Z7067,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,(R Z7234 u82 82),(R u65 Z127 65)⟩,⟨(R u22 Z1031 22),(R Z4726 u126 126),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R Z1947 u40 40),Z5523,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2739 113),Z6729,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3848,Z7357,(R u79 Z335 79)⟩,⟨Z1292,Z4892,Z1292,Z1292⟩,⟨Z2157,(R Z5689 u106 106),Z2157,Z2157⟩,⟨Z2966,(R (R Z6856 u40 40) u104 104),Z2966,Z2966⟩⟩,⟨⟨Z567,(R Z4116 u76 76),(R (R Z7653 u40 40) u104 104),Z567⟩,⟨Z1452,(R Z5019 u76 76),Z1452,Z1452⟩,⟨Z2329,(R Z5847 u106 106),Z2329,Z2329⟩,⟨(R u63 Z3128 63),(R Z6988 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4456,(R (R Z7778 u40 40) u104 104),(R u15 Z739 15)⟩,⟨Z1798,(R Z5150 u106 106),Z1798,Z1798⟩,⟨(R u49 Z2509 49),Z6276,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3394,Z7112,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3680,(R (R Z7254 u82 82) u116 116),(R Z189 u76 76)⟩,⟨(R u22 Z1086 22),(R (R Z4750 u76 76) u126 126),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z1974 u104 104),Z5557,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2801 u86 86) u126 126),(R Z6754 u82 82),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩⟩,⟨⟨(R u88 Z393 88),Z3878,Z7417,(R u88 Z393 88)⟩,⟨Z1308,(R Z4915 u76 76),Z1308,Z1308⟩,⟨Z2230,(R Z5769 u106 106),Z2230,Z2230⟩,⟨(R (R Z3014 u106 106) u126 126),Z6880,(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z621 15),Z4172,(R (R Z7694 u94 94) u116 116),(R u15 Z621 15)⟩,⟨Z1506,(R (R Z5037 u76 76) u106 106),Z1506,Z1506⟩,⟨Z2352,(R Z5871 u126 126),Z2352,Z2352⟩,⟨Z3201,(R (R Z7016 u40 40) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z762 15),Z4556,Z7814,(R u15 Z762 15)⟩,⟨Z1828,Z5169,Z1828,Z1828⟩,⟨(R u113 Z2538 113),(R (R Z6468 u40 40) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,(R (R Z7152 u40 40) u104 104),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3534,(R Z7175 u82 82),(R u65 Z26 65)⟩,⟨Z917,Z4628,Z7836,Z917⟩,⟨Z1880,Z5422,Z1880,Z1880⟩,⟨(R u49 Z2598 49),Z6588,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u22 Z259 22),Z3756,(R Z7285 u82 82),(R u22 Z259 22)⟩,⟨(R Z1181 u95 95),Z4822,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2108,Z5579,Z2108,Z2108⟩,⟨Z2855,(R Z6782 u94 94),Z2855,Z2855⟩⟩,⟨⟨Z471,(R Z4021 u106 106),Z7481,Z471⟩,⟨Z1375,(R Z4974 u76 76),Z1375,Z1375⟩,⟨Z2254,(R Z5800 u106 106),Z2254,Z2254⟩,⟨Z3071,(R Z6912 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z692,Z4360,(R (R Z7734 u40 40) u104 104),Z692⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5088,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2389,Z6084,Z2389,Z2389⟩,⟨(R u127 Z3255 127),(R Z7043 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,(R Z7201 u82 82),(R u65 Z66 65)⟩,⟨(R u20 Z980 20),Z4684,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1924,(R Z5490 u106 106),Z1924,Z1924⟩,⟨Z2668,Z6688,Z2668,Z2668⟩⟩,⟨⟨(R Z297 u86 86),Z3813,Z7339,(R Z297 u86 86)⟩,⟨Z1268,(R Z4867 u126 126),Z1268,Z1268⟩,⟨Z2145,(R (R Z5637 u106 106) u126 126),Z2145,Z2145⟩,⟨Z2935,(R Z6838 u94 94),Z2935,Z2935⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4086 u76 76),Z7629,(R (R Z511 u76 76) u106 106)⟩,⟨(R u20 Z1403 20),(R (R Z4995 u76 76) u106 106),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5831 u126 126),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3110,Z6940,Z3110,Z3110⟩⟩,⟨⟨(R Z721 u94 94),Z4412,Z7758,(R Z721 u94 94)⟩,⟨(R Z1759 u106 106),Z5118,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2454,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2454,Z2454⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7079 u116 116),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨Z139,Z3644,(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),Z139⟩,⟨Z1064,(R Z4737 u76 76),Z1064,Z1064⟩,⟨Z1956,Z5542,Z1956,Z1956⟩,⟨Z2753,Z6738,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z344 79),Z3859,Z7368,(R u79 Z344 79)⟩,⟨Z1296,Z4899,Z1296,Z1296⟩,⟨Z2191,Z5700,Z2191,Z2191⟩,⟨Z2977,(R (R Z6865 u40 40) u104 104),Z2977,Z2977⟩⟩,⟨⟨Z576,Z4136,(R (R Z7671 u40 40) u104 104),Z576⟩,⟨Z1470,(R Z5023 u76 76),Z1470,Z1470⟩,⟨Z2339,(R (R Z5851 u106 106) u126 126),Z2339,Z2339⟩,⟨(R u127 Z3163 127),Z6993,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4466 u126 126),(R Z7788 u116 116),(R u79 Z744 79)⟩,⟨Z1811,Z5155,Z1811,Z1811⟩,⟨(R u113 Z2525 113),Z6312,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3410,(R (R (R Z7121 u40 40) u94 94) u104 104),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3699,(R Z7260 u82 82),(R (R Z193 u76 76) u84 84)⟩,⟨(R u22 Z1096 22),Z4760,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2001 u40 40),Z5562,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2805 u86 86) u126 126),(R Z6760 u82 82),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨(R u1 Z414 1),Z3882,(R (R Z7427 u40 40) u104 104),(R u1 Z414 1)⟩,⟨Z1324,(R Z4919 u76 76),Z1324,Z1324⟩,⟨Z2237,(R (R Z5773 u106 106) u126 126),Z2237,Z2237⟩,⟨Z3018,(R Z6890 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z634 15),Z4184,(R (R (R Z7713 u40 40) u94 94) u104 104),(R u15 Z634 15)⟩,⟨Z1510,(R (R (R Z5041 u76 76) u106 106) u126 126),Z1510,Z1510⟩,⟨Z2356,(R Z5964 u82 82),Z2356,Z2356⟩,⟨(R u63 Z3233 63),(R (R Z7020 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4572,(R (R Z7818 u40 40) u104 104),(R u79 Z786 79)⟩,⟨Z1838,(R Z5173 u106 106),Z1838,Z1838⟩,⟨(R u49 Z2542 49),(R Z6504 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3458,(R (R Z7156 u40 40) u104 104),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3467,Z7161,(R u1 Z6 1)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4584,(R (R Z7823 u40 40) u104 104),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1859,Z5179,Z1859,Z1859⟩,⟨(R u49 Z2547 49),Z6536,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3713,(R (R (R Z7272 u40 40) u82 82) u104 104),(R u65 Z225 65)⟩,⟨Z1129,(R Z4767 u126 126),Z1129,Z1129⟩,⟨(R Z2025 u104 104),(R Z5567 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2815 63),Z6766,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3915,(R Z7439 u94 94),(R u65 Z437 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z4959 u76 76) u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2243,Z5783,Z2243,Z2243⟩,⟨(R u63 Z3037 63),Z6900,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4320,(R Z7722 u94 94),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5046 u76 76) u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2361,Z5996,Z2361,Z2361⟩,⟨(R u63 Z3238 63),(R Z7028 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3542,(R Z7182 u82 82),(R u65 Z31 65)⟩,⟨Z963,(R Z4648 u126 126),Z7842,Z963⟩,⟨Z1899,(R Z5436 u106 106),Z1899,Z1899⟩,⟨(R u113 Z2635 113),(R (R Z6632 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z269,Z3762,(R (R Z7290 u82 82) u116 116),Z269⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4834,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2133 u106 106),Z5584,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6817,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z482,Z4040,(R Z7567 u94 94),Z482⟩,⟨Z1387,(R Z4979 u76 76),Z1387,Z1387⟩,⟨Z2259,(R Z5810 u126 126),Z2259,Z2259⟩,⟨Z3091,Z6919,Z3091,Z3091⟩⟩,⟨⟨Z697,Z4372,Z7746,Z697⟩,⟨Z1723,Z5102,Z1723,Z1723⟩,⟨(R (R Z2399 u106 106) u126 126),Z6124,(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨Z3264,(R (R Z7050 u82 82) u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3594,(R Z7222 u82 82),(R u1 Z92 1)⟩,⟨(R (R u20 Z991 20) u24 24),Z4704,(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z1933,(R Z5508 u126 126),Z1933,Z1933⟩,⟨(R u49 Z2713 49),(R Z6720 u94 94),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3829,(R Z7348 u94 94),(R u15 Z305 15)⟩,⟨Z1285,(R Z4884 u106 106),Z1285,Z1285⟩,⟨Z2150,(R Z5652 u126 126),Z2150,Z2150⟩,⟨(R u113 Z2952 113),Z6843,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4098 u76 76),(R (R Z7640 u94 94) u116 116),(R u15 Z531 15)⟩,⟨(R u20 Z1414 20),(R (R Z5001 u76 76) u126 126),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2312,(R Z5839 u106 106),Z2312,Z2312⟩,⟨Z3120,Z6972,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z728 15),Z4432,Z7764,(R u15 Z728 15)⟩,⟨Z1765,Z5129,Z1765,Z1765⟩,⟨(R Z2479 u40 40),Z6244,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3324,Z7101,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3656,(R (R Z7247 u82 82) u94 94),(R u20 Z158 20)⟩,⟨(R Z1074 u86 86),(R Z4743 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1967,Z5549,Z1967,Z1967⟩,⟨(R u22 Z2768 22),Z6746,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3864,Z7387,(R (R Z376 u24 24) u40 40)⟩,⟨Z1301,(R Z4906 u76 76),Z1301,Z1301⟩,⟨Z2214,(R Z5706 u126 126),Z2214,Z2214⟩,⟨Z2986,Z6872,Z2986,Z2986⟩⟩,⟨⟨Z586,Z4154,(R Z7682 u116 116),Z586⟩,⟨Z1493,(R (R Z5028 u76 76) u126 126),Z1493,Z1493⟩,⟨Z2344,(R Z5859 u126 126),Z2344,Z2344⟩,⟨Z3183,Z6999,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z751 79),Z4500,(R (R Z7799 u40 40) u104 104),(R u79 Z751 79)⟩,⟨Z1817,Z5160,Z1817,Z1817⟩,⟨(R u113 Z2530 113),Z6412,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3432,Z7131,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3515,Z7166,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4600,(R (R (R Z7827 u40 40) u104 104) u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1868 u116 116),Z5187,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u49 Z2551 49),Z6552,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3721,(R (R (R Z7276 u40 40) u82 82) u104 104),(R u65 Z233 65)⟩,⟨(R Z1153 u24 24),Z4813,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2083,(R (R Z5571 u106 106) u126 126),Z2083,Z2083⟩,⟨(R u127 Z2840 127),Z6770,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3992,(R (R Z7446 u40 40) u104 104),(R u65 Z447 65)⟩,⟨Z1362,(R Z4966 u76 76),Z1362,Z1362⟩,⟨Z2247,(R Z5787 u126 126),Z2247,Z2247⟩,⟨(R u127 Z3051 127),(R Z6905 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4336,(R Z7726 u94 94),(R u79 Z660 79)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z5050 u76 76) u126 126),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨Z2365,Z6040,Z2365,Z2365⟩,⟨(R u63 Z3247 63),(R Z7034 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3560,(R Z7187 u82 82),(R u1 Z42 1)⟩,⟨(R Z967 u84 84),(R Z4661 u106 106),(R Z7847 u116 116),(R Z967 u84 84)⟩,⟨Z1906,Z5469,Z1906,Z1906⟩,⟨(R u20 Z2656 20),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨Z284,Z3767,Z7303,Z284⟩,⟨Z1248,Z4846,Z1248,Z1248⟩,⟨Z2138,Z5614,Z2138,Z2138⟩,⟨(R u88 Z2900 88),Z6825,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z491,(R Z4062 u76 76),(R (R Z7585 u94 94) u116 116),Z491⟩,⟨(R Z1392 u95 95),(R (R Z4984 u76 76) u106 106),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2266,(R Z5815 u126 126),Z2266,Z2266⟩,⟨Z3095,Z6926,Z3095,Z3095⟩⟩,⟨⟨Z708,Z4387,(R (R Z7750 u40 40) u104 104),Z708⟩,⟨Z1735,(R Z5108 u106 106),Z1735,Z1735⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6168,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3269 63),(R (R Z7061 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R Z7228 u82 82),(R u65 Z117 65)⟩,⟨Z1023,Z4716,Z1023,Z1023⟩,⟨Z1943,Z5515,Z1943,Z1943⟩,⟨(R u113 Z2732 113),(R (R Z6724 u40 40) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3837,(R Z7352 u94 94),(R u15 Z320 15)⟩,⟨Z1289,(R (R Z4888 u106 106) u126 126),Z1289,Z1289⟩,⟨Z2154,Z5678,Z2154,Z2154⟩,⟨(R u113 Z2958 113),(R (R Z6849 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4108 u76 76),Z7646,(R u79 Z556 79)⟩,⟨(R u96 Z1433 96),(R Z5015 u76 76),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2326,(R Z5843 u106 106),Z2326,Z2326⟩,⟨Z3124,Z6981,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z735 15),Z4448,Z7768,(R u15 Z735 15)⟩,⟨Z1789,Z5136,Z1789,Z1789⟩,⟨Z2503,Z6264,Z2503,Z2503⟩,⟨Z3380,(R Z7107 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z174,Z3670,(R Z7251 u82 82),Z174⟩,⟨(R u22 Z1083 22),(R Z4747 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z1971 u104 104),Z5554,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2782,(R Z6751 u82 82),Z2782,Z2782⟩⟩,⟨⟨(R u88 Z382 88),Z3875,(R Z7395 u116 116),(R u88 Z382 88)⟩,⟨Z1305,(R Z4912 u76 76),Z1305,Z1305⟩,⟨Z2224,(R Z5761 u106 106),Z2224,Z2224⟩,⟨Z3006,Z6877,Z3006,Z3006⟩⟩,⟨⟨Z590,(R Z4163 u106 106),(R (R (R Z7690 u40 40) u94 94) u104 104),Z590⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5034 u76 76),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2349,(R Z5868 u126 126),Z2349,Z2349⟩,⟨Z3198,Z7012,Z3198,Z3198⟩⟩,⟨⟨Z758,Z4508,Z7807,Z758⟩,⟨Z1822,(R Z5164 u126 126),Z1822,Z1822⟩,⟨(R u113 Z2535 113),Z6448,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3437,Z7136,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,(R Z7171 u116 116),(R u65 Z23 65)⟩,⟨(R u22 (R u20 Z875 20) 22),Z4616,(R (R (R Z7831 u40 40) u104 104) u116 116),(R u22 (R u20 Z875 20) 22)⟩,⟨Z1873,(R Z5191 u126 126),Z1873,Z1873⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z6576 u40 40) u104 104),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩⟩,⟨⟨Z244,Z3735,(R Z7282 u82 82),Z244⟩,⟨(R u88 Z1159 88),Z4818,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2093,(R Z5576 u126 126),Z2093,Z2093⟩,⟨(R u127 Z2849 127),Z6777,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z459,Z4012,(R (R Z7472 u40 40) u104 104),Z459⟩,⟨Z1369,(R Z4971 u76 76),Z1369,Z1369⟩,⟨Z2251,(R Z5797 u106 106),Z2251,Z2251⟩,⟨(R u127 Z3062 127),(R Z6909 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z689,Z4352,(R (R Z7730 u94 94) u116 116),Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5054 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2376,Z6068,Z2376,Z2376⟩,⟨(R u127 Z3251 127),(R Z7040 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3574,(R Z7197 u82 82),(R u65 Z62 65)⟩,⟨(R u20 Z974 20),(R (R Z4672 u106 106) u126 126),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1920,(R Z5481 u106 106),Z1920,Z1920⟩,⟨(R u20 Z2665 20),(R (R Z6652 u40 40) u104 104),(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R Z294 u86 86),Z3774,(R Z7332 u94 94),(R Z294 u86 86)⟩,⟨Z1262,(R Z4861 u106 106),Z1262,Z1262⟩,⟨Z2142,(R Z5634 u106 106),Z2142,Z2142⟩,⟨(R u49 Z2921 49),(R Z6835 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4076 u76 76),(R (R Z7613 u40 40) u104 104),(R (R Z508 u76 76) u106 106)⟩,⟨Z1397,(R Z4989 u76 76),Z1397,Z1397⟩,⟨Z2285,(R Z5821 u106 106),Z2285,Z2285⟩,⟨Z3101,Z6931,Z3101,Z3101⟩⟩,⟨⟨(R Z718 u94 94),Z4400,Z7754,(R Z718 u94 94)⟩,⟨Z1751,Z5112,Z1751,Z1751⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6192 u82 82) u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3296 127),Z7070,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,(R Z7236 u82 82),(R u65 Z128 65)⟩,⟨(R u22 Z1032 22),(R Z4728 u126 126),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R Z1948 u40 40),Z5527,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2743 113),(R Z6731 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3849,Z7360,(R u79 Z340 79)⟩,⟨Z1293,(R Z4893 u126 126),Z1293,Z1293⟩,⟨Z2159,(R Z5690 u106 106),Z2159,Z2159⟩,⟨Z2968,Z6861,Z2968,Z2968⟩⟩,⟨⟨Z568,(R (R Z4120 u76 76) u126 126),Z7658,Z568⟩,⟨Z1454,(R (R Z5020 u76 76) u126 126),Z1454,Z1454⟩,⟨Z2330,(R Z5848 u106 106),Z2330,Z2330⟩,⟨(R u63 Z3137 63),(R (R Z6989 u94 94) u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4458,(R (R (R Z7779 u40 40) u104 104) u116 116),(R u15 Z741 15)⟩,⟨Z1799,Z5152,Z1799,Z1799⟩,⟨(R u49 Z2514 49),Z6280,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3395,(R Z7115 u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3684,(R Z7255 u82 82),(R Z190 u84 84)⟩,⟨(R u22 Z1093 22),Z4754,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1975,(R Z5558 u126 126),Z1975,Z1975⟩,⟨(R Z2802 u86 86),(R Z6755 u82 82),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u88 Z396 88),Z3879,Z7422,(R u88 Z396 88)⟩,⟨Z1310,(R Z4916 u76 76),Z1310,Z1310⟩,⟨Z2231,(R Z5770 u106 106),Z2231,Z2231⟩,⟨(R Z3015 u106 106),(R Z6881 u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z622 15),Z4176,(R Z7696 u94 94),(R u15 Z622 15)⟩,⟨Z1507,(R (R Z5038 u76 76) u106 106),Z1507,Z1507⟩,⟨Z2353,(R Z5872 u126 126),Z2353,Z2353⟩,⟨Z3202,(R (R Z7017 u40 40) u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z763 15),Z4560,(R Z7815 u116 116),(R u15 Z763 15)⟩,⟨Z1832,Z5170,Z1832,Z1832⟩,⟨(R u113 Z2539 113),Z6472,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3454,(R (R Z7153 u40 40) u104 104),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3536,(R (R Z7177 u82 82) u94 94),(R u65 Z27 65)⟩,⟨(R u20 Z922 20),Z4632,(R Z7837 u116 116),(R u20 Z922 20)⟩,⟨Z1881,(R Z5424 u106 106),Z1881,Z1881⟩,⟨(R u49 Z2610 49),Z6596,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3758,(R Z7286 u82 82),(R u22 Z261 22)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4823,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2121,(R Z5580 u126 126),Z2121,Z2121⟩,⟨Z2859,(R (R Z6786 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨Z472,(R Z4024 u106 106),Z7484,Z472⟩,⟨Z1376,(R Z4975 u76 76),Z1376,Z1376⟩,⟨Z2255,(R (R Z5801 u106 106) u126 126),Z2255,Z2255⟩,⟨Z3080,(R (R Z6914 u82 82) u116 116),Z3080,Z3080⟩⟩,⟨⟨Z693,Z4362,Z7736,Z693⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5092,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2395 u106 106) u126 126),Z6096,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u127 Z3257 127),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,(R Z7215 u82 82),(R u65 Z68 65)⟩,⟨(R u20 Z984 20),Z4688,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1929,(R Z5491 u106 106),Z1929,Z1929⟩,⟨Z2700,Z6713,Z2700,Z2700⟩⟩,⟨⟨(R Z298 u86 86),Z3823,Z7341,(R Z298 u86 86)⟩,⟨Z1273,(R Z4869 u106 106),Z1273,Z1273⟩,⟨Z2146,(R Z5642 u126 126),Z2146,Z2146⟩,⟨(R u113 Z2940 113),Z6839,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z512,(R Z4088 u76 76),(R Z7631 u116 116),Z512⟩,⟨Z1404,(R Z4996 u76 76),Z1404,Z1404⟩,⟨(R Z2293 u76 76),Z5832,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3113,(R Z6943 u116 116),Z3113,Z3113⟩⟩,⟨⟨(R Z722 u94 94),(R Z4418 u126 126),Z7759,(R Z722 u94 94)⟩,⟨(R Z1760 u106 106),(R Z5120 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2475 u40 40),(R (R (R Z6208 u40 40) u82 82) u104 104),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z7095,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨Z141,Z3647,(R (R Z7243 u82 82) u94 94),Z141⟩,⟨Z1069,(R Z4738 u76 76),Z1069,Z1069⟩,⟨Z1957,(R Z5544 u106 106),Z1957,Z1957⟩,⟨Z2755,(R (R Z6741 u40 40) u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u79 Z346 79),Z3860,(R (R Z7378 u40 40) u104 104),(R u79 Z346 79)⟩,⟨Z1297,(R Z4900 u126 126),Z1297,Z1297⟩,⟨Z2203,(R Z5701 u126 126),Z2203,Z2203⟩,⟨Z2978,(R (R (R Z6866 u40 40) u104 104) u116 116),Z2978,Z2978⟩⟩,⟨⟨Z579,Z4138,(R (R Z7672 u40 40) u104 104),Z579⟩,⟨Z1471,(R Z5024 u76 76),Z1471,Z1471⟩,⟨Z2340,(R (R Z5852 u106 106) u126 126),Z2340,Z2340⟩,⟨(R u127 Z3164 127),(R (R Z6994 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4468 u126 126),Z7793,(R u79 Z746 79)⟩,⟨Z1812,(R Z5156 u126 126),Z1812,Z1812⟩,⟨(R u113 Z2526 113),Z6316,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3412,(R Z7123 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z194,Z3703,(R (R Z7262 u82 82) u116 116),Z194⟩,⟨(R (R u22 Z1098 22) u24 24),(R Z4761 u106 106),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨(R Z2002 u40 40),Z5563,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2806,(R (R Z6761 u82 82) u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z415 1),Z3883,Z7429,(R u1 Z415 1)⟩,⟨Z1330,(R (R Z4920 u76 76) u126 126),Z1330,Z1330⟩,⟨Z2238,Z5775,Z2238,Z2238⟩,⟨(R u63 Z3019 63),Z6891,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4188 u126 126),(R (R (R Z7714 u40 40) u94 94) u104 104),(R u79 Z645 79)⟩,⟨(R u22 Z1517 22),(R Z5042 u76 76),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2357,Z5968,Z2357,Z2357⟩,⟨(R u63 Z3234 63),(R (R Z7021 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z4574,(R (R Z7819 u40 40) u104 104),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1843 u40 40),(R Z5174 u106 106),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2543 49),(R (R (R Z6507 u40 40) u94 94) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3460,(R (R Z7157 u40 40) u104 104),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3510,Z7162,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4588 u126 126),(R (R (R Z7824 u40 40) u104 104) u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5180,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2548 49),Z6540,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3716,(R (R (R Z7273 u40 40) u82 82) u104 104),(R u65 Z226 65)⟩,⟨Z1141,Z4799,Z1141,Z1141⟩,⟨(R Z2027 u104 104),(R Z5568 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2826 63),Z6767,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3976 u76 76),(R Z7440 u94 94),(R u65 Z440 65)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z4963 u76 76),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2244,Z5784,Z2244,Z2244⟩,⟨(R u127 Z3045 127),(R Z6901 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4322,(R Z7723 u94 94),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5047 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2362,(R (R Z6003 u40 40) u104 104),Z2362,Z2362⟩,⟨(R u63 Z3241 63),Z7030,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3543,(R Z7183 u82 82),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),(R Z4652 u106 106),Z7844,(R Z964 u84 84)⟩,⟨Z1900,Z5441,Z1900,Z1900⟩,⟨(R u113 Z2636 113),(R (R Z6636 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z275,Z3763,(R (R Z7291 u82 82) u116 116),Z275⟩,⟨Z1235,Z4835,Z1235,Z1235⟩,⟨(R Z2134 u106 106),(R Z5585 u126 126),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6818 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z483,Z4044,Z7577,Z483⟩,⟨(R Z1388 u95 95),(R Z4981 u76 76),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2260,Z5812,Z2260,Z2260⟩,⟨Z3092,Z6920,Z3092,Z3092⟩⟩,⟨⟨Z702,Z4374,Z7747,Z702⟩,⟨Z1729,Z5105,Z1729,Z1729⟩,⟨(R (R Z2400 u106 106) u126 126),(R Z6128 u94 94),(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,⟨(R u63 Z3265 63),(R Z7052 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3595,(R (R Z7224 u82 82) u116 116),(R u1 Z104 1)⟩,⟨(R (R u20 Z992 20) u24 24),(R Z4708 u126 126),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z1934,Z5511,Z1934,Z1934⟩,⟨(R u49 Z2719 49),Z6721,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3830,(R Z7349 u94 94),(R u15 Z308 15)⟩,⟨Z1286,(R Z4885 u106 106),Z1286,Z1286⟩,⟨Z2151,Z5669,Z2151,Z2151⟩,⟨(R u113 Z2953 113),Z6844,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4100 u76 76),(R Z7641 u94 94),(R u79 Z550 79)⟩,⟨(R u96 Z1421 96),(R Z5012 u76 76),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2313,(R Z5840 u106 106),Z2313,Z2313⟩,⟨(R Z3121 u116 116),(R (R Z6975 u40 40) u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u15 Z730 15),Z4436,Z7765,(R u15 Z730 15)⟩,⟨Z1770,Z5130,Z1770,Z1770⟩,⟨Z2492,Z6248,Z2492,Z2492⟩,⟨Z3325,Z7102,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z159,Z3661,(R Z7248 u82 82),Z159⟩,⟨Z1075,(R (R Z4744 u76 76) u106 106),Z1075,Z1075⟩,⟨Z1968,(R Z5550 u126 126),Z1968,Z1968⟩,⟨(R u22 Z2769 22),Z6747,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3866,(R Z7389 u116 116),(R (R Z377 u24 24) u40 40)⟩,⟨Z1302,(R Z4907 u76 76),Z1302,Z1302⟩,⟨Z2215,(R Z5707 u126 126),Z2215,Z2215⟩,⟨Z2989,Z6873,Z2989,Z2989⟩⟩,⟨⟨Z587,Z4156,Z7684,Z587⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z5029 u76 76) u106 106),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2345,Z5860,Z2345,Z2345⟩,⟨Z3184,Z7000,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z753 79),Z4502,(R (R Z7801 u40 40) u104 104),(R u79 Z753 79)⟩,⟨Z1818,Z5161,Z1818,Z1818⟩,⟨(R u113 Z2531 113),Z6416,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3433,Z7132,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3521,(R Z7167 u116 116),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4604,(R (R Z7828 u40 40) u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5188,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2572 113),Z6564,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3722,(R (R (R Z7277 u40 40) u82 82) u104 104),(R u65 Z237 65)⟩,⟨(R Z1154 u24 24),Z4814,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2084,Z5573,Z2084,Z2084⟩,⟨(R u127 Z2841 127),(R (R Z6772 u40 40) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3996,(R (R Z7469 u40 40) u104 104),(R u65 Z449 65)⟩,⟨Z1363,(R Z4967 u76 76),Z1363,Z1363⟩,⟨Z2248,(R Z5788 u126 126),Z2248,Z2248⟩,⟨(R u127 Z3056 127),(R (R Z6906 u82 82) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z669,(R Z4342 u106 106),(R (R Z7727 u94 94) u116 116),Z669⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z5051 u76 76),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨Z2366,Z6052,Z2366,Z2366⟩,⟨(R u127 Z3248 127),(R Z7035 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3561,(R Z7192 u82 82),(R u1 Z43 1)⟩,⟨Z969,(R Z4663 u106 106),(R Z7850 u116 116),Z969⟩,⟨Z1913,(R Z5472 u126 126),Z1913,Z1913⟩,⟨(R u20 Z2657 20),(R (R Z6647 u40 40) u104 104),(R u20 Z2657 20),(R u20 Z2657 20)⟩⟩,⟨⟨Z286,Z3769,(R Z7304 u116 116),Z286⟩,⟨Z1254,(R Z4848 u126 126),Z1254,Z1254⟩,⟨Z2139,(R Z5616 u126 126),Z2139,Z2139⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6826 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z502,(R Z4064 u76 76),(R Z7587 u94 94),Z502⟩,⟨(R Z1393 u95 95),(R Z4985 u76 76),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2273,(R Z5816 u126 126),Z2273,Z2273⟩,⟨Z3096,Z6927,Z3096,Z3096⟩⟩,⟨⟨Z710,Z4388,(R (R (R Z7751 u40 40) u104 104) u116 116),Z710⟩,⟨Z1736,Z5109,Z1736,Z1736⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6172 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3270 63),Z7062,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R (R (R Z7231 u40 40) u82 82) u104 104),(R u65 Z118 65)⟩,⟨(R u22 Z1025 22),(R Z4720 u126 126),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1944,Z5517,Z1944,Z1944⟩,⟨(R u113 Z2733 113),Z6727,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3842,(R (R Z7355 u40 40) u104 104),(R u79 Z328 79)⟩,⟨Z1290,Z4890,Z1290,Z1290⟩,⟨Z2155,Z5685,Z2155,Z2155⟩,⟨Z2961,Z6851,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z557 79),(R Z4112 u76 76),Z7650,(R u79 Z557 79)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5017 u76 76),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2327,(R Z5844 u106 106),Z2327,Z2327⟩,⟨(R u63 Z3126 63),(R Z6982 u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z736 15),Z4450,(R (R Z7776 u40 40) u104 104),(R u15 Z736 15)⟩,⟨Z1796,Z5148,Z1796,Z1796⟩,⟨(R Z2504 u104 104),(R (R Z6268 u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3392,Z7108,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z180,Z3672,(R Z7252 u82 82),Z180⟩,⟨(R u22 Z1084 22),(R Z4748 u76 76),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z1972 u104 104),Z5555,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2791,(R Z6752 u82 82),Z2791,Z2791⟩⟩,⟨⟨(R u88 Z385 88),Z3876,(R Z7396 u116 116),(R u88 Z385 88)⟩,⟨Z1306,(R Z4913 u76 76),Z1306,Z1306⟩,⟨Z2225,(R Z5767 u126 126),Z2225,Z2225⟩,⟨(R (R Z3012 u106 106) u126 126),(R Z6878 u116 116),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨Z591,(R Z4164 u106 106),(R Z7692 u94 94),Z591⟩,⟨(R Z1499 u95 95),(R (R Z5035 u76 76) u126 126),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2350,Z5869,Z2350,Z2350⟩,⟨Z3199,Z7014,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z759 15),(R Z4510 u126 126),Z7811,(R u15 Z759 15)⟩,⟨Z1826,(R Z5165 u106 106),Z1826,Z1826⟩,⟨(R u113 Z2536 113),(R Z6452 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3439,(R (R Z7145 u40 40) u104 104),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3531,Z7172,(R u65 Z24 65)⟩,⟨(R u22 (R u20 Z876 20) 22),(R Z4620 u126 126),(R (R Z7832 u40 40) u104 104),(R u22 (R u20 Z876 20) 22)⟩,⟨Z1874,(R Z5192 u126 126),Z1874,Z1874⟩,⟨Z2594,Z6580,Z2594,Z2594⟩⟩,⟨⟨Z247,Z3737,(R Z7283 u82 82),Z247⟩,⟨(R u88 Z1161 88),(R Z4819 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2102,Z5577,Z2102,Z2102⟩,⟨(R u127 Z2850 127),Z6778,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z460,Z4016,(R (R Z7473 u40 40) u104 104),Z460⟩,⟨Z1370,(R (R Z4972 u76 76) u106 106),Z1370,Z1370⟩,⟨Z2252,(R Z5798 u106 106),Z2252,Z2252⟩,⟨(R u127 Z3063 127),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z690,Z4356,(R (R Z7731 u94 94) u116 116),Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5055 u76 76) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2378,(R (R Z6075 u40 40) u104 104),Z2378,Z2378⟩,⟨(R u127 Z3253 127),(R Z7041 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,(R Z7198 u82 82),(R u65 Z63 65)⟩,⟨(R u20 Z978 20),Z4676,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1922,(R Z5488 u106 106),Z1922,Z1922⟩,⟨(R u20 Z2666 20),Z6656,(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨Z295,Z3793,(R (R Z7336 u40 40) u104 104),Z295⟩,⟨Z1264,Z4864,Z1264,Z1264⟩,⟨Z2143,(R Z5635 u106 106),Z2143,Z2143⟩,⟨(R u49 Z2929 49),(R (R Z6836 u94 94) u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4082 u76 76),(R (R Z7617 u40 40) u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨Z1398,(R (R Z4990 u76 76) u126 126),Z1398,Z1398⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z5822 u106 106) u126 126),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3107,Z6936,Z3107,Z3107⟩⟩,⟨⟨Z719,Z4404,Z7755,Z719⟩,⟨Z1754,Z5113,Z1754,Z1754⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6196 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7071 u94 94),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,(R Z7237 u82 82),(R u65 Z129 65)⟩,⟨Z1049,(R Z4732 u126 126),Z1049,Z1049⟩,⟨(R Z1950 u40 40),Z5530,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2744 113),Z6735,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3854,Z7361,(R u79 Z341 79)⟩,⟨Z1294,(R Z4897 u126 126),Z1294,Z1294⟩,⟨Z2162,(R (R Z5692 u106 106) u126 126),Z2162,Z2162⟩,⟨Z2971,(R (R Z6863 u40 40) u104 104),Z2971,Z2971⟩⟩,⟨⟨Z569,Z4130,(R (R Z7668 u40 40) u104 104),Z569⟩,⟨Z1456,(R Z5021 u76 76),Z1456,Z1456⟩,⟨Z2331,(R (R Z5849 u106 106) u126 126),Z2331,Z2331⟩,⟨(R u63 Z3140 63),(R Z6990 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4460,(R (R Z7781 u40 40) u104 104),(R u79 Z742 79)⟩,⟨Z1800,Z5153,Z1800,Z1800⟩,⟨(R u49 Z2515 49),Z6288,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3397,Z7116,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3686,(R Z7256 u82 82),(R (R Z191 u76 76) u84 84)⟩,⟨(R u22 Z1094 22),Z4758,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R Z1976 u104 104),(R Z5559 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2803 u86 86) u126 126),(R (R (R Z6757 u40 40) u82 82) u104 104),(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩⟩,⟨⟨(R Z401 u104 104),Z3880,(R Z7423 u94 94),(R Z401 u104 104)⟩,⟨Z1317,(R Z4917 u76 76),Z1317,Z1317⟩,⟨Z2235,(R Z5771 u106 106),Z2235,Z2235⟩,⟨(R (R Z3016 u106 106) u126 126),(R Z6882 u116 116),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z630 15),Z4178,(R (R (R Z7705 u40 40) u94 94) u104 104),(R u15 Z630 15)⟩,⟨(R u22 Z1508 22),(R (R Z5039 u76 76) u106 106),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2354,Z5956,Z2354,Z2354⟩,⟨Z3203,(R (R Z7018 u40 40) u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z765 15),(R Z4564 u106 106),(R Z7816 u116 116),(R u15 Z765 15)⟩,⟨Z1833,(R Z5171 u126 126),Z1833,Z1833⟩,⟨(R u113 Z2540 113),Z6476,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3455,(R (R Z7154 u40 40) u104 104),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3538,(R Z7178 u82 82),(R u65 Z28 65)⟩,⟨(R u20 Z925 20),Z4636,Z7838,(R u20 Z925 20)⟩,⟨Z1885,Z5427,Z1885,Z1885⟩,⟨(R u113 Z2632 113),Z6600,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z262,Z3759,(R (R Z7287 u82 82) u116 116),Z262⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4824,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2125,Z5581,Z2125,Z2125⟩,⟨(R Z2880 u40 40),(R Z6790 u116 116),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z475,Z4028,Z7485,Z475⟩,⟨Z1377,(R Z4976 u76 76),Z1377,Z1377⟩,⟨Z2256,Z5803,Z2256,Z2256⟩,⟨Z3085,(R Z6915 u82 82),Z3085,Z3085⟩⟩,⟨⟨Z694,Z4364,(R (R Z7741 u40 40) u104 104),Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5093,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2396 u106 106),Z6100,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3258 127),(R Z7047 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,(R (R Z7216 u82 82) u94 94),(R u65 Z70 65)⟩,⟨(R u20 Z985 20),(R Z4692 u126 126),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1930,(R Z5492 u106 106),Z1930,Z1930⟩,⟨(R u49 Z2706 49),(R Z6714 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z299 u86 86),Z3826,Z7342,(R Z299 u86 86)⟩,⟨Z1274,Z4878,Z1274,Z1274⟩,⟨Z2147,Z5647,Z2147,Z2147⟩,⟨(R u113 Z2943 113),Z6840,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4092 u76 76),(R (R (R Z7636 u40 40) u94 94) u104 104),(R u15 Z518 15)⟩,⟨(R u20 Z1408 20),(R Z4998 u76 76),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5835,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3116,Z6945,Z3116,Z3116⟩⟩,⟨⟨(R Z723 u94 94),(R Z4420 u126 126),(R Z7760 u116 116),(R Z723 u94 94)⟩,⟨Z1761,Z5121,Z1761,Z1761⟩,⟨(R Z2476 u40 40),(R Z6212 u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3317,(R Z7096 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3649,(R (R Z7244 u82 82) u94 94),(R u20 Z149 20)⟩,⟨(R Z1070 u86 86),(R Z4739 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1958,Z5545,Z1958,Z1958⟩,⟨Z2761,Z6742,Z2761,Z2761⟩⟩,⟨⟨Z349,Z3861,(R (R (R Z7380 u40 40) u104 104) u116 116),Z349⟩,⟨Z1298,Z4901,Z1298,Z1298⟩,⟨Z2210,Z5703,Z2210,Z2210⟩,⟨Z2979,(R (R Z6867 u40 40) u104 104),Z2979,Z2979⟩⟩,⟨⟨Z580,Z4140,Z7676,Z580⟩,⟨Z1490,(R Z5025 u76 76),Z1490,Z1490⟩,⟨Z2341,(R Z5856 u126 126),Z2341,Z2341⟩,⟨(R u127 Z3165 127),Z6995,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4480,(R Z7794 u116 116),(R u79 Z747 79)⟩,⟨Z1813,Z5157,Z1813,Z1813⟩,⟨(R u113 Z2527 113),(R (R Z6323 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3417,(R (R Z7125 u94 94) u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3704,(R (R (R Z7265 u40 40) u82 82) u104 104),(R u1 Z201 1)⟩,⟨(R (R u22 Z1099 22) u24 24),Z4764,(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨Z2015,Z5564,Z2015,Z2015⟩,⟨(R u63 Z2808 63),(R Z6762 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3884,Z7432,(R u1 Z426 1)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z4952 u76 76),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2240,Z5777,Z2240,Z2240⟩,⟨(R u63 Z3023 63),(R (R Z6894 u40 40) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4314,(R (R (R (R Z7715 u40 40) u94 94) u104 104) u116 116),(R u79 Z646 79)⟩,⟨(R u22 Z1518 22),(R Z5043 u76 76),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2358,Z5980,Z2358,Z2358⟩,⟨(R u63 Z3235 63),Z7023,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4576,(R (R (R Z7820 u40 40) u104 104) u116 116),(R u79 Z788 79)⟩,⟨Z1846,(R Z5175 u106 106),Z1846,Z1846⟩,⟨(R u49 Z2544 49),(R (R (R Z6508 u40 40) u94 94) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3462,Z7158,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3512,Z7163,(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4592,(R (R Z7825 u40 40) u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1866 u104 104),Z5183,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2549 49),(R (R Z6544 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3718,(R (R (R Z7274 u40 40) u82 82) u104 104),(R u65 Z227 65)⟩,⟨(R Z1150 u24 24),Z4803,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2028 u104 104),(R Z5569 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2834 127),(R Z6768 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3980,(R (R Z7441 u94 94) u116 116),(R u65 Z441 65)⟩,⟨Z1341,(R Z4964 u76 76),Z1341,Z1341⟩,⟨Z2245,(R Z5785 u126 126),Z2245,Z2245⟩,⟨(R u127 Z3049 127),(R Z6902 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4324,(R (R Z7724 u94 94) u116 116),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5048 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2363,(R (R Z6004 u40 40) u104 104),Z2363,Z2363⟩,⟨(R u63 Z3244 63),Z7032,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3553,(R Z7184 u82 82),(R u65 Z34 65)⟩,⟨(R Z965 u84 84),(R Z4656 u106 106),Z7845,(R Z965 u84 84)⟩,⟨Z1901,Z5452,Z1901,Z1901⟩,⟨(R Z2645 u116 116),(R (R Z6640 u40 40) u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z277,Z3764,(R Z7292 u82 82),Z277⟩,⟨Z1236,Z4836,Z1236,Z1236⟩,⟨Z2135,(R Z5586 u126 126),Z2135,Z2135⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6822 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z484,(R Z4048 u126 126),(R (R (R Z7581 u40 40) u94 94) u104 104),Z484⟩,⟨(R Z1389 u95 95),(R Z4982 u76 76),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2261,(R Z5813 u126 126),Z2261,Z2261⟩,⟨Z3093,(R Z6921 u94 94),Z3093,Z3093⟩⟩,⟨⟨Z704,Z4383,(R (R Z7748 u40 40) u104 104),Z704⟩,⟨Z1730,Z5106,Z1730,Z1730⟩,⟨Z2401,Z6136,Z2401,Z2401⟩,⟨(R u63 Z3266 63),(R Z7057 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R Z7226 u82 82),(R u65 Z115 65)⟩,⟨(R (R u20 Z995 20) u24 24),Z4712,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1941,Z5512,Z1941,Z1941⟩,⟨(R u113 Z2727 113),Z6722,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3831,(R (R Z7350 u94 94) u116 116),(R u15 Z309 15)⟩,⟨Z1287,(R Z4886 u106 106),Z1287,Z1287⟩,⟨Z2152,(R Z5671 u126 126),Z2152,Z2152⟩,⟨(R u113 Z2955 113),Z6846,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4104 u76 76),(R Z7642 u94 94),(R u79 Z551 79)⟩,⟨Z1424,(R Z5013 u76 76),Z1424,Z1424⟩,⟨Z2318,(R Z5841 u106 106),Z2318,Z2318⟩,⟨(R Z3122 u116 116),(R Z6979 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u15 Z731 15),Z4440,(R Z7766 u116 116),(R u15 Z731 15)⟩,⟨Z1782,(R Z5131 u106 106),Z1782,Z1782⟩,⟨(R Z2501 u104 104),Z6256,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3326,(R Z7104 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3666,(R Z7249 u82 82),(R u20 Z160 20)⟩,⟨(R u22 Z1081 22),(R Z4745 u76 76),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1969,Z5551,Z1969,Z1969⟩,⟨(R u22 Z2773 22),(R Z6748 u82 82),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3873,(R Z7392 u116 116),(R (R Z378 u24 24) u40 40)⟩,⟨Z1303,(R Z4909 u76 76),Z1303,Z1303⟩,⟨Z2217,(R Z5754 u106 106),Z2217,Z2217⟩,⟨Z2990,(R Z6875 u116 116),Z2990,Z2990⟩⟩,⟨⟨Z588,Z4160,(R Z7685 u116 116),Z588⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5032 u76 76),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2347,(R Z5862 u126 126),Z2347,Z2347⟩,⟨Z3195,(R Z7006 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z755 79),Z4504,(R (R Z7802 u40 40) u104 104),(R u79 Z755 79)⟩,⟨Z1820,Z5162,Z1820,Z1820⟩,⟨(R u113 Z2532 113),(R (R Z6424 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3434,Z7133,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,Z7168,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4608,(R (R Z7829 u40 40) u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5189 u126 126),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u113 Z2573 113),Z6568,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3729,(R Z7278 u82 82),(R u65 Z238 65)⟩,⟨(R u88 Z1156 88),Z4816,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2089,Z5574,Z2089,Z2089⟩,⟨(R u127 Z2846 127),Z6775,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4000,(R (R Z7470 u40 40) u104 104),(R u65 Z450 65)⟩,⟨Z1364,(R Z4969 u76 76),Z1364,Z1364⟩,⟨Z2249,(R Z5789 u106 106),Z2249,Z2249⟩,⟨(R u127 Z3057 127),(R Z6907 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z671,(R Z4344 u106 106),(R Z7728 u94 94),Z671⟩,⟨Z1659,(R Z5052 u76 76),Z1659,Z1659⟩,⟨Z2367,(R Z6060 u94 94),Z2367,Z2367⟩,⟨(R u127 Z3249 127),Z7036,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3563,(R (R (R Z7195 u40 40) u82 82) u104 104),(R u1 Z44 1)⟩,⟨(R u20 Z972 20),(R Z4664 u106 106),Z7851,(R u20 Z972 20)⟩,⟨Z1918,(R Z5474 u106 106),Z1918,Z1918⟩,⟨(R u20 Z2662 20),(R (R Z6648 u40 40) u104 104),(R u20 Z2662 20),(R u20 Z2662 20)⟩⟩,⟨⟨Z288,Z3771,Z7305,Z288⟩,⟨Z1259,Z4859,Z1259,Z1259⟩,⟨Z2140,(R Z5618 u106 106),Z2140,Z2140⟩,⟨Z2912,Z6827,Z2912,Z2912⟩⟩,⟨⟨(R Z506 u76 76),(R Z4068 u76 76),Z7596,(R Z506 u76 76)⟩,⟨Z1394,(R Z4987 u76 76),Z1394,Z1394⟩,⟨Z2274,(R Z5819 u106 106),Z2274,Z2274⟩,⟨Z3097,(R Z6929 u116 116),Z3097,Z3097⟩⟩,⟨⟨Z712,Z4392,(R (R Z7752 u40 40) u104 104),Z712⟩,⟨Z1737,Z5110,Z1737,Z1737⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6184 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),Z7064,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R Z7233 u82 82),(R u65 Z126 65)⟩,⟨(R u22 Z1027 22),Z4724,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R Z1946 u40 40),Z5518,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2738 113),(R Z6728 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3847,Z7356,(R u79 Z331 79)⟩,⟨Z1291,Z4891,Z1291,Z1291⟩,⟨Z2156,(R Z5688 u106 106),Z2156,Z2156⟩,⟨Z2965,(R Z6853 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R Z562 u76 76),(R Z4114 u76 76),Z7651,(R Z562 u76 76)⟩,⟨Z1447,(R Z5018 u76 76),Z1447,Z1447⟩,⟨Z2328,(R (R Z5846 u106 106) u126 126),Z2328,Z2328⟩,⟨(R u63 Z3127 63),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z738 15),Z4452,(R (R Z7777 u40 40) u104 104),(R u15 Z738 15)⟩,⟨Z1797,Z5149,Z1797,Z1797⟩,⟨(R Z2505 u104 104),Z6272,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3393,(R (R Z7111 u40 40) u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3677,(R Z7253 u82 82),(R (R Z188 u76 76) u84 84)⟩,⟨(R u22 Z1085 22),(R Z4749 u76 76),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z1973 u104 104),Z5556,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2800 u126 126),(R (R Z6753 u82 82) u94 94),(R Z2800 u126 126),(R Z2800 u126 126)⟩⟩,⟨⟨(R u88 Z391 88),Z3877,Z7413,(R u88 Z391 88)⟩,⟨Z1307,(R (R Z4914 u76 76) u106 106),Z1307,Z1307⟩,⟨Z2229,(R Z5768 u106 106),Z2229,Z2229⟩,⟨(R Z3013 u126 126),Z6879,(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨Z618,Z4168,(R Z7693 u94 94),Z618⟩,⟨(R u22 Z1505 22),(R (R Z5036 u76 76) u106 106),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2351,(R Z5870 u126 126),Z2351,Z2351⟩,⟨Z3200,Z7015,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z760 15),(R Z4512 u126 126),Z7813,(R u15 Z760 15)⟩,⟨Z1827,Z5168,Z1827,Z1827⟩,⟨(R u113 Z2537 113),Z6460,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3451,Z7147,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3533,(R Z7173 u82 82),(R u65 Z25 65)⟩,⟨(R u22 (R u20 Z877 20) 22),(R Z4624 u106 106),Z7833,(R u22 (R u20 Z877 20) 22)⟩,⟨Z1879,Z5421,Z1879,Z1879⟩,⟨(R u49 Z2597 49),Z6584,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z256,Z3739,(R (R Z7284 u82 82) u116 116),Z256⟩,⟨(R u88 Z1162 88),Z4820,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2107,Z5578,Z2107,Z2107⟩,⟨(R u127 Z2852 127),Z6781,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z470,Z4020,(R Z7480 u116 116),Z470⟩,⟨Z1371,(R Z4973 u76 76),Z1371,Z1371⟩,⟨Z2253,(R Z5799 u106 106),Z2253,Z2253⟩,⟨Z3068,(R Z6911 u82 82),Z3068,Z3068⟩⟩,⟨⟨Z691,Z4358,(R Z7732 u94 94),Z691⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5056 u76 76) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2383,(R (R Z6076 u40 40) u104 104),Z2383,Z2383⟩,⟨(R u127 Z3254 127),(R (R Z7042 u82 82) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3577,(R (R Z7199 u82 82) u116 116),(R u65 Z65 65)⟩,⟨(R u20 Z979 20),Z4680,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1923,(R Z5489 u106 106),Z1923,Z1923⟩,⟨(R u20 Z2667 20),Z6672,(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨(R Z296 u86 86),Z3794,Z7338,(R Z296 u86 86)⟩,⟨Z1267,Z4865,Z1267,Z1267⟩,⟨Z2144,(R Z5636 u106 106),Z2144,Z2144⟩,⟨(R u49 Z2932 49),(R Z6837 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4084 u76 76),Z7622,(R Z510 u106 106)⟩,⟨(R u20 Z1402 20),(R Z4993 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R (R Z2291 u76 76) u106 106),Z5829,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3109,(R (R Z6939 u40 40) u104 104),Z3109,Z3109⟩⟩,⟨⟨(R Z720 u94 94),Z4408,(R Z7756 u116 116),(R Z720 u94 94)⟩,⟨Z1757,(R Z5114 u126 126),Z1757,Z1757⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6200 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3298 127),(R (R Z7075 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R (R Z7238 u82 82) u94 94),(R u65 Z130 65)⟩,⟨Z1063,(R Z4733 u76 76),Z1063,Z1063⟩,⟨Z1955,(R Z5531 u126 126),Z1955,Z1955⟩,⟨(R u113 Z2745 113),(R Z6737 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3858,(R Z7367 u116 116),(R u79 Z343 79)⟩,⟨Z1295,Z4898,Z1295,Z1295⟩,⟨Z2189,Z5698,Z2189,Z2189⟩,⟨Z2976,(R (R Z6864 u40 40) u104 104),Z2976,Z2976⟩⟩,⟨⟨Z575,Z4132,(R (R (R Z7670 u40 40) u104 104) u116 116),Z575⟩,⟨Z1469,(R (R Z5022 u76 76) u106 106),Z1469,Z1469⟩,⟨Z2338,(R Z5850 u106 106),Z2338,Z2338⟩,⟨(R u127 Z3162 127),(R Z6991 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4464,Z7786,(R u79 Z743 79)⟩,⟨Z1808,Z5154,Z1808,Z1808⟩,⟨(R u49 Z2524 49),Z6292,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3399,Z7117,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3697,(R (R (R Z7258 u40 40) u82 82) u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨(R u22 Z1095 22),Z4759,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z1989,Z5561,Z1989,Z1989⟩,⟨(R (R Z2804 u86 86) u126 126),(R Z6759 u82 82),(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩⟩,⟨⟨Z406,Z3881,Z7424,Z406⟩,⟨Z1318,(R Z4918 u76 76),Z1318,Z1318⟩,⟨Z2236,(R Z5772 u106 106),Z2236,Z2236⟩,⟨(R (R Z3017 u106 106) u126 126),Z6883,(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z631 15),Z4180,(R (R (R Z7712 u40 40) u94 94) u104 104),(R u15 Z631 15)⟩,⟨(R u22 Z1509 22),(R (R Z5040 u76 76) u106 106),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2355,Z5960,Z2355,Z2355⟩,⟨(R u63 Z3232 63),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4568,Z7817,(R u15 Z767 15)⟩,⟨Z1834,(R Z5172 u106 106),Z1834,Z1834⟩,⟨Z2541,(R Z6500 u94 94),Z2541,Z2541⟩,⟨Z3456,(R (R (R Z7155 u40 40) u104 104) u116 116),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3539,(R Z7179 u82 82),(R u65 Z29 65)⟩,⟨(R u20 Z926 20),Z4640,Z7839,(R u20 Z926 20)⟩,⟨Z1886,Z5429,Z1886,Z1886⟩,⟨(R u113 Z2633 113),(R (R Z6604 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3760,(R Z7288 u82 82),(R u22 Z263 22)⟩,⟨(R u88 Z1218 88),(R Z4825 u126 126),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2130 u106 106),Z5582,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2881 u24 24),Z6791,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z478,Z4032,(R Z7486 u116 116),Z478⟩,⟨Z1381,(R Z4977 u76 76),Z1381,Z1381⟩,⟨Z2257,Z5805,Z2257,Z2257⟩,⟨Z3086,(R Z6916 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z695,(R Z4366 u126 126),Z7743,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5095 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2397 u106 106) u126 126),(R Z6104 u82 82),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨(R u127 Z3260 127),(R Z7048 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3591,(R Z7217 u82 82),(R Z87 u82 82)⟩,⟨(R u20 Z986 20),Z4696,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1931,(R (R Z5493 u106 106) u126 126),Z1931,Z1931⟩,⟨(R u49 Z2707 49),Z6715,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z300,Z3827,(R Z7343 u94 94),Z300⟩,⟨Z1282,Z4879,Z1282,Z1282⟩,⟨Z2148,Z5648,Z2148,Z2148⟩,⟨(R u113 Z2946 113),(R (R Z6841 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4094 u76 76) u106 106),(R Z7638 u94 94),(R u15 Z519 15)⟩,⟨(R u20 Z1409 20),(R Z4999 u76 76),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2295,(R Z5837 u126 126),Z2295,Z2295⟩,⟨(R Z3118 u116 116),(R Z6960 u94 94),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u15 Z726 15),Z4422,Z7762,(R u15 Z726 15)⟩,⟨(R Z1762 u106 106),Z5125,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2477,(R Z6216 u82 82),Z2477,Z2477⟩,⟨Z3318,Z7097,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3651,(R (R (R Z7245 u82 82) u94 94) u116 116),(R u20 Z153 20)⟩,⟨(R Z1071 u86 86),(R Z4741 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1959,Z5547,Z1959,Z1959⟩,⟨(R u22 Z2762 22),Z6744,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨Z353,Z3862,(R (R Z7381 u40 40) u104 104),Z353⟩,⟨Z1299,(R Z4902 u126 126),Z1299,Z1299⟩,⟨Z2211,(R Z5704 u126 126),Z2211,Z2211⟩,⟨Z2981,(R (R Z6868 u40 40) u104 104),Z2981,Z2981⟩⟩,⟨⟨Z581,Z4144,Z7677,Z581⟩,⟨Z1491,(R Z5026 u76 76),Z1491,Z1491⟩,⟨Z2342,Z5857,Z2342,Z2342⟩,⟨(R u127 Z3166 127),Z6997,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4484,(R (R Z7797 u40 40) u104 104),(R u79 Z748 79)⟩,⟨Z1814,(R Z5158 u106 106),Z1814,Z1814⟩,⟨(R u113 Z2528 113),Z6404,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3418,(R Z7127 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3706,(R Z7267 u82 82),(R u1 Z213 1)⟩,⟨(R (R u22 Z1100 22) u24 24),Z4765,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2022,(R Z5565 u126 126),Z2022,Z2022⟩,⟨(R u63 Z2811 63),(R Z6763 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z429,Z3885,Z7433,Z429⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z4953 u76 76),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2241,(R Z5778 u126 126),Z2241,Z2241⟩,⟨(R u63 Z3024 63),Z6895,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4316,(R (R (R Z7716 u40 40) u94 94) u104 104),(R u79 Z647 79)⟩,⟨Z1519,(R Z5044 u76 76),Z1519,Z1519⟩,⟨Z2359,(R Z5988 u94 94),Z2359,Z2359⟩,⟨(R u63 Z3236 63),(R Z7024 u116 116),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4580,(R (R Z7821 u40 40) u104 104),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1848,(R Z5176 u106 106),Z1848,Z1848⟩,⟨(R u49 Z2545 49),(R Z6516 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3463,Z7159,Z3463,Z3463⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33706 ok33706)
