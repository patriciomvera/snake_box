import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s18513 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008911877701107776) (lf 57349) (lf 57349)) (node (lf 11437512784544503480342) (lf 990910671452045324) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 62129856913489) (lf 3309923)) (node (node (lf 13892706443) (lf 1004411578487455764) (lf 13892706443) (lf 13892706443)) (node (lf 1630345) (lf 1044916484659019796) (lf 1630345) (lf 1630345)) (lf 16980599027) (lf 8264843985735028801552)) (node (node (lf 1269787) (lf 990910671653404760) (lf 1269787) (lf 1269787)) (node (lf 9076798002144061571270) (lf 891810590002561074) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3219847) (lf 15033171992)) (node (node (lf 6509830169) (lf 1044909887320621064) (lf 6509830169) (lf 6509830169)) (node (lf 942181) (lf 1098989367538040892) (lf 942181) (lf 942181)) (lf 3424567) (lf 105561169854504))) (node (node (node (lf 1006706695) (lf 119861129461846) (lf 1006706695) (lf 1006706695)) (node (lf 94905178124558541550665754) (lf 81367887331348) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16577896691) (lf 3482023)) (node (node (lf 5570207763) (lf 1098983323579875366) (lf 5570207763) (lf 5570207763)) (node (lf 129207314800843) (lf 972868784883367974) (lf 129207314800843) (lf 129207314800843)) (lf 114852675792889672658288700) (lf 927820696129224720)) (node (node (lf 1286173) (lf 101164196659208) (lf 1286173) (lf 1286173)) (node (lf 104576584825608357357961242) (lf 9003001997752602951730) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293453) (lf 10469310492)) (node (node (lf 88859811120682653817520134) (lf 1098959680723648524) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6912794663) (lf 127550597431356) (lf 6912794663) (lf 6912794663)) (lf 3506497) (lf 837765196256067630))) (node (node (node (lf 22541666164743) (lf 8855419057754612645974) (lf 22541666164743) (lf 22541666164743)) (node (lf 1581247) (lf 8560090972305744085012) (lf 1581247) (lf 1581247)) (lf 1675407238955417700) (lf 3506553)) (node (node (lf 15944596496389) (lf 12348915775) (lf 15944596496389) (lf 15944596496389)) (node (lf 53331750412305) (lf 127550328635434) (lf 53331750412305) (lf 53331750412305)) (lf 2105583) (lf 837755296490422296)) (node (node (lf 120956816408724) (lf 666607518889443336) (lf 120956816408724) (lf 120956816408724)) (node (lf 15101305051) (lf 972888582535184458) (lf 15101305051) (lf 15101305051)) (lf 3490073) (lf 8265006121918684200988)) (node (node (lf 11142328850567594819598) (lf 990889780730806284) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13282196222757368004648) (lf 972892974139195472) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3178833) (lf 8855446061760190873654))) (node (node (node (lf 15944059559947) (lf 1098953083654496264) (lf 15944059559947) (lf 15944059559947)) (node (lf 680003) (lf 1044916484390223892) (lf 680003) (lf 680003)) (lf 16577650871) (lf 138546786926627)) (node (node (lf 5838921751) (lf 108858899685446) (lf 5838921751) (lf 5838921751)) (node (lf 133605092909203) (lf 134148204101674) (lf 133605092909203) (lf 133605092909203)) (lf 8658067553) (lf 12214255640)) (node (node (lf 1269903) (lf 909828288926007304) (lf 1269903) (lf 1269903)) (node (lf 1843423) (lf 120958627971164) (lf 1843423) (lf 1843423)) (lf 3244331) (lf 8855419025868775440412)) (node (node (lf 12282388627) (lf 5369200652) (lf 12282388627) (lf 12282388627)) (lf 7584211023) (lf 3359067) (lf 1135009369001230394)))) (node (node (node (node (lf 90119) (lf 117661569302606) (lf 90119) (lf 90119)) (node (lf 9076653869361651925158) (lf 120953527566348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 13577380161132323209296) (lf 3228009)) (node (node (lf 7600842263877932630150) (lf 1004418175557320724) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 127557845958792) (lf 909818389160345638) (lf 127557845958792) (lf 127557845958792)) (lf 16846315739) (lf 864770297587630096)) (node (node (lf 3959644179) (lf 118754504335448) (lf 3959644179) (lf 3959644179)) (node (lf 9076798001593970114710) (lf 909824988512075826) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3318163) (lf 1008923970718318616)) (node (node (lf 10805813393) (lf 9002983960264349253640) (lf 10805813393) (lf 10805813393)) (node (lf 942115) (lf 7248412732) (lf 942115) (lf 942115)) (lf 3391803) (lf 14362001448))) (node (node (node (lf 2617368583) (lf 138552827412566) (lf 2617368583) (lf 2617368583)) (node (lf 1126004372998078618) (lf 972858889278406676) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16577880275) (lf 3506547)) (node (node (lf 10134659219) (lf 14966161450) (lf 10134659219) (lf 10134659219)) (node (lf 1802442) (lf 1098976173398310954) (lf 1802442) (lf 1802442)) (lf 1153060609606975708) (lf 131951059927056)) (node (node (lf 33537319477269) (lf 74772159496200) (lf 33537319477269) (lf 33537319477269)) (node (lf 121510733439131) (lf 108863999754300) (lf 121510733439131) (lf 121510733439131)) (lf 3457297) (lf 8264925057125391384604)) (node (node (lf 126456052433063) (lf 111055640805388) (lf 126456052433063) (lf 126456052433063)) (node (lf 15638257831) (lf 972886377069412422) (lf 15638257831) (lf 15638257831)) (lf 3211591) (lf 117659421818926))) (node (node (node (lf 9740061023700435124228) (lf 8855446081551400173658) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1581121) (lf 891813891221798932) (lf 1581121) (lf 1581121)) (lf 2023543) (lf 3391869)) (node (node (lf 1243008891726479364) (lf 122609640030268) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1513262256791076880) (lf 1044946171204288554) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 2056431) (lf 1008892084880637976)) (node (node (lf 778273) (lf 74772159741960) (lf 778273) (lf 778273)) (node (lf 14832853149) (lf 115461069619280) (lf 14832853149) (lf 14832853149)) (lf 3490079) (lf 8265069172313467502620)) (node (node (lf 1433745) (lf 12348522508) (lf 1433745) (lf 1433745)) (node (lf 7315742795) (lf 120953527566416) (lf 7315742795) (lf 7315742795)) (lf 3293521) (lf 8855301948771138011194))) (node (node (node (lf 1206980094371930122) (lf 6375997452) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 12027664488512300269574) (lf 891794097328144404) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 70926621024345) (lf 16107044931)) (node (node (lf 14429642887) (lf 972888576562495562) (lf 14429642887) (lf 14429642887)) (node (lf 133055538421906) (lf 972878686527881266) (lf 133055538421906) (lf 133055538421906)) (lf 8658034753) (lf 1135009369000722456)) (node (node (lf 1564823) (lf 1044936277747367944) (lf 1564823) (lf 1564823)) (node (lf 1843297) (lf 134152767570028) (lf 1843297) (lf 1843297)) (lf 3359023) (lf 9298239962830412316700)) (node (node (lf 1089973376620322962) (lf 7248248844) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 16175194347) (lf 3244381) (lf 927847084408291392)))) (node (node (node (node (lf 1138823) (lf 13825409102) (lf 1138823) (lf 1138823)) (node (lf 12953526455) (lf 134148204101644) (lf 12953526455) (lf 12953526455)) (lf 1990771) (lf 3195245)) (node (node (lf 10035172900632860393480) (lf 1044957719029415956) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12175328513094792527882) (lf 1044936279760633894) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16846119099) (lf 95667175669776)) (node (node (lf 12550643867) (lf 1098999263142862940) (lf 12550643867) (lf 12550643867)) (node (lf 66526426882073) (lf 97863783284786) (lf 66526426882073) (lf 66526426882073)) (lf 3211529) (lf 123153356161048)) (node (node (lf 15100813457) (lf 81366679191564) (lf 15100813457) (lf 15100813457)) (node (lf 1990891) (lf 115455969345596) (lf 1990891) (lf 1990891)) (lf 3277117) (lf 983080))) (node (node (node (lf 11208302727) (lf 138553095848026) (lf 11208302727) (lf 11208302727)) (node (lf 68723570860061) (lf 1098959680723828756) (lf 68723570860061) (lf 68723570860061)) (lf 16309182643) (lf 3277173)) (node (node (lf 12013723795) (lf 1004423675128807474) (lf 12013723795) (lf 12013723795)) (node (lf 100949364644900102929432590) (lf 12348686378) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140754468896988) (lf 963849493148254224)) (node (node (lf 51131384569869) (lf 74774038544392) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224371956382669815962) (lf 120958627840060) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178773) (lf 9297978754052024352796)) (node (node (lf 162730472685576) (lf 7248101388) (lf 162730472685576) (lf 162730472685576)) (node (lf 15503777959) (lf 990900776921169990) (lf 15503777959) (lf 15503777959)) (lf 3342663) (lf 11677925422))) (node (node (node (lf 1138699) (lf 9298240000213807661152) (lf 1138699) (lf 1138699)) (node (lf 11806492703664705601568) (lf 990893083024130068) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 7986896983) (lf 3506559)) (node (node (lf 1237015) (lf 127550328922172) (lf 1237015) (lf 1237015)) (node (lf 63228026216531) (lf 127550328799274) (lf 63228026216531) (lf 63228026216531)) (lf 2023647) (lf 102258474024984)) (node (node (lf 778263) (lf 801715504489578504) (lf 778263) (lf 778263)) (node (lf 139103322218653) (lf 12348915792) (lf 139103322218653) (lf 139103322218653)) (lf 3227943) (lf 117658213859356)) (node (node (lf 1974417) (lf 115461069619212) (lf 1974417) (lf 1974417)) (node (lf 7181262891) (lf 134148204101712) (lf 7181262891) (lf 7181262891)) (lf 3227987) (lf 12483231802))) (node (node (node (lf 3154255887) (lf 127558314950668) (lf 3154255887) (lf 3154255887)) (node (lf 13893165191) (lf 1044916484390387732) (lf 13893165191) (lf 13893165191)) (lf 13872528070710259417176) (lf 963849490866044944)) (node (node (lf 18143619751945) (lf 120952655151184) (lf 18143619751945) (lf 18143619751945)) (node (lf 47834326425623) (lf 1098979476094484530) (lf 47834326425623) (lf 47834326425623)) (lf 17249050865) (lf 1135012667535654936)) (node (node (lf 8191210140627507527822) (lf 909801896486076424) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 106390194929471083827036192) (lf 990900775847247932) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3522863) (lf 1135002771930857512)) (node (node (lf 2007219) (lf 972888576092618764) (lf 2007219) (lf 2007219)) (lf 16040943823) (lf 3408225) (lf 123158187999296)))) (node (node (node (node (lf 872488965) (lf 8265123242996786741326) (lf 872488965) (lf 872488965)) (node (lf 33539064487963) (lf 8117315071340380995604) (lf 33539064487963) (lf 33539064487963)) (lf 7986896979) (lf 3342701)) (node (node (lf 10805715081) (lf 860285396503117862) (lf 10805715081) (lf 10805715081)) (node (lf 13893197963) (lf 972868784883204134) (lf 13893197963) (lf 13893197963)) (lf 68727329366109) (lf 105562780467216)) (node (node (lf 12550627467) (lf 1099005867393450088) (lf 12550627467) (lf 12550627467)) (node (lf 15034163414) (lf 972875383295377458) (lf 15034163414) (lf 15034163414)) (lf 3178765) (lf 783712100156768284)) (node (node (lf 352291) (lf 909808493555515404) (lf 352291) (lf 352291)) (node (lf 7852630117) (lf 1098997064119550012) (lf 7852630117) (lf 7852630117)) (lf 3375425) (lf 1135030259721961512))) (node (node (node (lf 13356032135) (lf 16107110512) (lf 13356032135) (lf 13356032135)) (node (lf 532543) (lf 7453286327881157722132) (lf 532543) (lf 532543)) (lf 13724936103172250681444) (lf 3375481)) (node (node (lf 14161436819) (lf 12348809296) (lf 14161436819) (lf 14161436819)) (node (lf 999912930287337614) (lf 12348915754) (lf 999912930287337614) (lf 999912930287337614)) (lf 974943) (lf 1008885489422041104)) (node (node (lf 121506840682645) (lf 828743704423596040) (lf 121506840682645) (lf 121506840682645)) (node (lf 68725718605853) (lf 108863999836230) (lf 68725718605853) (lf 68725718605853)) (lf 3293461) (lf 837755300651417628)) (node (node (lf 10994736881380117200906) (lf 891810587452260364) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 66527500738601) (lf 111057922818122) (lf 66527500738601) (lf 66527500738601)) (lf 3260747) (lf 9297996782744185028662))) (node (node (node (lf 2885902347) (lf 122604673957896) (lf 2885902347) (lf 2885902347)) (node (lf 17248559289) (lf 891794094777925652) (lf 17248559289) (lf 17248559289)) (lf 16577880279) (lf 100059182333987)) (node (node (lf 5838675991) (lf 909835982755938374) (lf 5838675991) (lf 5838675991)) (node (lf 12470512451469747699730) (lf 1044953867785797674) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 9445859000902036996286) (lf 131948911853592)) (node (node (lf 1319055) (lf 801715507710803976) (lf 1319055) (lf 1319055)) (node (lf 794719) (lf 1044953873154637912) (lf 794719) (lf 794719)) (lf 3424553) (lf 10469965852)) (node (node (lf 63225878437907) (lf 12348915724) (lf 63225878437907) (lf 63225878437907)) (node (lf 1639371844329750628) (lf 1044956067077619804) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3424599) (lf 1008908579166224442))) (node (node (node (lf 9731956871) (lf 1004393986301149204) (lf 9731956871) (lf 9731956871)) (node (lf 118211393151111) (lf 8117540251321749930004) (lf 118211393151111) (lf 118211393151111)) (lf 8389615707) (lf 6862891436130552741904)) (node (node (lf 10330573015638421454868) (lf 134148203995216) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 119311441748167) (lf 990889780730888242) (lf 119311441748167) (lf 119311441748167)) (lf 17248821441) (lf 1080977167783411736)) (node (node (lf 4362346525) (lf 1044909887320457224) (lf 4362346525) (lf 4362346525)) (node (lf 1153045214564941984) (lf 111056043720764) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3277107) (lf 1080966172666970152)) (node (node (lf 2007189) (lf 120952453726220) (lf 2007189) (lf 2007189)) (lf 16040714415) (lf 3514795) (lf 8265105220901695832128))))) (node (node (node (node (node (lf 90117) (lf 9298167925027583557696) (lf 90117) (lf 90117)) (node (lf 101717107859607) (lf 1044953867785797644) (lf 101717107859607) (lf 101717107859607)) (lf 70926084186217) (lf 3342691)) (node (node (lf 11745222791) (lf 1004413777510744084) (lf 11745222791) (lf 11745222791)) (node (lf 1908953) (lf 9003056024455457079316) (lf 1908953) (lf 1908953)) (lf 16980599019) (lf 8855139796094808195088)) (node (node (lf 1946378259) (lf 1004423677678944344) (lf 1946378259) (lf 1946378259)) (node (lf 8191327264458147414166) (lf 9002902918560800620594) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3260675) (lf 16107044888)) (node (node (lf 4362346513) (lf 74774039101448) (lf 4362346513) (lf 4362346513)) (node (lf 876647) (lf 118753162035260) (lf 876647) (lf 876647)) (lf 3506487) (lf 1135012667535654952))) (node (node (node (lf 1543577607) (lf 123159664394326) (lf 1543577607) (lf 1543577607)) (node (lf 94905178124558541550600218) (lf 891794094777778196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16846332147) (lf 3506545)) (node (node (lf 5570224147) (lf 6375997482) (lf 5570224147) (lf 5570224147)) (node (lf 129206509461643) (lf 8560262118987189125158) (lf 129206509461643) (lf 129206509461643)) (lf 114852675792889672121417788) (lf 117657408552976)) (node (node (lf 15944730714125) (lf 74770817318920) (lf 15944730714125) (lf 15944730714125)) (node (lf 104576584825608357357895706) (lf 1044932977333436466) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326221) (lf 1008892084880736284)) (node (node (lf 100617059360903) (lf 101166210138124) (lf 100617059360903) (lf 100617059360903)) (node (lf 16040927463) (lf 1099005860212703292) (lf 16040927463) (lf 16040927463)) (lf 3522881) (lf 105564793733166))) (node (node (node (lf 13745036271621) (lf 8855446079352376918102) (lf 13745036271621) (lf 13745036271621)) (node (lf 1564859) (lf 801722104780570644) (lf 1564859) (lf 1564859)) (lf 1675407239156768868) (lf 3539321)) (node (node (lf 10182728842672787832836) (lf 14966784108) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 62127843434513) (lf 134148203708458) (lf 62127843434513) (lf 62127843434513)) (lf 2105567) (lf 864776894657298456)) (node (node (lf 120957017759892) (lf 9002677715489687502856) (lf 120957017759892) (lf 120957017759892)) (node (lf 139103322218715) (lf 1044946176573243466) (lf 139103322218715) (lf 139103322218715)) (lf 3391773) (lf 8855301932278463594524)) (node (node (lf 11745419407) (lf 1044932977064558604) (lf 11745419407) (lf 11745419407)) (node (lf 16175145191) (lf 115455969345616) (lf 16175145191) (lf 16175145191)) (lf 3211601) (lf 7600923351756606799930))) (node (node (node (lf 9887580933094851559428) (lf 122605478772748) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1630279) (lf 81371108704276) (lf 1630279) (lf 1630279)) (lf 66528440393833) (lf 138546787147816)) (node (node (lf 12282159251) (lf 1098987168514957382) (lf 12282159251) (lf 12282159251)) (node (lf 133055538446547) (lf 101167015624754) (lf 133055538446547) (lf 133055538446547)) (lf 8658067521) (lf 864793387331960856)) (node (node (lf 1564827) (lf 101164197216264) (lf 1564827) (lf 1564827)) (node (lf 1827035) (lf 1098999267706437724) (lf 1827035) (lf 1827035)) (lf 3260715) (lf 8855446047466539712540)) (node (node (lf 16308953267) (lf 118753161871372) (lf 16308953267) (lf 16308953267)) (lf 7584210991) (lf 3391835) (lf 113262583201856)))) (node (node (node (node (lf 155655) (lf 119860592590926) (lf 155655) (lf 155655)) (node (lf 9076653869361651925142) (lf 1098999263142838284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16175194345) (lf 3309929)) (node (node (lf 1187857) (lf 972882532805312532) (lf 1187857) (lf 1187857)) (node (lf 1663051) (lf 828760199111524390) (lf 1663051) (lf 1663051)) (lf 16846315707) (lf 9664004112)) (node (node (lf 6107389979) (lf 1098997069152944216) (lf 6107389979) (lf 6107389979)) (node (lf 1777753) (lf 9002920932959310135346) (lf 1777753) (lf 1777753)) (lf 3326211) (lf 1080981565829988376)) (node (node (lf 12953329821) (lf 990866692060708872) (lf 12953329821) (lf 12953329821)) (node (lf 106994141370981130044981282) (lf 134148203872316) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506491) (lf 14630469672))) (node (node (node (lf 4765048839) (lf 123159932829786) (lf 4765048839) (lf 4765048839)) (node (lf 137451705688218) (lf 990873288056324116) (lf 137451705688218) (lf 137451705688218)) (lf 16577880243) (lf 3539315)) (node (node (lf 10403094675) (lf 134155384815658) (lf 10403094675) (lf 10403094675)) (node (lf 44535523139655) (lf 12348522538) (lf 44535523139655) (lf 44535523139655)) (lf 140754468946164) (lf 9664659472)) (node (node (lf 33537050976269) (lf 972852292208394248) (lf 33537050976269) (lf 33537050976269)) (node (lf 138003407855819) (lf 111063023042620) (lf 138003407855819) (lf 138003407855819)) (lf 3490065) (lf 9297942725255005323292)) (node (node (lf 126455515504774) (lf 5369053196) (lf 126455515504774) (lf 126455515504774)) (node (lf 16040911047) (lf 108858899562566) (lf 16040911047) (lf 16040911047)) (lf 3227975) (lf 119858445107246))) (node (node (node (lf 9740061028098481635332) (lf 1008926171352268890) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 70922862567457) (lf 909828289731313684) (lf 70922862567457) (lf 70922862567457)) (lf 8121147507) (lf 3416479)) (node (node (lf 1243008891927830532) (lf 118760074313788) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1513271052884099088) (lf 111057922768938) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 2056415) (lf 1080949679992307736)) (node (node (lf 221207) (lf 972852292208640008) (lf 221207) (lf 221207)) (node (lf 139103053766813) (lf 118759604551760) (lf 139103053766813) (lf 139103053766813)) (lf 3522847) (lf 8855364982673246896156)) (node (node (lf 1974447) (lf 108863999754252) (lf 1974447) (lf 1974447)) (node (lf 7315742763) (lf 1098999263142838352) (lf 7315742763) (lf 7315742763)) (lf 3342673) (lf 864793391090106426))) (node (node (node (lf 1206980094170578948) (lf 118760074313740) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12027736546106338197510) (lf 8560199058696801173524) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 13872528070710259515496) (lf 702640708586242064)) (node (node (lf 14429905047) (lf 1044957722653294666) (lf 14429905047) (lf 14429905047)) (node (lf 1089990970954113170) (lf 990893085037396018) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 8657969249) (lf 12885426200)) (node (node (lf 1826967) (lf 101164197445640) (lf 1826967) (lf 1826967)) (node (lf 53332555800657) (lf 909835981346619452) (lf 53332555800657) (lf 53332555800657)) (lf 3408175) (lf 1134992876326813724)) (node (node (lf 1515699) (lf 134148203708428) (lf 1515699) (lf 1515699)) (lf 16175194343) (lf 3277149) (lf 9298086860234290741312)))) (node (node (node (node (lf 1204359) (lf 138552290541646) (lf 1204359) (lf 1204359)) (node (lf 12886417590) (lf 6567788569145960087572) (lf 12886417590) (lf 12886417590)) (lf 7986913395) (lf 3244397)) (node (node (lf 10035389081661512728588) (lf 122605479493652) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12175328519691862294538) (lf 101166210711590) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 2072701) (lf 7084387473004291375120)) (node (node (lf 14698127515) (lf 1099000919389798492) (lf 14698127515) (lf 14698127515)) (node (lf 66526963769369) (lf 1098976173398556722) (lf 66526963769369) (lf 66526963769369)) (lf 3227913) (lf 1135030259721961496)) (node (node (lf 15101075617) (lf 801722100888010764) (lf 15101075617) (lf 15101075617)) (node (lf 16242262246) (lf 990910671452045372) (lf 16242262246) (lf 16242262246)) (lf 3309885) (lf 16912449576))) (node (node (node (lf 13355786375) (lf 131956428636256) (lf 13355786375) (lf 13355786375)) (node (lf 68723839311901) (lf 828760197903564820) (lf 68723839311901) (lf 68723839311901)) (lf 9224480056519836713138) (lf 3309941)) (node (node (lf 14161207443) (lf 122607492759602) (lf 14161207443) (lf 14161207443)) (node (lf 131405532717255) (lf 118759604551722) (lf 131405532717255) (lf 131405532717255)) (lf 1056887) (lf 9298122862643030704144)) (node (node (lf 85837127663781805736280084) (lf 1098953083653816328) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1810525) (lf 127555697705020) (lf 1810525) (lf 1810525)) (lf 3195157) (lf 102265050841116)) (node (node (lf 162734700568614) (lf 134148203560972) (lf 162734700568614) (lf 162734700568614)) (node (lf 9076870068535266164902) (lf 1044943972449714246) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162443) (lf 138550143057966))) (node (node (node (lf 2885787659) (lf 1004384089891045384) (lf 2885787659) (lf 2885787659)) (node (lf 11806492703664705601568) (lf 1044936278552674324) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 7986896951) (lf 3539327)) (node (node (lf 1677910035) (lf 127558314950716) (lf 1677910035) (lf 1677910035)) (node (lf 63227757748243) (lf 7248412714) (lf 63227757748243) (lf 63227757748243)) (lf 2023615) (lf 105557411561496)) (node (node (lf 86441664369572614215221262) (lf 7453286321284087955464) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 16980353181) (lf 134152767570000) (lf 16980353181) (lf 16980353181)) (lf 3309863) (lf 119857237147676)) (node (node (lf 131954281660560) (lf 118759604551692) (lf 131954281660560) (lf 131954281660560)) (node (lf 137454927306954) (lf 990910672525819992) (lf 137454927306954) (lf 137454927306954)) (lf 3277139) (lf 138550948364346))) (node (node (node (lf 5301739535) (lf 7248535564) (lf 5301739535) (lf 5301739535)) (node (lf 15503909063) (lf 81371108868116) (lf 15503909063) (lf 15503909063)) (lf 13872528070710125199448) (lf 1008885487810838544)) (node (node (lf 48929945329673) (lf 122610311200848) (lf 48929945329673) (lf 48929945329673)) (node (lf 65426781003799) (lf 909824986230259762) (lf 65426781003799) (lf 65426781003799)) (lf 17249050849) (lf 13825064984)) (node (node (lf 1318945) (lf 74772159889416) (lf 1318945) (lf 1318945)) (node (lf 1153045214564942040) (lf 1044943972181000252) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3162419) (lf 864793387331960872)) (node (node (lf 16443138197) (lf 1044946171204288524) (lf 16443138197) (lf 16443138197)) (lf 16040943791) (lf 3440993) (lf 131954281152576)))) (node (node (node (node (lf 1409359877) (lf 1008919574282502222) (lf 1409359877) (lf 1409359877)) (node (lf 33539064422427) (lf 747678909252026388) (lf 33539064422427) (lf 33539064422427)) (lf 8255332435) (lf 3285391)) (node (node (lf 87970662170760) (lf 105015709843494) (lf 87970662170760) (lf 87970662170760)) (node (lf 15772377291) (lf 990883183661121574) (lf 15772377291) (lf 15772377291)) (lf 68727329366077) (lf 8265006115321614434320)) (node (node (lf 14698111115) (lf 134148204101727) (lf 14698111115) (lf 14698111115)) (node (lf 1794139) (lf 9002983983354093436978) (lf 1794139) (lf 1794139)) (lf 3195149) (lf 837755296490520604)) (node (node (lf 417827) (lf 81369229328396) (lf 417827) (lf 417827)) (node (lf 1892455) (lf 1044956066809086012) (lf 1892455) (lf 1892455)) (lf 3408193) (lf 131949449314344))) (node (node (node (lf 7305658333200028598407) (lf 138554572243056) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 516155) (lf 801722102901522452) (lf 516155) (lf 516155)) (lf 13724936103172250681444) (lf 3424633)) (node (node (lf 7748434236364146507923) (lf 118760075100248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1071978770998050958) (lf 111055640952874) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 115457138689183988937637950) (lf 9298167898639304491024)) (node (node (lf 87971467575444) (lf 666607515668217864) (lf 87971467575444) (lf 87971467575444)) (node (lf 68725987057693) (lf 1044943977549987910) (lf 68725987057693) (lf 68725987057693)) (lf 3326229) (lf 9297996768450533867548)) (node (node (lf 1433647) (lf 909824986230177804) (lf 1433647) (lf 1433647)) (node (lf 66528037642281) (lf 972888577434910794) (lf 66528037642281) (lf 66528037642281)) (lf 3293515) (lf 9298023804341949300790))) (node (node (node (lf 5033517067) (lf 972852292678778888) (lf 5033517067) (lf 5033517067)) (node (lf 1153027620231119008) (lf 81369229656084) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16577880247) (lf 100060054863912)) (node (node (lf 3691175955) (lf 990900776048754758) (lf 3691175955) (lf 3691175955)) (node (lf 12470512453668770955282) (lf 120953527566378) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 2105473) (lf 138546786926616)) (node (node (lf 1564833) (lf 9002812823478508863496) (lf 1564833) (lf 1564833)) (node (lf 778331) (lf 118759604715608) (lf 778331) (lf 778331)) (lf 3457321) (lf 138548935098396)) (node (node (lf 11289920813158002606098) (lf 134152767569932) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1639378441600868458) (lf 3490135) (lf 9298167921729048674362))) (node (node (node (lf 11745239183) (lf 801722101760671764) (lf 11745239183) (lf 11745239183)) (node (lf 1035945575865442438) (lf 8560262109091584475156) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 8389615675) (lf 7084252365015470014480)) (node (node (lf 10330573011789929414664) (lf 134155384815696) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 135804250415315) (lf 1044932977064640562) (lf 135804250415315) (lf 135804250415315)) (lf 1157563658807279808) (lf 113257751363608)) (node (node (lf 6509830173) (lf 74774038937608) (lf 6509830173) (lf 6509830173)) (node (lf 1153045214564909216) (lf 972888576092618812) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3309875) (lf 1135009369000722472)) (node (node (lf 134152768077972) (lf 7248412684) (lf 134152768077972) (lf 134152768077972)) (lf 8855513644349823500462) (lf 3539297) (lf 8265123235300205346880))))) (node (node (node (node (node (lf 155653) (lf 9298239982621621616704) (lf 155653) (lf 155653)) (node (lf 135802102669479) (lf 118754504278028) (lf 135802102669479) (lf 135802102669479)) (lf 62129722695761) (lf 3178857)) (node (node (lf 13892706439) (lf 81370236452884) (lf 13892706439) (lf 13892706439)) (node (lf 1777801) (lf 1098959680724369428) (lf 1777801) (lf 1777801)) (lf 16980599003) (lf 9297861653864642740240)) (node (node (lf 3959660571) (lf 1044957723592818776) (lf 3959660571) (lf 3959660571)) (node (lf 9076798002144061571222) (lf 909824986633027634) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3285391) (lf 983064)) (node (node (lf 6509830161) (lf 1098953083654373384) (lf 6509830161) (lf 6509830161)) (node (lf 942183) (lf 120952453726268) (lf 942183) (lf 942183)) (lf 3522871) (lf 13825065000))) (node (node (node (lf 2617319431) (lf 131955757547606) (lf 2617319431) (lf 2617319431)) (node (lf 104466155454618) (lf 909808493555695636) (lf 104466155454618) (lf 104466155454618)) (lf 16443662547) (lf 3539313)) (node (node (lf 5570453523) (lf 14965932074) (lf 5570453523) (lf 5570453523)) (node (lf 1053962173398212746) (lf 101167015542826) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 139105067245789) (lf 119856431841296)) (node (node (lf 33537051025421) (lf 891787497707765768) (lf 33537051025421) (lf 33537051025421)) (node (lf 121510733439179) (lf 9003056040948131495986) (lf 121510733439179) (lf 121510733439179)) (lf 3375377) (lf 1134992876326158364)) (node (node (lf 127005875298439) (lf 990883183660941324) (lf 127005875298439) (lf 127005875298439)) (node (lf 16577798375) (lf 134148204101692) (lf 16577798375) (lf 16577798375)) (lf 3547567) (lf 8265006131814288850990))) (node (node (node (lf 22541666230281) (lf 9298167937122211463254) (lf 22541666230281) (lf 22541666230281)) (node (lf 1564855) (lf 9002812830075578630164) (lf 1564855) (lf 1564855)) (lf 16980549875) (lf 3187075)) (node (node (lf 1243008891927830546) (lf 6375997500) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 62128917192721) (lf 111056043720746) (lf 62128917192721) (lf 62128917192721)) (lf 2105535) (lf 927827290380009496)) (node (node (lf 270363) (lf 101164196904968) (lf 270363) (lf 270363)) (node (lf 123709890977949) (lf 111063023321162) (lf 123709890977949) (lf 123709890977949)) (lf 3490077) (lf 864776898415689756)) (node (node (lf 1071961176664227982) (lf 97863783038988) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16108036326) (lf 118754504278096) (lf 16108036326) (lf 16108036326)) (lf 3244369) (lf 105565599039546))) (node (node (node (lf 9887580933094851559428) (lf 105014500835340) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 56630687948871) (lf 1098959680723976212) (lf 56630687948871) (lf 56630687948871)) (lf 70926621122665) (lf 11677319203)) (node (node (lf 14429642899) (lf 111057050402890) (lf 14429642899) (lf 14429642899)) (node (lf 119861130453138) (lf 891813893235064882) (lf 119861130453138) (lf 119861130453138)) (lf 8658034801) (lf 1008908577555300376)) (node (node (lf 1826971) (lf 972878683709308936) (lf 1826971) (lf 1826971)) (node (lf 1827031) (lf 127555697737832) (lf 1827031) (lf 1827031)) (lf 3309867) (lf 1008892086491807772)) (node (node (lf 12550824083) (lf 120952453562380) (lf 12550824083) (lf 12550824083)) (lf 7449927727) (lf 3490139) (lf 8043708263219759530048)))) (node (node (node (node (lf 155659) (lf 123159127523406) (lf 155659) (lf 155659)) (node (lf 9076653869361651826838) (lf 127550597431308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 17248952553) (lf 3342697)) (node (node (lf 44531361898509) (lf 1004421474092253204) (lf 44531361898509) (lf 44531361898509)) (node (lf 12175328519692063694914) (lf 101166210318374) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16846250203) (lf 1008885487810969616)) (node (node (lf 10537361555) (lf 1044957723861254236) (lf 10537361555) (lf 10537361555)) (node (lf 66526963769431) (lf 972875381953134642) (lf 66526963769431) (lf 66526963769431)) (lf 3350935) (lf 1008926169741606936)) (node (node (lf 15100813469) (lf 1044909887589253128) (lf 15100813469) (lf 15100813469)) (node (lf 1925351) (lf 972892974139195452) (lf 1925351) (lf 1925351)) (lf 3178813) (lf 15033172008))) (node (node (node (lf 9597689991) (lf 131956025983066) (lf 9597689991) (lf 9597689991)) (node (lf 35738222026781) (lf 1044916484390076436) (lf 35738222026781) (lf 35738222026781)) (lf 16846315731) (lf 3178869)) (node (node (lf 12013707411) (lf 97862910869554) (lf 12013707411) (lf 12013707411)) (node (lf 44535523139599) (lf 108863999754282) (lf 44535523139599) (lf 44535523139599)) (lf 140754468946140) (lf 138548129792016)) (node (node (lf 51129237020685) (lf 990866690986311688) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224371956933029675162) (lf 12348686396) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3522833) (lf 100066027552796)) (node (node (lf 126456052375686) (lf 118753161723916) (lf 126456052375686) (lf 126456052375686)) (node (lf 16040911015) (lf 1098987168514834502) (lf 16040911015) (lf 16040911015)) (lf 3260743) (lf 123156980039726))) (node (node (node (lf 9731907719) (lf 9298239996915272777818) (lf 9731907719) (lf 9731907719)) (node (lf 1441187619047702560) (lf 101165002522644) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 8121147479) (lf 3359103)) (node (node (lf 10537312403) (lf 122610311200828) (lf 10537312403) (lf 10537312403)) (node (lf 1513271053890756624) (lf 1098989367538040874) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 2056383) (lf 85769960259608)) (node (node (lf 221199) (lf 1098953083654062088) (lf 221199) (lf 221199)) (node (lf 16980386013) (lf 120958627840080) (lf 16980386013) (lf 16980386013)) (lf 3162407) (lf 927827293198991388)) (node (node (lf 1581201) (lf 111063023042572) (lf 1581201) (lf 1581201)) (node (lf 7449960523) (lf 127550597431376) (lf 7449960523) (lf 7449960523)) (lf 3162451) (lf 123157785346106))) (node (node (node (lf 1206980094371930116) (lf 118753631862796) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 12027736550504384708614) (lf 909808495837659156) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 13872528070710259515480) (lf 864770297587499024)) (node (node (lf 13745439023113) (lf 1098989367538212938) (lf 13745439023113) (lf 13745439023113)) (node (lf 1761367) (lf 1044936280565940274) (lf 1761367) (lf 1761367)) (lf 8657969217) (lf 1008911876090232856)) (node (node (lf 1564815) (lf 1098979473275912200) (lf 1564815) (lf 1564815)) (node (lf 106390194929471084095537184) (lf 108857020432444) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3440943) (lf 837765192095219752)) (node (node (lf 16443187379) (lf 108858899480588) (lf 16443187379) (lf 16443187379)) (lf 16175194319) (lf 3318163) (lf 117660629778496)))) (node (node (node (node (lf 1204363) (lf 8043744299713359953998) (lf 1204363) (lf 1204363)) (node (lf 1531963) (lf 828753600833699860) (lf 1531963) (lf 1531963)) (lf 7852679251) (lf 3260781)) (node (node (lf 10035389081661512728584) (lf 1098959680724262932) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 14698537163) (lf 1098979475289178150) (lf 14698537163) (lf 14698537163)) (lf 68727732084845) (lf 102264245534736)) (node (node (lf 12550627475) (lf 127558314983528) (lf 12550627475) (lf 12550627475)) (node (lf 1549304248956297302) (lf 8117540267814424346674) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3260681) (lf 131949449314328)) (node (node (lf 1008911880453062800) (lf 101165002031116) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7315726437) (lf 1044953867785797692) (lf 7315726437) (lf 7315726437)) (lf 3326269) (lf 1080981565829988392))) (node (node (node (lf 11208351879) (lf 15033368672) (lf 11208351879) (lf 11208351879)) (node (lf 1423205656064114716) (lf 801722101559345172) (lf 1423205656064114716) (lf 1423205656064114716)) (lf 2007157) (lf 3342709)) (node (node (lf 12013756563) (lf 1099000916571226162) (lf 12013756563) (lf 12013756563)) (node (lf 113813078204559) (lf 120958627840042) (lf 113813078204559) (lf 113813078204559)) (lf 1056863) (lf 8855419019271705673744)) (node (node (lf 85837127663781805736280076) (lf 666607514460258312) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68725987057755) (lf 12348915772) (lf 68725987057755) (lf 68725987057755)) (lf 3227925) (lf 8264979100320919928860)) (node (node (lf 1333122667058085896) (lf 101167015542796) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1908841) (lf 1098987168515063878) (lf 1908841) (lf 1908841)) (lf 3195211) (lf 8264979114614571089974))) (node (node (node (lf 5033271307) (lf 122607895642120) (lf 5033271307) (lf 5033271307)) (node (lf 1441222253865320480) (lf 101165002752020) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 7986798647) (lf 85764591607836)) (node (node (lf 1677910023) (lf 14966161468) (lf 1677910023) (lf 1677910023)) (node (lf 63228026183699) (lf 134148203872298) (lf 63228026183699) (lf 63228026183699)) (lf 1958111) (lf 327704)) (node (node (lf 1319067) (lf 7969795155348894924808) (lf 1319067) (lf 1319067)) (node (lf 1135030266232520860) (lf 1044950574619754578) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3326247) (lf 123155772080156)) (node (node (lf 1466419) (lf 120958627840012) (lf 1466419) (lf 1466419)) (node (lf 13429788193594314408036) (lf 1044953868054364248) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342675) (lf 8855401027962940342330))) (node (node (node (lf 5301985295) (lf 134148203995148) (lf 5301985295) (lf 5301985295)) (node (lf 14430036103) (lf 1098959680724140052) (lf 14430036103) (lf 14430036103)) (lf 2056315) (lf 79172890460176)) (node (node (lf 48930482233353) (lf 127558314950736) (lf 48930482233353) (lf 48930482233353)) (node (lf 103367511432038939215151126) (lf 97861904072754) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249050817) (lf 963883575726948376)) (node (node (lf 2214830105) (lf 972852292208787464) (lf 2214830105) (lf 2214830105)) (node (lf 1013431976714764448) (lf 108858899480636) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3195187) (lf 12482723880)) (node (node (lf 1515669) (lf 111057922768908) (lf 1515669) (lf 1515669)) (lf 16040911055) (lf 3473761) (lf 12885884992)))) (node (node (node (node (lf 1409392645) (lf 1080977168320561230) (lf 1409392645) (lf 1409392645)) (node (lf 67624059232299) (lf 801722100888190996) (lf 67624059232299) (lf 67624059232299)) (lf 7718199347) (lf 3375473)) (node (node (lf 1204243) (lf 105014501015590) (lf 1204243) (lf 1204243)) (node (lf 14698504331) (lf 891803991053746214) (lf 14698504331) (lf 14698504331)) (lf 68727329235005) (lf 9298023783451228373008)) (node (node (lf 14698373275) (lf 134155384815724) (lf 14698373275) (lf 14698373275)) (node (lf 51133398278219) (lf 8560280139982768406578) (lf 51133398278219) (lf 51133398278219)) (lf 3244301) (lf 864776894657396764)) (node (node (lf 1368103) (lf 972858889278226444) (lf 1368103) (lf 1368103)) (node (lf 7047274567) (lf 120953527566396) (lf 7047274567) (lf 7047274567)) (lf 3440961) (lf 100067235512366))) (node (node (node (lf 1122313) (lf 16912449656) (lf 1122313) (lf 1122313)) (node (lf 516151) (lf 7969795161945964691476) (lf 516151) (lf 516151)) (lf 1675407239156768882) (lf 3449251)) (node (node (lf 1220629) (lf 122610043519064) (lf 1220629) (lf 1220629)) (node (lf 1071978770998018190) (lf 118753161871402) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 2105595) (lf 1080943083460100112)) (node (node (lf 990879889489084564) (lf 666607517010395144) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1567320846489067610) (lf 108864000065606) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3375385) (lf 7600923335263932383260)) (node (node (lf 25841409253391) (lf 97861903990796) (lf 25841409253391) (lf 25841409253391)) (node (lf 13282196226605860044900) (lf 1044946171472969802) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3342667) (lf 117659958689846))) (node (node (node (lf 13624369291) (lf 1044957718224109576) (lf 13624369291) (lf 13624369291)) (node (lf 581699) (lf 945837291111677972) (lf 581699) (lf 581699)) (lf 16577781975) (lf 327715)) (node (node (lf 5838659603) (lf 1004423676470984774) (lf 5838659603) (lf 5838659603)) (node (lf 133605361377491) (lf 1098999263142838314) (lf 133605361377491) (lf 133605361377491)) (lf 8658067577) (lf 11677319192)) (node (node (lf 1826977) (lf 101164197052424) (lf 1826977) (lf 1826977)) (node (lf 778327) (lf 1098997068683182168) (lf 778327) (lf 778327)) (lf 3162411) (lf 8265105201110486532124)) (node (node (lf 11289920815357025861650) (lf 108856349261836) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1639378441399517284) (lf 3178841) (lf 1080966173204283450))) (node (node (node (lf 13892722831) (lf 801722103908155412) (lf 13892722831) (lf 13892722831)) (node (lf 1777863) (lf 972858890620960788) (lf 1777863) (lf 1777863)) (lf 8255332411) (lf 7600761199080276983824)) (node (node (lf 10330573015638421454856) (lf 1004423677276291154) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 135804250415303) (lf 97863783120946) (lf 135804250415303) (lf 135804250415303)) (lf 3162371) (lf 14362001432)) (node (node (lf 2214797329) (lf 1098953083654209544) (lf 2214797329) (lf 2214797329)) (node (lf 843877) (lf 1044946171204288572) (lf 843877) (lf 843877)) (lf 3326259) (lf 12885426216)) (node (node (lf 1499191) (lf 134148203872268) (lf 1499191) (lf 1499191)) (lf 1974385) (lf 3162467) (lf 9298140903429819285568))))) (node (node (node (node (node (lf 548869) (lf 1135012667536113728) (lf 548869) (lf 548869)) (node (lf 100617327796375) (lf 1044956066809085964) (lf 100617327796375) (lf 100617327796375)) (lf 13577380161132323242064) (lf 3211625)) (node (node (lf 13892968591) (lf 122605479264276) (lf 13892968591) (lf 13892968591)) (node (lf 1908873) (lf 101166210170918) (lf 1908873) (lf 1908873)) (lf 16980598971) (lf 819734300642836496)) (node (node (lf 6107144219) (lf 118760074477656) (lf 6107144219) (lf 6107144219)) (node (lf 9076798002144061472918) (lf 8560199075189475590194) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293443) (lf 16912449560)) (node (node (lf 6510092321) (lf 972852293551194120) (lf 6510092321) (lf 6510092321)) (node (lf 942187) (lf 127550328799292) (lf 942187) (lf 942187)) (lf 3359035) (lf 1135020364117164072))) (node (node (node (lf 4764803079) (lf 14362280022) (lf 4764803079) (lf 4764803079)) (node (lf 137451705688242) (lf 81369229508628) (lf 137451705688242) (lf 137451705688242)) (lf 16443662515) (lf 3424627)) (node (node (lf 82814444134824463330082835) (lf 122610311200810) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1810635) (lf 909824986230177834) (lf 1810635) (lf 1810635)) (lf 141304224719069) (lf 123154966773776)) (node (node (lf 18143888187405) (lf 909801896485683208) (lf 18143888187405) (lf 18143888187405)) (node (lf 138003542139091) (lf 1098976173398786098) (lf 138003542139091) (lf 138003542139091)) (lf 3440913) (lf 95667980976156)) (node (node (lf 100067236438150) (lf 12348375052) (lf 100067236438150) (lf 100067236438150)) (node (lf 15638257863) (lf 909835983628353606) (lf 15638257863) (lf 15638257863)) (lf 3162439) (lf 113261375242286))) (node (node (node (lf 9739988966106397196292) (lf 1080981566367072342) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1564847) (lf 101165002358804) (lf 1564847) (lf 1564847)) (lf 16913441010) (lf 3219847)) (node (node (lf 1243006692703223812) (lf 14965932092) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1513271053890756686) (lf 972888576092618794) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2056439) (lf 10469212184)) (node (node (lf 270359) (lf 909801896485928968) (lf 270359) (lf 270359)) (node (lf 16980353243) (lf 1098989372101787722) (lf 16980353243) (lf 16980353243)) (lf 3359007) (lf 113260167282716)) (node (node (lf 1581231) (lf 1098976173398310924) (lf 1581231) (lf 1581231)) (node (lf 1925227) (lf 1098997064119550032) (lf 1925227) (lf 1925227)) (lf 3260753) (lf 8265006138411358617658))) (node (node (node (lf 1206973497100812292) (lf 14966784012) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12027736550504854511682) (lf 7453376399873705295892) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 66528306077785) (lf 16107044899)) (node (node (lf 12282159239) (lf 122609103142986) (lf 12282159239) (lf 12282159239)) (node (lf 133055269986450) (lf 101167015788594) (lf 133055269986450) (lf 133055269986450)) (lf 8658034785) (lf 1080966172666970136)) (node (node (lf 1237135) (lf 990893082218823688) (lf 1237135) (lf 1237135)) (node (lf 1827023) (lf 1099005864776204392) (lf 1827023) (lf 1827023)) (lf 3326251) (lf 9298167905236374257692)) (node (node (lf 16308986035) (lf 127550328635404) (lf 16308986035) (lf 16308986035)) (lf 7449731119) (lf 3539291) (lf 8265069192104676802624)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131955220676686) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9076653868811560468630) (lf 1099005860212703244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 140753663541480) (lf 3178861)) (node (node (lf 44531361882121) (lf 1004423673115541524) (lf 44531361882121) (lf 44531361882121)) (node (lf 12175256455500754599946) (lf 101166210482214) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16846250171) (lf 1134986279256391696)) (node (node (lf 10537361547) (lf 122610311331932) (lf 10537361547) (lf 10537361547)) (node (lf 53332287348761) (lf 990889780731052082) (lf 53332287348761) (lf 53332287348761)) (lf 3178761) (lf 1080987063388209176)) (node (node (lf 12953329809) (lf 1098953083654602760) (lf 12953329809) (lf 12953329809)) (node (lf 1990887) (lf 1044950569250865212) (lf 1990887) (lf 1990887)) (lf 3244349) (lf 16107044904))) (node (node (node (lf 10134560903) (lf 14630715482) (lf 10134560903) (lf 10134560903)) (node (lf 68723839311931) (lf 81371108556820) (lf 68723839311931) (lf 68723839311931)) (lf 16846315699) (lf 3228021)) (node (node (lf 14161191059) (lf 1004418177570586674) (lf 14161191059) (lf 14161191059)) (node (lf 100949364644900102929465358) (lf 111063023042602) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139105000128732) (lf 8265105194513416765456)) (node (node (lf 51131384569877) (lf 1044909887320064008) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224371956933029609626) (lf 118759604551740) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490067) (lf 8264961085922410414108)) (node (node (lf 57727112241161) (lf 127550328487948) (lf 57727112241161) (lf 57727112241161)) (node (lf 16577781927) (lf 8560262136579375169606) (lf 16577781927) (lf 16577781927)) (lf 3293511) (lf 131953073193006))) (node (node (node (lf 9664798854) (lf 1080987063925211232) (lf 9664798854) (lf 9664798854)) (node (lf 1441222253865320508) (lf 972878684514615316) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 8121147447) (lf 3383707)) (node (node (lf 10470203538) (lf 127550328660028) (lf 10470203538) (lf 10470203538)) (node (lf 1728595) (lf 118753162035242) (lf 1728595) (lf 1728595)) (lf 2023663) (lf 1134992876326060056)) (node (node (lf 188431) (lf 828760197098258440) (lf 188431) (lf 188431)) (node (lf 15101304989) (lf 127555697705040) (lf 15101304989) (lf 15101304989)) (lf 3211559) (lf 9298086840443081441308)) (node (node (lf 1974465) (lf 12348686348) (lf 1974465) (lf 1974465)) (node (lf 7449960491) (lf 1099005860212703312) (lf 7449960491) (lf 7449960491)) (lf 3195219) (lf 131953878499386))) (node (node (node (lf 1140973575) (lf 122610311200780) (lf 1140973575) (lf 1140973575)) (node (lf 14430101703) (lf 990873288056635412) (lf 14430101703) (lf 14430101703)) (lf 13872496543863466164312) (lf 9663873040)) (node (node (lf 48929945346057) (lf 115455096930384) (lf 48929945346057) (lf 48929945346057)) (node (lf 48934106587207) (lf 101167016017970) (lf 48934106587207) (lf 48934106587207)) (lf 8657838145) (lf 1080969471201902616)) (node (node (lf 1826959) (lf 891787497708158984) (lf 1826959) (lf 1826959)) (node (lf 106390194929471084095471648) (lf 972886377069330492) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3506479) (lf 11677319208)) (node (node (lf 1466517) (lf 111056043720716) (lf 1466517) (lf 1466517)) (lf 16175194287) (lf 3375457) (lf 119859653066816)))) (node (node (node (node (lf 9799024774) (lf 8265105228598277226574) (lf 9799024774) (lf 9799024774)) (node (lf 33539064487979) (lf 747678906030800916) (lf 33539064487979) (lf 33539064487979)) (lf 7852679219) (lf 3309933)) (node (node (lf 9731956873) (lf 105014500868134) (lf 9731956873) (lf 9731956873)) (node (lf 15772278987) (lf 891803990382575654) (lf 15772278987) (lf 15772278987)) (lf 70926889558077) (lf 9297996761853464100880)) (node (node (lf 14698111123) (lf 1099005860212703327) (lf 14698111123) (lf 14698111123)) (node (lf 15101272279) (lf 8560262125584258891826) (lf 15101272279) (lf 15101272279)) (lf 3293449) (lf 1135039055815114776)) (node (node (lf 319523) (lf 81367887151116) (lf 319523) (lf 319523)) (node (lf 7852597349) (lf 118754504278076) (lf 7852597349) (lf 7852597349)) (lf 3350935) (lf 123153356161064))) (node (node (node (lf 11208417415) (lf 138553498501216) (lf 11208417415) (lf 11208417415)) (node (lf 1423205656265465884) (lf 7305712375291212873748) (lf 1423205656265465884) (lf 1423205656265465884)) (lf 68727597867123) (lf 3252619)) (node (node (lf 14161240211) (lf 12819300432) (lf 14161240211) (lf 14161240211)) (node (lf 1071978770998051014) (lf 127555697705002) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 974959) (lf 8855446040869469945872)) (node (node (lf 121506572230805) (lf 6567707497755597504520) (lf 121506572230805) (lf 121506572230805)) (node (lf 53332555816989) (lf 134152767569980) (lf 53332555816989) (lf 53332555816989)) (lf 3277077) (lf 8855274910680699322396)) (node (node (lf 10994736874783047434250) (lf 97860561813516) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 66527500754985) (lf 972888576092667978) (lf 66527500754985) (lf 66527500754985)) (lf 3244363) (lf 837769594302578742))) (node (node (node (lf 2885804043) (lf 1004413776705437704) (lf 2885804043) (lf 2885804043)) (node (lf 12953526433) (lf 1098979474081218580) (lf 12953526433) (lf 12953526433)) (lf 7986667575) (lf 85766403588124)) (node (node (lf 3691192343) (lf 134155384815676) (lf 3691192343) (lf 3691192343)) (node (lf 12470512453668972421186) (lf 990910671452045354) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 1958079) (lf 123151745089560)) (node (node (lf 1319063) (lf 8117369107938839773192) (lf 1319063) (lf 1319063)) (node (lf 1826911) (lf 115461069832274) (lf 1826911) (lf 1826911)) (lf 3375401) (lf 131951865233436)) (node (node (lf 63225878470707) (lf 127555697704972) (lf 63225878470707) (lf 63225878470707)) (node (lf 13429788193594314408036) (lf 1098997064119713880) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359063) (lf 9298140900131284402234))) (node (node (node (lf 9731956875) (lf 860278798225293332) (lf 9731956875) (lf 9731956875)) (node (lf 127008023109831) (lf 945837292856688660) (lf 127008023109831) (lf 127008023109831)) (lf 8389615723) (lf 702640709391581200)) (node (node (lf 10330320810210796666888) (lf 7248535632) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 103367511432038939215052822) (lf 972875381952970802) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 17248952545) (lf 1008919572671741976)) (node (node (lf 2214830097) (lf 990866690986704904) (lf 2214830097) (lf 2214830097)) (node (lf 9445746397716005191840) (lf 1098987168514752572) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3227955) (lf 1008908577555300392)) (node (node (lf 2007225) (lf 1098989367538040844) (lf 2007225) (lf 2007225)) (lf 16040911023) (lf 3490145) (lf 138551351017536)))) (node (node (node (node (lf 1105927) (lf 1135020364117508174) (lf 1105927) (lf 1105927)) (node (lf 32439015923739) (lf 101165002211348) (lf 32439015923739) (lf 32439015923739)) (lf 111830139851395719213236274) (lf 3457393)) (node (node (lf 3422724115) (lf 105014501408806) (lf 3422724115) (lf 3422724115)) (node (lf 15772246155) (lf 7969885243834116915238) (lf 15772246155) (lf 15772246155)) (lf 68726792364093) (lf 113259361976336)) (node (node (lf 8043618171440365453450) (lf 801715503818178568) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 67626206978131) (lf 990889781804892210) (lf 67626206978131) (lf 67626206978131)) (lf 3260685) (lf 927827290380107804)) (node (node (lf 30239724216359) (lf 81371108376588) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047274535) (lf 1098999263142838332) (lf 7047274535) (lf 7047274535)) (lf 3473729) (lf 8264979110216524578862))) (node (node (node (lf 13745036271623) (lf 8265123247394833252438) (lf 13745036271623) (lf 13745036271623)) (node (lf 516143) (lf 8117369114535909539860) (lf 516143) (lf 516143)) (lf 1675405039932162148) (lf 3473785)) (node (node (lf 15944596496403) (lf 122610311954524) (lf 15944596496403) (lf 15944596496403)) (node (lf 62128917192783) (lf 120952453562410) (lf 62128917192783) (lf 62128917192783)) (lf 2105591) (lf 85764591550488)) (node (node (lf 120957017759898) (lf 8559955857719852957704) (lf 120957017759898) (lf 120957017759898)) (node (lf 1567320846489067548) (lf 1098987173078532166) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 3424537) (lf 105563585773596)) (node (node (lf 11142328850567594852366) (lf 972875381952888844) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13282160193960349040680) (lf 1098989367538319434) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3490127) (lf 131953610063926))) (node (node (node (lf 111061010333835) (lf 74774039224328) (lf 111061010333835) (lf 111061010333835)) (node (lf 614467) (lf 972858889278554132) (lf 614467) (lf 614467)) (lf 16577781943) (lf 548904)) (node (node (lf 5838659591) (lf 1044957722384859206) (lf 5838659591) (lf 5838659591)) (node (lf 120410953375891) (lf 1099005860212703274) (lf 120410953375891) (lf 120410953375891)) (lf 8658067569) (lf 95665565057048)) (node (node (lf 1269911) (lf 891813890416492552) (lf 1269911) (lf 1269911)) (node (lf 778319) (lf 1044956072177893468) (lf 778319) (lf 778319)) (lf 3195179) (lf 8265123215508996046876)) (node (node (lf 12550856883) (lf 111055640952844) (lf 12550856883) (lf 12550856883)) (lf 1639378441600868452) (lf 3227993) (lf 9298239979323086733370))) (node (node (node (lf 11745222795) (lf 105013293056020) (lf 11745222795) (lf 11745222795)) (node (lf 1908935) (lf 990873289130475540) (lf 1908935) (lf 1908935)) (lf 8255135803) (lf 85771570872336)) (node (node (lf 10330573015638421438472) (lf 1099000918718709842) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 135804116164807) (lf 1098976173398392882) (lf 135804116164807) (lf 135804116164807)) (lf 3187075) (lf 14630469656)) (node (node (lf 4362346521) (lf 909801898767892488) (lf 4362346521) (lf 4362346521)) (node (lf 876645) (lf 111057922768956) (lf 876645) (lf 876645)) (lf 3359031) (lf 1008911876090232872)) (node (node (lf 11437512784544503578646) (lf 972892974139195404) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 62129856946281) (lf 3228003) (lf 8855446067257749012544))))))
set_option maxRecDepth 524288 in
private def p18513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8e412642d984c20b62134c25d04d109ae12e826a85af098416b432386b60c8a157c35f055d14be2d2852e8b4716942d145858b4a16122b8c5a50ae114b62d2852c82a717e40a940a78bf2029a2a2c5f90a8916fe2fc85be8b2f17e42f2452b8bf214aa2a0c5f90a81003e2cb800e8b2b165c2ca45238b2e148a2bec5970af9141e2f685068b9317b42e445218bda148230fc6210c3d156e310855a8bfb18f42fe45d98c7a1762313c64b0c91178e32585e28b13192c2c446018c9e1802285c64f0a15178632785e08baf193c2eb45878c9e161a2bfc64f0afd186e30d86308bd7186c2f545918c3616422f4c6370bd1171631b85c48b6f18dc2db458f8c6e163a28ec6370a39170e32385c2871719141c544fd8c8a13f22e6c6450b9912ee32984ba8c07194425d46018c9a12ea20fc62b083d17f6313841e8a9718a420f438b8bfa0e2a2a4c6030715151e300838a82a715240a9452f8a96054a285c54702a5029e29780a6801f142c00745078a0e003a281c503001d13f627e800e844308ec11042238476088a190c35b06410bd61ae82f485ef0d7417b42b186be0ac2147c25f051d0a4e12f8292851b097c14642db84c20b6a1b6c35906d9319e0c38c82934b090c4d2437b86c20dea12dc24104b5314e1218c66988706146294c3189de30c22ffc3d10bfd30b62188c42985708ec6164be584ba30aa1a5c34b17c9071612381c485730d9c15c42b786ce0ada15ec367057908261228208841b0914106420f848a083a113c243044d0896121822486130d94184430786ca0c1a182c3650609082e122820a86030d94180430386ca0c0a1bbc36106ed0cc61b18330865b0d8c196432f86c60cba1bac36106e90dce1b0837286f30d841bc4c0786ca301a605c2451815322607c85f30a7f18f429f4c878b3a06c42acc63d0ab1176e2fc85da8b0318f42c0454d8a9a076a642c5390c65020e01c83b104f501fe041807f002d320e1ac84ef06d93206082813298ff046c03b8170934b121c113437186b20dc249fc3eb07d20e4a31dc63d0c7524be4bc892f025624fa3bac1790eea1e3411689a498fb0ea41e24a9b88622a6a63dc10f027531e627884aa98ef0d9422e8273060d2a6e05c82e694331e4438280450d5526961ac84ef06da30cc1294797943226940958a9a8e231c443cb80450d7108a6121822898eb00c402745678b2e159a639c0af05d131c6009804e98df0d941b0831898db0d8c1b282e298d70ebc1d684d883b7066c0ed47d18eb21f4411687f498d302bc1734c67890e08a2632c3cb033230620a1c4f10285096e27a825a98c7182c28bc5ed0a2d18761d481a88ad318742b44c6180e20702115c2430455317e121848704550fde62c8c5c87e70fdc1f9839298bb066402981b886f713dc1bd4c5b879606640298c51037231665fd851898af137c250450984be0f4428485fe97c7090c2118427044d17fe0cc805b037114e62f685388ac3103420584d88a77165c29d455187622f8a294c24109f2064c12d447589f20de206dc2c5030a13ac1ac83e3047e01c410a85ef0bea193c31085470ad21934294861f18aa07040498095080e10241cf802500a600641e58395037215942b085ed0c6e141c2ff8551001e0e2c0d080db08a6054c25d810108ea08aa62ac3e3047e01c40df425189c60942629c35909d60b141b74c5180a6307a627c39909360f72626c36706ca09ea623c4f9188d312e07980c69893016c0db45738c8a15ca623c36103260dea622c07d0135310e05c82ea83ff08f40ff4c31847230c2620c64f0ad130fe0ad816d0135150e3258542985f113c6174481890612041c94c3d8482096a61dc107064530e61f18408986f0f8c0cf81c085770d9c04382ba986b0d640c38c3106de30ce2d085f78bf217da618c18704a930be11e819f07c607040a78200985b11fc085822082870fa426c4141828205540a14c19871630641ee4c2b874200ac13645118c8e1442614c38307b1309e24c8c25880a0dfa611c5d70c9e14f2610c49907b9307e00c808f00cd3076202839d07b2306e1c58c198c1e19142fe4c178932110260ac40518270f241ec4c1187960f62607c49b06fd184e31b8612981b126c22045058a0a18c42204c0b88c203ac1054c0981420322603c46101d60c12602c17b02a60db42a3864f0bdd14de30d85368b6716cc3228518980704b40364c0181b2113407e84710c8315042fc864087bf08f406b844f040211c42bf864f0c710f6e1b0837a84070ea410181ad806e06b21bfc3df06fe0f6a5fec3c907b92fde53281f7148d2fc605580a902e115362b986450c5912c61e08bfd0a990aee1fc82ba895f12bc25e84b0800f001c0018bf68aab0d9c15d450d8a1a15522d7c5ed0b5d15765f8855c8c3b193c30e45a78c8a16ca27fc4ff0b4d2ffe2d38bfd8c8a18125fdc6450ab92fe62d485b48ba714142e94001800e0004303c39d04d5140628086068af314142bc45a98a0216a25fbc3c90521142614885090ac92fd61ee8bf38b662fc6322860e8b77137c204454f8c8e153a284c5090b752fbe272846c97db19142a645778aee18dc2b04beb8bea2fa6310852897cf0394074801681c7039c071801697cb1214089832c97c700e40d642538472094a5f0c15702be04fa5efc15902c204fa5eecb33080a2cd25edc18704a1) (ReplayFast.packedGroup 6 0xafc38146f58dea0d841b28319120a1c141868700985b0d941b18c2c9b0b32142204d838996130c256470982ba059409f46f589aa130c20788f506c20d941b386f50e120afc3854d818a3a144a645c4ed07c2060c1618c8b04a935fe27582c51886312662484089917322c2cf4d7d815e0baa6bdc36506c635da6bcc42518d935de05782e49aeb1d6c3a9c3350ea5326e248811d04551b8e11982310dc5128e271847909451ac60aa8c9a8d5f1abc3584d7383ba15dc62e4d71883610741104d6f825601ac6b6c0c91ad714dc28f4d69899e103a18ac4670629140e28181dc80c700fc0314d67811e01b26b2c00900c5358e02a8066981301546044c0d873a009c1354c0987920a42003c39d000d1ae6606812b0c6614e460442db85b61ae42f24cef873e33ba679c46119e52fd602a83c917ea0a426b0c1190449357e128850b0b3133460bc8cd09abb03cc0254d5b801a07726acc3cb07b91f5e2d186428e771f5c3ed83370e75355e30d86149aab07742be85489aa711b43218d518b46095202bc4e904a900a60cb80570052003a6a7c391088d1f1611887c4981b10546064d4d848e09040e94629879618a2003c027000d318e20283be97f3012463183be800f0aac13540018556001c5fc80009a970e741df4d4997f20a4261fc247048230fc20781d29a63349c2b285211a51090e69884d7098a103c1218d1d1a8f091c1208c3f03a5151e2d785468b5b14142d64d4587a2300c2ff4d43814a13f26a0c64101f134fe013804a9a7b14640314d3b80a6019a69cc3cb071534c669882429a6f0f441484d359136321431b489b872e226a35cc5d30b591abe18883130d5d1ac63588675061e1ae2699c35f00ea054a44dc417113534c612282470c3934be1ce82669a5710141ec48a180b60f44149489f80aa307a44ec05500d51f4e11682330fa5226e233843e913310942234897817210c40f44877800600140dc857703b921962b884ba848734ac43b8865099a090c262815b02c6227c44e813b112e04ac44d81f703d6228425588990936085c39d4d2d83e212aa695c1f5113534a6029806a9a4f085c62ec3cb18b934961ce8d23804e09b2690c41d014a0b6268fc417087d347612282471a3700c40d34d1987c6101a681c3111a05345e11d847b0c0134560ac8161027510be1708308885710bc2154d1389820f6a688c189027d343e03b8079002d335e2798cd698c3318412a4d0d820a11ec1104d0b869a342a23ac19308e9342e27984ac9a13117c1074d0789c20cd41b74d0583220f6a681c0d9089a0bd2680c33b0f2533fe2c285fa99fb038c00b81e1041533ee19c883699f3035c227820099ef2d942338b6899eb0c44411499d825e04c44ce4c4b8776312a679c0eb0611206e0c080fc816f113423640b3816e02cc0b84111822208aa35ec11305360cba350c6a1109e1af4160881c8d431a8416282c310351a8635c82bf0d4133c61fc8087057933ae0708cea864711fc1914cef804a0682676c0eb060d33ae22b81fe99d30a7408d832e99cf0a5425e84c1065e05842aa4ce58476161c285822101a207541054ce382c20cba670c1b9004a141c2b24cdf831a32d2654cca904a9123e247822a980330040274cdd8a7e167412a4c97890a325a66dc61d19b31544144434582260d1409f4cd7869a0de266ac18d069e32d2669c0450129334612981350a8a16821a8c4f306a1333e01880168af3035406981db0a0715e42814cb7820a32da086c10d021e005a65bc231196d333606b80fc9997044c09f4cc9897e131c2564cc787ba33162918618998705040fc84ae9983116426c442b8856136265fc5a10bee0dc2128c23304a10f9611883e4997b133c0e24cbb867613841b74cb98bea187c5f485ef188201c41f18c390c0e06bc04a4cb788f6088a65ac4f706f1128e12984a30c4e166a659cc7f080d32c62808610855f0a2c1574caf89e60d346414cad97d60dc2655c2531953150407e4ca781c60832652c0e105ed0f9623d810504760cec270817b06b217bc2f885870a86189c1118221026604d425184a10c8e014c1e58417013e0f643078bfb0ae60e2c0db81db08aa0f943004ca3821611fc111432382160c8a650c03103550fbe1f7840e993f0ea40d54c9d81b203f264dc16101353266083833908f20c8a64bc295065d32560c6834f06f1324e13782b8992309bc15e8c8f899e0c1a646c4ed04a5318629585a086a30d446304c8b8c3e1022312c5a30c49320e0c8837898ff31241b84c61831a0de22a0c5410b41312e1f08408989317dc3114c3b87ce0702296c0950a5a102261ac479064130866218c1797d60252602c18d07b5300e2b38548980300b4017817097b7141c2a3452d8a5a1892329c3ed057919461f6840e8c9f09bc183464d80e60252325c4e10c930cec1b6464789420e6425140db8486036a322c359180918f61888c008c6f006c6254631803a300a315c399182d18a61cc8c208c4308e461a448386c631fa0a1c4830285142602d85088c0f08fc630447586c211d2128c23904a117e61e88c488bdb0d6c61d45e584ba181a12ac23904a906fe11f81be837306640dc41b7833206da1b7c35906dd099e12e826684db09741364201847a08020d0c1970341070611f81c08523097c14841dd833607722d2c23917b5093e11c824e849b)) (q (ReplayFast.packedGroup 6 0x2d3c2338b529b4f061c1b84da18992368449f40b981720ba26cec1df1b3a08a23cdc79b07b509e613c803a9b4b132426084aa9b47033409d4d758992133c6ba480389ba200a655c1df1ac1210e0c08caa8e831d043e3823110051c5605780ce8e171c54421870b0e1d210e189831110851c2e186870a99db01f415c47ff89ce13a43ff480589d233b203cc07900751f260c3817b03021b0a3a1c8050e8608c43e44da1888a31e254fc39f153d367e37681750e811bf618686fc9b3b057c1054d9b802a033a6ccc3130fe1365e2ed85a088670b742194d95830a0b041b84209820a2462073c20b0412039c0d548538336214a6c9c1df04510e8e1d183c49b23135c26a81371a1e05c2459c3f51165363e0f382289b1b07dc25544b383c6082a085c47f02160c82239cbe7060d11be23984b308dd35ee1a3832e9a670c1c69983009aeb0cc40af83088f2b03643ca4d7381d6120a6a0cd4108d9335e075820e8327064c66b43df833e0f7a346c18102fa1a326b3c0330571355646b82129a8b05541964c23984603f269cc33b04661692699c0e505d134ae0ef8c5283ff035c0ff42f7889a0bda686c4eb06e1342e06b80f88bc7178c29e46418c8203f267dc49f09362d8a24ac4950c0133be08e811505d132ae18984e701fa1904236484781d608323cdc157060d178e2bf820081ff178c2cd40fb81fe051c07d4715909e1c5418788468f2b05fc65546d98db21e6c1888794997f32fc41c4039807206aa676c253199f1f5c2384cbf8e060c4c4194cbb8a1e0122656c4e703020c4c1b84c978aa616bc5f24c8986223272036c18700d9319e64483708b4b319c61985a480db13bc65f85a480d3113c238400380da000c0344c6d831204ea631c417013e0772006c0c9001a01aa446c09f111907a600981e890a709844294c4d84be3512473c45911cd311602984a888730e6421c46b987321ae261bc0191acd30561ca8d2a912705ec44948a5866e229248ec3951829246611f8d32922b0cdc67d490d847e30da482c1af19dd10be22c842e91ff08c46864487890e342a35ec3490d7909460bc8250868b06341a248fb82f632ea47ac347192d17e60cc85f88b4b13bc2d2434b86c60d2a475c053079606da473cbe7002e09d418348df8532020415c48d788c233b246ac3a3074a13620ffc44f03fd234e089832c919306341ba48c78912044c16e83490659230e1a482e8916b05fc07c4893866e0db2335c179030605fc33545e9861a224a2e8c5e90ba122ce1f8839286f30d0414a8ce706f205540ac832f09921552310c4ef0c410ac603982c307c20ac21bbc19309f20dda213c427088d22be0c48c449157062c61e48a5820e2292454c17b026522960bd81349127139c05b48918bf6168c618488d882e076a444c2ef1a41221e3c2878d057e1e3a441cd750ea918e62eb86389103203c41982c10d51153604f84170a9a226a433c4ab06a9218e30283bc8107020c43181f510cd21e60cc83951a712136426876890a7029420e8d54895304c403540838dea21e42548083111a13540b784c302ba0a14207888710a6026c440408381060a9c254888f10f212a437a84d509860d842078887080a0dac419485586721cee19d882a895321e425480828873126421c4505882a3062254c1f91af61bd426a84cb09860d840ae816506c60a9c254840f03de08ac09f885511120f2c28288c911fa22bc24d82170e7514161ca84151106313c24d85050c29220e46388831199215645588ff11ae22d420e80a510a9222645388a511071264202883a90f3020c44982a7121e22a426584c306c205740b2836303f2247425481ef0456235409f88b3042e127439d484d909a0cdc42848598556237a42bc52300cd1346155860f0b4e3022041c2a909a2020a42ac2171ae5134642a88790dea13540b784c302ba1344207809b10ae21644738881880a023c3544859872a132c261836106c601541e4885911020f7430b852100d604841aa81f909552206463849b03f223ea42cc055072a30546628c1e90af0e541b0885710b2101460a860f0c2e169c2908c091ac60b044194855803207d442a84d19af61354265816f09860d840b284d106c60a040fc81ef095610cc02f83d306aa0e4c0668ccf076521e60fa88c285ab061c27782551866319a041c88305aa020a35ac30d07790b5637a84d509860d9c44382ab1126103c202880e8107220c37a88810d6a224c1b38365010621e41408853004a06bc00c8c4d1112065c02a825f11220e541e482d50c0a318c44342d589fa0b541c546b591020a0442986f509aa05bc261815d06c6221c04d8893081e023c20286b491230d941b3839f073a21e4041888090e314f407e485d858201cc0c28cad01291bd642e81f910e231bc48288d30dea0d841b2815d02ca224409d812b0ea20c3c3aa48df80560e84135485d8dea0d8442e8285120a237c188830f1069237e48c885d050a241426188df11d6132c1b08365054e243447a891509520dac24c884491bf0a0446f86f506ca0d9c47a82ab10220c44404485d9b1a2174438816f02ba23d404d808f09aa130c1b086a7057e103c3544c4d86ca0d8c1728c6d00260e3c6264d8d90ba21c40b7815d06ce23d404d808f0d3d362e2db8c0899eb0c4c67a4d8986c20d8c3ad8831066e20da6c3c7010de6) (ReplayFast.packedGroup 6 0x17742ef84ff0b8a232416488e110e6023c140885e90eb023c164486386be0d6c1ae8359107e09bc40c486189e63412420c4f306e50a361af8359051a0b1c2dac5c30b69207646485ab0b8a0b1a40ac013019d0c561ae835906291be61ce88c908ce13fc43146318c1e2ff22e8c29510110cf618b8c4685af0d6c1ae841505ad0a3e1ad835d082a09a42e882d684d30d6c1ac8499067905460a8889506be0d6c40e886104d217042e585a70a4621d40478631051e23b2318c2a70c622442146c35f06b60f24146426984d21be448b4269903a21841af835904d216ac2e28815059109a640e886106be0d74134481d903a21042e084ff11920a0447148c986be0d7469748418df2207614389168df30d641af86f8902b023c43a46f9858e101448d428f80aa0a3a0a8c91b0df2245c0a888ed06be0d6c1ae83c9051a16d42d48287187509a613f82688df30544476835f06b6246c1e4828d0b4e183c48e4151854e0d7c1ac8815052a203448d88410506245c2028841061602f425c835f0292054425a88c919be1be46a0881c91931c5406780ab065a12f4264840f101d21061b988c906ea12f438a8d44902b0d6c1ae8dbd102a0dcc4648375097e1c540ab8305104120566de835f06b60d7442083171029210648d8283122e10146de835b06ba0c5c6ca88409b7b0d6c1ac882a9b5b13dc1b94d9589ee194261dc27f10c209a6471802704d101665fd80590372042427e41db883a076a45ec3c90525012600c80489177126c1cc83d68c7b05f4022863c8a83130415e442988ba0c1a211c42d08521362210c45909b210b4184441b8846108426c440189d236b412a437180ea30ea18fc8bd117605c216dc4ef030e09542ce863b089a11c42d085f706e203642a0844d09de061c1ac8239057e100416a82550b3a166429f85d90c0222d417b8d0308360c7c050802705b52ffe2ce85a10bb217dc17b8d951a962ffc2f24dbb889a0c442384dab84de193c6d1c167057916ce6b185b31811363602285419036150461842f781b20c4417b4d538a8236e2667c4eb199d34b61378cf08ad30eec2728071187215a44864cf5896e1022667c185058a0dc2661c37f198a000a65eccbd041d32361a788c890cb0d7c11f83e710ca0702629cc61012521461dd8c8a9093333c12a484782b205846d18d0e8197132425e840e818b0f0c24040058196001406247eb845e1c6a3c1c73d0f8608c43f547698e3a1e0c11887728e8308bc3b447358e6a1d0241ac84910a20ce43b146b9803a1ae2401c4e710051ffe0be8daa8d7b13943ff44b388b612ca1d8c461108d00e61d88038885f03942174693891a1af22bcc0d70af110c61a98cc2875720d4166418f899e0eac14084c9098212ac2228c53095a0d1c699869306660a1c6828d8d031e124c0458d2d03f236844d28c8d197e10c45ee86fd0fa132365ad8a4f13a62acc5ac801d072a2a72629c2850755221e273836c906b170c308430f8dfa0c3c41a46fd99ea1bf21efc4e507bd1f0615f881106261bca3dac0fd0a8209323bfc0311b85046608c822a875707441d546218a4618641bf43ab995e132426084ab07461f0422284350c4207342678db50d62072464682890f920eac01c877f0f6a34b465988b31b96314c65f8d991b7213b45ee859d0c76221c3ba8d530776113c2354d538eb208b43ec4887857e1bcc18987d08f831f0426484c109560c641d184450c4207340e48d8d110e0eb44598cb30fe236f43f9488781d61ed23e0c30b0992130425583a3095a0ccc21a8621039a36d435881c9191a1f2416a8d8d0f6a1f041d68d2d18a6221c65943ad875a06a23e0c84f1aa61f02443cbdd0eea354c41a47b5899e07c410547758e5e08b43da46219b1a1dd46dd84c9098212b41998d2d039a1ac4646822b1b96221c59686210eed372e4b289d3165e2d6c5748ab31696085c62d4775899213040e684ad06661ac4646822b06161dd2203c4071b7137260ef89a48f031b543c883130f19188631086d306261e023bfc1ed0efd371e1e483cb155d34b626484c11a59363626484c11b1937166288c5911d5364654681af166532360c48db50d6231b46c8813e80f701ec04d4625880e3232218cd990c4210c2203c625080d34de02d8d36831f063c12d4dc3875a06aa6e0c347023d1dd639087750ef9002e00580469b7f0c2418c4dbd857e1f8a663c415088111be1dd846e8eff083c10947778efe1c8c116877699672d3c54781af12c510c66598834817310c405c4a9d8796014c66380668fb7009c0128a9c8f931f6c3e44dbb899213042558445116536460668d909b3f05fc6dc4d998fea366437547c98f92367a237c4e908de095226ac4d709aa0b9605982e4900b05fc22688049b7313b412a4cb399ea1c02203c4ed080d02b605680ce904f13ac659430f904e0c3c3824db7852a0ae26a9c4e9089e354a37ec6fd0e0136d60ab816701351f6e3e4817f02f21b2239ac7db045e08cc39a47db8fb608b43b34daf88f2041c19c83208fc305fc0bc86cc8ed71dac11782330e711dae3b5822d0fc11a7633d869c88df1f5c23741a180560682320c0d90c8202da349c4c909820d4c256464989ba0c4c324467b9b5e19ec11886929b6731dc1c94db184de0c22401c4e9100536be11782330cf136b63eb80b69b5705fc0ba867a9b53))) (q (q (ReplayFast.packedGroup 6 0xada2dfc1810c9233fc0ff432b89b20cac2df481b80ba0a923efc31301ae206a3a1c7570fe620cc69c883a864b0c941aa47418e861d0439b82330fbd1d06116874088af115c06c8c23194921b6309837e90d7109417442a381020a8a42fc27301ca0c14170839290b713cc1a683728dd706ec01c42b185621baa425c2171ab606e2151c2a30aa9211618880d918460bda414c46119ad1cae19280b88e0f09bc18a470183ee07c460546ff804e098427f84fd05a634922dfc42305d11336039835f0b3a168429f852b02a603dc123c123012105b60b4816d02b6058c12381f5063d091e44588cb02b6058c435813b025616fc48588cb048613342628245048e241c255849b0e4a1cc40cf872a8b7f056c0b1816902da07dc18f44a980aa12a22aec55d1a4d0abe2d085bf05860f8403982af05511bf61b28cc08c4b0b0c31246f9838606aa37ac07d1b6a3242370c4e50b3a167c31d861f19ea11c2359c23d01ae14ba327c4e3020e0ce4668462388b6078c10742b18e0a1bfc37087070326071c0e6866f0e020b1436a83bb09ca1b742f48c3906161bf4359862308c203ac46b85bf0c9e098c15886f28dc31b540e6866f09ba1bd43808529039e071c10887030dba1b841dd8071089e24342b68c470c760c2c23846f58dfe1bd4363833b09ba1b540e6866f02ee0b1437c48238916363a405c26f19d91bfe0e787028df3310c65c81c70db91bd638286f509f2325237ac6f50e0206140c581cf0e060b14218870709ba071c36a86dd07760f8c65c8d7f1a0e0ccc66586fe8deb073433746b3862619bc37086d50dba0b142b4464384220ec22f4c3e309d6333c1628c488ba302e467941b5877606d207dc0fb0b8b05fc66e41db814a076a2d1c82906221c1a27ac38d078912e646b8039076112d6086813a86cf0074095806a856b05fc0c1867284cb0c4c2ce863b0bb214fc0c3815109ce0bdc06c8dbb0bd2363440d8397004e2ffa041c26501061bd4479890f119a229c437812b0796007460a82a1998a34a2132c28312060d9c26184cb095a233443788f3121e229c1e58053033209fc46e816f06c20d940ae8265056a126c48981f9111e007415042b5908a0a1c160809b0d65099612e826505de23f46bc8913056a0e6424d8c1886cf05740b2813f119a21bc1b384b5111e04ac3a344b583ea22fa23ac19900a613f2150c2a11ade23321a1c011009d0bfe1778d248543028404f82a0856b105c20a82a1916230b447e4151999e30cc6dc414982a20a840a4835f06ba0c5c4044151854205441a1834105fe0dd40aa889905690d0e0a485de85ff13cc1a18372856b0cb425e83728543052423a411b868e33a208bc11b022d05260a482b50542054467384a7088d0be617c83188293171415a82a102a210d425c835b029212d41ae835905fe20fc417830b08da190c22385a304aa13d43fd45c585fe1be21abc19106e90bfe15084f3056a111c0a842b5856a17141508151084a130425f82f984de0be215ac2a102a212f42608425052a0adc15a855485f3174415e42a182a2216c150842505f209bc2ee42f990960d6c1ac829510550a8642d885f054222cc14a82f88543216c42f83571166208c40582c907260a842aa816d05fe136242fc84b1b79216e2e3884b90960c5c1ed815702b232423f7c26f0fdd212e1ad835d06f2208240ec2110a51205e08e849104511be61ad835910950bfe26382ff0569054640b86f902a220741a08372903b207440b86f902a212f442d837502aa055c197832d18ee0b7414d839290b71be41a08816905f130425f8daa90470e3c13b880a903b0d7c1ae88090df20de440bc47506ba0d6440b882308ea05441ae83591039208e23a86f902a20d741ac882308ea0d741ac88169047208c16e880a903b1fbc411481784de208a08bc117002d202e45982b7057a0a840b3833188520e4a15ac161056a0cc23f7c3030602059c26782bc8df30d741ad882102a236f437c826f0bbd1be61af835b0df2055c0ac8307099e0af440546f987b612fc26083071b46177e1af835b1015177615b82b9099e17460b38308891b0adc15c84c919c505460a8848d0ba20d7c1ad8359101a20ac13782f91aea0b7445945d1891a171e1ae83591045123618b85c5062e0de41af835d10110be615b855505f209dc0b0848986620b26244848d072505461af835d059217440a8447586be0d6440642c982a20c5c1ac829506be20320a8c2c902a236f423a830b09720d6c0a484b5105e21243f7431580fa0af2164c35b06ba0b24410835f06ba0d641a08295102d0ace26782b306110b26164835b06b20c5c41542c986be0d641a0829510190a361d28459072509a60e4803882a3054413e826882a30b24202828d02a20d7c1ac82c70b82170c27f86111192177446d428d8592101414685c7059210141af8359103909a60a882c9080a0d7c1ac8315051a09a42ef881d0b8f0a9c46c4269880a0d7c1ac82c70b8e17ac13445df872e240437c88da862b05441648405072e0d7c1ac831508ce0b1c2e185c90c22182c61483bc862b21b418a828110b50c560a882c9080a0c5414685c711d217ac13482a71201177624c837e8b8b0d6c1ae8820862b0d7c1ac8874859321cc18a890906be0d741ac828510be023c16485c109fe349413e88e0862b05441af8359062a) (ReplayFast.packedGroup 6 0xfda198cc8f066135d60b486fc986709146194a6f970a27e40958a6e9adf34cc1874a79940204ac53c4cc3893e04c46614d6b972e2dbc4f185b516f5210e22780d7108535a61c783c49acf1b4411786da8e671ccc3ad822f0e7d358e34c82d50d4d1d2e0ad813a8d071d2c34182c10ec5357e45982bc9973077c11484c719712376381883911ba1fca6aec4e90f29356e22f8ca69a8302e45f948dd8f2a209239cc3bb0e71236e0ab813a8ec30da43b0416b872a05aa37fc1790dfd101e0bf84068c9713a446d448b891635020bdc17b0c950d8e0ce8362899b05f426646ff86b623721c4c3890dfd101e1f1840680b3066402c4c4b89ca312a16dc31105b5354e109834318ea329466041b38b3a15640d94d4588460c1205ac0b502e135060f382268fd7358c6628c128ed31fac3b48233045a1dea3f5c7250fd61c7269cc1e50449319e5f38304866f24fc6334029866e00a237ec6fd063d34de24d8984895b13c447984c9095932a606c8ca89a5f31041b84d218312026a680c4e9049d30ee2638c3a99ff06740d4836384860d8a5f9cbf3105133d61cb8bf899db064404d432f84e609d41974ce79a021c82671c15f00be038a432c07510c920263d483711011337e1b080ce99bb067c1b8427b802209ea198c4210661335e22e83b2985b1174616457781b215da668c4c509ae103a665c4bf1ad1330610681eb041d32e60ef820e994b038c1094bf9835e2fe240dc38d10350a961c7844680bb017408b82a4992f2a4c59e8b4519030f4402d82ab1a9221622dac2ab181216d416540eb88c203ac10681eb10511b3e37186ce98df117c1054c6b88be083a633c3d307253136473885f085d21362728470905724544154761909a0cec19a876098930e9c214416989a605a41834c3b87a60a322aac4c707a6117a14cc2990aa930e626c81a69867117c18f4bdb804e0e745ed46fd8dfa11741c94c2d84e60eca614c6a5066a1ab2611c1810cd910ce34f82bf0d4d0b9e1648432816702cc17346af8d560c4c353445f88be116c1c9416f8d5e05ba197c2c9022e0cba610cd8501912dae59b8b3308ce2cba255c25d04be2daa062c4f1018a12aa60bc4c7099e0f4a600c1e5002d2fe6012839f17f12fc60168d6687ef0fdc69d4b0d80ba05c2567c1170659003600e85390a420032470c49f093a2f4246ac25d10cd22a630985aa914b164428f489197ce0c0a43ac29f002d219e69d84750a312156050812b0e1300746b680028873105c21c4675893e0dfa339cbc1161a2b3c5c180a5176d19c602a812d003a01ac6b580048c8b0f2412f8399082a306c60945ed855616ca2eac117053a017a2bec115002d15e6687809a88ff22446564321993602e2111c97d011e2e2a0edc28d08e502fe0ef8874805311fc0bd8313110e17bc2f085ed04be041c19085f10a86161c2f985810476139c45288a9044608846b88055018202fc2bc8d210c8a1754014857d19f2076a1f9c3f30ac301fc0e244d9806e00d40b844cb839a084a261c3b11535020e0418c008657020c19542e581060b92210c0830841108e04184228837020c20d442b810623521c1c0830ac10d96041842a8167020c05941438106050a1b1c08318d50d860418bf0863f020c26c4171810605c2148c383052105ae2028c1082cb0e841c5415d90b20aac6c585aa81070d940418c6f02d5020e0ae81f502ca04ec0fb87090106132c261836106c6219a0b7c6730ce20c3433a416b82de05ac0ae8165063d0d961b08365061d1d4e5ff880c8e1323843848d890e120d841b188550ea61d5242ac36106c62152384c3330e1123861998d828dc71b8c360822f0d8521d610888751b3a082c25e88e097ff0b04161883297fb1b7418987b097e700e446b484b882e0e6424d83cb088218b45fd85731095246e3238c0917e6304a48bc5191a5103d607a81528f2b0c443ca490f80e2243a488c3391221068606b80d90341047608e84911b25244e04280169223041c61a80ff04a1243e16281851841151e2a3826a8343325c0d0490d8036357221cc6291aae10e2442cc51198a0f62370c3bb0dc11ed619d8d7e8aef05fc3da44a182c615da0c3c233094105460c3815087e312146bd42b5830e0ad2151c3f1054505260a4888491e3052447848b9829222e2434c14910d123de0a488f691cb052447248ef829223ba47cc14911f115e60cd857892170664626464982ea1922484c4e900d1241e02280909147052445148ad829222b2462c1491189240e2db8d369203044c1a48d108c6317fc5fd863091fb062c665440987761022479c4f1081d18960c1862489430ce425048ed82fa011407b4875898e12fc43a82288c7336ec31c82f691d327845c2812d14b51946417865091c705fc6a988b48bcb13bc2f248e182ae30f246ec239020e357a270c4e106d9236e227846c8bcb22446d345858302319a25dc4bb0b0a07fa2d6c3970b5a179246cc185182d23360ce837091970eec6dd48c98462320245fc155045518961f086248c9f08cc32740a5883a0292458c179020e04ca250c47909c612822bbc16509b1077652781ef15d10296052821703ba15dc2ff48a7988e0d5206dc0db058a32e20d0c3a10341225626384aa911f01c4445c185012514b6272807305860f841dd852c90eb055461e487389ca0eec31e486f87da)) (q (ReplayFast.packedGroup 6 0x3082200c17f062210024cdc31704de20bc4cd82bc8f3713ac15f8c7f18950c8e13784c1099e0c5c3cd4265864617ba0dcc265186105b61e581b882d305a4187816c94f307340da43238bc20c8a261c4c306411a0665c821286630d4c0a0432b95462a7c5d740e589a60cc4180868101ca0caa102c2050351083e3d2820e94bf062409f80cd18c1083e05a820e933b297c4ce8a7894bf297c4f1812d172531ae14d82e88757305420283aa97f310145fc4c67803633d2551c39d07422a8a630cd0f02e117462e88c0a984712bc4d28dc0892b134c18443ff87fe125215ac2b51845316615a8c5902fa1a6a62cc2b518461bb2624c9fb14e604ac5c44c3b83361912619c26f0489308e0c28c228e9f1d3c3b382c10d0930a633586c29683134c6198d7493ff069467e49f183063184048457d844a35842be40a5814a278a1d9c31f07660b224d6c6cf008a19ea415c88306d620aa052c9bf135a27fc05289f094df1a0418148cb991a1bea087cd15021d11763798703058619ba044cd9b0112033a1fac77f110509ce22e827284ef0fd413b40db89d6036a2a3c25d0a8d22062678c3a8c830c44320475391ce31ca219c8810ea610ca1fcc3f90d070a64138c27118591a060af81671195117e22f845a83cf1a0c34082c503cd19f638b8131025e26520f3c6830cfa1a020f2c1e703c923a60298d2918b206da3a9c2c50ea51eee086813e8eff1eec5374717948e2cc409689c88d830d3c0a0418d831a12d222dc7a504150c1e18382ea81cf0e3c22d80e689a712fc269469d9b522d2a33cc71b0cf2011436046978efe2d02139c273060119ee34e867b0d2e08b434246ef8e2e1b2c11986ee87ef27940478976821f043c02f4223844627aa15dc3d107ed021615d803901091eee3dd88e88d4f30a435340af815e224202ec161057a0172619c42d060130b604082bc9803366c38a8c668533005c0408298933705641ed47bb825e04c44cd458f8b1e18ba236c4e708d91ee61098ca5041d1cc63dc87bb045a1cc221dc46708752fce0b88814922731ac109408585720adc0428dc287f70fec18f40818102244a58bc467087919f615f867c95b33424109427784ee335a53dc4d3060905c609c813702e10fee1b183fa94071a6435682330cfd232e02f8be68fb31f64400822d0ec9231e619821281c7038c10748978256281a442c4c918591f4e29087d2909f15840e948279b2e0bda403cce70f191f8625f87e087e706742a88243060e12fc1984227993602e41138225085a33ba0f2c1e507e503ee02280fa8fef1e342f2877c8fc3131c26786fc8ad335ec2b447d39a5201ac02a8aba8d031a0c34082c30e91134e26384cf09a61bf23e8c21103690c8619088968ad31d643ab872d0e4e19fc2b487208f9b08943b447cb87960f2455d44918d26231c1c942a3912e124405c427b854609ea256c34d09591f16022896c8b5b10542d6468999f62da424e8b6084f303a413c44e1830a138213cc08504f118fe344867704661a3a278c4f10c7d1e960b38ce28f070b043c1436586ca106c0fd411982323004113479f8232089c0f2822b002e057c0b0803a8903120463c46d39ace1b4a146cc4907260a346a2476b8f121b5418887908e8b108c17146f18836111a374c7290f3e08b43d2436187962212044c08906c11b8e39a86cf06261d12367c6e30d9e1bc411686e88e8b1dac3a244d9802613623bfcb4308ce2d1a382c96301e6293203dc19100f50fbe27b83ee87cb09d401d417b87ca05ea36cc42b0725188e22f820c810f0fe404381c489b3004408f84d88ab7039c30e45598986225a296c9d7124206bc4d14443808a05f429640eb81d60c3a21ec443070210f22aacc070aa20c0418183af0359136e25c81a7007206a40748428862b0f8c413424591660ada0dac245050e06d2127c7690e821f841dd8744836b1fdc04c81f5009a12d410981eb11ba07241428bf3012e07440fb803d05020c542aa8d0506ae218426d84bf054e338c0b88cc1020206740da85590f2a1c141278c870db106d601e87410ed220240d8855b0b3e188c3a281b50fd9188e3a087e11b72280c58b8a7b15b22f540bc87c4862b084c46f8315116632943bf86228aab0c3c140809703a2022c3e584af031e0ccc1538ce30aaa33040ce87cd0fa62e0a3e6c30f007a1f443e682d50fda0ac43be88cb0fe51f363aa87f1045a1f3235ecdb904aa1af442747cb8df61ef43a141b5889a06d23a2c7450f9608c440348dd995615f411247f798ea013c017802d0426354c0f58cbd03a60a1c66547c5803a34c2122c24504251cce00085ec8df71bec39987c50fed204642d844690131bec3ca47e18ed21d041dd876a8f7b2e5c3de8b948fa735ac5cb840517291ef62028b828df71f4c39946df8d4619bc18886aa8c7f3684207457781ae1ef22acc03d11ba00f42ac87ed0fea11343be81b5836a0eec2ad863f1099156601e824f0b3a16642ac8c41101215dc3f086fb06e21b7a3cac7ed0fea0c441584705807a093c2ce85a10ab2202438287950fc306d436a47058fc21c1406c881112321ec2404c599188220223a2c76b0e89236e0af88da9b07341418740b5899e1552058c0b10169232e27281b10ab618fc4654c2d985a12026bfc3eb076535ee3ab867f058a1d526bcc78d0f1e0b143454c8f8796) (q (ReplayFast.packedGroup 6 0xef423284dd09d2107c1788153046e082407540b184ba016c0cc80270a0e15942ff8217043617e41b8856f0ada003c2d88d2508a211f443284fd0a1e18cc2c984e509be13b405840c981b20322058c47d0476009c1af823701620bc407ac20902a603ae0bb80468163114421e85fc8133097402d8199004e141c2b285f907020dc42b585890ade165c2b685d90ae2003c2d88d2508a217fc23e886505da13f4298850f0b7a18cc3058411073a02641de84df080602c402380eb020a05dc6b880f481d709740cc805b004e13f400785b11a4a0bb429885bd08220f4406180eb172231a453140eb9a4a0b44149409984ba016c0cc80270a0e15942fc838106e215ac2c4856f0b2e15b42ec800f0b62349422885ff08fa219427e85310a1e182c68084e508ca11a46a580eb008e036468182091ae2051404c40eb84ba016c0cc80270a0e185c1e8838109ca13741eb85d908a20bb42b285ff001e16f4208804501d6107417a814701eb024c450831b021619c45c88d7d14c503ae26e84e508a211f42fe822118560b3c08280eb09ba139c36180f510060d143fe40f586960d443fd40eb81d603d40e7875681eb073c1a5882c81d7073c41d40b19a4a114411d835f01b20824058841d043e032607a82f481633494228847d0442051404c82ff087a107a04cc0d9019203e2028c47d04760e041ce81af120a0f041df8d3f03ae139425d404d873a0d7c620860106e206bc1e084e5077d00ae0028c851a3d000653c8051000222e4026828703a2022c142828101322d944ec88c115de2a4c5ad8b3d005609740e481cd0afa2cd455c8217016203dc52a81f90c8a03ac67b87dc81d70eec3d0819f01d61eda07bc053003a027c09584751a7902c601e81d10ef21db43688773037a06840bf8d9f0b3a168429f815301ee049405e81890e350266140828500a20004143803d011602c45738aed15162ba45728405072a02646088aa4816302c404582eb075606c45568b290aba05aa0d8c08b074206c21d5cab716660f2c10b8d27191e2fec00e860f14a607e435c43a1811610142da83a1090610fa1d0c395080a05ac307809917f6349c59741b195222a1c1ce805303610bae5968ab1042e0f2c647801d10ee293420b81f916a502c604589cf13a6272c4eb8395080a268c04c8c11134d02661cf860f0c2e184427f85c90a022f9435a82cc812f0f2c60d8c1080a30a040008099012e0a1c045805101622adc5488b3b16ca2ccc0cc825d07420f2c0f88b670d72126c1cc860f183213fc20a8be516aa0bb454d40b181160a1c04b80990002014405889cb134e27644d1839d072a1014608860f0c2e184427f85c90a022f9416683bd061a0a144e940b181160a1c04b8099000201440588ab9155a2aac20285b51986117c55740b181160a1c04b80990002014402980b1167a2a4c12e802b05d6019c433851909fe2f9417681ef14aa028454d8b5685d700740f78a548163014c1ca8405079605ac1d5860f0c2e184427f85210a02019c00e81ef142a29241cf8be5050a0ef41868a4e80a32d445478b39116e273c5a78ab1072a065c1cf825d0056014c1e5805100ce219c28c84ff07162f9420882d305da02cc5a44051803a07bc5264001809a026468e81c91a360a1465083af19fa32ac01c8849039a0a1c0008b4f165a1b9c5a54001809a025c04c8d1d0392346c00080b1050a32841d78cfd195600e44248051073607340ce828705d6155c5ad8b65166a1b9e187864583a23234430824e8aaf0a1c01e855716662d641878c8d10c220222abc08b080a06c4241caab1986117e1538ab4836310140b583cb175e183c30b81b117f617242ab81b71a5e0b2a175c1d113ae26d44e989a713b2272420282170faa1b9c18887dc800302640e48d1b19420ebc0268cfd1a3a00e4424801500a20e6c1c7838d050e022c3d2845f09060bac0f781f1040e00044eb89d113b6269c4ec89cd080a06643224001800229545ab8855166900066e3800116662ca43998b2a80031ae430b852106ce019c5298a4b0002292235ccc4f182a2d9a103cb51139e2cb45a98a4d0d722d22058c0b1040e2c3400b420982ea0822424cd730ba1078e0f180e68013002400f81b70fc306ec0d54205898e12fc1b182048c7313a4424457b988e084a2bac7e10601132e211832c841b1e9405a820c887f10fc4a38a79155d10fe21f81f5155d10fe5128aaf03ee07ac5668aa7087e2a242ba81fd099515d604f888d0af615d429c854f0c6e24145638283159110fe55781f5144a2aec0fb8acd011626a40958ac5000610fc56585231592126c30c8c24887f074463e40c7882a028429b861b198e031c21f84dd0c71002e0058af08093023c6288d810091256e0478bf880172aa44ad81f5148a2bfc4e38b0300162c6a581caff138e2c9c141827d164a2c0c5898405011e16d46618b0b054e2c82005c12b003603cc589808f186e147c28d85370a22002c0614aa9964e0a1c5928aff03ea29144e38aa9003a04ac69485230c3205ac5894c218fa2069a5d7c395077e32c460845919a4e085c2b18591046912d646d83048103020464941898312013425a4aa3892a0c6244ac4bf11291d2e0b1874a8db3129c252841b0db111ae274846a9337060c048414d9a5233146ac4135829a023409a43238646266a54fc417013e) (ReplayFast.packedGroup 6 0x30b464884d4806307d4004803104fe29a2018c1f70062031400481f514c60a0c0288287128229cc1fe8a7d021629fc6d6804c82170a9c4cf8a6d011e015415580c90b820b2a026c49d06d620da023c88905de173c2e685a90c5a09b41be8d1e806307d40048031050e2502018c00903ea31f41e283a714d200240fa8a1b050607dc5398031054e267c5368019011e216402a88570b6100c65398a6314fa014453f84af028212741b5883706ea0ddc0aa81570d021bea004c1f5006207dc028800903d6264c4258990806300c402382a7001207dc0fa8051050a0a0c101810b109601340478a26809b00240fb81f500a207ac0b28cc31455011e092804703ee07d4028800903d60a1c24d816506fe185430d804d1452075c516404d8c2a186c30b85210936014c425804d148105960b2884b1482101451d4165944e1014516412583ee07d4028800903d604940b2420383ea07dc028800903d6059649b884b1269049608581f703ea0144004884b006207dc0fa8009054e28a45138a2b011e0492085c01903ee07d4028800909360e640f58a3b011e2a7450e4047806207dc0fa80510012126c1cc81eb070e0e1420b899307ba183c30b861509fe145c290861b087a042c51e846714820a1c13f8937146e0064013826d0622011c0478a3a82170a141538937147e28ec0988c36806307dc0fa80510012126c1cc80310216212c0b283c9126a26441ee86170a42227c513416583ee07d402880090062212c512410b83ee07d40288031082e066c004839903d60a04143810b133229ac5128a670796349c12e839d1805042e20b819b09360e6412f83c910963064101839d144501360eb8a3d050a0b1a018c1f503d600244c98a3903ee01441cc849b07920f7430b852105a2015430785a705262fec5fa825f143a18c447581bb07ce01d4101810b142600c401c8937146e006460f839d009a21e2085c009043a08540fa81eb132607dc028839909360f743078bfb11d6184428086190b2a185c2908165021605042578a3f0262311411b8725003209240cf89370fa21cc2085c41508260e1443d887d07320ccc0858a3b0b2e1014301846507790b4602a8287058f24dc60f8a3a82cb066424d839918ca05941cf8a3704fe2902101ca4114d628b4024c2170c61002600481f503ee01440f58a35082e066c1cc828714c20a0452c825d073a296c2028097144100260fa8997127600240478a5a801307d44cb8a2100a60f2c49d801903ee01440f58a35082e066c1cc804914c20b1c5fd88eb0376002450b816504fe29620b2c25d02c900265fd81f510fe07ac51a83a9040600240518c7d0072081464f8a5d081a102c1c180130506108c1648306858f14646288a5a8093006420b8049142e0b1c28c8d3a858f2fec47581bb0072296412e839d10f1012601281af0092296a094cc410afe30ba093c4e50811048e013812880470b3c09681270256048c00c8ac11742233c4688b9b00a60a9c5c38b7d011e307c62d85b30a32146c15682ab0b4e14445b988bd04fa042c5ca85e701e614bc0118046856b006406185350a6614742888d65008d0a46079800484c30e4462640a384c2028a135c17f04a9099e00086f4849700d437c40318062308208ac1151a71087e62c83690569036e0c280da843730c435e4209861635ba0ecc0110ba9075e1cb843a81d70e3c07541bd869223f20dbc34d095d06c61c9829b066d06860ba817702f219b20c4c3f71709051e33e871713aa04ac5284145854e0f4a09ec29505510496199836b093e04c425781410d0a0d5c3b34109880a0aac48e81250c2101460288109128501460288a848253015400c808f019232ea028c9a114ae01445fb8a31042e316c53a4125873a16a428085c304ce0ef418682c682130a1c5418a8514ca28c44d08a7502d6183c5fd8d2700a2295a07cca53003a275a07ac08f19e903ae22c82e681bb05840ac813c8193169c27f802705560a4413540b197ce1252053c7611069028e0cd8d4281332d4464b8ab881271a2459b8b3109322cd2028c1f703d6002a026c04d07a2016c1af823b08fa0764051809300a206dc2b285630b5e186c69284510a96180c24b8465087901462b78381073a01442258453014e0dc2028c23b08fa02641c0835f0a96032469285b109fe14343028051016103261af860308ca160c1ce8ceb0162029e0d784b1120902662c1850f09fe2fb46928ceb120a02c2049c04d014604240ec847d0476009c1af85db01262fec27f85f91a4a037422882f5014e054c06481290132145429b8004813304a44868047035e0dc443281830ada11a42fe8497046e163c21e40938bb60134051810903b208ec1e8805b06be14c404981b70aca16bc69280dd08a2029c0a980c902520012049c5190a1e165c295804d0146009c04c814701a603740238d25012616ac25485b70216228204cc5310a1e04240ec823b004e0d7c0538153013203c400240a3821211f411d80270702016c1ce835f0712028c16984190a1e16343028d250b62159c28685f900a202c40a9809910ca092c11b84dd09be0ef2058c56f06e1026611d835f01e90136013838100b60e740cc825d06be141c00784fd0aa615942c9860b0b62143c2ff85f91a4a08ec23e8451009a14f4292859900a221941b8856f0ae2026410d82170162))))) (q (q (q (ReplayFast.packedGroup 6 0x5b44dd83c907aa183c30b84ff0a72001c4dc827d010600120b6c01f001a002c00d849b072e2a7a006c05d0066007c0f5800d136e248c4f489e713ca027c15389e113be2474092c60f0c2e13fc29c80070c6e277413e89e2801b00cc00f81eb001a2bf44bd809f022f045c5c4400d8066007c0f5800d054e2be40c4809f0e11003600f801d00ba00cc0f5800d170e2bec4bc8b7d011e027c02a82b500ca03cc28c8b95019209f45b9400d80160e6400f801d006607ac006816d04fa12ac0b9840512e62bd45bc8b6d0336027c20b812482e71f2c1ec87d30c2d05b60058399003e007402e803312ea2e0c5bd81658f7a058e04787ea801b002c00f81eb001a185c319889b15ea24745794125879201541ce800f0a91047e24d8a9e822f023c38440f7879201546278cc506cd002e0fb8117142207dc08b8bd1003e07dc08b8ba50256047c0f5800b013e023c15a80f317ae09f45da825d004e03dc5704117803e07dc02e8117024a04ac0b28a0f054e07dc4fb89fd03d6002c48e860f17f6016c4d9412580ba07dc5d18395022e007c08f801b006627ac0968b9f054e2e2c1118b81080a1faa08bc1f7022e27ac00f811f003607ac005809f0066088c15a80f3173209f45bb825d004e219c561411782c6007c08f801b03d607dc0058117054e282c6988adc822f05b408b8163003e047c00d81eb03ee002c02e812502e6023c6988adf159a0e543f54173941e26cc0e2839518220a9c30789f717f6016a0b6c117003e047c00d81eb03ee002c092837f0c2e18642908595186e08d410b89b2822f007c08f801b03d607dc005805d024a101408b8a0e82c707dc0fa8333093e12bc09dc1410eb504964fe8d3115a9047e0fb8033131e25f40f5800b003e24cc00e812b1a62253208bcd3115bd04362028621186d016e10b805b02d9042e5b8825d004e219c55f40e581ca04bc0958a0881cb27a40968b9c8187126c20b844110da18ba031c09f1a69003e29d85230186018c00740b395fa04ac4e240a5814a04bc09689e6814b225c5cd405d84fe0172041c9bf01e6247a02ec2830106073c02e81eb014a03940ce80b3041e084a059c3c303ee03140f58225039e10342058033003e07d41538dad01660b2414d88c681cb020c1e181f7018a02940f5805d044a073c206840b0066007c0fa824301ca0a9c6d680b30592132c0d840b3828202cc371818910560fd2072c24301060f0c0fb80c5014a07ac02e8225039e103420581d1076a00cc154810d01ca33541bd857b02e6235c3a2810b0f2a1dac37d81b304990396199824303d600cc0fb80e50425043624482c9084606c2052c1eb0106073c206840b03a200cc0fb81f5014a05043a586c10692084c19982a701cb235c187874503ad029604181f7018a073c0e883b51aaa1b7c09d40838066007c0f581f703ea0a0c0418895095e0cc40db8347054e13d46b48c7d1a660b8c08680e502de19fc092812b0149043669982e3006607ac0fb82090217047c339808f0149020e01981eb09ea31f404180e5839a0432041c3c5074a058c1538d69048a31f41d184f50066351c141805d003e07ac0fa8117188e020c12c88a708560394193830f0215058e0198d47050607d40a084f502c6084462381cd04b2071c1d180e50439058e63e803309ea07ac1e283a3074a043408bc84f002a1ee2086cdb5122502ce0a0811f133a006c4418b9317a6280458a8d3115ad017601981170506057c00f81eb04061ac40b1816102be055427a8d69074631f46d98d5f016600ec187810d00ba042e085812484070a0c62383c518fa2b6208bc16302c2055401981eb03ee07d40e881cf018a0f0c141837b0426235c187840b022e05040898333054e0b940ebc673014a047c0478d62823f25d44aa8989130e212c4a54117839e084c46b830f03a20ed420681cb022e0d544ce811e822f05840af8117059200ec10284a0838b282424d8a0a836b03642bb413b8d56280c3518699100a19ba08fc73f0eb21d44335844d0c7103ae0e281d28107062c09d4033850e0a140f581f7046e06d424581cd0482095c0418c710686085408f80eb03ea080c63a804f0066073c0e387d1003e311c0eb821d861e26742b4421583ea07ac0da81cd068631c41208257009e00b40198259039e06f40a08c95050a085410e423783ea07ac0da81cd18e200cc12c81cf046e050464a88c3050a0876027802f06060c3c10e423783ea07dc0f581b5039a0d0c638824104ae020c101804f005a31d401981cf038e1f4400f8285188e357c2b4843303ae1dfa10ec2a717e210cc339421585ca230c22c847283af311c01782a7114e2fc41948303061e075c085c0a5021619ca101c3311845079e0bc805683af2dec5cc8af7172e1ef41958c3b17190596097812b141504261ca8108824b2a645c18b7b157a32045b7410b8256079a019c033008d01360dd81a8803f07d400f80091282267c00c8a6303d6290c0fb8051145e085c0268a7f054e29cc536808f0575013624e8131188a229411a40318e361ce439b401f8062007c023c001009d00c60fa8009050229a40188a8103ee01440f58a43082e0e5c517839d14c6085c4858a6d036a07340fa8009050229a40188a8114e607ac52181f700a206d40278c7104ae09640e7802d005e0a141ed8a7d08ce011c3508a77052a) (ReplayFast.packedGroup 6 0x1a440b187a706461ea4439876e82c7012434887b108861dba024c16303a207240b486dd0f5e367c2ce863b09da01243d681650f620eec6dd89090f521e7418b8005097105960e487b102ca0c2c0b181c90dba0c443d4800110c234143d984bf191a0d046da87270f560c14167891082cb0c2c1ab40498392058c12481d10dba1ebc6cf85a10bee05fc0b287b300021ac43d88bfd0c92221c02483331a2105960e4816303a205a436e87af02fe063c3d88bfd0f360b6c0b287a682d307243b741658e0e1ea20b1c1cd03921e8a018c4f3069a058c24381b7195e0d441a6819309e612b40fc81f106e60a140028493028e074c0dd803102ca05a410b8b2d12ba27246e28b3482d32bb457389b5129e04345774165934e2adc55c8945021a2ac2018c0310cf225a2091cb53168e048c59f416385060dca011c02319bd056e01186d88287008c2ba413b8046297a044c023011104a601183b2824b008c5f9411f80460fea08bc02302e1042e011828c81ef008c37840f580460d92078c02309b103b601186fc81cb008c61c40df80461082064c0230845031e011841a8187008c1c140b38046050a052c023063d028644189150e7620c204fc1d5086a026e05e8064810705fc666406b875e27fa034c1751a15019e0ea81fe80cb00140fd400994c60024523406384a2166c31385a10b2e15142cc84e302f208e41ad84a308f222c464c8daf030e191c00e825f00aa304c20a80a10fd6183c2d385cd18120b6403986ff05e6037c30084fd07ce199202ec1cf0f4501260e887570eb21c841dd86c709ca1cfc135859d0c7636ec3a880490eaa0174034872d062e06441ba8c0703920d046a0405d83221b1c39081d10eae0eec272826b0b3a18ec6dd87510b320c2c6828375097e00041a081c90066026c3938c77060a04a412580b910521cb2024c7590d8e1c840e887570776139439f826b0b3a18ec6dd87510d8e0c4c0c0836903a21d5c3cd82d50e8e1c1c03e8c93031e0a544414033800236d2015c5c51169008e26b84c5004609fc1408c3e8047135c262802b00460a0c61f4023804605a2015c28719a200046a64023898a056c1ed828309ae103c1428d46804306843ff8c28803f113c236400f894a129c1b1400d8752156a005cda511e500160fb8005066612bc005801f03ea003c24e800c801f007c007803312f607ac57e809f000a0ccc072811713d1003e0fb8005066612bc005801f00ba07ac0fa8499001e05043ad812d014a26dc20b862b0c5e184c61389e0801f002c24c81f7066612bc00f81f5001b04bc09d400580160174019801f03d607d4002800d125e029400d800f13ce2bec5d082a7013e105c1cc8b8716fa023c44f85b30046146428f82ab171e173406382d8801f007c02e80a5001607ac09589c300422832006c005001600cc00f81eb072e0034007812b09360124153802b137a247c4dd840507920f54307861509fe186c00389b904fa2c5c4df402b803e04ac0058397109600ac4d5404982560e5c4fc89c100571014061400f800a003400583970066007c0f5800f136e248c4f289e1013e0a9c20289df024a304a007c00b00ba00cc00f81eb03ea003c0158977054e25c2015c02b080a007404780f500920a9c3e58abb182a33146284049803a2be43cb809f009209f40854049851226742a881fd0a9900ae5c282a716f1003e00e8397005609f40078049004a018c57a404992a225cc44d8d57123900ae1e4825f072e00ac4a8897312de066c20b8c1c805701541e4825f003a0e5c0128af516da066c04f841717b500962028162801f2e0c0b28974801b002c019801f03d607d407280b3001a27a44bd82a7003a31245bf808f00aa019c28c851f0192186c5ba889b04fa2e5a006c00b03d6007c0598417013e066c0728397006604ac15389fb126227d404189ed04fa34d45024005801a002c02e81eb000a003c4e18a0d140e00861cc849b054e27cc02489ae801f0174019801f03d60074007898d179a2f64591808f054e027c15a8bbd01e601545ea806504fa14640648bb2801f007c00e805d001607ac07b800f0732047a007cb1d054e2c1a002c00d001600cc00f81eb072e001400e800f093603dc010810d153e2c3c1538b04804303dc24d801d072e2a7c4ab82a712a5003e00f801d006607ac00789591316027c153897f00aa35b400f801d00d5003e47b801f003a002c1cb81eb00422c445e4819b013e105c1538bb904be0154007863511362f1413e8bab073a15241e88ad28043007c00e81eb011e008458f82a71612015403285190a3e032429b8b0104fa0a4458c4021811e007c00e800b013e0ad40798021004a0a9c5e9827d17620974013886715b500960478bbb04fa2e9c12e802710ce2b2a010c0f101da027c0cd801d072e097c02a800f00ca183428c857309fa318c44680250042010411d821902a6160c1008cf908aa0f02002c00b072e00cc00f81eb000a27144988a0913f6066c20b82a713ea020c4f6827d140a119c079802a8107009c1ce82ab0a8e0f444d84005806607ac00282a7138205b449640058016003424d8397006607ac0028929124e247c202825f0792066c20b83d50c1e18541c5861b073a226c492827d12550016005800d09360e5c0f58005137a27bc02489aa800b002c006849b072e00cc00f81eb080a)) (q (ReplayFast.packedGroup 6 0x10c46e487570f9e08b4126859d0b4216642ec863b18821fcc116805d02ea040424981d3031e20e43c784e900022574020828f104a03641888dbb05ee340c05b89190b590a3e38383b1119a203a12dc703039a14a412d86a9106605540ab878f008a20e465f84e703ba217412b880f08c2302c6d888f5017109ee13d81c70fe509ee6e487cf0376012435484310eae1c0c116878f107201146ae895d104a088c1d8424d8e0605fc12641018202041469587ce80cf041408387cf105a047440b80670f7d09c60e98c9f1b8623ca120c0ff1b5e0c742514149881a052201ac1a7006a0902134c30b1809097e19a84e08183030432387ea845705fc4138056802300440d18ca6844f097c6d9416f800205bc01941ab800a275a041c0d71212192c0418cf918ce22d2078c0f1035506b61c8838f035a0fca07fc25101fe32620dfc60719c206fa08cc27d1afe0e4a019c1c5000200cc08c82890d62084c09182690a5a086437d848f0456089c25e8a7b1b0509a600087810ed60d5c0c88d05054e15e425f84bd09820f4c42f41c580021ac46da813a8247084c0ee4119800a00041448123038a0ec408c8ca7097e341410bc30f03b90716000816f84d20a22091c2691b6a188a08cc38d04f502be00a80ae821b048c4ed410982de001459b8109167e276c5b38b69038a2d1a084c00502de07440e580cb199604241428119054e13c40e782170242276c5b3809316d204344b642178d9e19ec3e287688233122c6ce8c9b023208ac3cf893f0352066440d4109800a07740b781d1051200242788ccb000a073c08482a71b5a03aa084c86f042e09c459f8b6702121a5a10bc217167e2d9c0848b46842f2ed45708bbf0556207c3f4822f0a11048e091896c82df05bc00289da82df0014143896d011e0f0c24081d1050600141fe8217167e2da42da8b47054e2d8c6d686a702de0a7414d81da851b1a743c8427199ee077210cca8d1666257459a8219165909b6596895d16562aac5998007165109ae1f6829884c30b1444740e981d20f9212fc45904c106660098270812f066404b4089902a0222040c4030101086e124821a84b3077c46e413582ee04d209dc13b18d9021614a808484af14a418c424781e60142122c3c30725052620581488487234c40a8ace82d70f240b5424180720eb415e402d82b21502004c005050e2ccc0028b35050200140168009080a2cb2016c39d073e088c54b4009872a00240028285050e07e45b583bd0c12184c6098c1106fe2b0c55d8499054e2afa004c281050a0a1c0168b8316de2e545cb89e300120a9c0e28b7a801300244f1801d172a2e5c1ca87bd133a081455e402d84820a041428001050e00b46d68ccb01d70d0c239830e805b09041548281050a0004111804f18e20d0c017802d04860c3c6238373098203aa121c30311ce31ac6d940b5816a116a120c005165a0a041538005050e2cd45998b2902122caa11bc005165908d614b8244824b04940234223800231d210ec7051695059e0ab816717c2008a0eecb4b043a2d645ad89d315662cbc1ca840500a63044307861717f61484693836703b9087610b828712c9085e01e8216843300641ca895a842f2d2c4b289d315662cbc5ad83cb18a2316c10b852315d218640f88c4f16b9085633787030562322c379420f8586204a106c71515360192104c499170908161508c1080a30144526416b9a923032028c995040a24e452a820914a610141ca8281143e291c524816b073a183c3088bfb0a02349c1de8a3303e201442338285149d082610282871271081652a808f0032287c1028a470796323c29182170c3228cc62781f100a108164ca8c51143d001e00382ab120616aa100c17310e1067e0cf8607096e0802101cbc909362f2a0fecc8d061d07de153820c814b129425380a483d701140ba859d0b4214fc2958153048e23b20ebc44f0fbe035c0cf85e281f701cc07d41c589a22472092c02d005e04920dcc391168106de28c889c83570d8c0d541b397d6333a040c08107fd068604086b2833b020468b4189810233920a9c08102a505ce040850a82e302042974169810218020b2cb4d16c210145af4149818e0e4a09ec3cb11d104b66a78142810305944348149010204f443488f1025a0d7c1ad835d06b205a43a4875f0eba05b614a832f091905a61af835d0e8e0c8c3a8413d82920d7c1ac8169027a1d2409588c4827b0a9c09e85c704de0adc2ee8425116505a61ad835d0682177c1918820810305041af835b06ba0d641538349069e206441f8863010210bc619416583f204f643488f911ee0594478849906be0d6c2578813027a20c20b2c8f911ee0594477839906be231424d8bf511ca1cac456884b114505960b288e5051e0a9c478416586be30242dc85d305ad058e00c8d3081f7060c62940dd8a52074a031c38f18e501760b1805d02c60ff43d880490d22060c27480dd0f5a13dc36e876f04aa01142ce85a10a7e14ac64487a906460c5c3d38dad180a01cc19987270122216c1a087b30f5608cc03140dd97fa1b743d884e900921a440c181630ede30c423f81b905aa363402280fb0b420b043d48333029e02f429587a7012209bc096865301ba1c9a0b1c7af0dba058c3d680490d222ff466785f50c3e17cc31d82c50f621dbc1dd8127096e21320b1c7b10092) (ReplayFast.packedGroup 6 0x124c007877f165a2ac45a889cf0b222b9a017c1f1007200343808289016a078c153802f006e36d4223825704e100be1058c6f1992353a008cb5103f600441908206802300440fd81df005e15641034011809e01a41ca8b2d00a22ac45a989cf012a006c008406994e22e1c5688bcf0356006c09583990021013e4c0893d12e625244c28929072a00740958010805f07ec14184db1536081a008c49b0299002e0058005050a0004140804f18e20d0c023802f002207f40ee4011860610a4248875280170024143800500d20a14000828103f6088c0278c710686130c44880830016213c0e984cf1b4a0794008812311960c3a005c00b0196332c6538123061e32341bd88bf0df5020e0008343050a0a04002806903f6088c2618891188e085a034c083000a088c000804f005e0a140348281050e11140ee830f01d636cc44284cf028a3322041c00500d20a041428091042d01a61428c47191a00c400486fb0916111a016c373005a0dd202bc2ed1aed011e40a8046801b01bc02b800d05060e8c27a815b108200341e283a709ea001414181db042d015e1418083050600140ee8057002a0c3c048806910d6050c14f8a6e80d3121408d4057801a0e9c1e2400d881a102c0638447081a003420580c700d20912006c40b011a00140e8840d0816031c122806f039e10c401080b3089200341438283086a0ed40fb812300ce366402b8a18801b07c400281cf0506072c206840b018e0744006861d098e02fc0378811068e10c46e4819501e102fe141840d06e6001414181cb09b6085a05bc713008a1aea04dc40b074502564e7812b1659015e23587d700ad024644c812c811b0a0c42d84f701ed020e42d806e80e70e4414b8c3280df0a946a78149078901b639487630e5e1b241ef876480971f6c0254069999202ca033c27f12d6258c14181dd00ce259c1b5895d093e07e40288141025e1d54018875a80cf257c4b58963054e25844908055055630242de852312ba24841b381f900a101260378069104a038441c878f089e08f4033883b09ba00a435480490eae05dc3338703008a0c4422b863d00da32241ce83b90f9e14f42bf85d70bc233ac17a81d510a6205c23b882d02d20f3464c40698e0601a4014878f011a0cf43f9406980521e3c04687f30d5201140378067107620e40248757106601a421a884280df019c41d88390f1e01243ab80290d52199c3df8703011a1fcc10880bf0f9e08c4082847b00da209460581d50442162c2fb86490a5220ca036c1050476011426e8177089a03641888c890c7a211432082010a7a0edc1dc843700de01cc2c3819d0a8e0f3c65b406790721e3c01486a90e06023402287f300ce1efc036883303ae01d60e3805c80db00a43c7808d03261fca033c211016d012638180290092019c41980290d5205f4036878f038e011402e8071012a149c29f807501fa035c40e87be80eb019c41984f904d1012602487f280cf00a4354817d00da019c3f98431107606f44168d070bea2fa40e3805d0f1e01c4669406d805201b404887f280db071c01486a900ba01b44198c47067a1c0c185882502fa03643c78529008a327429e8c410afe08440cf87be80db10c441d802906d210cc3c781bd105a1c0c65f80290d52011419a818504be17cc2f7853f0bc220e43ef80fd193a1efc068814b104a11846d882cf186901a638188390cce19a44198cbf02f619243e785f3017e14fc3df85bf00d2075404d406780520242024c08d0f1d00a60e687030fe605fc014882d009220ec657883309de019c2188757112635442fd4067809220ec6578cbe80931fcc0458703005220b4271817f04aa16842a285970b36189c02481c50ead012623c84e302fe041c119833901fe193c12080c1026500a648087570fe600a441d823300da1c0c0bf80490e8609441a08379190616742d085991072203c25f858100ea019c48c80d70f7e04743e7847b000a0622014c7030fe60d1c2578839086a1004014882480db0c2c036834106ad01b63858029839a00a41a48347068232fc3a1402980520c5c1ab4029920207340368757106600a43a1406d86160d5c65f40298e0620e401487cf102e12bc0f981ed028d00a63f984ef06d205e4176822d005201b412985a5105a16742cc83330a7e160431d8c4102da203c2198bff0092063c04187bf000a0a3a048c78f0e060236354804503060924046883318621684295824d04f63634354808d030601144198c310b4214ac1268249052502360488757011a0402048c6a9008a060c1a8883b09c609542ce85a10a7e14ac646830b01fa053c04886a9011a1d5c0c183511076138c12a859d0a7e011441c8c8d19120c5c412408d8d52060c124808d09c608cc12885a10b36165c3138175101e0de441680ff067211e448d824082eb09440228239099a034406b80d90f7e20942308174820304045f4859f03ce20e2080c6a90306040402e8045133601cc4078cf104c6096c1918825045620e212dc045106613bc4f8814f00e201cc6c6805d04b6203a046c6a9008a1fcc41d8183047200c44198c310b4214ac1268291011a07ac149c0d9104a34b40e942918bca09ee0e9825b9a5a1c2a126c6a9101e10cc3264175862e0c141678911105a0d0416e82a9053636ca080c071120d02de13d80b704b61fca05bc2490e06))) (q (q (ReplayFast.packedGroup 6 0x4404e4067800a019a083c30b03f9040668d8cda81fb0e4411a40f9858a06cc44540f7858a236466740f580960b143f840d79046123c1c940c991b60c2200fccad0be618ec2c0831309ce035c0ff801f013e161205cc23f00e205c201bc283006e032444c827f0786072c25c840d081606e40fd82a3036202e2064c27f019100de1e1827f006e03260a1889106020a7c44040378e2a12446398459006d01ce07a808a806b00d40398d950ca2001410b4073800a00d407b8dad07da03e418787ef105e0324039824481f300d40ee40f784fe0a9c437403585060fb46ca8ccb033209f44378cf106320be414a8297017209ac2178119006a0014605404f80f201b402580ff009d02de06f87688003000405b40f580021aba06ec00101b903b6000821481d7000422e402180020082070c001043d037e00089ac81b300043a740898002022206ac0011405034e000863e818f000436f40c5800219ea05fc0011af102ee00084328153000434640a580021c4204ec00103a50246000819481170004337408380021a1a03ec0010ced01ee000869e80f3000433f407780021a2a036c0010d59013e00086a48097000434c404180021a52019c0010d6d00a6000868e800f1a6c000c005039a002c6da8041006607440008283074607740e884fb09ea042c187400180161ac40e4804102de000403b8159018a211c687804b022a1bea000c00b1a4200cc0e8804109f60c6413e806d015a00a415383551936013c000800b00f201ec4b58b651572001c59e407b8002022c20289d7167603e42f64079968610145a2404f801607443a0826c8053002c69081c91b6a013c0e882a900520a6c64d807909a61254264811f0ab100a6020803303a202840b2802880f3037c14d81d909a60e4c24a80ed025201ac151406d84fa00cc00586b11b6a01040e880bf03f601a405484c7099e123c1e982a70536020c0508164809f0104019800b03a201f40278db50d6201b4133826f0e0e202c1598db709920c9405c80a104520a0c0b2808280db00cc18c8033042d013e00588ae80830744014800b0d62317c0e48db5006610c43e4800103a201040ee8d990f020c3c10d8267097231dc2cc83c518822f74027880d0dd233743ba404f8f820002020c00b0d62317c0c781c91b6a00cc21887c900020c2c18c870700f201b427582bf00f612bc0208333068e0a2c16a836d009e09943f2407b886a07e405281470e7a1d34237871e80f3063c00584bf098e225417d82fd08c2134c67f81f903e202ec03c887507a501b601983190616002c3588c5f031e0724218800103a201ec14181f90e0202945ee81470fb21ddc1dd806c80f712bc153804180161ac46da84310066024413e806900c900ce020827d10c209fc294800b00f600e401940418a520644005857919da01ec3588077018a01044308357022a36d409d8001054e1bec04c89c9151a2cac0ae8b28808306440058ced00f61ac403b80c50af2045404e8db5027614a40e8808b050632bc0258769049e1b3c2968b3b156e25a4020801911a90316125806b01c9012e005804a818700e42e840c18b4620f202bc23b00ad02fe44c8d4f154502d6002895c81670034062406f83d2069a027c7c7057e1f0a025c219139100be0028b328023002c03781cb002200145a78ab1005e00e46598a8f073e0ff45d7402f800a00445588b4f00de0ff459c839d001e2eba008c0050396013c00583c3001a0ff400881cf09020a0c13f800f043a1b6c205840d03f600bc07a8019048a0f1c059804b0a26184c5a88b5311762cb2059c21d001e18740ef86d31659028e051895e8153366c38a80b1014f0c6410b40a38556258200ac0150ac1025606980d50a0d015e0828152800300040e68db50d62003c09d805703f200f40f787cd046d015e0008db50d6204ec00780570efe1c8202bc0011b6a1ac409d8005001e015c04a86be80af000400282a71b6a1ac409d81d1001e1e3c0e481cd043a09f4051871d0e32029c0f880910e4a015c5a840a7880e2cb44b189cf1562058c57340a3800a025604a8050812309f41f88895006202e46df408d896e049a041c0a70e822cc201ec00f004e00f400288950f221a7413e8431006201a60678715015236fa01ec4af068e0a9c062827f050631f41e28d69007a0e6c6398bc717522edc5e28aa1178209741e48399032e141201ec28310b61e02013c027007a07e40348209171500f65c481f900d1009e007802703f200f41da8005051900f601e808d03f2020c13f8b6d09362eb2041c083170d02365e6827f175500f601e806f800a2d4201ec263007a01bc0178009050e020e24d8bce80df124c005806f051100f6131803d05120a9c249806f03ea00f41318057965a126c086402783f2009c02b849b000a2d4a02bc1f51659009e5c48027054e2ee2013c27d17560a144c18283179a27ec01381ef1621009e02a8019004e097404181210692227428c84ff0146349402b8bc28107015438a8083178608c405181b68107066c38a80cf1786027420e850280d323841014037885a030a007c00f000a07e40f78036809f07bc006803796a22ac45968b5310962b9a017c9831a6e25ca007c00f000a01445a8800515620f2c00881bb003a02544744011800a273a007c00b000a00440068cb3005e06a40f8838f088e) (ReplayFast.packedGroup 6 0xc46238c8d006a001c00a8cf10042356c02180cf015a030405582250006024a013c03b00aa0034002828304fe0a1c03284c304e6077400e80a7040e091c01580908043003c04c8027007a1e1c64580288007008404a800709c609542d0833304721bec0da8341005a000c027807b00820ab402b4003800616842a28135058607ac3c2402d80061d1c1618078805700b415382b9056e05646894019803a364400c81af16ce2d94576884b156d00665498a8b150e212c54a4001800a012c0008d9b00321c5413e82a700d2305c0584019800a012c18c4001800a033402c803500fe045c06883f903760d3c070830b000e0d241a981370242049419980bd03de089402f8045003a0b5400084e304aa00ac2cc808b007201cc37286f70e1a161c059822f0c4a00646514059869e04e40668005187a1304341805f063207bc6058139026e0c2c0e380e500b2026402e86d50f1a197403b865f007d016614181251965012e0088096808b02642f288e30dad008e0e387708023071c1418317006209f46788023000a0114007804b00221da4596404b841a012a022c025008a02643c28bdd0586034a022c045000603545ee4045811e01144eb89d913921014044404b801e1e4c0138206804709f46788031069e1b0400281f901261e4c011800e8033006409e40179816078460388d704ea07bc0a080170e56043a003c04b011a1bb4025808d1002001c3be8059017621cc05f809d0ff1023602c80bb00961df427582b10302366468685f30bea18ec30f87f50776023423840bf800e1bb422187e68177000c02580f4816f0f842dd404b8006012c3fa82b10efa02ec19180b681771df402587e30fea110c15840b790e61fb204ec26f013902d613788df01fa09e413b839301620b8400b40b3811603ec37b409f91f617c431385430bde161c19d847b046223fc464809f18ad028e2318168810308fc66785e90be617bc040863b17dd02861f187b4813b33c40854033808a00ca011c0230005012604c8723058a01f2001c00300910266001878e812f000c06e4095800603b2048c00301d5022600186ee80e7000c6c3406f8006086a036c003017d019e0018d6880bf000c05d405b800613d202cc0030fe501560018c7c8077000c1e2403980061c3a019c003006500de00186ca806b000c04e4023841e01b2008cbe3088e07c44d24003800600dc2784003839e00dc065801107fa000c1b484f707de103c1f583e9000a0e4c2088023004a00e401a8019011e057c0ab82cd01ae32d402c85cb0b860a9c29186110132371c69d8c15156d00e601b83fd13b2275c4e589a7072a09741ce8096806b00dc00184f7081e0fac1f4800507de002c1c980cb096633fc24580550431008e002803700060fbc005801104fa00e401281dd00461dac063808f0a59008e001837b02b2055c0aa80371b5a0a9c27b840f07d2017c11340038006008c1aa8c9b00761b8c01a403b806e00bc0028009166900d601183330006004401a8735018a0b543c140238396008c213844711320a940018005001607e407381a9007602840128051028e27545b08ab515d62cc400d8d30807700dc065832d159e057c0b0803b01d209f410b4023806e032c001805b00461c540128243014200dc00883fd16be27545b08b63156a0e5c1b0402380b6000c04880371996000c01a82131b36022405680230386038a02dc003002200d400281470126036202ac003016d00de002828304fe01540188dad006e0a9c0088035004a07743b580c7008a023c4e589cd05561bca02ac0b300a9000e66a8005000610c402a40038396016c002800b19aa00440e780250006048c08087810a5a023c0394003800a3354008802500ce09f418c82ed0212000c04789d913ae272c4d389c9072a126c69288a91ab1000e008827d00ce042466a831905da0014218805b000627644e4849b00d9000e0658111000a0094005812107fa006400185190a4613fc30c806f0432303c5498cf516c901be0d4838f073601bc6918ae5167a2ab44258b2880cf332c66a806711e6226404a827d063207e40644095839e019c479889900b6332c66a809480cf073c02d8ccb19aa24fc2128067012b048c18781f90969019e665893f084a09f466a83190612055c1f480b103f231ea02dc0cb000a335402d81cb0972085a02dc00519aa09f418c83b119e617441a4849119d20b7c0d2801680b3335427b8cb5068203c202ac037014d014e3498db28087134c2394025801600764b180b5004a259c4b5801d00a224840218969080a19d43078bfb00a625b40f9894f1a4e2512029c96b03de253c4258944808700944b38921026225ac24f828300ce07744b6836b067e17ac30a862912890076021896900ce02d44b6896b073200944b3812f093e248400e814d1289010e05a802512ce04bc4b58395080a248400e82051289009605a804300ce25a4490802512d5010e4b682a7016a2584490896b0732009424d896917ea09fc051402580160a9c4b08055123a183c30b8bfb0a420d9c02881ef129e016c4a24009939200241538b2a80130e5400480b500320094596403f87c601c411f81851a1a03dc18a85e901f217bc2fd803f0086310462a86070796014c04a80590206245a04ac1a102e6241404a8552820701c40828103037d036e06d836e8217)) (q (ReplayFast.packedGroup 5 0x440068005001e005c40a8d9b0fc201ac004400f80160014003800f0a5209240098011063232cc05a805e80270084158400f800e01d400880050a52003c00e801a801f001c0088075000a14a4007800900261a0c014401d8632007c014401b8dd60a2200bc075000d00560dd8022801f06ec1d640098376069a003c00b0012001401a80070616012c00e80e100de003c13e8cf100bd003e00885e5014a1b8401980388013001400481dd0022003c0fc81ef019a041c00b8019035a155417488c317c2014a007c00500120074008802101160054296808f001d00560ee8011006a33640d1818d004d0026002801d006a00440038009010e14b46c8801500a20084095808b0d9a00dc42886c4801300140ee801d006a004466c81a304b2006c0fc81ef1816002401280de80130014555802f166a00245b58b3715c610e4598401b800a00d40088cd9034609640ee801d0376006c06f8031004d006e0178005003a014400d89c915562cd400483cb028e23a2010c02100a100a602f800e804f009c007402580620c3a011c035031614a40008319027e044c012401f842200aa008c0110086007c0118049037a084401280a6804700a436a80110086008c3c883130059007e01486d50f22010c008807500da0c4c04c801f0082020a014c0430f190096108803a8047010c01e8121100e010c01e80450f3200a404c8c430bf600943bd8105058a198433186d501520044011803f017203bc4874025807a0114021802901321e6416284eb0cc2198c09086d5015200440e3802500b9011603b804301320114162878c808b1b5402180a9002201143c64049838e0042022c099013e01d447d85f50c3e2fa42f78c410676137c1f180a1121e09840388c551a3207041ca839f18ba157c2a78501120a0f0422783130101010e00880050a51004603b8045008632340088034808b1c843c886d5000e02646cf85a10b2e167431d804302fe13b40248233008a1e141bc83230f161e243b5864f01fe09041158ca91b7601840b540458b3e187c04c84ed05860f8405b82af008a0d043c54049807a1e4a022c59b0c4e166411c84790146061a021c09900861e34162807680871e043fb403d807a1b543c8831300861b543c883130132001c0a88076808700c404c865d0cbe01dc036803f00e9010632d8659007d00f6018878c8077030c321402d80ea026403e86570caa012401f402b876209bc04285d0804f0a24187826f00bd009640380da804307740798024802b07e4006c1ef0031000e013803b074a016c033809b00aa0034002828304fe0ed40ee8003061e31dc13980af1802230c0b3400383ba) (q (ReplayFast.packedGroup 1 0x22ac25f800d0002005418c8be10f7623f45ef827501d20c24031804c801b001c002800f002201d40f781f900360062004c00f008e003c0fc8005001e) (ReplayFast.packedGroup 0 0x6002c00380090316003c002852900ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18513 : (runProg 6 (evenMask 217) (s18513,get4 s18513 0) p18513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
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
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h28 h36 h38 h42 h76 h82 h84 h86 h88 h94 h98 h104 h106 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u82 (R u65 Z71 65) 82) 98)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u113 (R u98 (R u82 Z2577 82) 98) 113)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u90 := (R (R (R u82 (R (R Z914 u66 66) u81 81) 82) u84 84) u114 114)
  have u26 := (R u90 Z1288 90)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u100 := (R (R (R u98 (R (R Z1762 u66 66) u97 97) 98) u106 106) u114 114)
  have u102 := (R (R (R u98 (R (R Z1763 u66 66) u97 97) 98) u106 106) u114 114)
  have good : Claims4 f s18513 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5748 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1366 u28 28),(R Z7027 u70 70),(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2865,Z3773⟩,⟨⟨(R u79 Z341 79),Z6136,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u100 (R u98 Z1848 98) 100),(R Z7170 u118 118),(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,(R u127 Z3151 127),Z4764⟩,⟨⟨Z618,Z6675,Z618,Z618⟩,⟨Z2236,(R Z7603 u118 118),Z2236,Z2236⟩,Z3320,(R (R (R Z5038 u42 42) u76 76) u106 106)⟩,⟨⟨(R u15 Z765 15),(R Z6866 u104 104),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u49 Z2511 49),(R Z7711 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3575,(R (R Z5266 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5838 u42 42) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1470,(R (R Z7071 u85 85) u94 94),Z1470,Z1470⟩,(R u113 Z2940 113),Z3830⟩,⟨⟨(R u1 Z415 1),Z6290,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1911,(R Z7378 u104 104),Z1911,Z1911⟩,Z3200,(R Z4881 u124 124)⟩,⟨⟨Z671,(R (R Z6719 u28 28) u70 70),Z671,Z671⟩,⟨Z2318,Z7629,Z2318,Z2318⟩,Z3378,(R (R (R Z5066 u42 42) u84 84) u106 106)⟩,⟨⟨Z941,(R Z6900 u70 70),Z941,Z941⟩,⟨(R u49 Z2610 49),(R (R Z7730 u94 94) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3618,(R Z5452 u124 124)⟩⟩,⟨⟨⟨Z149,Z5854,Z149,Z149⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7104,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R (R Z2990 u26 26) u42 42),Z3863⟩,⟨⟨Z470,(R (R Z6485 u28 28) u118 118),Z470,Z470⟩,⟨Z2039,(R (R Z7441 u85 85) u94 94),Z2039,Z2039⟩,(R u127 Z3250 127),(R Z4909 u76 76)⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z6746 u118 118),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u102 Z2376 102),(R Z7662 u28 28),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3437,Z5144⟩,⟨⟨(R Z1154 u24 24),(R Z6967 u70 70),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2671 u36 36),(R Z7818 u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3689,Z5647⟩⟩,⟨⟨⟨Z249,Z6027,Z249,Z249⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7125 u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z3063 127),(R Z4249 u84 84)⟩,⟨⟨(R u15 Z531 15),(R Z6595 u118 118),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z2125,(R (R Z7488 u85 85) u118 118),Z2125,Z2125⟩,(R u63 Z3267 63),(R (R (R Z4984 u42 42) u76 76) u106 106)⟩,⟨⟨(R u79 Z748 79),(R Z6821 u28 28),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7683 u28 28) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3521,Z5184⟩,⟨⟨(R u90 Z1264 90),(R (R (R Z6985 u70 70) u94 94) u104 104),(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u63 Z2814 63),Z3733,(R Z5707 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5817 u42 42) u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1389,(R (R Z7032 u70 70) u118 118),Z1389,Z1389⟩,(R Z2884 u24 24),Z3795⟩,⟨⟨Z349,Z6148,Z349,Z349⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z7299 u85 85),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,(R u127 Z3162 127),(R Z4773 u84 84)⟩,⟨⟨(R u15 Z630 15),(R Z6683 u118 118),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z2241,(R Z7610 u118 118),Z2241,Z2241⟩,Z3326,(R Z5043 u76 76)⟩,⟨⟨(R u79 Z786 79),Z6877,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 Z2522 49),(R (R (R Z7716 u94 94) u104 104) u118 118),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3591,(R (R (R Z5292 u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5842 u42 42) u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1496 u94 94),(R Z7077 u85 85),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u113 Z2952 113),Z3840⟩,⟨⟨(R u65 Z434 65),(R (R Z6344 u85 85) u118 118),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u118 118),(R Z7422 u85 85),(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u118 118),(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u118 118)⟩,(R Z3224 u118 118),(R (R Z4886 u42 42) u106 106)⟩,⟨⟨Z683,(R (R Z6724 u70 70) u104 104),Z683,Z683⟩,⟨Z2328,(R (R Z7634 u28 28) u94 94),Z2328,Z2328⟩,Z3395,Z5098⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R (R Z6938 u70 70) u85 85),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u113 Z2624 113),(R Z7777 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3644,(R (R Z5488 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5863,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1606,(R Z7109 u28 28),Z1606,Z1606⟩,Z3018,Z3874⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z6512 u94 94),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z7465 u85 85),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u127 Z3254 127),(R Z4917 u76 76)⟩,⟨⟨(R u15 Z730 15),(R (R Z6786 u85 85) u104 104),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z2383 102),(R (R Z7667 u28 28) u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3465,Z5168⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R (R (R Z6971 u28 28) u70 70) u94 94),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u49 Z2706 49),(R (R Z7828 u104 104) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3694,Z5660⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z6075 u70 70) u104 104),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1787 u36 36),(R Z7143 u118 118),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z3088,(R (R Z4663 u42 42) u106 106)⟩,⟨⟨(R u79 Z556 79),Z6611,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z7573 u28 28),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,(R u63 Z3271 63),(R Z5001 u76 76)⟩,⟨⟨(R u79 Z752 79),(R Z6826 u28 28),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2454,(R (R Z7687 u28 28) u118 118),Z2454,Z2454⟩,Z3536,Z5191⟩,⟨⟨(R Z1287 u81 81),(R (R (R Z6990 u70 70) u94 94) u118 118),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u127 Z2834 127),Z3745,(R Z5730 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5821 u42 42) u106 106) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1421 90),(R (R Z7036 u70 70) u118 118),(R u90 Z1421 90),(R u90 Z1421 90)⟩,Z2912,Z3811⟩,⟨⟨(R Z374 u24 24),Z6160,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1894 u38 38),(R Z7340 u28 28),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3166 127),(R (R Z4806 u42 42) u106 106)⟩,⟨⟨(R u79 Z647 79),Z6699,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2252,(R (R Z7616 u104 104) u118 118),Z2252,Z2252⟩,Z3352,(R (R Z5052 u76 76) u124 124)⟩,⟨⟨(R u79 Z793 79),(R (R Z6886 u70 70) u85 85),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u113 Z2534 113),(R (R Z7721 u94 94) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3602,(R (R (R (R Z5296 u42 42) u84 84) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5846 u42 42) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1510,(R Z7081 u85 85),Z1510,Z1510⟩,(R u113 Z2958 113),Z3847⟩,⟨⟨(R u65 Z446 65),Z6436,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z2002,(R (R (R Z7427 u28 28) u85 85) u104 104),Z2002,Z2002⟩,(R (R Z3229 u94 94) u118 118),(R Z4892 u124 124)⟩,⟨⟨Z691,(R (R Z6729 u70 70) u118 118),Z691,Z691⟩,⟨Z2347,(R (R Z7639 u28 28) u94 94),Z2347,Z2347⟩,Z3412,Z5126⟩,⟨⟨(R (R (R Z991 u18 18) u24 24) u28 28),(R (R (R Z6944 u70 70) u85 85) u118 118),(R (R (R Z991 u18 18) u24 24) u28 28),(R (R (R Z991 u18 18) u24 24) u28 28)⟩,⟨(R u113 Z2636 113),(R Z7792 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3651,(R (R (R Z5492 u42 42) u106 106) u124 124)⟩⟩,⟨⟨⟨Z194,Z5870,Z194,Z194⟩,⟨(R Z1629 u28 28),(R Z7114 u28 28),(R Z1629 u28 28),(R Z1629 u28 28)⟩,(R u63 Z3030 63),Z3885⟩,⟨⟨Z512,(R Z6523 u94 94),Z512,Z512⟩,⟨Z2095,(R (R Z7471 u85 85) u104 104),Z2095,Z2095⟩,(R u127 Z3258 127),(R (R Z4925 u76 76) u84 84)⟩,⟨⟨(R u15 Z737 15),(R Z6807 u94 94),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2390,(R (R (R Z7671 u28 28) u104 104) u118 118),Z2390,Z2390⟩,Z3501,(R (R Z5172 u42 42) u106 106)⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R (R Z6976 u28 28) u70 70),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u49 Z2719 49),(R (R Z7832 u104 104) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3701,(R (R (R Z5691 u42 42) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z6092 u70 70),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u100 Z1798 100),(R Z7155 u104 104),(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R Z3096 u28 28),(R Z4745 u76 76)⟩,⟨⟨Z576,(R Z6639 u104 104),Z576,Z576⟩,⟨Z2204,(R Z7577 u28 28),Z2204,Z2204⟩,(R u127 Z3292 127),(R Z5011 u76 76)⟩,⟨⟨(R u79 Z757 79),(R Z6831 u94 94),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2479,(R Z7701 u94 94),Z2479,Z2479⟩,Z3543,(R Z5221 u84 84)⟩,⟨⟨(R u90 (R u82 Z1323 82) 90),(R Z7011 u70 70),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,(R u127 Z2846 127),Z3759,(R (R Z5734 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5828,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1453,Z7064,Z1453,Z1453⟩,(R u49 Z2926 49),Z3817⟩,⟨⟨(R u88 Z396 88),Z6242,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u102 Z1901 102),(R Z7348 u94 94),(R u102 Z1901 102),(R u102 Z1901 102)⟩,Z3194,(R (R Z4852 u42 42) u106 106)⟩,⟨⟨(R u79 Z658 79),Z6708,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z7625 u118 118),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,Z3372,(R Z5058 u84 84)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6893 u70 70),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 Z2546 49),(R Z7726 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3614,(R Z5309 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5850 u42 42) u106 106) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7099,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z2986 u42 42),Z3858⟩,⟨⟨(R u65 Z452 65),(R (R Z6467 u28 28) u104 104),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z2025 u104 104),(R (R (R Z7432 u28 28) u85 85) u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u63 Z3242 63),(R Z4899 u124 124)⟩,⟨⟨Z710,(R Z6736 u28 28),Z710,Z710⟩,⟨Z2358,(R (R Z7653 u28 28) u104 104),Z2358,Z2358⟩,Z3418,(R Z5136 u124 124)⟩,⟨⟨(R Z1048 u22 22),(R Z6962 u70 70),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2662,(R (R Z7801 u104 104) u118 118),Z2662,Z2662⟩,Z3666,Z5597⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z6004 u104 104),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 Z1650 88),(R Z7119 u94 94),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u127 Z3056 127),(R Z4201 u84 84)⟩,⟨⟨(R u15 Z519 15),Z6571,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z2107 u42 42),(R Z7480 u85 85),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3263 127),(R (R Z4934 u76 76) u84 84)⟩,⟨⟨(R u79 Z744 79),(R Z6816 u118 118),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7679 u28 28),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3510,(R (R (R Z5176 u42 42) u106 106) u124 124)⟩,⟨⟨Z1254,(R (R (R Z6980 u28 28) u70 70) u118 118),Z1254,Z1254⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7849 u118 118),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3719,(R Z5703 u124 124)⟩⟩,⟨⟨⟨(R u79 Z331 79),Z6108,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1809,Z7163,Z1809,Z1809⟩,(R u63 Z3127 63),Z4756⟩,⟨⟨(R Z588 u28 28),(R Z6651 u104 104),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z2217,(R Z7584 u94 94),Z2217,Z2217⟩,(R u127 Z3300 127),(R Z5033 u76 76)⟩,⟨⟨(R u15 Z761 15),(R Z6836 u94 94),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2504 u104 104),(R (R Z7705 u94 94) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3559,(R Z5255 u84 84)⟩,⟨⟨(R u90 (R u82 Z1334 82) 90),(R (R Z7018 u70 70) u104 104),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,(R u127 Z2852 127),Z3763,Z5739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5749,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1375,(R Z7028 u70 70),Z1375,Z1375⟩,Z2870,Z3774⟩,⟨⟨(R u79 Z343 79),Z6140,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u100 (R u98 Z1858 98) 100),Z7171,(R u100 (R u98 Z1858 98) 100),(R u100 (R u98 Z1858 98) 100)⟩,(R u127 Z3152 127),Z4765⟩,⟨⟨(R u15 Z619 15),Z6676,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z2237,Z7604,Z2237,Z2237⟩,Z3323,(R (R (R Z5039 u42 42) u76 76) u106 106)⟩,⟨⟨(R u15 Z766 15),(R (R Z6867 u104 104) u118 118),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 Z2514 49),(R (R Z7713 u94 94) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3578,(R Z5267 u84 84)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5839 u42 42) u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1471,(R Z7073 u85 85),Z1471,Z1471⟩,(R u113 Z2943 113),Z3831⟩,⟨⟨(R u1 Z421 1),(R (R Z6323 u85 85) u104 104),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1913,Z7389,Z1913,Z1913⟩,Z3201,(R (R Z4883 u42 42) u106 106)⟩,⟨⟨Z676,(R (R Z6720 u70 70) u94 94),Z676,Z676⟩,⟨Z2319,(R Z7630 u118 118),Z2319,Z2319⟩,Z3380,(R Z5069 u84 84)⟩,⟨⟨Z960,(R (R Z6920 u28 28) u70 70),Z960,Z960⟩,⟨(R u113 Z2621 113),(R Z7731 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3619,(R (R Z5457 u42 42) u106 106)⟩⟩,⟨⟨⟨Z152,Z5857,Z152,Z152⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7105 u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R (R Z2991 u26 26) u42 42),Z3864⟩,⟨⟨(R Z480 u26 26),(R (R Z6488 u28 28) u118 118),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z2040,(R (R Z7443 u85 85) u94 94),Z2040,Z2040⟩,(R u127 Z3251 127),(R Z4910 u76 76)⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z6747,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z2377,(R Z7664 u28 28),Z2377,Z2377⟩,Z3452,Z5145⟩,⟨⟨(R u88 Z1161 88),(R Z6968 u70 70),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u100 Z2679 100),(R (R Z7821 u104 104) u118 118),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3690,Z5655⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z6032 u70 70),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1765,(R (R Z7126 u94 94) u118 118),Z1765,Z1765⟩,Z3073,(R Z4251 u84 84)⟩,⟨⟨(R u79 Z550 79),Z6599,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z2130 u97 97) u106 106),(R (R Z7567 u28 28) u94 94),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,(R u63 Z3268 63),(R Z4991 u76 76)⟩,⟨⟨(R u79 Z749 79),(R (R Z6822 u28 28) u104 104),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7684 u28 28),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3522,Z5187⟩,⟨⟨(R u90 Z1265 90),(R (R Z6987 u70 70) u94 94),(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u63 Z2815 63),Z3735,(R (R Z5725 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5818 u42 42) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1390,(R Z7033 u70 70),Z1390,Z1390⟩,(R u88 Z2892 88),Z3799⟩,⟨⟨Z353,Z6150,Z353,Z353⟩,⟨Z1871,(R Z7320 u28 28),Z1871,Z1871⟩,(R u127 Z3163 127),(R (R (R Z4777 u42 42) u84 84) u106 106)⟩,⟨⟨(R u15 Z634 15),Z6686,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2242,Z7611,Z2242,Z2242⟩,Z3327,(R Z5044 u76 76)⟩,⟨⟨(R u79 Z787 79),(R Z6879 u118 118),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 Z2524 49),(R (R Z7717 u94 94) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3595,(R (R (R Z5293 u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5843 u42 42) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z7078 u85 85),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,(R u113 Z2953 113),Z3841⟩,⟨⟨(R u65 Z437 65),(R Z6348 u85 85),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1978,(R (R (R Z7423 u28 28) u85 85) u94 94),Z1978,Z1978⟩,(R (R Z3225 u94 94) u118 118),(R (R (R Z4887 u42 42) u106 106) u124 124)⟩,⟨⟨Z688,(R Z6726 u70 70),Z688,Z688⟩,⟨Z2338,(R (R Z7635 u28 28) u94 94),Z2338,Z2338⟩,Z3397,Z5101⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R (R (R Z6939 u70 70) u85 85) u104 104),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u113 Z2632 113),(R (R Z7780 u104 104) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3645,(R (R Z5489 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z5864 u124 124),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1622,(R Z7110 u28 28),Z1622,Z1622⟩,(R u63 Z3019 63),Z3875⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z6514 u94 94),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z7466 u85 85) u118 118),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u127 Z3255 127),(R Z4918 u76 76)⟩,⟨⟨(R u15 Z731 15),(R Z6788 u85 85),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2384,(R (R Z7668 u28 28) u104 104),Z2384,Z2384⟩,Z3467,Z5169⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R (R Z6973 u28 28) u70 70),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u49 Z2707 49),(R Z7829 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3696,(R Z5661 u124 124)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R Z6082 u70 70),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1788 u36 36),Z7149,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z3093 u28 28),(R Z4733 u76 76)⟩,⟨⟨(R u79 Z557 79),Z6620,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z2135 u97 97),(R Z7574 u28 28),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u63 Z3272 63),(R (R (R Z5005 u42 42) u76 76) u106 106)⟩,⟨⟨(R u79 Z753 79),(R (R Z6827 u28 28) u118 118),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2465,(R Z7697 u94 94),Z2465,Z2465⟩,Z3538,(R Z5192 u124 124)⟩,⟨⟨(R u90 (R u82 Z1316 82) 90),(R (R Z6991 u70 70) u94 94),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,(R u127 Z2837 127),Z3746,Z5731⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5822 u42 42) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z7055,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,(R u49 Z2914 49),Z3813⟩,⟨⟨(R Z377 u24 24),(R Z6164 u118 118),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1896 u38 38),(R (R Z7341 u28 28) u118 118),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3177,Z4838⟩,⟨⟨(R u79 Z648 79),Z6700,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2261,(R Z7617 u104 104),Z2261,Z2261⟩,Z3353,(R Z5053 u76 76)⟩,⟨⟨(R u79 Z794 79),(R Z6888 u70 70),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),(R Z7723 u94 94),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114)⟩,Z3603,(R (R (R Z5297 u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5847 u42 42) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1516,(R Z7095 u28 28),Z1516,Z1516⟩,Z2961,Z3848⟩,⟨⟨(R u65 Z447 65),(R Z6444 u118 118),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z2015,(R (R Z7429 u28 28) u85 85),Z2015,Z2015⟩,(R u63 Z3233 63),Z4893⟩,⟨⟨Z694,(R Z6730 u70 70),Z694,Z694⟩,⟨Z2348,(R (R Z7640 u28 28) u94 94),Z2348,Z2348⟩,Z3413,(R (R Z5131 u42 42) u106 106)⟩,⟨⟨(R (R (R Z992 u18 18) u24 24) u28 28),(R (R Z6945 u70 70) u85 85),(R (R (R Z992 u18 18) u24 24) u28 28),(R (R (R Z992 u18 18) u24 24) u28 28)⟩,⟨Z2645,(R Z7794 u118 118),Z2645,Z2645⟩,Z3661,(R (R Z5493 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5960,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1630 u24 24),(R Z7115 u28 28),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u63 Z3031 63),Z3886⟩,⟨⟨(R u15 Z513 15),(R Z6524 u94 94),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z2099,(R (R (R Z7472 u85 85) u104 104) u118 118),Z2099,Z2099⟩,(R u127 Z3259 127),(R (R Z4926 u76 76) u84 84)⟩,⟨⟨(R u15 Z741 15),Z6810,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z2394 102),(R (R Z7672 u28 28) u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3505,(R (R Z5173 u42 42) u106 106)⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R (R Z6977 u28 28) u70 70),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z7844 u118 118),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3703,(R (R Z5692 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z6095 u70 70) u118 118),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u100 Z1799 100),(R (R Z7156 u104 104) u118 118),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R Z3097 u28 28),(R Z4747 u76 76)⟩,⟨⟨Z580,(R Z6640 u104 104),Z580,Z580⟩,⟨Z2205,(R Z7580 u94 94),Z2205,Z2205⟩,(R u127 Z3293 127),(R (R (R Z5029 u42 42) u76 76) u106 106)⟩,⟨⟨Z758,(R (R Z6832 u94 94) u104 104),Z758,Z758⟩,⟨(R Z2501 u104 104),(R Z7702 u94 94),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3553,(R Z5247 u84 84)⟩,⟨⟨(R u90 Z1324 90),(R Z7013 u70 70),(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u127 Z2847 127),Z3760,(R (R Z5735 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5833 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1455,(R Z7066 u118 118),Z1455,Z1455⟩,(R u49 Z2929 49),Z3823⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z6246 u28 28),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u102 Z1905 102),(R Z7349 u94 94),(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z3195,Z4855⟩,⟨⟨(R u79 Z659 79),(R Z6711 u118 118),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2295,Z7626,Z2295,Z2295⟩,Z3373,(R Z5061 u84 84)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6894 u70 70) u104 104),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2594,(R Z7727 u94 94),Z2594,Z2594⟩,Z3615,(R (R Z5310 u84 84) u124 124)⟩⟩,⟨⟨⟨Z139,(R (R Z5851 u42 42) u106 106),Z139,Z139⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7100 u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2987 u26 26),Z3860⟩,⟨⟨Z455,(R Z6474 u28 28),Z455,Z455⟩,⟨(R Z2027 u104 104),(R (R Z7436 u85 85) u94 94),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3247 63),Z4900⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z6737 u94 94),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z2364,(R Z7657 u28 28),Z2364,Z2364⟩,Z3420,Z5137⟩,⟨⟨Z1129,(R Z6963 u70 70),Z1129,Z1129⟩,⟨Z2665,(R Z7810 u118 118),Z2665,Z2665⟩,Z3668,Z5607⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6011,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1655 u94 94),(R (R Z7121 u94 94) u104 104),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u127 Z3057 127),(R Z4203 u84 84)⟩,⟨⟨(R u15 Z524 15),Z6587,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z2108 u42 42),(R (R Z7484 u85 85) u118 118),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3264,(R (R Z4936 u76 76) u84 84)⟩,⟨⟨(R u79 Z745 79),Z6817,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7680 u28 28) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3512,(R (R Z5177 u42 42) u106 106)⟩,⟨⟨(R Z1259 u26 26),(R (R Z6981 u28 28) u70 70),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R (R Z2777 u22 22) u38 38),Z3722,Z5704⟩⟩,⟨⟨⟨(R u79 Z334 79),Z6117,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1817 u97 97),Z7164,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u63 Z3128 63),Z4757⟩,⟨⟨(R Z589 u28 28),(R Z6652 u104 104),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z2218,(R Z7585 u94 94),Z2218,Z2218⟩,(R Z3316 u124 124),(R (R Z5034 u76 76) u124 124)⟩,⟨⟨(R u15 Z762 15),(R (R Z6837 u94 94) u118 118),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2505 u104 104),(R Z7707 u94 94),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3560,(R Z5257 u84 84)⟩,⟨⟨(R (R u90 Z1337 90) u94 94),(R (R (R Z7020 u70 70) u104 104) u118 118),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,Z2855,Z3764,Z5743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5751,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1376,(R (R Z7029 u70 70) u118 118),Z1376,Z1376⟩,Z2871,Z3793⟩,⟨⟨(R u79 Z344 79),(R Z6143 u104 104),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u100 (R u98 Z1859 98) 100),(R Z7172 u118 118),(R u100 (R u98 Z1859 98) 100),(R u100 (R u98 Z1859 98) 100)⟩,(R u127 Z3153 127),Z4767⟩,⟨⟨(R u15 Z621 15),Z6680,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2238,(R Z7605 u104 104),Z2238,Z2238⟩,Z3324,(R (R (R (R Z5040 u42 42) u76 76) u106 106) u124 124)⟩,⟨⟨(R u15 Z767 15),(R Z6868 u104 104),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 Z2515 49),(R (R Z7714 u94 94) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3579,(R (R (R Z5285 u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5840 u42 42) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z7074 u85 85),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,(R u113 Z2946 113),Z3832⟩,⟨⟨(R u1 Z426 1),(R (R Z6324 u85 85) u104 104),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1923 u97 97),(R (R Z7411 u28 28) u85 85),(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z3209,(R (R Z4884 u42 42) u106 106)⟩,⟨⟨Z679,(R Z6722 u70 70),Z679,Z679⟩,⟨Z2326,Z7631,Z2326,Z2326⟩,Z3392,(R Z5072 u84 84)⟩,⟨⟨Z963,(R Z6928 u70 70),Z963,Z963⟩,⟨(R u113 Z2622 113),(R (R Z7732 u94 94) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3620,Z5460⟩⟩,⟨⟨⟨Z158,Z5859,Z158,Z158⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7106,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u90 Z2998 90),Z3866⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R Z6507 u94 94) u104 104),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z2050,(R (R Z7461 u85 85) u104 104),Z2050,Z2050⟩,(R u127 Z3252 127),(R Z4913 u76 76)⟩,⟨⟨(R u15 Z726 15),(R (R Z6781 u28 28) u85 85),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2378,(R (R Z7665 u28 28) u118 118),Z2378,Z2378⟩,Z3456,(R Z5146 u124 124)⟩,⟨⟨(R Z1181 u85 85),(R (R Z6969 u70 70) u118 118),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R (R (R Z2695 u84 84) u114 114) u124 124),(R (R Z7825 u104 104) u118 118),(R (R (R Z2695 u84 84) u114 114) u124 124),(R (R (R Z2695 u84 84) u114 114) u124 124)⟩,Z3691,(R (R Z5656 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z6038 u70 70),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1782,(R Z7127 u94 94),Z1782,Z1782⟩,Z3082,(R (R Z4341 u42 42) u106 106)⟩,⟨⟨(R u79 Z551 79),(R Z6603 u104 104),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z7569 u28 28),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,(R u63 Z3269 63),(R Z4998 u76 76)⟩,⟨⟨(R u79 Z750 79),(R Z6824 u28 28),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7685 u28 28) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3524,(R Z5188 u124 124)⟩,⟨⟨(R u90 Z1267 90),(R (R Z6988 u70 70) u94 94),(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R u63 Z2824 63),Z3739,Z5727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5819 u42 42) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1392,(R (R Z7034 u70 70) u118 118),Z1392,Z1392⟩,(R u88 Z2903 88),Z3800⟩,⟨⟨Z357,Z6152,Z357,Z357⟩,⟨(R Z1892 u38 38),(R (R Z7332 u28 28) u94 94),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u127 Z3164 127),(R Z4780 u84 84)⟩,⟨⟨(R u79 Z645 79),Z6692,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2248,(R Z7613 u104 104),Z2248,Z2248⟩,Z3328,(R Z5047 u76 76)⟩,⟨⟨(R u79 Z788 79),(R Z6881 u118 118),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 Z2530 113),(R Z7718 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3598,(R (R (R Z5294 u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5844 u42 42) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1503,(R Z7079 u85 85),Z1503,Z1503⟩,(R u113 Z2955 113),Z3842⟩,⟨⟨(R u65 Z440 65),(R Z6423 u104 104),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1981,(R (R Z7425 u28 28) u85 85),Z1981,Z1981⟩,(R (R Z3227 u94 94) u118 118),(R (R Z4888 u42 42) u106 106)⟩,⟨⟨Z689,(R Z6727 u70 70),Z689,Z689⟩,⟨Z2344,(R (R (R Z7636 u28 28) u94 94) u104 104),Z2344,Z2344⟩,Z3399,(R (R Z5120 u42 42) u106 106)⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R (R Z6941 u70 70) u85 85),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u113 Z2633 113),(R Z7781 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3647,(R (R Z5490 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z5867,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R Z7111 u28 28) u104 104),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,(R u63 Z3024 63),Z3880⟩,⟨⟨(R u90 Z491 90),(R Z6520 u94 94),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z7467 u85 85),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,(R u127 Z3256 127),(R (R Z4919 u76 76) u124 124)⟩,⟨⟨(R u15 Z732 15),(R Z6792 u85 85),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z2388 102),(R (R Z7669 u28 28) u104 104),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3498,(R Z5170 u124 124)⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R (R Z6974 u28 28) u70 70),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u49 Z2712 49),(R (R Z7830 u104 104) u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3697,(R (R Z5689 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),(R Z6083 u70 70),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1789 u36 36),(R Z7150 u118 118),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z3094 u28 28),(R Z4740 u76 76)⟩,⟨⟨Z567,Z6627,Z567,Z567⟩,⟨Z2189,(R Z7575 u28 28),Z2189,Z2189⟩,(R u63 Z3273 63),(R Z5008 u76 76)⟩,⟨⟨(R u79 Z754 79),(R Z6828 u28 28),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2477,(R (R Z7698 u94 94) u104 104),Z2477,Z2477⟩,Z3539,(R Z5210 u84 84)⟩,⟨⟨(R u90 Z1318 90),(R (R Z7007 u70 70) u118 118),(R u90 Z1318 90),(R u90 Z1318 90)⟩,(R u127 Z2840 127),Z3756,(R (R Z5732 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1447,(R Z7056 u28 28),Z1447,Z1447⟩,(R u49 Z2920 49),Z3814⟩,⟨⟨(R Z378 u24 24),Z6167,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u102 Z1899 102),(R Z7342 u28 28),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z3182,(R (R Z4842 u42 42) u106 106)⟩,⟨⟨(R u79 Z656 79),(R Z6704 u118 118),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z2263 u36 36) u42 42),Z7623,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,Z3355,(R (R Z5054 u76 76) u124 124)⟩,⟨⟨(R Z810 u76 76),(R (R Z6889 u28 28) u70 70),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u49 Z2542 49),(R Z7724 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3604,(R Z5300 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5848 u42 42) u106 106) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z7096 u94 94),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,Z2965,Z3849⟩,⟨⟨(R u65 Z449 65),Z6448,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z2016,(R (R Z7430 u28 28) u85 85),Z2016,Z2016⟩,(R u63 Z3235 63),Z4895⟩,⟨⟨Z695,(R Z6733 u85 85),Z695,Z695⟩,⟨Z2351,(R (R (R Z7641 u28 28) u94 94) u118 118),Z2351,Z2351⟩,Z3415,Z5134⟩,⟨⟨(R (R Z995 u24 24) u28 28),(R (R Z6959 u28 28) u70 70),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2647,(R Z7796 u118 118),Z2647,Z2647⟩,Z3663,Z5594⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5984 u28 28),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R Z7116 u28 28) u118 118),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,(R u63 Z3036 63),(R Z4121 u84 84)⟩,⟨⟨(R u15 Z517 15),(R (R Z6528 u94 94) u118 118),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z2102,(R (R Z7473 u85 85) u104 104),Z2102,Z2102⟩,(R u127 Z3260 127),(R (R (R (R Z4930 u42 42) u76 76) u84 84) u106 106)⟩,⟨⟨(R u79 Z742 79),Z6813,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2397 u106 106),(R Z7675 u28 28),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3506,(R (R Z5174 u42 42) u106 106)⟩,⟨⟨Z1235,(R (R Z6978 u28 28) u70 70),Z1235,Z1235⟩,⟨(R Z2774 u38 38),(R Z7846 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3706,Z5695⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z6099 u70 70),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u100 Z1800 100),(R Z7157 u104 104),(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z3124,(R (R Z4749 u76 76) u124 124)⟩,⟨⟨Z583,(R Z6644 u104 104),Z583,Z583⟩,⟨Z2212,(R (R Z7581 u94 94) u104 104),Z2212,Z2212⟩,(R u127 Z3294 127),(R Z5030 u76 76)⟩,⟨⟨(R u15 Z759 15),(R Z6834 u94 94),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2502 u104 104),(R (R Z7703 u94 94) u118 118),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3555,(R (R (R Z5251 u42 42) u84 84) u106 106)⟩,⟨⟨(R u90 (R u82 Z1328 82) 90),(R (R Z7014 u70 70) u118 118),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,(R u127 Z2849 127),Z3761,(R (R (R Z5736 u42 42) u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5835 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1456,(R Z7069 u85 85),Z1456,Z1456⟩,(R u49 Z2932 49),Z3826⟩,⟨⟨Z406,(R Z6250 u94 94),Z406,Z406⟩,⟨(R u102 Z1906 102),(R Z7363 u104 104),(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z3196,Z4858⟩,⟨⟨(R u79 Z660 79),(R Z6712 u118 118),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2300,Z7627,Z2300,Z2300⟩,Z3375,(R Z5062 u84 84)⟩,⟨⟨Z917,(R Z6896 u70 70),Z917,Z917⟩,⟨(R u49 Z2597 49),(R (R Z7728 u94 94) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3616,(R (R Z5436 u42 42) u106 106)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5852 u42 42) u106 106) u124 124),Z141,Z141⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7102,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R (R Z2988 u26 26) u42 42),Z3861⟩,⟨⟨Z459,(R Z6476 u28 28),Z459,Z459⟩,⟨(R Z2028 u104 104),(R (R Z7439 u85 85) u94 94),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3248 127),(R Z4901 u124 124)⟩,⟨⟨(R Z719 u70 70),(R Z6741 u104 104),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z7658 u28 28) u118 118),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3432,Z5140⟩,⟨⟨Z1141,(R (R Z6964 u70 70) u104 104),Z1141,Z1141⟩,⟨(R Z2668 u36 36),(R Z7815 u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3670,(R (R Z5632 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6020,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7122 u94 94),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z3061 127),(R (R (R Z4225 u42 42) u84 84) u106 106)⟩,⟨⟨(R u15 Z525 15),Z6588,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z2121,(R Z7485 u85 85),Z2121,Z2121⟩,(R u63 Z3265 63),(R (R (R Z4959 u42 42) u76 76) u106 106)⟩,⟨⟨(R u79 Z746 79),(R (R Z6818 u28 28) u94 94),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7681 u28 28),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3517,Z5179⟩,⟨⟨(R Z1260 u26 26),(R (R Z6983 u70 70) u94 94),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R (R Z2778 u22 22) u38 38),Z3725,(R Z5705 u124 124)⟩⟩,⟨⟨⟨(R u79 Z335 79),Z6119,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u100 (R u98 Z1846 98) 100),(R Z7165 u118 118),(R u100 (R u98 Z1846 98) 100),(R u100 (R u98 Z1846 98) 100)⟩,(R u63 Z3137 63),Z4760⟩,⟨⟨(R Z590 u28 28),Z6660,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z2223,(R (R Z7586 u94 94) u118 118),Z2223,Z2223⟩,Z3317,(R (R (R Z5036 u42 42) u76 76) u106 106)⟩,⟨⟨(R u15 Z763 15),(R Z6838 u94 94),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 Z2509 49),(R Z7709 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3561,(R (R (R Z5261 u42 42) u84 84) u106 106)⟩,⟨⟨Z1341,(R (R Z7021 u70 70) u104 104),Z1341,Z1341⟩,Z2859,Z3765,Z5746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5752 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1381,(R Z7031 u70 70),Z1381,Z1381⟩,(R Z2883 u24 24),Z3794⟩,⟨⟨(R u79 Z346 79),(R Z6144 u104 104),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u100 (R u98 Z1860 98) 100),(R (R Z7295 u28 28) u85 85),(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,(R u127 Z3154 127),(R Z4771 u84 84)⟩,⟨⟨(R u15 Z622 15),(R Z6682 u118 118),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2240,Z7609,Z2240,Z2240⟩,Z3325,(R (R (R Z5041 u42 42) u76 76) u106 106)⟩,⟨⟨(R u15 Z768 15),(R Z6876 u118 118),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u49 Z2518 49),(R (R Z7715 u94 94) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3589,(R Z5291 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5841 u42 42) u106 106) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z7075 u85 85) u104 104),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,(R u113 Z2947 113),Z3837⟩,⟨⟨Z429,(R Z6336 u85 85),Z429,Z429⟩,⟨(R u102 (R u98 Z1955 98) 102),(R Z7415 u85 85),(R u102 (R u98 Z1955 98) 102),(R u102 (R u98 Z1955 98) 102)⟩,Z3215,(R (R Z4885 u42 42) u106 106)⟩,⟨⟨Z682,(R Z6723 u70 70),Z682,Z682⟩,⟨Z2327,(R Z7632 u118 118),Z2327,Z2327⟩,Z3394,(R (R Z5095 u42 42) u106 106)⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R (R (R Z6934 u28 28) u70 70) u85 85),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u113 Z2623 113),(R Z7774 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3642,(R (R Z5481 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5860 u124 124),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7107 u28 28) u94 94),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R (R (R Z3012 u106 106) u114 114) u124 124),Z3868⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z6508 u94 94) u104 104),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z7463 u85 85),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u127 Z3253 127),(R (R (R Z4914 u42 42) u76 76) u106 106)⟩,⟨⟨(R u15 Z727 15),(R Z6785 u85 85),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z2382 102),(R Z7666 u28 28),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3460,(R (R Z5165 u42 42) u106 106)⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R Z6970 u70 70),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2700,(R Z7826 u104 104),Z2700,Z2700⟩,Z3692,Z5659⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z6056 u28 28) u70 70),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1786 u36 36),Z7137,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z3085,(R (R Z4661 u42 42) u106 106)⟩,⟨⟨(R u79 Z555 79),(R Z6604 u104 104),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z2133 u97 97) u106 106),(R (R Z7571 u28 28) u104 104),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R u63 Z3270 63),(R Z4999 u76 76)⟩,⟨⟨(R u79 Z751 79),(R Z6825 u28 28),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7686 u28 28),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3525,Z5189⟩,⟨⟨(R u90 Z1268 90),(R (R Z6989 u70 70) u94 94),(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u63 Z2826 63),Z3741,Z5728⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5820 u42 42) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1393,(R Z7035 u70 70),Z1393,Z1393⟩,(R (R Z2906 u104 104) u118 118),Z3810⟩,⟨⟨Z366,Z6156,Z366,Z366⟩,⟨(R Z1893 u38 38),(R (R Z7336 u28 28) u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 Z3165 127),(R Z4783 u84 84)⟩,⟨⟨(R u79 Z646 79),(R Z6696 u118 118),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2249,(R Z7614 u104 104),Z2249,Z2249⟩,Z3351,(R Z5051 u76 76)⟩,⟨⟨(R u79 Z792 79),(R Z6883 u118 118),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u113 Z2531 113),(R Z7720 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3601,(R (R (R Z5295 u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5845 u42 42) u106 106) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1504,(R (R Z7080 u85 85) u118 118),Z1504,Z1504⟩,(R u113 Z2956 113),Z3845⟩,⟨⟨(R u65 Z441 65),Z6428,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z2001,(R (R Z7426 u28 28) u85 85),Z2001,Z2001⟩,(R (R Z3228 u94 94) u118 118),Z4890⟩,⟨⟨Z690,(R Z6728 u70 70),Z690,Z690⟩,⟨Z2345,(R (R Z7638 u28 28) u94 94),Z2345,Z2345⟩,Z3408,Z5123⟩,⟨⟨Z980,(R (R Z6943 u70 70) u85 85),Z980,Z980⟩,⟨(R u113 Z2635 113),Z7788,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3649,(R (R Z5491 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),(R Z5869 u124 124),(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z7113 u28 28),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,(R u63 Z3025 63),Z3881⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u106 106),(R Z6521 u94 94),(R (R (R Z507 u66 66) u76 76) u106 106),(R (R (R Z507 u66 66) u76 76) u106 106)⟩,⟨Z2083,(R (R Z7469 u85 85) u104 104),Z2083,Z2083⟩,(R u127 Z3257 127),(R Z4920 u76 76)⟩,⟨⟨(R u15 Z735 15),(R Z6806 u28 28),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z2389 102),(R (R Z7670 u28 28) u104 104),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3500,Z5171⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R (R (R Z6975 u28 28) u70 70) u104 104),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u49 Z2713 49),(R Z7831 u104 104),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3699,(R (R Z5690 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u15 Z305 15),(R Z6088 u70 70),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u100 Z1796 100),(R Z7154 u104 104),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R Z3095 u28 28),(R (R (R Z4744 u42 42) u76 76) u106 106)⟩,⟨⟨Z574,(R Z6631 u104 104),Z574,Z574⟩,⟨Z2191,(R (R Z7576 u28 28) u118 118),Z2191,Z2191⟩,(R u63 Z3274 63),(R Z5009 u76 76)⟩,⟨⟨(R u79 Z755 79),(R Z6830 u94 94),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2478,(R Z7700 u94 94),Z2478,Z2478⟩,Z3542,(R (R (R Z5215 u42 42) u84 84) u106 106)⟩,⟨⟨(R u90 (R u82 Z1322 82) 90),(R (R Z7009 u70 70) u104 104),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,(R u127 Z2841 127),Z3758,(R (R Z5733 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z5824,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1452,(R Z7057 u94 94),Z1452,Z1452⟩,(R u49 Z2921 49),Z3816⟩,⟨⟨(R u88 Z385 88),(R Z6234 u85 85),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u102 Z1900 102),(R Z7344 u94 94),(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z3190,Z4848⟩,⟨⟨(R u79 Z657 79),Z6707,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z2273 100),Z7624,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3357,(R Z5055 u76 76)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6890 u70 70) u94 94),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 Z2543 49),(R (R Z7725 u94 94) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3613,(R (R Z5308 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5849 u42 42) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1526 u22 22) u26 26),Z7098,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,Z2966,Z3854⟩,⟨⟨(R u65 Z450 65),(R (R Z6466 u28 28) u104 104),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z2024 u104 104),(R (R Z7431 u28 28) u85 85),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u63 Z3241 63),Z4898⟩,⟨⟨Z704,Z6735,Z704,Z704⟩,⟨Z2352,(R (R Z7642 u28 28) u94 94),Z2352,Z2352⟩,Z3417,Z5135⟩,⟨⟨(R Z1046 u22 22),(R (R Z6960 u70 70) u94 94),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2656,(R Z7798 u104 104),Z2656,Z2656⟩,Z3665,(R Z5596 u124 124)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z6000,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1649 88),(R Z7117 u28 28),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u63 Z3037 63),(R Z4123 u84 84)⟩,⟨⟨(R u15 Z518 15),(R Z6532 u94 94),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z2104 u42 42),(R Z7479 u85 85),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3261 127),(R (R Z4933 u76 76) u84 84)⟩,⟨⟨(R u79 Z743 79),Z6814,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2401,(R (R Z7676 u28 28) u118 118),Z2401,Z2401⟩,Z3508,(R (R Z5175 u42 42) u106 106)⟩,⟨⟨Z1248,(R (R Z6979 u28 28) u70 70),Z1248,Z1248⟩,⟨(R Z2775 u22 22),(R Z7848 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3716,Z5701⟩⟩,⟨⟨⟨(R u79 Z328 79),Z6106,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1808,(R Z7161 u118 118),Z1808,Z1808⟩,(R u63 Z3126 63),(R Z4751 u84 84)⟩,⟨⟨(R Z586 u28 28),(R (R Z6647 u104 104) u118 118),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z2214,(R Z7583 u94 94),Z2214,Z2214⟩,(R u127 Z3298 127),(R Z5032 u76 76)⟩,⟨⟨(R u15 Z760 15),(R Z6835 u94 94),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2503,(R Z7704 u94 94),Z2503,Z2503⟩,Z3557,(R Z5254 u84 84)⟩,⟨⟨(R u90 (R u82 Z1329 82) 90),(R Z7015 u70 70),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,(R u127 Z2850 127),Z3762,(R (R Z5737 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z5837 u124 124),Z88,Z88⟩,⟨Z1464,(R (R Z7070 u28 28) u85 85),Z1464,Z1464⟩,Z2935,Z3829⟩,⟨⟨(R u1 Z414 1),(R Z6286 u118 118),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u102 Z1907 102),Z7365,(R u102 Z1907 102),(R u102 Z1907 102)⟩,Z3197,(R (R Z4876 u42 42) u106 106)⟩,⟨⟨Z669,(R Z6718 u70 70),Z669,Z669⟩,⟨Z2301,(R Z7628 u118 118),Z2301,Z2301⟩,Z3376,(R Z5065 u84 84)⟩,⟨⟨Z922,(R (R Z6899 u70 70) u118 118),Z922,Z922⟩,⟨(R u49 Z2598 49),(R Z7729 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3617,Z5450⟩⟩,⟨⟨⟨Z146,Z5853,Z146,Z146⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7103,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R (R Z2989 u26 26) u42 42),Z3862⟩,⟨⟨Z460,(R Z6480 u28 28),Z460,Z460⟩,⟨Z2038,(R (R Z7440 u85 85) u94 94),Z2038,Z2038⟩,(R u127 Z3249 127),(R (R Z4904 u76 76) u84 84)⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z6745,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z7659 u28 28),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,Z3434,(R (R Z5141 u42 42) u106 106)⟩,⟨⟨(R Z1153 u24 24),(R Z6966 u70 70),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2670 u36 36),(R Z7817 u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3686,(R (R Z5635 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z6023 u118 118),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7123 u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z3062 127),(R (R (R Z4227 u42 42) u84 84) u106 106)⟩,⟨⟨(R u15 Z530 15),Z6592,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z2122,(R Z7487 u85 85),Z2122,Z2122⟩,(R u63 Z3266 63),(R (R Z4964 u76 76) u124 124)⟩,⟨⟨(R u79 Z747 79),(R Z6820 u28 28),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7682 u28 28),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3519,Z5183⟩,⟨⟨(R u90 Z1262 90),(R (R Z6984 u70 70) u94 94),(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R (R Z2779 u22 22) u38 38),Z3727,Z5706⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z6126 u94 94),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u100 (R u98 Z1847 98) 100),(R Z7168 u118 118),(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,(R u63 Z3140 63),(R (R Z4761 u42 42) u106 106)⟩,⟨⟨(R Z591 u28 28),Z6672,(R Z591 u28 28),(R Z591 u28 28)⟩,⟨Z2229,(R Z7587 u94 94),Z2229,Z2229⟩,Z3318,(R (R (R Z5037 u42 42) u76 76) u106 106)⟩,⟨⟨(R u15 Z764 15),(R Z6861 u118 118),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 Z2510 49),(R (R Z7710 u94 94) u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3572,(R Z5264 u84 84)⟩,⟨⟨(R Z1364 u28 28),(R Z7022 u70 70),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2860,Z3769,Z5747⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18513 ok18513)
