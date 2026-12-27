import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s31980 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359023) (lf 990900777458040902) (lf 57349)) (node (lf 1581217) (lf 98965710602256) (lf 1581217) (lf 1581217)) (node (lf 129207314800843) (lf 1008905280899776564) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642341) (lf 891789699818504204) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476885643) (lf 3342675) (lf 11476885643) (lf 11476885643)) (node (lf 102816619585683) (lf 117658213859356) (lf 102816619585683) (lf 102816619585683)) (node (lf 1089990970954113218) (lf 1008916274136907848) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8855513644349823500462) (lf 909824986230177828) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013723795) (lf 3473785) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648939) (lf 123157382692916) (lf 103916399648939) (lf 103916399648939)) (node (lf 12691900407449987481672) (lf 11946156082) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 113643749955258445950943320) (lf 11945836594) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 33537050976269) (lf 1008913530592428078) (lf 33537050976269) (lf 33537050976269)) (node (lf 97926681115943860034904130) (lf 136354475212896) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 794719) (lf 1062957271447273480) (lf 794719) (lf 794719)) (node (lf 8658067569) (lf 107764756545596) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1204363) (lf 3326265) (lf 120960372670546) (lf 1204363)) (node (lf 1892535) (lf 6862999522521609830416) (lf 1892535) (lf 1892535)) (node (lf 51132458639373) (lf 864793388674187322) (lf 51132458639373) (lf 51132458639373)) (node (lf 7181262891) (lf 801722100888141844) (lf 7181262891) (lf 7181262891))) (node (node (lf 112709673787525) (lf 3490139) (lf 112709673787525) (lf 112709673787525)) (node (lf 29140480991253) (lf 7379562406379015110684) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327672078421) (lf 1080976068271833164) (lf 64327672078421) (lf 64327672078421)) (node (lf 8255332403) (lf 990895278289027108) (lf 8255332403) (lf 8255332403))) (node (node (lf 12147925139) (lf 3473791) (lf 12147925139) (lf 12147925139)) (node (lf 35738222026781) (lf 123157785346106) (lf 35738222026781) (lf 35738222026781)) (node (lf 104576584825608357357895706) (lf 852031) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 115460666966066) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914654638229) (lf 918841538850160698) (lf 103914654638229) (lf 103914654638229)) (node (lf 98531217785703672605851654) (lf 9150593962542034059310) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1153045214564942040) (lf 15838576648) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162371) (lf 12617416764) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 8707836095766389784658) (lf 13221601413)) (node (lf 1433647) (lf 9150449830861283524624) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464516) (lf 900825486912454720) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 110016824881924623630630988) (lf 103364025614356) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5301985295) (lf 3195235) (lf 5301985295) (lf 5301985295)) (node (lf 103915996995733) (lf 981870486714220572) (lf 103915996995733) (lf 103915996995733)) (node (lf 103367511432038939215151126) (lf 981902372551442516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 112434676557187077582389332) (lf 14093533220) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429642899) (lf 963877533110681628) (lf 14429642899) (lf 14429642899)) (node (lf 864795044787683484) (lf 13422461000) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 68725987057755) (lf 882786895388639240) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366077) (lf 972880879511109688) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270359) (lf 112163272949836) (lf 270359) (lf 270359)) (node (lf 57729259987013) (lf 8043645206227906461748) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925351) (lf 7453151215494289850380) (lf 1925351) (lf 1925351)) (node (lf 3293453) (lf 13154189380) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740205138888510980100) (lf 3244363) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16174669969) (lf 8265105194513416765456) (lf 16174669969) (lf 16174669969)) (node (lf 1071978770998051014) (lf 8265123235300205346880) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211047) (lf 120956211920916) (lf 7584211047) (lf 7584211047))) (node (node (lf 1224996691971784716) (lf 3285391) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1107989974220161174) (lf 11677630510) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798001593970114710) (lf 1008926171620704346) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130743) (lf 129750157590564) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959644179) (lf 13826023502) (lf 3959644179) (lf 3959644179)) (node (lf 11806492703664705601568) (lf 13825441870) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 68725718556701) (lf 972875381952888840) (lf 68725718556701) (lf 68725718556701)) (node (lf 909407) (lf 111058459639864) (lf 909407) (lf 909407))) (node (node (lf 1826971) (lf 136352529055828) (lf 1826971) (lf 1826971)) (node (lf 118760746303684) (lf 8265060178308352278580) (lf 118760746303684) (lf 118760746303684)) (node (lf 7852564517) (lf 97865930522636) (lf 7852564517) (lf 7852564517)) (node (lf 3473693) (lf 107759925002308) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 548869) (lf 3506479) (lf 120959835799626) (lf 548869)) (node (lf 303139) (lf 109960827043856) (lf 303139) (lf 303139)) (node (lf 8043708269824413548682) (lf 8265006136212335362102) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13282160193960349040712) (lf 118756651761676) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1155085) (lf 3359063) (lf 1155085) (lf 1155085)) (node (lf 837769598330101906) (lf 136349911810076) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 8929206034056095482002) (lf 8265105225299742343240) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1657386792662171752) (lf 97864319909924) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161436819) (lf 3219847) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393259) (lf 105565330604086) (lf 138001394393259) (lf 138001394393259)) (node (lf 136903762043081) (lf 12617244732) (lf 136903762043081) (lf 136903762043081)) (node (lf 113643749955258445145505848) (lf 107764085456946) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85837127537679366701088780) (lf 918833285130780707) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 125907840344261) (lf 16644014200) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843423) (lf 945864778902454280) (lf 1843423) (lf 1843423)) (node (lf 8658034785) (lf 882808888842813500) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1089541) (lf 3506491) (lf 120960775323736) (lf 1089541)) (node (lf 32438747488267) (lf 8264952072126085890064) (lf 32438747488267) (lf 32438747488267)) (node (lf 12249052438445024641036) (lf 7896107285733515526202) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15906726059) (lf 945837291111481364) (lf 15906726059) (lf 15906726059))) (node (node (lf 7526974222789667537028) (lf 3277149) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 33538930286613) (lf 7527172387765978988572) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327403610133) (lf 981896877275037772) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846315731) (lf 945863679390810148) (lf 16846315731) (lf 16846315731))) (node (node (lf 12147925125) (lf 9664225296) (lf 12147925125) (lf 12147925125)) (node (lf 68723570860061) (lf 109964048269376) (lf 68723570860061) (lf 68723570860061)) (node (lf 138003542139083) (lf 15838576703) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250171) (lf 129754318340146) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719763613) (lf 1008913531397734458) (lf 121508719763613) (lf 121508719763613)) (node (lf 127007486189767) (lf 819754093865517108) (lf 127007486189767) (lf 127007486189767)) (node (lf 1153045214564909216) (lf 115455700910088) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227907) (lf 972880881390387260) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1006706695) (lf 3260741) (lf 990907374527807570) (lf 1006706695)) (node (lf 11142328850567594852366) (lf 8265042144118633463824) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854107422429315212) (lf 918839885421969472) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429788191944845590604) (lf 107762072190996) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13892722831) (lf 3178857) (lf 13892722831) (lf 13892722831)) (node (lf 12148162708) (lf 8265123215508996046876) (lf 12148162708) (lf 12148162708)) (node (lf 135804250415315) (lf 1008926169741606996) (lf 135804250415315) (lf 135804250415315)) (node (lf 112434676543674628493180980) (lf 15838576676) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14563860629) (lf 11677319203) (lf 14563860629) (lf 14563860629)) (node (lf 105565801316508) (lf 131954818023496) (lf 105565801316508) (lf 105565801316508)) (node (lf 51133398294557) (lf 1062930883167813640) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419772) (lf 103361878130744) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 221199) (lf 1080976073842098252) (lf 221199) (lf 221199)) (node (lf 57729259986953) (lf 7527172400960118521908) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925315) (lf 666609717644263436) (lf 1925315) (lf 1925315)) (node (lf 3440913) (lf 8117513256112264724548) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1138699) (lf 3391821) (lf 1138699) (lf 1138699)) (node (lf 16174817425) (lf 9150593946049359642640) (lf 16174817425) (lf 16174817425)) (node (lf 8781650092016033906830) (lf 1080969472007602240) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927759) (lf 7969939277134040809492) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715085) (lf 3482023) (lf 10805715085) (lf 10805715085)) (node (lf 66524816023605) (lf 131953073193006) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526426882133) (lf 1117024657305698416) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781943) (lf 891806192492920874) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361547) (lf 15033983072) (lf 10537361547) (lf 10537361547)) (node (lf 1153027620231151776) (lf 16107044948) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 105181121531399715726917660) (lf 7785086984) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2105583) (lf 852024) (lf 2105583) (lf 2105583))) (node (node (lf 8191210140627507527822) (lf 1080981571400237142) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033081294923) (lf 8265069185507607035956) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892455) (lf 76972793724940) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 118760544075846) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227955) (lf 8117513259410799607882) (lf 77978150488493595035746308)) (node (lf 1315106070263537698) (lf 119856431841296) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1679437) (lf 963870381587464246) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 9396191244) (lf 1925227) (lf 1925227))) (node (node (lf 42333143965709) (lf 3490135) (lf 42333143965709) (lf 42333143965709)) (node (lf 1089973376620322962) (lf 7084360458003596869660) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 48933972369429) (lf 9150566955237920948296) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175194349) (lf 458788) (lf 16175194349) (lf 16175194349))) (node (node (lf 46732801187861) (lf 3441021) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001260044443) (lf 131953610063926) (lf 138001260044443) (lf 138001260044443)) (node (lf 16711950553) (lf 13288333382) (lf 16711950553) (lf 16711950553)) (node (lf 16712122584) (lf 7969885250431186681906) (lf 16712122584) (lf 16712122584))) (node (node (lf 85837127663781805736230924) (lf 1008913530995081268) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1026932878649893058) (lf 810743598760230958) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1843297) (lf 108859436351496) (lf 1843297) (lf 1843297)) (node (lf 8657838145) (lf 891816088097570876) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630585349) (lf 3326269) (lf 14764802140) (lf 4630585349)) (node (lf 10994736881380117200906) (lf 9150404794865009737744) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 112713566560397) (lf 918836586887086138) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846250155) (lf 81371645378580) (lf 16846250155) (lf 16846250155))) (node (node (lf 918820095555379332) (lf 3375457) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 64325255864341) (lf 8265042150715703230492) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 963883575726997582) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867123) (lf 909835981346619428) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5838659603) (lf 10469269532) (lf 5838659603) (lf 5838659603)) (node (lf 68723570810909) (lf 117660629778496) (lf 68723570810909) (lf 68723570810909)) (node (lf 9224371956933029675210) (lf 950367) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084829) (lf 8117540267814424346674) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 121508719730829) (lf 109964249694280) (lf 121508719730829) (lf 121508719730829)) (node (lf 118211393151111) (lf 7379535397975390371892) (lf 118211393151111) (lf 118211393151111)) (node (lf 876647) (lf 118755041148936) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 108864805060676) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3211591) (lf 118755041280088) (lf 13355835527)) (node (lf 1958063) (lf 918813497142902800) (lf 1958063) (lf 1958063)) (node (lf 43435743043599) (lf 963875879145603136) (lf 43435743043599) (lf 43435743043599)) (node (lf 1080994218402152652) (lf 8707745989688981749780) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 13892706439) (lf 3309929) (lf 13892706439) (lf 13892706439)) (node (lf 65424767508531) (lf 1116978477817331740) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804250415255) (lf 1117015860944044116) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147495) (lf 990910671452045348) (lf 8121147495) (lf 8121147495))) (node (node (lf 118757994446996) (lf 13087703092) (lf 118757994446996) (lf 118757994446996)) (node (lf 516143) (lf 119860458373196) (lf 516143) (lf 516143)) (node (lf 53332555767885) (lf 108856349065224) (lf 53332555767885) (lf 53332555767885)) (node (lf 114852675792886373586534460) (lf 990899676335603768) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 86441664369572614215221262) (lf 981897981551394894) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57730333745161) (lf 8043681235024925491252) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315726437) (lf 76969572335628) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 8117540277710028996676) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2885804043) (lf 3457359) (lf 2885804043) (lf 2885804043)) (node (lf 92484965266054652776169490) (lf 98966515908636) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102158438020456222141603906) (lf 8043699260418551283784) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194343) (lf 8117540251321749930004) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422724115) (lf 3195253) (lf 3422724115) (lf 3422724115)) (node (lf 1405189058732695604) (lf 102266661453876) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 53332287332425) (lf 9396019212) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528440393833) (lf 115460130095146) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698111123) (lf 16644595832) (lf 14698111123) (lf 14698111123)) (node (lf 614467) (lf 131955757547606) (lf 614467) (lf 614467)) (node (lf 121510733389981) (lf 990895278289027080) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056383) (lf 115456506216504) (lf 2056383) (lf 2056383))) (node (node (lf 4362346513) (lf 1080983770423492698) (lf 4362346513) (lf 4362346513)) (node (lf 99740291179273090748661770) (lf 981883680853753908) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911047) (lf 846753702739410956) (lf 16040911047) (lf 16040911047)) (node (lf 3227941) (lf 13288505414) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 990902976481296458) (lf 1597573)) (node (lf 1499311) (lf 9664692240) (lf 1499311) (lf 1499311)) (node (lf 59929625469003) (lf 9150593966940080570422) (lf 59929625469003) (lf 59929625469003)) (node (lf 7315742763) (lf 972854493111320588) (lf 7315742763) (lf 7315742763))) (node (node (lf 86321394720907) (lf 3293529) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325255864371) (lf 7896017197248293535772) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135158341) (lf 927853679062138956) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986913395) (lf 129749620293668) (lf 7986913395) (lf 7986913395))) (node (node (lf 10182981059645083369476) (lf 3359103) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9224227824150619963546) (lf 109963645616186) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398278219) (lf 14496235583) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615731) (lf 111062620389426) (lf 8389615731) (lf 8389615731))) (node (node (lf 103914386186381) (lf 963877534855512118) (lf 103914386186381) (lf 103914386186381)) (node (lf 1026932878448541828) (lf 864786794288775214) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 12987084341976450695200) (lf 14093533192) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17248952545) (lf 118759872987196) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2483200005) (lf 3440961) (lf 950376) (lf 2483200005)) (node (lf 128655344124075) (lf 864770298930003984) (lf 128655344124075) (lf 128655344124075)) (node (lf 130306960629957) (lf 7896107289032050409536) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930667) (lf 801722105317441556) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3154255887) (lf 3490145) (lf 3154255887) (lf 3154255887)) (node (lf 64324987297813) (lf 8043699236229295472668) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 8855419053356566134862) (lf 1761367) (lf 1761367)) (node (lf 68727597867061) (lf 1062958370958917668) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237127) (lf 878301993364799516) (lf 1237127) (lf 1237127)) (node (lf 106115557187765) (lf 136352327729216) (lf 106115557187765) (lf 106115557187765)) (node (lf 9224371956382669815962) (lf 9395339272) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926889558125) (lf 891816085010481208) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8117414157133615939724) (lf 1080973874818842696) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8486466154191170060422) (lf 7379562419573154644020) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892581) (lf 129749620686856) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 909834884653596740) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40133315338247) (lf 3375433) (lf 1062970466124005468) (lf 40133315338247)) (node (lf 131403384971407) (lf 981863889644453904) (lf 131403384971407) (lf 131403384971407)) (node (lf 12322920488879339913230) (lf 105561438453824) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 130307833233612) (lf 909808495569223700) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 9346855575561) (lf 3244397) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282388631) (lf 105564793733166) (lf 12282388631) (lf 12282388631)) (node (lf 9076798002144061571270) (lf 1008923972597448790) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 1062970465587003428) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 12885450816) (lf 1269787) (lf 1269787)) (node (lf 1564847) (lf 13691224140) (lf 1564847) (lf 1564847)) (node (lf 53332555702301) (lf 7784923144) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056863) (lf 13288128568) (lf 1056863) (lf 1056863))) (node (node (lf 1564833) (lf 117660831105108) (lf 1564833) (lf 1564833)) (node (lf 119310502125765) (lf 7600977391653600460852) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852630117) (lf 76973598867468) (lf 7852630117) (lf 7852630117)) (node (lf 3326229) (lf 990899677141106756) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11476770955) (lf 3195219) (lf 11476770955) (lf 11476770955)) (node (lf 100617462112403) (lf 109961632350236) (lf 100617462112403) (lf 100617462112403)) (node (lf 102158438020456222074355730) (lf 918844283468480584) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040943791) (lf 93462246801444) (lf 16040943791) (lf 16040943791))) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (node (lf 32439015923739) (lf 113261777895476) (lf 32439015923739) (lf 32439015923739)) (node (lf 103972048137830297584173128) (lf 1564708) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 66528306077785) (lf 129753781469226) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8043618171440365453450) (lf 918841538044854318) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663171) (lf 131956025983066) (lf 1663171) (lf 1663171)) (node (lf 123160135155868) (lf 13153894408) (lf 123160135155868) (lf 123160135155868)) (node (lf 1958079) (lf 129749620686904) (lf 1958079) (lf 1958079))) (node (node (lf 10805813393) (lf 123158389555296) (lf 10805813393) (lf 10805813393)) (node (lf 129206509478091) (lf 8043744285419708792884) (lf 129206509478091) (lf 129206509478091)) (node (lf 1892551) (lf 7969876222341210996748) (lf 1892551) (lf 1892551)) (node (lf 3162411) (lf 972886378143219782) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 90117) (lf 3408175) (lf 108859436630086) (lf 90117)) (node (lf 1843361) (lf 100065222246416) (lf 1843361) (lf 1843361)) (node (lf 120410416439435) (lf 1080962874937835572) (lf 120410416439435) (lf 120410416439435)) (node (lf 66527500738633) (lf 111060070252556) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13624369291) (lf 3375445) (lf 13624369291) (lf 13624369291)) (node (lf 133603213631667) (lf 119857237147676) (lf 133603213631667) (lf 133603213631667)) (node (lf 981902380672499858) (lf 1117002666804412488) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1974385) (lf 11945787428) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 3506553) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648923) (lf 131953475846196) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709622509769) (lf 516152) (lf 123709622509769) (lf 123709622509769)) (node (lf 113643749955258445950943288) (lf 990889780730855474) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51129237020685) (lf 1080971124630487086) (lf 51129237020685) (lf 51129237020685)) (node (lf 97926681079912863791333380) (lf 15033401440) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778331) (lf 107759924707336) (lf 778331) (lf 778331)) (node (lf 8658067553) (lf 7969876248729490063420) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1597579) (lf 3359035) (lf 14093713490) (lf 1597579)) (node (lf 1892487) (lf 7084360451406527102992) (lf 1892487) (lf 1892487)) (node (lf 59928551661581) (lf 8043645209526441345082) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 846758097832935444) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479126669) (lf 3539291) (lf 112710479126669) (lf 112710479126669)) (node (lf 64324987412517) (lf 864776895999770652) (lf 64324987412517) (lf 64324987412517)) (node (lf 51133264076821) (lf 1117004865827668044) (lf 51133264076821) (lf 51133264076821)) (node (lf 7718199347) (lf 103361072824356) (lf 7718199347) (lf 7718199347))) (node (node (lf 99516339626131) (lf 3506559) (lf 99516339626131) (lf 99516339626131)) (node (lf 68723839311931) (lf 131953878499386) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733439179) (lf 1564776) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 118759201898546) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506840682645) (lf 927848738104918074) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217821732469624815622) (lf 1116988373421981742) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1013431976714764448) (lf 950280) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3187075) (lf 945859283626115132) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3178821) (lf 972892976018292818) (lf 13221666949)) (node (lf 1360121175480811534) (lf 864770301614358544) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 990904631520952460) (lf 918839882737614912) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13429788193594314408036) (lf 7748479269057321205780) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731956875) (lf 3228003) (lf 9731956875) (lf 9731956875)) (node (lf 103366241173652) (lf 1008892084881096732) (lf 103366241173652) (lf 103366241173652)) (node (lf 103367511432038939215052822) (lf 1008923970718318676) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 112434676557187077582389300) (lf 14496235556) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12282159239) (lf 1008913529384468508) (lf 12282159239) (lf 12282159239)) (node (lf 105565801365684) (lf 117661166649416) (lf 105565801365684) (lf 105565801365684)) (node (lf 53332555816989) (lf 909808493555515400) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329235005) (lf 990895278289027128) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270351) (lf 963882483530252364) (lf 270351) (lf 270351)) (node (lf 40136939708425) (lf 8265006135112823734324) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990887) (lf 81373255860236) (lf 1990887) (lf 1990887)) (node (lf 3326221) (lf 129755526299716) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1188989884648439812) (lf 3260747) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1581201) (lf 9150548910053085855760) (lf 1581201) (lf 1581201)) (node (lf 999912930287337614) (lf 981890280205271104) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584211023) (lf 9932963860) (lf 7584211023) (lf 7584211023))) (node (node (lf 1224996691971784712) (lf 3375473) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 35737953558581) (lf 117659421818926) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777753) (lf 1117012562677792858) (lf 1777753) (lf 1777753)) (node (lf 16577880279) (lf 11408965674) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107389979) (lf 1597524) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705568800) (lf 14362001492) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68725718491165) (lf 97863514603528) (lf 68725718491165) (lf 68725718491165)) (node (lf 115457138689183988937637950) (lf 14093533240) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1237135) (lf 13087244372) (lf 1237135) (lf 1237135)) (node (lf 14497161414) (lf 918833288352202804) (lf 14497161414) (lf 14497161414)) (node (lf 6778560549) (lf 846753699786588172) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 1062957271984472132) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 90119) (lf 3522863) (lf 13556842570) (lf 90119)) (node (lf 352291) (lf 113259361976336) (lf 352291) (lf 352291)) (node (lf 8634004080183119200394) (lf 864791192335286326) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282196222757368004680) (lf 120955675049996) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 15944059559947) (lf 3408215) (lf 15944059559947) (lf 15944059559947)) (node (lf 1089973376620331187) (lf 10469998620) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 51133264076883) (lf 9150548940839411433544) (lf 51133264076883) (lf 51133264076883)) (node (lf 1657395039200723052) (lf 103358120001572) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1220629) (lf 3375485) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 109963377180726) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564384969) (lf 13153894463) (lf 14564384969) (lf 14564384969)) (node (lf 113643749955257345633878072) (lf 8707746006181656166450) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85837127663781805736280084) (lf 918833285130903604) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 112713432342661) (lf 6862999539014284247086) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827035) (lf 972886377069330440) (lf 1827035) (lf 1827035)) (node (lf 8658034753) (lf 108864268189756) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 872488965) (lf 3522875) (lf 14496366680) (lf 872488965)) (node (lf 10994520702000933650442) (lf 810727106085814288) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12249124504285601103884) (lf 9150485882748046737466) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040943819) (lf 990873288056274964) (lf 16040943819) (lf 16040943819))) (node (node (lf 918813498284261508) (lf 3293533) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325524332597) (lf 900805693018800156) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327672045637) (lf 9150593979034708475980) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315699) (lf 990899676335603748) (lf 16846315699) (lf 16846315699))) (node (node (lf 99516339626117) (lf 13087408144) (lf 99516339626117) (lf 99516339626117)) (node (lf 35738221977629) (lf 112163071557696) (lf 35738221977629) (lf 35738221977629)) (node (lf 121510733373595) (lf 15838576735) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846119099) (lf 11946328114) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386137229) (lf 1080971125435793466) (lf 103914386137229) (lf 103914386137229)) (node (lf 113812943986823) (lf 8264961099116549947444) (lf 113812943986823) (lf 113812943986823)) (node (lf 843877) (lf 115456506216456) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 990895279094595644) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543577607) (lf 3293509) (lf 1062964968565866578) (lf 1543577607)) (node (lf 1433771) (lf 9150485859658302554128) (lf 1433771) (lf 1433771)) (node (lf 1062970472097415308) (lf 927847081992372288) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13429788193594314358860) (lf 7748515297854340235284) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 11745222795) (lf 3211625) (lf 11745222795) (lf 11745222795)) (node (lf 103366241173652) (lf 981870488995971100) (lf 103366241173652) (lf 103366241173652)) (node (lf 119311441748119) (lf 1080983764853276756) (lf 119311441748119) (lf 119311441748119)) (node (lf 112434676557187076642734132) (lf 950308) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14563942549) (lf 11677491246) (lf 14563942549) (lf 14563942549)) (node (lf 532543) (lf 136352864600136) (lf 532543) (lf 532543)) (node (lf 68725718605901) (lf 81371645247496) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672658288700) (lf 13153894456) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 188431) (lf 112163273277516) (lf 188431) (lf 188431)) (node (lf 57730333745221) (lf 7600959377255090946100) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990851) (lf 8707529812508821061644) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 945863680867319876) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1812045835) (lf 3490125) (lf 1812045835) (lf 1812045835)) (node (lf 131954281660560) (lf 1008885489690476560) (lf 131954281660560) (lf 131954281660560)) (node (lf 1728595) (lf 1116998269026631744) (lf 1728595) (lf 1728595)) (node (lf 7449927727) (lf 8117513229723985657876) (lf 7449927727) (lf 7449927727))) (node (node (lf 87970662170764) (lf 3506545) (lf 87970662170764) (lf 87970662170764)) (node (lf 1405158271937331252) (lf 136351119769646) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 53332287348809) (lf 1564680) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577650871) (lf 111062083518506) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550643867) (lf 16107044899) (lf 12550643867) (lf 12550643867)) (node (lf 1597507) (lf 16643981396) (lf 1597507) (lf 1597507)) (node (lf 105181121517887267174711324) (lf 882808885621522440) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2105535) (lf 15838576696) (lf 2105535) (lf 2105535))) (node (node (lf 2214830097) (lf 1117010368419266646) (lf 2214830097) (lf 2214830097)) (node (lf 58829979639883) (lf 8855364995867386429492) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449944167) (lf 76973599031308) (lf 7449944167) (lf 7449944167)) (node (lf 3522847) (lf 120959567364166) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1106053) (lf 3309875) (lf 945866979402203210) (lf 1106053)) (node (lf 1315106069256880132) (lf 123154966773776) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 51132458688581) (lf 1008906378532257846) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449976939) (lf 8117513225325939146764) (lf 7449976939) (lf 7449976939))) (node (node (lf 81000833945388945089052676) (lf 3178841) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1482805) (lf 7379508363183486566428) (lf 1482805) (lf 1482805)) (node (lf 51132995625029) (lf 9150593976835685220424) (lf 51132995625029) (lf 51132995625029)) (node (lf 17248952557) (lf 118753161838628) (lf 17248952557) (lf 17248952557))) (node (node (lf 10182836931262867980292) (lf 3473789) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7010609527555859234970) (lf 136351656640566) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16711885001) (lf 14966898758) (lf 16711885001) (lf 16711885001)) (node (lf 140754200477912) (lf 8117459203021131530290) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 86322065875085) (lf 918841538581725238) (lf 86322065875085) (lf 86322065875085)) (node (lf 918844288368394372) (lf 7379562416274619760686) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 12987084341976450695256) (lf 13556596744) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 17249018097) (lf 111063291478076) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 129757136912476) (lf 1409392645)) (node (lf 102816082649227) (lf 7084387473004291375120) (lf 102816082649227) (lf 102816082649227)) (node (lf 130306960629963) (lf 7527172407557188288576) (lf 130306960629963) (lf 130306960629963)) (node (lf 15772246187) (lf 93468420816916) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 3408225) (lf 1171471) (lf 1171471)) (node (lf 33538661720085) (lf 9150485866255372320796) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762089264516544363790356) (lf 981897974504915022) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528306159701) (lf 13288128548) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5838659591) (lf 10469531676) (lf 5838659591) (lf 5838659591)) (node (lf 11658900736126696767540) (lf 119859653066816) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 8191345281055680184474) (lf 666609712007053320) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084797) (lf 972875383026942002) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 6936696433977169445004) (lf 963880284506996808) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8486466157489772093634) (lf 7527109350565335220276) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 942183) (lf 120953259130888) (lf 942183) (lf 942183)) (node (lf 3178761) (lf 7969885260326791331908) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1237127) (lf 3227975) (lf 1062968267100749912) (lf 1237127)) (node (lf 16040452239) (lf 8043708236831480463376) (lf 16040452239) (lf 16040452239)) (node (lf 61028197556239) (lf 981890277923520576) (lf 61028197556239) (lf 61028197556239)) (node (lf 131957302051044) (lf 882786898610257940) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13892968591) (lf 3342697) (lf 13892968591) (lf 13892968591)) (node (lf 11437512784544570728498) (lf 98967723868206) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 135804116164807) (lf 123153624596564) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147479) (lf 118754235842596) (lf 8121147479) (lf 8121147479))) (node (node (lf 14496743572) (lf 13087719478) (lf 14496743572) (lf 14496743572)) (node (lf 1581247) (lf 123158993305676) (lf 1581247) (lf 1581247)) (node (lf 68725987057749) (lf 294920) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056891) (lf 107759119401016) (lf 1056891) (lf 1056891))) (node (node (lf 1319067) (lf 1008919579315667022) (lf 1319067) (lf 1319067)) (node (lf 12101460469257547055112) (lf 8265042163909842763828) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7852597349) (lf 882782497342259212) (lf 7852597349) (lf 7852597349)) (node (lf 3195157) (lf 972885278631592004) (lf 3195157) (lf 3195157)))) (node (node (node (lf 5033517067) (lf 3490127) (lf 5033517067) (lf 5033517067)) (node (lf 92487031301390908245950482) (lf 100066027552796) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102157552558725185994768402) (lf 8265060189303468556360) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194319) (lf 972858891157831700) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570207763) (lf 3277173) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 105565196386356) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 9932627988) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440393785) (lf 118758665027626) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12550627467) (lf 1015843) (lf 12550627467) (lf 12550627467)) (node (lf 680003) (lf 136353804124246) (lf 680003) (lf 680003)) (node (lf 123709890863261) (lf 103361072824328) (lf 123709890863261) (lf 123709890863261)) (node (lf 2023663) (lf 990910671452045368) (lf 2023663) (lf 2023663))) (node (node (lf 6509830161) (lf 119859854671962) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233316286277107722) (lf 1008905279020630068) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1958119) (lf 846753703544717324) (lf 1958119) (lf 1958119)) (node (lf 3260709) (lf 7969939304621831503942) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 111058459885642) (lf 1138823)) (node (lf 1433735) (lf 6641611572038928285712) (lf 1433735) (lf 1433735)) (node (lf 51132458688525) (lf 1116992771468492854) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449960523) (lf 990868891620835340) (lf 7449960523) (lf 7449960523))) (node (node (lf 112709673787531) (lf 3359067) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538661834789) (lf 810733703155580956) (lf 33538661834789) (lf 33538661834789)) (node (lf 46734814781461) (lf 963882476215369804) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255348851) (lf 7785087012) (lf 8255348851) (lf 8255348851))) (node (node (lf 83418980840616371454885892) (lf 3383707) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9224227823600260169882) (lf 112162668904506) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 50033349713947) (lf 14496292952) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615723) (lf 7969903264829696196658) (lf 8389615723) (lf 8389615723))) (node (node (lf 121506572230797) (lf 981891933365026870) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630279) (lf 7527172397661583638574) (lf 1630279) (lf 1630279)) (node (lf 12987084341976450662432) (lf 14496235528) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 17248952513) (lf 120958896275516) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630683653) (lf 3473729) (lf 15838642284) (lf 4630683653)) (node (lf 128654538793098) (lf 7896071233846752313360) (lf 128654538793098) (lf 128654538793098)) (node (lf 121509793800333) (lf 8043681241621995257920) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722712141) (lf 882786895388934164) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5301739535) (lf 3514795) (lf 5301739535) (lf 5301739535)) (node (lf 93091568025198314593337380) (lf 8265060165114212745244) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426781003847) (lf 8855446074954330406990) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528306045013) (lf 108859436351524) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1499287) (lf 900827138327379996) (lf 1499287) (lf 1499287)) (node (lf 106115557187741) (lf 12885917760) (lf 106115557187741) (lf 106115557187741)) (node (lf 1810525) (lf 76973598670856) (lf 1810525) (lf 1810525)) (node (lf 70926889558109) (lf 909830483788398648) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 8117414155484147122316) (lf 1117002671837872200) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8486466157489704943750) (lf 7527136372163099492404) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925349) (lf 7785480200) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 115461874925636) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40133315338245) (lf 3424585) (lf 129750157590632) (lf 40133315338245)) (node (lf 1581231) (lf 1008885487811330064) (lf 1581231) (lf 1581231)) (node (lf 131405532717255) (lf 8265105220901695832128) (lf 131405532717255) (lf 131405532717255)) (node (lf 131957302001868) (lf 8707773011286746021908) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 18143082815497) (lf 3260781) (lf 18143082815497) (lf 18143082815497)) (node (lf 16577388723) (lf 109962840309806) (lf 16577388723) (lf 16577388723)) (node (lf 8191327264458147414166) (lf 9150666042126304673878) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130803) (lf 120954064437284) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946378259) (lf 13087801408) (lf 1946378259) (lf 1946378259)) (node (lf 1581121) (lf 13825114190) (lf 1581121) (lf 1581121)) (node (lf 68725987057693) (lf 11408850952) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007735) (lf 1062958370958917688) (lf 1007735) (lf 1007735))) (node (node (lf 1269911) (lf 119859854393428) (lf 1269911) (lf 1269911)) (node (lf 118760746303684) (lf 918833285667848244) (lf 118760746303684) (lf 118760746303684)) (node (lf 7315693637) (lf 93467883945996) (lf 7315693637) (lf 7315693637)) (node (lf 3244315) (lf 8707854102468317904964) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13624254603) (lf 3227987) (lf 13624254603) (lf 13624254603)) (node (lf 133602945179827) (lf 112160655638556) (lf 133602945179827) (lf 133602945179827)) (node (lf 133605361377491) (lf 8265069196502723313736) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040911055) (lf 11408850980) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 3375481) (lf 10403094675) (lf 10403094675)) (node (lf 67623924883483) (lf 12080283700) (lf 67623924883483) (lf 67623924883483)) (node (lf 12691792317210438565960) (lf 778276) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 66528306077753) (lf 11409457194) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1286173) (lf 927848737299611694) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 136354072559706) (lf 1728707) (lf 1728707)) (node (lf 1008927827197264028) (lf 945863679390810120) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 9445859000902036996286) (lf 7785480248) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12953329821) (lf 131954482577520) (lf 12953329821) (lf 12953329821)) (node (lf 113813212455051) (lf 8265105214304626065460) (lf 113813212455051) (lf 113813212455051)) (node (lf 66528037642343) (lf 8707745985290935238668) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244331) (lf 972886378948526150) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155653) (lf 3440943) (lf 115462277578826) (lf 155653)) (node (lf 15100813457) (lf 102264245534736) (lf 15100813457) (lf 15100813457)) (node (lf 129206509461643) (lf 7379562420672666271798) (lf 129206509461643) (lf 129206509461643)) (node (lf 66528037642313) (lf 909804098328018956) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624500363) (lf 3391829) (lf 13624500363) (lf 13624500363)) (node (lf 133602945163411) (lf 123155772080156) (lf 133602945163411) (lf 133602945163411)) (node (lf 1089988771729391762) (lf 109959484964936) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 62129856946281) (lf 945853783786012708) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013756563) (lf 3539321) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393267) (lf 136351522422836) (lf 138001394393267) (lf 138001394393267)) (node (lf 136904298930391) (lf 778296) (lf 136904298930391) (lf 136904298930391)) (node (lf 113643749955258445950812216) (lf 8117414167024857743410) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51131384569877) (lf 107214061666350) (lf 51131384569877) (lf 51131384569877)) (node (lf 97926681115941660810297348) (lf 136355548954736) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778327) (lf 909835981346619400) (lf 778327) (lf 778327)) (node (lf 8658067521) (lf 8117450201319434911804) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597587) (lf 3391803) (lf 129756465823826) (lf 1597587)) (node (lf 126456052433030) (lf 7379508356586416799760) (lf 126456052433030) (lf 126456052433030)) (node (lf 59929625468941) (lf 8265006138411358617658) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846266603) (lf 882786895388770324) (lf 16846266603) (lf 16846266603))) (node (node (lf 112710479093893) (lf 3178845) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987412501) (lf 8043645193033766928412) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327403610181) (lf 112158508220492) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880275) (lf 103361878130724) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312389) (lf 3539327) (lf 10537312389) (lf 10537312389)) (node (lf 33539064504349) (lf 136351925076026) (lf 33539064504349) (lf 33539064504349)) (node (lf 138003542139091) (lf 852063) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315707) (lf 120958225186866) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914654638221) (lf 107214866645050) (lf 103914654638221) (lf 103914654638221)) (node (lf 98531217821735768159698950) (lf 6863008549512073887796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9445746397716005191840) (lf 972892974139195400) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3195139) (lf 8117540273311982485564) (lf 3195139) (lf 3195139)))) (node (node (node (lf 107762072780933) (lf 3195205) (lf 990907373722501202) (lf 107762072780933)) (node (lf 11142328850567594852366) (lf 7527172381168909221904) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1062962225558880396) (lf 8043699256020504772672) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13429734148749317144652) (lf 846758101591228436) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9731956871) (lf 3309923) (lf 9731956871) (lf 9731956871)) (node (lf 12617949362) (lf 1116978477548601372) (lf 12617949362) (lf 12617949362)) (node (lf 103367511432038389123694614) (lf 1117010363385823316) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 112434676557187077582258228) (lf 14764703780) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14429642887) (lf 1080971123422527516) (lf 14429642887) (lf 14429642887)) (node (lf 105565801365660) (lf 119860189937736) (lf 105565801365660) (lf 105565801365660)) (node (lf 51133398294605) (lf 9932275720) (lf 51133398294605) (lf 51133398294605)) (node (lf 68726792364093) (lf 103361072824376) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 778273) (lf 981896882039767116) (lf 778273) (lf 778273)) (node (lf 57730333745223) (lf 8855301945472603127860) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892547) (lf 7748299120674179547148) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 13154287684) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1188989885118226438) (lf 3293515) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1974465) (lf 8265123208911926280208) (lf 1974465) (lf 1974465)) (node (lf 1071978770998050958) (lf 9150593972437638709312) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584210991) (lf 129752305074196) (lf 7584210991) (lf 7584210991))) (node (node (lf 1224996691971768328) (lf 3441009) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 66524279136309) (lf 119858445107246) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287348821) (lf 1080987064193646688) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880247) (lf 107763548586026) (lf 16577880247) (lf 16577880247))) (node (node (lf 85232590957988797898440714) (lf 14362894422) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953559201) (lf 14630469716) (lf 12953559201) (lf 12953559201)) (node (lf 105181121531399715726983244) (lf 458760) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2105595) (lf 14496235576) (lf 2105595) (lf 2105595))) (node (node (lf 1564823) (lf 981902379597906006) (lf 1564823) (lf 1564823)) (node (lf 14497161412) (lf 927840484922605620) (lf 14497161412) (lf 14497161412)) (node (lf 15906676933) (lf 9395699724) (lf 15906676933) (lf 15906676933)) (node (lf 3522845) (lf 111063962566726) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155655) (lf 3162419) (lf 129755928952906) (lf 155655)) (node (lf 417827) (lf 9664364560) (lf 417827) (lf 417827)) (node (lf 8634058123378647646346) (lf 900819986669961270) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13282196226605860044872) (lf 9396092940) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 42332338626571) (lf 3424599) (lf 42332338626571) (lf 42332338626571)) (node (lf 1089971177462849682) (lf 6715425576528734748700) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 48933972369477) (lf 963880279742267464) (lf 48933972369477) (lf 48933972369477)) (node (lf 1657395039200723048) (lf 107756703383588) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 29139004465171) (lf 3391869) (lf 29139004465171) (lf 29139004465171)) (node (lf 138001260109995) (lf 12214501430) (lf 138001260109995) (lf 138001260109995)) (node (lf 16711885015) (lf 13154115652) (lf 16711885015) (lf 16711885015)) (node (lf 140754200477912) (lf 7453376416366379712562) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 85837127663781805736280076) (lf 918841538447507508) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125907571875973) (lf 7084360467899201519662) (lf 125907571875973) (lf 125907571875973)) (node (lf 1827031) (lf 990900775847247880) (lf 1827031) (lf 1827031)) (node (lf 8657969249) (lf 8117459208518689669180) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1409359877) (lf 3244349) (lf 129756868477016) (lf 1409359877)) (node (lf 10994736881380318601250) (lf 7084369458605781860368) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 121509793849541) (lf 900822188377571386) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943787) (lf 81370840072212) (lf 16040943787) (lf 16040943787))) (node (node (lf 918820095555379338) (lf 3342685) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 31339638464533) (lf 7896107269240841109532) (lf 31339638464533) (lf 31339638464533)) (node (lf 51132995510293) (lf 1008918475039309900) (lf 51132995510293) (lf 51132995510293)) (node (lf 16309182643) (lf 107759119400996) (lf 16309182643) (lf 16309182643))) (node (node (lf 810733704834072708) (lf 107212048072720) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723839311925) (lf 113262583201856) (lf 68723839311925) (lf 68723839311925)) (node (lf 138003407855819) (lf 950335) (lf 138003407855819) (lf 138003407855819)) (node (lf 1130536563082215610) (lf 7969939293626715226162) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 121506572181645) (lf 107214866972730) (lf 121506572181645) (lf 121506572181645)) (node (lf 127008023060679) (lf 819754096549871668) (lf 127008023060679) (lf 127008023060679)) (node (lf 876645) (lf 118754235842568) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 990895279899902012) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764803079) (lf 3342661) (lf 990910673062690904) (lf 4764803079)) (node (lf 11745452175) (lf 8043699229632225706000) (lf 11745452175) (lf 11745452175)) (node (lf 1695823) (lf 8265069192104676802624) (lf 1695823) (lf 1695823)) (node (lf 132507057873101) (lf 7969876226739257507860) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13892706443) (lf 3228009) (lf 13892706443) (lf 13892706443)) (node (lf 12617949332) (lf 9150593952646429409308) (lf 12617949332) (lf 12617949332)) (node (lf 135804250415303) (lf 1117012562409111636) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 990907372917112868) (lf 2023543) (lf 2023543))) (node (node (lf 10738647188) (lf 13087653934) (lf 10738647188) (lf 10738647188)) (node (lf 516155) (lf 13422788680) (lf 516155) (lf 516155)) (node (lf 51133398229021) (lf 3758391304) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792889672121417788) (lf 945863679390810168) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778263) (lf 113262784577614) (lf 778263) (lf 778263)) (node (lf 48933166948361) (lf 900818887158333492) (lf 48933166948361) (lf 48933166948361)) (node (lf 1089999768121016514) (lf 666609718449569804) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3490065) (lf 8707809066472044118084) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2885787659) (lf 3359055) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 1116971880747565072) (lf 1466419) (lf 1466419)) (node (lf 50033618231379) (lf 918844280784126024) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449731119) (lf 945837292588253204) (lf 7449731119) (lf 7449731119))) (node (node (lf 1204243) (lf 3539313) (lf 1204243) (lf 1204243)) (node (lf 11511308769138242404404) (lf 11677958190) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 66526963769431) (lf 778248) (lf 66526963769431) (lf 66526963769431)) (node (lf 9150697582724241866934) (lf 8117477213021594533930) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698127515) (lf 16107044931) (lf 14698127515) (lf 14698127515)) (node (lf 565315) (lf 1015892) (lf 565315) (lf 565315)) (node (lf 123709890977997) (lf 891816085010481160) (lf 123709890977997) (lf 123709890977997)) (node (lf 2056439) (lf 950328) (lf 2056439) (lf 2056439))) (node (node (lf 4362346525) (lf 117660831416406) (lf 4362346525) (lf 4362346525)) (node (lf 99740291233317385855918146) (lf 927840487606960180) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7986815079) (lf 103363488743436) (lf 7986815079) (lf 7986815079)) (node (lf 3178789) (lf 13288407110) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 945866980207509578) (lf 1138821)) (node (lf 10773348927598900822020) (lf 131951059927056) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928551710789) (lf 1116992771199762486) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255283307) (lf 945832894541742092) (lf 8255283307) (lf 8255283307))) (node (node (lf 9887797105876965343236) (lf 3211609) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538930286643) (lf 7600869292068403839004) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327672045651) (lf 1008916276016054344) (lf 64327672045651) (lf 64327672045651)) (node (lf 140753663541484) (lf 120952453529636) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10182981046450943836164) (lf 3506557) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227824150620029098) (lf 12214829110) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1117015867454570696) (lf 13556768842) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17181909208) (lf 891810589734125618) (lf 17181909208) (lf 17181909208))) (node (node (lf 103914386186389) (lf 927848737836482614) (lf 103914386186389) (lf 103914386186389)) (node (lf 8412634141899923931268) (lf 864786791604420654) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600517664) (lf 945866977925742600) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 17249018081) (lf 909830486607085628) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2483134469) (lf 3375425) (lf 14764900444) (lf 2483134469)) (node (lf 129204361715851) (lf 7379562399781945344016) (lf 129204361715851) (lf 129204361715851)) (node (lf 121509793849485) (lf 7600959383852160712768) (lf 121509793849485) (lf 121509793849485)) (node (lf 9224444023324234301610) (lf 6936777493816350752788) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140973579) (lf 3440993) (lf 1140973579) (lf 1140973579)) (node (lf 64325524299813) (lf 900805695703154716) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762974726248130400632852) (lf 1008919572671791182) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867109) (lf 972886377069330468) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5838921751) (lf 13087506460) (lf 5838921751) (lf 5838921751)) (node (lf 11658900734477227950108) (lf 123158187999296) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 9224371956933029675162) (lf 76968229961736) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732019293) (lf 990889782341763122) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8117288054694580748428) (lf 981894683016511560) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7896134315035445444742) (lf 8264979113515059462196) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 942187) (lf 1062970465587003400) (lf 942187) (lf 942187)) (node (lf 3211529) (lf 8117459212916736180292) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3293511) (lf 1062970465587101788) (lf 13355901063)) (node (lf 11745452175) (lf 8265069165716397735952) (lf 11745452175) (lf 11745452175)) (node (lf 12322848423038629232654) (lf 1008911876090396736) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1080994218402152652) (lf 108861583835156) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7600842263877932630150) (lf 3178861) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407855638) (lf 100067235512366) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 131949717749844) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 118755041148964) (lf 8121147447) (lf 8121147447))) (node (node (lf 14496825494) (lf 13087752250) (lf 14496825494) (lf 14496825494)) (node (lf 1564859) (lf 131955086458956) (lf 1564859) (lf 1564859)) (node (lf 53332555767837) (lf 118753161674760) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056887) (lf 1062957271447273528) (lf 1056887) (lf 1056887))) (node (node (lf 1319063) (lf 1080977173353726030) (lf 1319063) (lf 1319063)) (node (lf 12101532535098123534344) (lf 8855337974269622157364) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7047258181) (lf 9395535884) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 8707836088069808390212) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597722763) (lf 3539279) (lf 9597722763) (lf 9597722763)) (node (lf 92487031319405306755432466) (lf 102265050841116) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102158438002440724053245970) (lf 8855355999663247949896) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194287) (lf 990873288862040084) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570256915) (lf 3309941) (lf 5570256915) (lf 5570256915)) (node (lf 33539064487979) (lf 109963242962996) (lf 33539064487979) (lf 33539064487979)) (node (lf 66526426865737) (lf 12819005460) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528440295481) (lf 120957688315946) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14698111115) (lf 1015875) (lf 14698111115) (lf 14698111115)) (node (lf 1614019) (lf 14362312790) (lf 1614019) (lf 1614019)) (node (lf 123160135155916) (lf 103361878130696) (lf 123160135155916) (lf 123160135155916)) (node (lf 2023615) (lf 118755041148984) (lf 2023615) (lf 2023615))) (node (node (lf 6510092321) (lf 1080987068958376032) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233317385788735498) (lf 1080962874132299828) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781959) (lf 107761535320076) (lf 16577781959) (lf 16577781959)) (node (lf 3309861) (lf 945864780378947654) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3211577) (lf 1062960570519355466) (lf 1204359)) (node (lf 1892527) (lf 7084333429808762830864) (lf 1892527) (lf 1892527)) (node (lf 59928551710733) (lf 7379562422871689527354) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960491) (lf 76973599424524) (lf 7449960491) (lf 7449960491))) (node (node (lf 112710479093899) (lf 3391835) (lf 112710479093899) (lf 112710479093899)) (node (lf 33538661834773) (lf 7084387479601361141788) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135158293) (lf 981896874993287244) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852679251) (lf 12616957988) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182981059645553156100) (lf 3408255) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1548349) (lf 12482936890) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357961290) (lf 14764703807) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615707) (lf 909824988243640370) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719730843) (lf 1008913531129298998) (lf 121508719730843) (lf 121508719730843)) (node (lf 47834058006599) (lf 8265042160611307880494) (lf 47834058006599) (lf 47834058006599)) (node (lf 141302345474265) (lf 14764703752) (lf 141302345474265) (lf 141302345474265)) (node (lf 17248821441) (lf 12617318460) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630814725) (lf 3506497) (lf 8117540285406610391122) (lf 4630814725)) (node (lf 128655344099466) (lf 8043645186436697161744) (lf 128655344099466) (lf 128655344099466)) (node (lf 130305886822541) (lf 8265042170506912530496) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930661) (lf 9932570644) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3154239499) (lf 3539297) (lf 3154239499) (lf 3154239499)) (node (lf 93091568025198314593337364) (lf 9150503880653881835548) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 47834326425623) (lf 9150593980134220103758) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528305913909) (lf 13556596772) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1761431) (lf 927848736091652124) (lf 1761431) (lf 1761431)) (node (lf 103916399665309) (lf 112163608428616) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332555817045) (lf 81366276538376) (lf 53332555817045) (lf 53332555817045)) (node (lf 70926889558077) (lf 12616958008) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 8117414157133615890572) (lf 109964250021960) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1646665) (lf 864790090139303988) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 666609713080860684) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 118760409858116) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1188959098322862084) (lf 3162443) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1433745) (lf 1116971880478834704) (lf 1433745) (lf 1433745)) (node (lf 113813078204559) (lf 9150548936441364922432) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 115458653700116) (lf 1957999) (lf 1957999))) (node (node (lf 10035172900632860393480) (lf 3309933) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135801968418967) (lf 112161863598126) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571222) (lf 1117010363654537302) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130791) (lf 129749620686884) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959660571) (lf 13423370312) (lf 3959660571) (lf 3959660571)) (node (lf 11806208975238779568160) (lf 131955220676686) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 68725718556749) (lf 891810587452260360) (lf 68725718556749) (lf 68725718556749)) (node (lf 1007727) (lf 108859436351544) (lf 1007727) (lf 1007727))) (node (node (lf 1269903) (lf 123158389325908) (lf 1269903) (lf 1269903)) (node (lf 118760746303684) (lf 7896125296833490157620) (lf 118760746303684) (lf 118760746303684)) (node (lf 7315693605) (lf 765688910251900940) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 990899677946413124) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11476787339) (lf 3277139) (lf 11476787339) (lf 11476787339)) (node (lf 102816485367955) (lf 113260167282716) (lf 102816485367955) (lf 102816485367955)) (node (lf 120410953375891) (lf 963880277192114248) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040911023) (lf 93466273333284) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 3424633) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 117659824472116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12691900407449987498068) (lf 1826852) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 66528305946681) (lf 990885384295252010) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 15944730714125) (lf 107214061338670) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 14630748250) (lf 1613893) (lf 1613893)) (node (lf 121510666272924) (lf 972885277557686280) (lf 121510666272924) (lf 121510666272924)) (node (lf 2105473) (lf 129750157590584) (lf 2105473) (lf 2105473))) (node (node (lf 15100813469) (lf 85771570872336) (lf 15100813469) (lf 15100813469)) (node (lf 120410282221707) (lf 963869284625989684) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129454243913) (lf 882782500563746828) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309867) (lf 990900776652734534) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 286725) (lf 3457327) (lf 118760812511306) (lf 286725)) (node (lf 15101075617) (lf 105562780467216) (lf 15101075617) (lf 15101075617)) (node (lf 8634058124478226456770) (lf 864791189650931766) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13282196226605860044900) (lf 115458116829196) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 7453250302387237781643) (lf 3424597) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133603213598867) (lf 131951865233436) (lf 133603213598867) (lf 133603213598867)) (node (lf 1089990970752647314) (lf 8043744296414825070664) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 70926084186217) (lf 990889780730806308) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14161240211) (lf 3187075) (lf 14161240211) (lf 14161240211)) (node (lf 103916399583387) (lf 12080611380) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101272279) (lf 12616982588) (lf 15101272279) (lf 15101272279)) (node (lf 113643491687329514818043960) (lf 846774594265645106) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 51131384569869) (lf 878301994975412276) (lf 51131384569869) (lf 51131384569869)) (node (lf 97926681115943859833552900) (lf 16107143280) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 778319) (lf 13288128520) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 882808888037507132) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 873778601320824964) (lf 3440955) (lf 14093811794) (lf 873778601320824964)) (node (lf 1400875) (lf 810727103401459728) (lf 1400875) (lf 1400875)) (node (lf 12249124504285601153092) (lf 900822185693216826) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906726091) (lf 9932406804) (lf 15906726091) (lf 15906726091))) (node (node (lf 702640716170477700) (lf 3244381) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538930286629) (lf 864776898684125212) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972254741) (lf 8265123241897275113548) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880243) (lf 13153894436) (lf 16577880243) (lf 16577880243))) (node (node (lf 12147990677) (lf 13086916643) (lf 12147990677) (lf 12147990677)) (node (lf 68723570860085) (lf 12483264570) (lf 68723570860085) (lf 68723570860085)) (node (lf 121510733439131) (lf 1826920) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250203) (lf 11946229810) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506840682637) (lf 963877535123947578) (lf 121506840682637) (lf 121506840682637)) (node (lf 118211393167559) (lf 7379517383576880857140) (lf 118211393167559) (lf 118211393167559)) (node (lf 1153045214564941984) (lf 990907372917112840) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3219847) (lf 972880880585080892) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3227973) (lf 8707854110164899299410) (lf 1105927)) (node (lf 1360147564766552078) (lf 7896107262643771342864) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 1062970472097464460) (lf 8265060184905422045248) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13429788193594314408012) (lf 7453367392674450538516) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 11745239183) (lf 3342691) (lf 11745239183) (lf 11745239183)) (node (lf 103366241173652) (lf 85770229153820) (lf 103366241173652) (lf 103366241173652)) (node (lf 119311441748167) (lf 117656066375764) (lf 119311441748167) (lf 119311441748167)) (node (lf 112434528969722038816768052) (lf 852004) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14429905047) (lf 107212853706780) (lf 14429905047) (lf 14429905047)) (node (lf 103916332548252) (lf 123158724870216) (lf 103916332548252) (lf 103916332548252)) (node (lf 68725718605909) (lf 945837291111350280) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419804) (lf 1062952873400696888) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 221207) (lf 1008918479804039244) (lf 221207) (lf 221207)) (node (lf 48933166964745) (lf 864790092823658548) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990891) (lf 8117234002149041668108) (lf 1990891) (lf 1990891)) (node (lf 3408145) (lf 7969939303522319876164) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1188989885118226436) (lf 3342667) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1974417) (lf 981863891926204432) (lf 1974417) (lf 1974417)) (node (lf 1071978770998018190) (lf 1008911877969543232) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7449960527) (lf 9933062164) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731956877) (lf 3457393) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023607) (lf 123156980039726) (lf 66524816023607) (lf 66524816023607)) (node (lf 48934106603593) (lf 1117015861212676192) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781975) (lf 108863060230186) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361555) (lf 14631329882) (lf 10537361555) (lf 10537361555)) (node (lf 17248559293) (lf 15033172052) (lf 17248559293) (lf 17248559293)) (node (lf 105180088500219139439820828) (lf 120952453529608) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2105591) (lf 14764703800) (lf 2105591) (lf 2105591))) (node (node (lf 1564815) (lf 1008923977362178134) (lf 1564815) (lf 1564815)) (node (lf 1663051) (lf 8043708256622689763380) (lf 1663051) (lf 1663051)) (node (lf 15839568068) (lf 990868890009927692) (lf 15839568068) (lf 15839568068)) (node (lf 3359007) (lf 115462009143366) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155659) (lf 3195187) (lf 13556940874) (lf 155659)) (node (lf 1315079680977813508) (lf 117657408552976) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 8634058124478159274122) (lf 9150485880549023481910) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13282196226605860028488) (lf 129751768203276) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 15944059559941) (lf 3473751) (lf 15944059559941) (lf 15944059559941)) (node (lf 1089973376486105234) (lf 6862999529118679597084) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 64327403610195) (lf 8265123239698251857992) (lf 64327403610195) (lf 64327403610195)) (node (lf 1657395039200706664) (lf 108856349229092) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 46731190509587) (lf 3416479) (lf 46731190509587) (lf 46731190509587)) (node (lf 138001260109979) (lf 123157516910646) (lf 138001260109979) (lf 138001260109979)) (node (lf 15101272265) (lf 13289119814) (lf 15101272265) (lf 15101272265)) (node (lf 17181909238) (lf 108863597101106) (lf 17181909238) (lf 17181909238))) (node (node (lf 85837127663780156267462668) (lf 963877534721294388) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125907840311429) (lf 8264952088618760306734) (lf 125907840311429) (lf 125907840311429)) (node (lf 1827023) (lf 108858631045128) (lf 1827023) (lf 1827023)) (node (lf 8657969217) (lf 891816087292264508) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483101701) (lf 3277117) (lf 14496464984) (lf 2483101701)) (node (lf 10994736874783047434250) (lf 7896026197850478526480) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 130305886871749) (lf 918836584202731578) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250187) (lf 1062930883167944724) (lf 16846250187) (lf 16846250187))) (node (node (lf 918820095354028164) (lf 3318163) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64325255864357) (lf 8043681221830785957916) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327672045589) (lf 1117004866096398412) (lf 64327672045589) (lf 64327672045589)) (node (lf 1126035163082014898) (lf 107759924707364) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1237015) (lf 107212048400400) (lf 1237015) (lf 1237015)) (node (lf 68723839311901) (lf 12885590080) (lf 68723839311901) (lf 68723839311901)) (node (lf 138003407790235) (lf 1564788) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732084845) (lf 945853785262669874) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121508719730837) (lf 109956800512035) (lf 121508719730837) (lf 121508719730837)) (node (lf 118210990497927) (lf 7084387492795500675124) (lf 118210990497927) (lf 118210990497927)) (node (lf 942181) (lf 1062968266563715080) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 103361878491196) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1171591) (lf 3162439) (lf 1062968266563846232) (lf 1171591)) (node (lf 1433743) (lf 8265060158517142978576) (lf 1433743) (lf 1433743)) (node (lf 61028197556295) (lf 927847084676726848) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057823949) (lf 8117450179329202356244) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11745222791) (lf 3260777) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 1008892086760243228) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 119855089664084) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147507) (lf 115456506216484) (lf 8121147507) (lf 8121147507))) (node (node (lf 118757994446996) (lf 12080144436) (lf 118757994446996) (lf 118757994446996)) (node (lf 516151) (lf 13690896460) (lf 516151) (lf 516151)) (node (lf 68725718605853) (lf 107756703219720) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852565098911132447113276) (lf 972885277557686328) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 778255) (lf 963883583041880142) (lf 778255) (lf 778255)) (node (lf 57729259970569) (lf 7896107282434980642868) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876069) (lf 801717702841630732) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 945863681672626244) (lf 3522833) (lf 3522833)))) (node (node (node (lf 5033271307) (lf 3440975) (lf 5033271307) (lf 5033271307)) (node (lf 32439284441139) (lf 95667980976156) (lf 32439284441139) (lf 32439284441139)) (node (lf 47834460741651) (lf 7896125307828606435400) (lf 47834460741651) (lf 47834460741651)) (node (lf 16175194347) (lf 945837293393559572) (lf 16175194347) (lf 16175194347))) (node (node (lf 1543675923) (lf 3178869) (lf 1543675923) (lf 1543675923)) (node (lf 1405189058262908980) (lf 100067638165556) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 66526426882121) (lf 1826824) (lf 66526426882121) (lf 66526426882121)) (node (lf 2039929) (lf 909820591002435626) (lf 2039929) (lf 2039929))) (node (node (lf 12550627475) (lf 16107724912) (lf 12550627475) (lf 12550627475)) (node (lf 581699) (lf 123159664394326) (lf 581699) (lf 581699)) (node (lf 123709890977949) (lf 12616957960) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056431) (lf 972892974139195448) (lf 2056431) (lf 2056431))) (node (node (lf 6509830173) (lf 1008926176385433690) (lf 6509830173) (lf 6509830173)) (node (lf 99739700883462732043010058) (lf 963869282075836468) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7047274567) (lf 8117414146134136815628) (lf 7047274567) (lf 7047274567)) (node (lf 3195173) (lf 129755660517446) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 972888577971781706) (lf 1204357)) (node (lf 10773348927598900822020) (lf 136349106503696) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 42336231399437) (lf 9150548930943806783542) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742795) (lf 945832895347048460) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887797112474035109892) (lf 3277145) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 31339638579237) (lf 810733700471226396) (lf 31339638579237) (lf 31339638579237)) (node (lf 51132995624981) (lf 1117002667073142856) (lf 51132995624981) (lf 51132995624981)) (node (lf 1990771) (lf 6979780644) (lf 1990771) (lf 1990771))) (node (node (lf 10182981059645553156114) (lf 3539325) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 9224227824150620029082) (lf 105565599039546) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794139) (lf 14093639762) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 891810590539431986) (lf 2056315) (lf 2056315))) (node (node (lf 121506572230805) (lf 107214598209590) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026930679425286276) (lf 8265006131814288850990) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 106390194929471084095537184) (lf 990902974870536200) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249018049) (lf 115461338054716) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 15838576744) (lf 4630618117)) (node (lf 102266259726474) (lf 7600923328666862616592) (lf 102266259726474) (lf 102266259726474)) (node (lf 130305886871693) (lf 900825484228100160) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 97866467393556) (lf 1941613) (lf 1941613))) (node (node (lf 1140973575) (lf 3473761) (lf 1140973575) (lf 1140973575)) (node (lf 64325524299797) (lf 918820091528314908) (lf 64325524299797) (lf 64325524299797)) (node (lf 102762974726248130400518164) (lf 1117005965339295822) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727597867093) (lf 108858631045156) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237139) (lf 878300893853155356) (lf 1237139) (lf 1237139)) (node (lf 11658900736126696718364) (lf 131954281152576) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 9224371956933029609626) (lf 882782497342062600) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732019261) (lf 882808885621522488) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8117414157133615939732) (lf 1008916280780783688) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8486430125394151096454) (lf 837768495059386420) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 106994141370981130044981282) (lf 120954064437256) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 111063828348996) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1630343) (lf 3342663) (lf 120954064535644) (lf 1630343)) (node (lf 16040452267) (lf 963849490866536464) (lf 16040452267) (lf 16040452267)) (node (lf 12322920488879339945998) (lf 1116998268757901376) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 131957302051020) (lf 111060607123476) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 1187857) (lf 3195245) (lf 1187857) (lf 1187857)) (node (lf 11437512784544570728470) (lf 102266258800686) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 135804116066455) (lf 136347764326484) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 120953259130916) (lf 7986798647) (lf 7986798647))) (node (node (lf 14496825492) (lf 12885426211) (lf 14496825492) (lf 14496825492)) (node (lf 1564855) (lf 136353133035596) (lf 1564855) (lf 1564855)) (node (lf 68725987057741) (lf 6979616776) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056879) (lf 107759924707384) (lf 1056879) (lf 1056879))) (node (node (lf 1319055) (lf 113262784905294) (lf 1319055) (lf 1319055)) (node (lf 12101532535098123517960) (lf 900818889842688052) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7047258149) (lf 990868890009763852) (lf 7047258149) (lf 7047258149)) (node (lf 3293461) (lf 972885279436898372) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10403029131) (lf 3162451) (lf 10403029131) (lf 10403029131)) (node (lf 102816619602099) (lf 105563585773596) (lf 102816619602099) (lf 102816619602099)) (node (lf 102158438020455122562727954) (lf 9150503904843137646664) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040943823) (lf 990873289667346452) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570453523) (lf 3342709) (lf 5570453523) (lf 5570453523)) (node (lf 67624059232299) (lf 112162266251316) (lf 67624059232299) (lf 67624059232299)) (node (lf 66526963769417) (lf 9932890132) (lf 66526963769417) (lf 66526963769417)) (node (lf 70926621122617) (lf 11409358890) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14698373275) (lf 1597564) (lf 14698373275) (lf 14698373275)) (node (lf 1630403) (lf 123159932829786) (lf 1630403) (lf 1630403)) (node (lf 1008927827197264028) (lf 891820483057057800) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 1958111) (lf 120954064437304) (lf 1958111) (lf 1958111))) (node (node (lf 1319069) (lf 1117015865977405536) (lf 1319069) (lf 1319069)) (node (lf 120410416455883) (lf 98964368687156) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023655) (lf 7748515293456293724172) (lf 2023655) (lf 2023655)) (node (lf 3326245) (lf 945864781184254022) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597575) (lf 3277113) (lf 118761349382226) (lf 1597575)) (node (lf 1499271) (lf 6715425569931664982032) (lf 1499271) (lf 1499271)) (node (lf 59929625468997) (lf 7527136375461634375738) (lf 59929625468997) (lf 59929625468997)) (node (lf 8255266891) (lf 1062926485658894348) (lf 8255266891) (lf 8255266891))) (node (node (lf 86321394720901) (lf 3440987) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325524299827) (lf 837755300919853084) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133264076869) (lf 1008918473160163404) (lf 51133264076869) (lf 51133264076869)) (node (lf 7852679219) (lf 972880879511109668) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537312403) (lf 3441023) (lf 10537312403) (lf 10537312403)) (node (lf 35738222026805) (lf 117660227125306) (lf 35738222026805) (lf 35738222026805)) (node (lf 104576584825608357357961242) (lf 14764728412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615675) (lf 909824989048946738) (lf 8389615675) (lf 8389615675))) (node (node (lf 88521223348365) (lf 900827140340645946) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821735768226848834) (lf 981880382318870574) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 123709890961569) (lf 851976) (lf 123709890961569) (lf 123709890961569)) (node (lf 1157561459784024256) (lf 129754989428796) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 972892975212986450) (lf 10000375941)) (node (lf 1053944579064422538) (lf 8265006115321614434320) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 130306960629901) (lf 9150485886046581620800) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930637) (lf 81371645542420) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3154239495) (lf 3162467) (lf 3154239495) (lf 3154239495)) (node (lf 93091568025196665124454420) (lf 918820094212669468) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151174) (lf 1117005965608026190) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727329169461) (lf 1062960569982205988) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282159251) (lf 107212853379100) (lf 12282159251) (lf 12282159251)) (node (lf 106115557138589) (lf 113263120072776) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332555817037) (lf 81367618715656) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727329366109) (lf 945859281344233528) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270363) (lf 927853686511222860) (lf 270363) (lf 270363)) (node (lf 48933166964805) (lf 7896071253637961613364) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876163) (lf 7231790286609372577804) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 120959433146436) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205138888510980100) (lf 3195211) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1974447) (lf 79173159387152) (lf 1974447) (lf 1974447)) (node (lf 131405532717199) (lf 963875881695756352) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211051) (lf 118757188632596) (lf 7584211051) (lf 7584211051))) (node (node (lf 1224988445433233416) (lf 3342701) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16577388695) (lf 113261375242286) (lf 16577388695) (lf 16577388695)) (node (lf 9076798002144061472918) (lf 9150593986731289870426) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130775) (lf 7785480228) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107144219) (lf 13691805772) (lf 6107144219) (lf 6107144219)) (node (lf 96718788228421268288241696) (lf 136353267253326) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 51132995575837) (lf 11945787400) (lf 51132995575837) (lf 51132995575837)) (node (lf 974959) (lf 13556596792) (lf 974959) (lf 974959))) (node (node (lf 1564827) (lf 131954482479188) (lf 1564827) (lf 1564827)) (node (lf 13490503876) (lf 8043699249423435006004) (lf 13490503876) (lf 13490503876)) (node (lf 7852564549) (lf 801717703244398604) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 1062957271447568452) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13624270987) (lf 3293523) (lf 13624270987) (lf 13624270987)) (node (lf 133603213615283) (lf 10469670940) (lf 133603213615283) (lf 133603213615283)) (node (lf 133605092909203) (lf 981894675970031688) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040714415) (lf 846774590507466788) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161191059) (lf 3449251) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550600218) (lf 119858847760436) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12691900407449987498056) (lf 11409285162) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66527500640313) (lf 93466273841194) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51129505521677) (lf 963877534318641198) (lf 51129505521677) (lf 51129505521677)) (node (lf 46734412161093) (lf 131956428636256) (lf 46734412161093) (lf 46734412161093)) (node (lf 123160135041180) (lf 990899676335603720) (lf 123160135041180) (lf 123160135041180)) (node (lf 8658067577) (lf 7305793462074738245692) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319057) (lf 95667175669776) (lf 1319057) (lf 1319057)) (node (lf 129206375243915) (lf 8265123228703135580212) (lf 129206375243915) (lf 129206375243915)) (node (lf 66527500755017) (lf 108861046964236) (lf 66527500755017) (lf 66527500755017)) (node (lf 3326251) (lf 8707854103567829532742) (lf 3326251) (lf 3326251)))))))
set_option maxRecDepth 524288 in
private def p31980 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x165a8bdc24b047145e620a84231c0945de7298fd709223f3a8bace771fba126c82444858d5a12128b8d17115113e8e2c686e7075a137a655ce451f46126c7c444858212121255eccab159a154455e4cab8aaa157c65551738b021e442cb90f506c145c659c8321164945be01f885e862f0d5418b516d83a6076c0a6516b8c3201b42db822f118e1ffe41987fe873310b41cc5169a2c607dc0ed81b6a2cf03fc24342338522009c1198173063145962fb85f30ef509ce1068272a2c707dc0a6516196e611b45bd515f86f603fc242515d86f612128adc5ef009a182c031915991a21ee645787b8a13b07fc0aa4801a13a20028abc0b9048d0c661aa8318a2ab05ac0dc51538c66021411e51518efe1ae43a54ff9a2a23f4a33ec5d50c1508ae105806d045519e633e86790b993f4e105806d046116a63cc85a89f673fe47e983c91f653fe61e783c31ff1454684c87bca29f1db43b28712a29b1e043a5514b827a13728a4c1d303b6053a8a3c20b00e608c28a2c5db070d1fe621185db0c320db4105806d006e08c43fc8386909722bc425514383a6076c0aa514181e600e415c849d215244fe3ea81188faf22bc3eb513d909a1f6641987d89b4f369c6db84991afd44ee2e085c30e5944e62dd85bd0e5944de088818aa26b13cc2cb513386a61e741038368a26316144368871123623a43e2888f01c20704261512f8f3a169a896c66522570d4405c88b11236200412342458cca0d4405c8244a2531e141af51278b021e342cc51258bb21d0432451238bba1864105806d219e08bc890d0990fd944763ce911ca23f01cc117480d920e203288ec589040e16a288dc0c901d5055e0ab8fc30bbe40ea0abc5d90bb63f120a9c15303aa055a244c10909110b561a782d4a1e70d2c879511980620e0a142c02702860a14170511780f6102288ac16d02d21022889c8352223246c40041e783b2079c07541898b0216640c4910f9166443648787dea2170804884c13d02a902c684e886c815b02b400a80b0a20f01ec2055101a20a3f0c8808fb6a20b441420b84151c1d441680684231c05440e0e480e0a203107420a8df488cb163c0698464a1ff01ec20650fd9af236842118d38a1f743ec7e184211c1d43ee20f84251be943e6705903308463efa87bc58103ea43cc2cc90f5907a22e645d88b8a1e707d41b150f1807e002401350ef827608040aa50ed8e42058c17e466f86aa1ca4337877aa1d7162c1aa872b0ef543a60218394837b1ab4084828c837706ec0e981bca1a716dc8698648a1cf0a9425880f1023508562eb8214a1cb084c871c06121c31fbc3dac9090f69437e01f81ab025943760268062a1b705ec38ac5170af91c4638a87670e21436646c87f0a1af1cfc2128648a1ab1e8c42150d391aa241c45f50d18e7e12bc36450cf841200d410b50cd8c2e1912865c17b0235432610490c7856a085a862c6190c89430e0fb8150a183029c0c9819f03d142fe42388d991f2236285ec2b50e821b2285bc63b0c111fe685b87f88f5f212c3d790bb8fea084a3d5c7ab11e61b2285cc6eb028e0b8242ec85d216f241c42150b590ba241c3f650b38bbe00ec2588386a163172c2de843b073142be355872b051d42b624e80f3023542a62f082b9042d428e375814709b942560f781d10b2e1f9c48d88b0a11b046c3eac7f311c21f5242fc079014d192e2c485a88c8f0de442f45ad8c9616b432350858c2e1064324485f8c66021420547a78ba61ed43dc87a70f5e23c446886c70b66182a428c5b10c111ff603c80f9849608ea004c0fb01f207a2003c007210a1ff4017908106ea00a41cc802f0bca3b22003c0b900b602ec06b80b3005e00b48428e27211a1ff41ba802f0052002400190a9082210c475e8cfd19f2185c1f8885f0f4e214484a8eb300ae001c0c9819f013a428a232c67f08c942a601480b1015606b40d5807b1d8a3b2c74e90a91d7942ae2c7867f08d10e4e1ba8392a1531d0420c8b58a14f1bec7af50a582760532851c1e901f2009a850c58f08c921564578854a13f1d8c3468919213b246c471509b920e2172427c37507311e8e3d1884e9193213c48388c8a10310f47644007805e00a40039080a133241c3fc5097804204b2410c13d03d11ec63d8882090fb1eac43e509580120004849c5ef0741424621c8398a11f182c465c7a711951b0630585b30d8142360178ec6a1171e9c4285081814e01e473d439786ea0e5a3fec031005e3a9a003c02f005200240038003210202c43108411045e0fc443287fca113192442e890711a9421e3c0868ca10b00bc0158dd4a10703f409648658f5e2192408c8110ff723e43fd5081814e01ec75e507f81fe04b23e5c8b70cb723a43e541458282051401346578cb616ec32b4143828604fc013507d827204dc013507b8172038a83cc58b07ee119283bc8231236242a1b0c34b06c141d612a823694af297452d84ed14ad41ce0ea81db037141c60fb906f82760552836c16902da1032835c1d703ba06e2834cf77056a3a526c5c3c1079e0f2c6c542138412084a833c5c305060892832d06520d2419c75282971e0d41a61558295054e3a22833c299055e39fa832cf011d220a6c79e5063809e014c0f45061807e04b26ded05f20c200ac0178dbca0c3417c69e80351a65417e0168033007234d282ec1f506bd) (ReplayFast.packedGroup 6 0x15cc2d351f382da14da8f8c5f9077147be0ee80eaa3db057c2a791eb8e3a1482262c48f098947a62ee90cf23cf436432451e5840a169a8f1c3f708c947860bb872b0a6d1a3e1d384628d131a3c3ab8688a3bf1e3c1b051dd8f9a20f28edc79106c14766887818ca3af22e440451d58f220d8487a8598a3a702ec22b51d191ce1a328e7c07b015d47360c6910f0b31472e33191c9873a1162476c83f11d9471e101850f0c9547168df859a81630e7434680b108b1470e0af871d08da147a8e0c599237f22e447551bd8cda091a8ddc65b0fc146e643e8848a36f1c7428f51b583c605528d9c74d231f23cc459518d8f96038a8c3c84b0fcd460e225844507ee15e28c0c8c1116145de03e8085214145ae00887e6a2b70744462515781c21a2c3e7c7cf11d945163398466a28319cc34a5135874e137a897c0bb01c544a63c1855b0b2d447e41588bca2330424356828ea1f7004c00e812ca1f31d2c2ec874ca1ef15248c750c1807e4302873c20b22d50a161ab8284a12b160484a46c18ba61b02872c6d32319435e2799180a1a30f248ad418983de0622864c02f21c942f62799182a15339348bb50938f1244d283dc5d921a141762f090bc924b176486b4923869643da490d0fb21f1247e2c1918687330de41cc491d86a2455a48dc589225d243e1a59128921b08248a0490986da4512483c36d223123fe310911e91f30dbc84948e9807242a245dc5e1219108561048214915f00ec8734271841a09c2107c209041d0d8e1a58362845b082c1164231841608c2117c20b045d0fd61b883f4914307c483d45998b0216621cfc36f073d0e8e1b783a285af0d3c16b424786a2091a121c35104850fc61b883f085a70d3c169424986a20922108c2090421085e104821684eb083413a4841869641721afc34b06bd0d761a5835c87070db41c1438186da0e021c3c36d070d11d61b9847487430dbc1d043a586de0e92238c37308e111e61b9847888e70dcc23945218b06148222bc58708ad14762c1851c8fb721043ed483f908220fa415c8411055202e420880a8f9f21043e741d1917607423f1c8bb0fc521ae45d886a90e722ec4394833917622823e6c8bb0f9920c641988308fef20cc3fb47c390661f0a3ddc8330f7500464578010915722bc4554899915e22623e0c8af0f8121fe457887e91cf23a4473487191d221c2403c8e9100d221e47f8886902f23fc40b488d91fe223242dc8ff10b523ce487890c913b243c44e4885921e2212434c90f10d1209648788249183246c46047ad92361eb244dc91b1135222648d888890db246c43648239236208a40cc91b1031238647088f291532384454489791c2225a417c8e1105d207e470881e82cb23e40b248a791f2229a430c8f910c120b647c882c8f7f23e43df48959212225240ec90910391fae48387ea8f43241c3d04877920e21da3b1c9210ec524664928762918f24743b148c592461d8a461c91f0ec5230648c87628b6f230c2db48bf918216da3f5c8bf0b6d1fa646385b68fcf23142db41d18fd207423edc7eb03a11eb63f381d082cb1f6c0b240118f5a00423d4c7a900211e963d280108f431e8400847df83de16042cc88b3121e1f7c0ae818b121a1c7c3a588b11236208c15282fca18f08242ec90c6a363010c42742fd869a0bf217fc34d05fd147e2c1851e897f161425f44c18b0a1302262c5850989130e2c284c288ab161c22a44598b0e11621f7c37107dd0fce1b883f287db0dc41f6447786e611da2cbc5810b2d164e2c085928b2b16042ca509186ea42428cbc1f5232d16a62c485a8a29716348a5516786f6459a8d7c1f3224d43ce3c890f2a28f18848a3511586f2445288bc379222d12263568488a1ff0de487f50b386da42ca867c5dd219d43b61a690eca20f0de488350b1808242c2874c37521d111a62c78468872b0dd41ca45318b1614c21c8c3750721103e1bc840e88130de4204440786f2101a231c58f08c511862c7846088cf163c233448186f6120218dc35506350c561aa831486270d54189448386f6120a1dcc377077113862c684e089bf163426f44dd8b1a1372170c35705c10eee1bb83ba876f0ddc1db43b386ee0eca1dac3770769102e1bc840a881b0de4206448786f6121a26cc58d09b1136e2c684da86d30d4c1b445a58b12169229cc58b0a7114d62c585348a67162c29945378b1614da836c37920d9168e2c485a28b4316242d045a78b12169a8cdc37723353e8e2858fa2a147163485150b986ae42e28d6c4390cb146ae2a99172a35306540f451a780760e1289ed13d0709224645d8890903723fc40d51a5809e07a28d1c24d234301f411d519f8fae23d28cec5f70e1d42462f29090a337015c2fc83ba819f033c0658026870b0db41c2519986ae1b8409d82e0a32f16043c885969c9b393424784a9094a392a726d197093a126472651979cd212c47e3448586f612128cac55522e53e8e09e8fa2a32705740c55191893a3f228c6c7890b0a461c236889b113a246c48788b11116463489a518f82ba16148c3846d1136227448d890f0fba222c0c5918d838213028c5c78909e615548be918983de22f40c587e590821f928b9c1f522e5461e0b1872108da147a8c2c1ff0299166e2c0859aa30707bc2aa91818b021e2489a870122ff22d447ec8ff11f945f62c081ef0aaa)) (q (ReplayFast.packedGroup 6 0xfca687d0d90c8933e6322936b11bd33ae9d28cf91a46175c10987f50f72343c67593a7879243729d2ccf9005e33aa9d1c3e3072d4e8603783f0a73f17bc30453638e8a4d8a9cec1ab015d4e6e2e3823ea7330abc10b539780624dda9cac5c10cb14d9e1aa835706b208e49b38236a7271a0c32b539181ee1e829c6c5b927194e3e07e8290a71b1704328538b8c4e441a9c4c5c70cb14e1e0bd857ea70b148c24053838ed61dd4387537f807a4dfc10b52f380724bca9c0d2470c0d4dfe3f788cb26394df600e8224a1c34384109537b80da02529b5c7f70425343e9b58d0ea6f301348705377909a1eec0315375805e0a8c10a5311a62241ea947d28f0c154dce31083f0a6e3005c427536f8bae492410a50e1a1c2018a9b6d0e1042507462c380c103a14dae1ab835926d317e402b8224a64f00e41569326a6cf170400d8224a6cb189c87f53638bba085c86c9084a43f487c1c353618fee085a9afc03f035a473a9aec64511be4d6e3fb8210a4c349840c5535980de4d5e3fa87c1012d0e7e2f7839ea6ab148c87f535380e618841f9535180de025a9a7c6f909521b1a9a6c329162d4d2e3f988e10d854d2621e884ea68f00e408c534582121ab414853438c4e19429a0c041109d4cfe46c86429523083c5488094a67b10f41ca533b8a4615f299cc8e30d194cde4058918a66b07940ec814ca6670d541ac932890271a7c078933304e64c5c409533385ce4cc608c919f0d8d2ede1908bb6a65f495404b532d80da025a995c2f5153718647e94a918f7e1fc2547ca91151e0c8c54d532980f208da993c1190faa0852992c5e508720e42991c3c90bde01341d1532180724c6298fc7d5042d4c761e085ef0cf94c6e263915ea63344fc10b53178fae046298ac21726271b1c988c8e10fe54c3e34f86c6a61b1994345530b865a243a60ec34d0e3e23025d8cc1d17720c8c5d84c1d864e0cb460e53098f1e47760f891dc88ff170c1db847f09c14c1e0fa81f3146d1a9e35586a6a60b1c7c3a653039c7a3db415c8e90a3cb1e648f253018da613bc38052ff8cca1a3297ec2050b5149460609250a5f704f40a752f98a821c743c181ef24720cc494f52ab83e602ec955859aa5ef02ec447888910e222c422c875725d14bd601785e1055e4bce03192f1a1c2085a977c1770e5614d2950c78325414bb606180c5004d4bae0ae871f05f9246e103891aa4bf07cc92f52e983e6166a973c6d9026a0b5a972c55b03194b8e3fb87e8a5c3463c3a852df8286009c13c82e0a1e301e487852dd8a9e152466951d9a3b2165a96dd2db1ef21bf482d52db8df21bfc7be52d9a5b22df42a18a8aa5b315042ad8a82a5af051c27052d58da61c12969c107020607a2968c5570ab214fc56552cf8aae15642a88ac6a59b05ac19e81b2a29b1c742a3914ca5970d540b581e8a59315bc2d3527381a219cc93952c782d60c62962c50f072d4b0e0fc80a3018a03aa941c23b0cee4a0a960c67f01a6119a95fc293254e419295ec07925754a369468382a57718a411d51db83ea476a900c721240128c61718a30a4af230492b51fb83d61f343f191faa56f024495b52b981764ade0f59239256b1f2c07052b38c6208f2958c71d0e994abe3b686e50dd6457c29a52ad8eda42bc17052ab88ae4aa643888b6a54f03f414452a5828e137a951c13d09bd4a862cb929fa31e1d2a8d9c78323654a761bd83790a654a6e1fe81750a6d4a661fb9298a45b48b443752998eca1da429b81dd21414a5e902818ca52b00fc05347df8ab61f7a949c13d22694a4613682e0a51f232c45f524388b2115c2f7924307e5056e3e1884c821b04340ad528d8c164a2e4658844a46b07f491a52898a1e168a943c0412121493e1aa924ea50b463c2cb52838c664282940c5f5077149fe3cc91c6a4fb143c88e527b8e2e0c6293cc2670cad49de0fb81b6a4eb223445a52738756119a938c227063149be21b8656a4db1dbc34a526b83a60da2934c89d1165499e0fe857324694996236851ca4c70d840c692618fc620f292fc0bb01c1497690e8384a4b704f427042ff82ba0bfa92cc16702d2009a17fc32905fd495e471868aa4ab1f0c46f52538dc61dea928c66d08ad493e39283170d4f1a9c3bd524d8cda0922925c1fb22a94926305924791961fba922c83d1172166a921c8650fcd490601b8096a47f1ca418c523d8f421fb410b51f7865e47da335c3290cd548ee05c80e0a473156c91bc7830b310bfe38f82fea46b1e642d352338c5208e2410c58d104148c63c283610e9a48be4798836a3ff04948ff522d911a130a915c507221148a60fa91d4a38b471434552278406169a912c8cb11ad488e0208392a44307248ee521f842e48763fb884ca4371f2c2cd521983c6053290bc72107d2148290ac0c108b1484e395853882b7056c0c552118afe14da907c4eb241b0e7436bc6d9026a130a335c71f02ba0d342ad878303de160445888b31046443447982ff05fa062c0c6874d0e9643e403686190d3e03c4048864511aa426440687eb045e09cc36b866b1181482e09d82e0a3a7198c8e9520981724772903c03f015147761b091dd01c10a1e392816f050e0c6a902c7e5122d480e0b1872105fd48060b18520a3ff047c01351fd83ae078c0a751b3a36616628fdd103031947e62f28390a3ef1e141b051f583fa) (ReplayFast.packedGroup 6 0x344e01c931e99fb06ac8b74cef9a2633bc1e48cfd005e4de41c7513fa27e2b0aa11c7af070950861568216a83f0c041a34eb98a323ae475f541d8ffe215642a87f49a27163c2c6919b1a25506e1de8514a64f175c1569327001a4bcaa0cc1ab2529505e1de8396a82b127436353a380864e8a98cc03901e64c62a09c84728232364320540f80f208eaa06d19b07bd4cf62f280412679502e0208396a72f4e5c4835409830e025a945d28b0cf9501e01590d0a80b1a74363540381ee09d2a00c3cf120d4ffe0bd8578a6d7175c9b5521b83ea1e441b190f5232d056e0ad838282ff02ec0f9921b01c5017e0bf80db00bd423e84788f0a7fb03f414753fb8c52194a9fcd1bf0d154fde2aa8b76a7eb00d410953f385ea451a9f8c70111fa230a9a4c0410bca4d229f7d17f0e114fb60d783488007105430b887b10fa218442483f3000624223d5c7ab10914e562dc9394a7d710e49f4c5e523614f9e20b8386897b005c24144bb810a18cc2074451897a12ec228844f22b54f9600d80a6a79700f49e553e188420e1a8cfd19f0d914ed6170827b044217329d2c1ef269e16623dbc8951089017e02f80930f7e1eda9c3c78f0cc607c48e8d1d106c54db63c691af269f46fc34651d1a3a220ea931d36d00cd488607f848289130dec24451f18f061d428f7c563012207ac3c0832f2442498a89fcac70a822b0285dc72b02ee0c62849c05723e142362c085530d6e424c82dd17f0e093d863c987129e2f4a2c3044eff83a647ba774c5d3269d3afe037841b27493ae62da84769d631f0485d4e8fa11a433a697c7d7022917f602185fd1a8918ee3b986948bfb18ec6d1458b8c5219621c7c5d704250e36313840a85d701040218029002a004c2f2838f071a04642fe849d1b46004c00a80290bfa0bac24e8e1085d7004c00a80290bfa12747658013002a00a42fe849d2076004c00a80290bfa125c248849d05d6173c2dc82130fea1ee42c593a70052084c3f6909b0026403c4d78ff1089a0eda2c5c0290b9e084c3fa87d70fda1e8c24e8491092e16ec2dc801500261034205844d0ffe162c07990351a5e40bc7f8852b0772117426781e90b3e4e1c08982ad260523e62cf857e85d7173c2dc905b1dbe38749f382ea8a4301bc20e809485d7004c86787f3103e1fd43eb87ed10ee0824079802906e623e411282cf1ef60bac08982ef03da1e2c0c0817d06c220e441e88fd10661c043ad86d30d9e1b4423c87eb0c2e148247cc2410496448c77f45fd9cc635142e78dc30bfa399c2dd85cf0b72389c47c8e569cf315d40b6857e9a9315d42bf8cf582da14e247cc40d0816084c3f687a3089a1ffc24a848f1caa162c1dc845d19ea398472f852b099e07a42cf81f70afd17f67328e27083a185c03782130fda1fd43f8909b0f8223641f980970c92145c2a3817b0afa3982239c00d00c50466014801500264f9408c84731b8639942dd85cf0b72389c73382130fe223643f6820906e61a7447c8e570c2e10743f586450bfa31b247cc69d04261fb443b87a3081a102c28b844d08ee11c400684b9077223e472a4d33854638da4d7c06f0c2e3c5a239c5cf1a9234f46a58d330d3a11cc86787f311c21b1c37d8d3e88e70abc69f41198052005c00a801308e6046431dc90d1aa5046607985cf1dd218ec7b085bb0b723a0c15281188fff17bc1e4804d07411f4e30b83f082334ea43e88877023118ee2dc85cf227e1a7407985bd0b760dcc3e98293056e0ac414787ff10ae2204469847508ee12e428b83b9081a3a3c2f783c9009a0e8430489af18da0fa43f4863b1d7d1ffe17987ff1d323a2c54d83011cf11f4e2dc85cf227e03cc2dd93e102331a74079847508ee12e428b83b9081a04643e987b51d624e9c75c4eb19d620f247594eb198da437420e8eb0a27f03cc7b0c2b926313ba60798ee926323ba47b0869d11ee1b1c37d8dd09ec33ba407993b49dd30ae41588dd088e711cc7744f1f8bde0f243054ee981e637649938dea88e740ec6d185bd0b76173c2dc8ecb01e600a400a80130412084c99387ed0fea426c43b87b9227e0a4c15082b31dd2002c0268f5d076e0ee422684b908ea11cc2da8517081a3d8478bc41d07e13ba643b87a30052005c00a801306e61e84036806f1e2e0a3c78f83c91dd20ee425c84730a2e10347b04ee99dd20c047c84f1f98da02340304f17802a004c78f840d0816145c226847309720ee478b88f9879223e29f2ce6327c6416c76f8e1d27ca4f9e1568f7aa7cb03cc01493dea7c7243476353e1a76a2202890c619042644847e953dfa27e433a9eec13d09b54b5e37592d6a11301bc30b841d21120fc2416c217066a20b43f84d37806a00bc69b53db81ee0a6c13a93d1042d4f662919166a7af178c01e8216a7ab1e2c1af93c10e094f4e2f0869f042e09cc9e8c80d0fd94f3e8fb87ad10694f360f69262a63f4c7c08d53c981ee4f229e5c7af070d4f263518476a78f003c13a53c58c4e19629e1c32315e54f0641f8904a6ab10d49aa53bf8f161c14482883f06c54ef61978b26a777148c9d784868fb321343ec8114a773146423b53b7909a4ed63ec8118962b0b9c58a53b3802e008405553b1803602aa9d7c017004202a29d6c0d700b94d869b088f6a71316f49c453ab8df61b1a9d4c0f302314d9621b9364924b186449253a58a32))) (q (q (ReplayFast.packedGroup 6 0x30e427a8c50aa7b4594112552fa0fa54bc01354ad83de52b2a9dc6d32a4154e60939168aa6f064c057553583b60b82a99c013003602baa6fc54302be4252972c55b29be4b92383d4750e0d54c6439883caa5f04840a6552d83da0cbc48793c12a2d54ae2e185c70d0154a62c392170e42546aa93caf907d22bfaa2bc31528ae0c5a902c561240954960ae8325226d548e3118652aa43307438f83292a3f242c3a5551d8b0a470c38e951b913a231aa19c67b28655466543832f170d545e3bf86b70e09545600c8023015d544e1988a76aa2305dc1a254cb85c6532a973d2e711f513663b487730a261c4a030c37b06ee1362024c04900c1543e4b885cc92d325a42e6550d833602baa3cc2e728f109ee13d920aaa171c840b1851e8eab1d545c084eb16e51d5627b84ef16dd1c2e0a284de8e0f1c2c3aa8706a9ff1e0ca7f550982da06d2a83c3230e3e541635b874aaa0703540f455018d7e044425a54ff8aae164aa7ec3011a6553ee2a8855316b153e62358538a9ef457429c54f5992e321435e8bd6995f32bc35e8be2a45b030409a922ca40b1d2c902818aa9e71afc5825285a50a4c12a6ec8fd11e61ae4a6e522d873a1b6491654f1865e2a12a77c16d0ae214daa76c7890b3553ae0488a78a9d309dc85c54e79dee0f3c77254ad866252b28f8d28523e153963c486b925c1538e09a84c0a5c3156c91c833125c153863b487730e1d46268c48598a9bf443c2cb4d339a663b2c71382a51d0553763a4875b0e09536e19c82910591536670686fb1c21358e69c8e0d079e37d26abcd570546358aa6bc7830aa6165a916d22d08b153562ad832f290550fea1f8fc4a9a701843d2c7b50f49534629b853102e24572a67c78d0b3553363c6859285af206c16b54cb865652027d9c1cb08b11ea67d987a8a993354c75383cf1d8d4bc6978805ca98f17bc9b754c5807a0e1aa5cd4b91b41530e5b68557169d498e0179262a9831cbc46054278b7e509aa5fc17702de121aa5ec02f071e0f2402690e2a977368481b83c91fdd1ebe01e87aea67f4cfc3f854b99f860f0c7f754b783e613dc2cd87cb01b952d67a58d6507863d62a59c3c71fd9528608294a0a96307b4197890ea95f227441b47af8f5e5182958c0351d624dea94bc15f252e4ac20dfd0b507e5064618082c8831f063c0df8190a9570ae4a5554ad8ab648e48878190a95712c490f47df8f061f7aa54c5390af1529e1808344a94b28b41728a22a5cf2064973549d88760e4aa49c07729394fbe3c493eea8cb05dc18d508da8ca08926d6cdad06bd416e6a994931d4d36b69e087089b171ae482d859a9afb1b5484647a99b5a362c6be416582ca1ea2a51c055099e0ee2a50c303051d527e3bf86b90e094f9600993e4a91b3b2c14c8e829627523458982e3167152760cc80a6a93710544834457883a115aa40c1f52901526602b83b6a92f20e440d92e6a92b141c951549387863acaa48c4c311122162482c02d1a9d070647d8905103220fc16b81c106bd523e183823ca91b0b941748b08a9172c1c31f8af6a9130e74261548781fa0a32a42c1b10159520e8cb90f5108152063c89245108151fe37d9052a8fb2bec5b686b916d551ee01080a6a7df13dc9f7859aa8f31b543845187a30e42ca8bfd17f0b3551de21a9106a8eb23f447254738d720ba47a45471a8e20cb418f8b26a8e32c5c1938b3aa8df01e4055501d8d7e1af45c44e1f9fc6407420b8e1ea8db1a7c07882749e2f3c5c1c1546b823651a60078096a8cf23ec3825465803608eaa2bc08104754d762ee935ca7b71a8c9ed4e8f806a3a3a9efc03527bd204e1588812850b172c14253ab8ba64eaa1aec1f106b9165629e8594a81301b4a0453d385464f4a846c77f21194dfe2ea937ea5e70ab497952e583de4b92904c1f12411439627690e48fbf0c9c3ef543b894a515aa1cd43b287150c60f99430a43f178c90f5421807250829f3c03727cd4c7e24b931ea7c300dc9f041d186a2074296ec54325b9518e100814ca42f058c90b523b83e248ea8eac1f323a9470e2a491c2a8c3178ca30438f805e0e3a69bc03d1a6d4bae19492eaa59307f496451f783da47da91cc1ef247148ae101922a91ff082c47f48e9841223a2420c7911081518601e8382a8bf0d0c1a4816b063550062ea9400a8bb010421891cea8b701b4a2cc619045d515e2ef83cd07095156291840ca8a7002409652a58dd64a92846c4f321190b5636a82d4a8a315bc91a544f8b324aa422c544d82da14d2a25c1fd0b45512615682b11ab1511e02a83b488ff076c0ea81b4828300740a0847ea88b15c4243544380a207a21aec35d22262472a20c1f9018a07a26bbcd77288250ec1e48fc0a88350e46bc4d77a88250e46bb5441a8763ec2a1fcff1078240e2a1ecd5b1a7236848918d529a2703c46894d339a660a8415c8f2a9a6734cc733543b879e0f0c7f654399b3e0f046c354378d4e0a3a2c7c58f019207a2a12c4ed284921ee453887a857b09bc15e54359cc23b1415c9034a86719dc2e652998ada0fdc94c85a703a6075c29b876f214150c605c92b5235d248e3c88922a85f02ec3318458a85b020c295840ca43f00f490f542b80f208f2a14c1fb06d14db6331936ca84f41f40a6459589ca247c9348594a84b1e2496a5371890616f49b853b98d3e09ca98fc0f32771) (ReplayFast.packedGroup 6 0x4724af2835903fa162408f8149024a033c0f48169141557960dd81b508fe05acab98342abbf07c48ef47078c0a1c1c92855d98b720e5aae9d29b22cd564e3329250889302c42b9926703fa564c22492c31dfe03ac0da80c323fd564e2b99267123609aaa3ac1f106c14cde302866528ea4c02616cc41063e30b2400c665048e2004928c7872b25349e33692511a4e091a8eec54708da41227e5c58706a219b46d6d337048d11261bc83750b9216fc3298448816315cc48d80b0965b198c3c386050d1a2394475888d23b925c6ae98e628eaf00e410b87d5022502c62c49267014a027405195e90a22143c13595d906b2141c27180890ae607f40588757036e05b40b3848312e202740528a0b8436009a4b8c37512de25744b1897112ce2594302846d1cda41142568fca8eaf138c18e819903d204dc09d81392bbe1d5c83e895b125625c44a981f10c0a36b23abc96f20f902c605981dd01a606dc18e80b1142a2cdc5ae8757169102c65968a071412285c5078a0b0f1e181433180b0965b4c2459c8b3116522cb436995e4abb30d640a4824f218147764398fb2a3930de41ba85c90b7e194c2204cdbabb211823abc0bb03e2477407087570f161f1466d886d239157961ce95e4abd315cca2555e795ea2ca41968b4cabcb44c48e555e38cc6477aaf0c6d309de5222aefc95d004d57762dc85c10ca551d6a3a868cabb70eccaecc3b900a242829e1caf127862c1aaebc0430725101e3178406abab18943295595867e50a298cc7872b29349e439880899df33bc693411d840614443ca864a822f178c24d9318800b04740028116a70f2fd45de8a27270e2f929d2c78d27493fee82883c91ff5574e72483c11ca931a63c6878318d15746258925cab9f3d2c1e58f68a1cb14f48724d4b8bc6352aab3c7892acd4856336921482831b8c0a0543b806250eaae6c02f04294c5e2ee93f484f71b9413d44518b0e114202fc02b00bd3226079931698fb31f46448c9309ca322aae5cf6b2b9337942118f4aab8f190485f8380991331f42798c8898fb320464184ed18f9473e21a91ce93d327a44f8846d13bd0efe1df8fb1078a3f02ae2c081061604140bc43bf877e0f2c7f655c3a1523934253848d1cdd57068a98442914f15944538846ab7f104c701454d8a9a15646644df7893a37daad9d5bf2b6638c2adfc499096238a2049c1830236003c04955bd807600f471355bba0463f9c1e48d98a7f31e349fc94cca3831e348e0868a91db23b4ac8558f8bae0f240269052a3bf477c476c8ed2b1d4dce0399372ab73124425190489cd712a4250848f1cd536ae25584931b5556de7668e2b093a3b6a9ebd07d230949769eb85e3007a4972adac5df1dbd48769eb921d28c1352e2ed85d51db9351e76484151d793506ada8d411a8e12646a555b5ab6a12c424d8daaab6b360c24e8d7aab67126c76755b18d3e1b22ad7c69d0d9156b67548e25093a3aba644c4e9191156ae92d8514ab5319dc87f955eab4f3d2c6b283cf1ed1539ea738d5aaa9335bc7ce83cf1f01095e12b9548a1c71774829c02f21c6085a820d07d02a93f368208fd51fc6123c7e65041a0821234252904aa083414c24c9040ab4b1a74361505b8d5a416a548c06d1521568e01c8d40ab43177410b492385ce248aacdd59b1651567e2859108ab3b150c64e559b94f20c8458c5599829a054c09e8514ab2f4b4c2415595a99e18149a755938c0a1a32727ce6b0932393aac8c78f06c51ebe2f187aeab1f1e3c3455245a99a46fe8df8688a1e7491487951c58f1a4712ac6c1270599562e0fa87910b3643d48ed558991da477aac3c1d503c603aaac2c6d3097d560e1bb837507b9147e38e815f0a9e147a88fd239223e0bfa6c5c7891b1553e60ac94f8a84b155c2cc517f8f1213b48bf9424ab03076c0f1808720f90b5616a81c705f947360f991ccaaff1adc27985532541307e1938c1ea2a3463c8a851cd812215648e6557da2324b5a553c63f26090c961928327154d3d1e2b791f29e773cdc7a384151e75559e3c59566aaf7158c2a6855f199d4f0635c877f03e20ba498592d5a7824b52abcc2b31ccd55de7b486f91ed955d67b294a5a05e1bec81551bb978e0b946054c238e3a308a552c5411549469618c93fc8ef323cc3a347778ef21ddcaae91a5044903768dd80dca527142c949505b8212121a518d05b055e50fa50fca1f294a290250fca3105d20b9c50f4a3194622c12ab9c12722c555c608582c8aa6b09dca9a83169b5b1b541738daca89f1e0ca27556f83fa192a517c6d3145d500e34f9402aadb491c108556b81820922ab4c3c1273d559e3bf8c66a50b156c94255658f160d7aab1c63f20b1394620b8e50aac318fc8d9555f8192118a6d6c78b1b595576029953caab7366c7f483c920554b7e10f92deaab3150c2aa8c7eaaaf366c7de83cf205555562f883b2aa83395c73284151c911c2e553854318c50a1610f828480c301843854a9f863e0cac1968a9eaa7f17749314c0f85d2303aa39d53f2a8213bc2748c36932327e44c8832d28e554f63bc876f0eee1da4a9e55538c56102a7fecffd07863f62aa8c07700ea07a2aa7c041014d5536009801501a9552e02883b69f671b4c1ce8fb309855526316823aaa8f0f7c1f2850b0775551604081e8aa87142c9515541987e139c62b553f98ba)) (q (ReplayFast.packedGroup 6 0xef47928e371e323c3c8d883d90b7a3cac7918e830df24c5c3f987ef11c2232c307863f0d82123c9ec8f208233575c71b40ed80da45aa046c41d084a104404680170042213c2dd80ed08d6598a08ac2b927bd03b6208808d002e0e4c1de8d5f01da3a0c7918f211e4e124408a40ed8822023400b839301da357c08583d91d063c9c6998f0f1e1a52f40488e8e811b3c1c6af841102161074212863701123c4c74284e31d0202341c8839302323c82046c425083a357c7838e8509c63a04019808c9d0b3c4c6af8f1b1d0a0ef474181151e4d3a166af8411021618dc0448391072604647968e851e3a3cba78dcf1b1e0e1074abe4f1d87a2045278dc4251e493c4e7838d5f083a1094b008e811e19023679383d91d063c847878209071e0dcc079804d297a1fb404687a09e1b3cac24e8f209d03457478684c71d023c947228f1c9e1b3c6c7228f309d03457425c8e811c8a3c4c7434e819e1a3a02b00cf07083a10942488f211e4a55f67228f189e1b55f47864f139e2655f6b0093229e0f357c208841d084a171c2de884f07220054abe8f070922598e7928f1928aa3c82abec41d08223c9c7418f191e460e3c20583d90fda113478787a30ffd3c1e7938d5f082216f41c883bd1d0604562e88033071e1fd493187d70f720244031800d0229391629184869c6b0a8c15a82b91c6938e671c82a105663c1a71cce45053638e29f0c51302a541be101906ea6630574194818ca52f153c94b4a9d8f2e5922547d57d21710c965478a9f064a2a72995c4ab27c1494e995829b21321fb4867458d8b1a494a8d4c6a705211c2634e80f32661070e004812d029246a2072c3030521037e06f81c301c913563c38839107623f447384d50e11598635a863d0e8d22162cb84b7110a22cab2fc78502be153c9e6530981764c22b12c53b12352a9e3c08aa6a37f46fc8d74161864e0582afbc4372c49551611b807d2a894d3e332878d269e0592adad5b51c2132beafb94f3195d597682d92d6acb710441ba8d2f22011a8e07b86a2a7a303dc9e886a2abdb175c10855b59f8a108c81d55af9f82108c81b54dd8c4e1032a4fc4432bda112a9b0d05b05894d0e2ea95b4a45b108c76451f1a05a401c20e8e089a5f17242df8650921f16e41dc41e58dc20b820ecc1e503b2055247dc0330302025a413c5dd1a1e4c5a40dc66d2459206630c8648902b2adc652855b193d1d2692a932c8947082c03687a088ef17849b095ae85fb1e14174890f1072537441b42d58f0647c2169c0f3093a1a7423b42bd8bca4d0a15dc5d7071e491c78f416185ca09bc36a871f0efe1ae416a881511f6242c15e82bb293e1c0c3a5874909461744169882725d60bf40b08039042634bc3fa42d384de0b9436a881b05a50b5640c882305a94a862ad81ef254143d60b290f52b2159662a3891eacaf227444551d983de47620b8c17502e1595609e90c2aca707dc0da55658e9648bcab2565188c25914850564f91fa545aa96c2e72a59592e0bb9213090a592ab26c1772c971cac18b564984020da2b23c91706c320fc1b051358dbe142489a55f18ed21d9caf8417182e2009ab22c1dd08ba14e2b21c2030b51192e101864a89c31184231877303c61382b20c1dd0a7158fe3b687650e1d484e0bb92128e471c8c39385ccac7b19cc850563b8bc212543a182b52b5d03260648466ac73010c1cb56378ee6116c27056358a0e3322b19c4c70a4651542e38480ac6318943138530996f1be465b562f806e584c42e8382ac5b1a443bd43f58b0e160c039862107e92296b0b88a52c3158ae33996298f261a52386c6df0e19552e22e954aac4f422435f90ce96c32d8494c8b7c90ab21541cf562580f6588e01f80aaac4301ec055561f85725732b09c5870b06584ab0ec1ad252958662c185812c3121ee2c185850d3a11c22b2c5830b0a1a7424a856510f611c22b2c5830b021cfc24a8564ac3700748ae51b98b06161424c869d23722422b0cc73f0ac946e68dc8470ac2f161c2c1861707d90e7e2c38585073d585644b84faac2701bc1f756118306159a452d09b1149505e0219416ac1f1e8c99145a18f321682b06c7992281582e02185e5085e213a351c6a304e5582637f83d10c1d581e00e821f0511581630b83f2ac071fb41c7560190ae1fdc1c740658a1a019293ad4cf24ea130a8bbc67322ee4aeaaffc7410bb2190a693c0c11a4d57f61ab86e10ef557e602b95f88b47080c2d155fb8dbe1c3a831d063044957e62fc83b6a5670c2495954f5a9ea53cc5e686b919054c562f09314a9e71adca7946a58d521a943bd4ea9892a3aa2766c4991d9957de6528bdb0d72328a83bc77f0e3e0bfc83b874aa5ab07c43c592d506c557d638e85470e8d4a7e3c185530d7e1c7c94f8592a37b03048de50f383ea43ca97fc6dd0db617323e7c78f11421f3c97f55f38c5250aa7b7c7972b293d3e7b78f7509323d3aaf8c3a7226a078c23341658f1a4ba2035c06b02c9467e3c392e9116a22dc47e88e70e0213563af868c80cf135402a83b880cb1b7c26f400180ce000403248af8bbe22bc34f919eabdf0cf496355ed8c4e103aaf5c5f50ef530b65d88c2cabd345240da55e5888e110c505c5e5072d16962778b2c8b131e5428885a48893049408f8359019e07a40b491fe8163112412d857303fa57a422480b124ce) (q (ReplayFast.packedGroup 6 0x1ac42db88d90c890636194877f0e3e05741a689192a421f9441f882b0d6a06344fb94b110224baa6acc3290e3e05741a6837506f219b448c88c70fca23cc0c696c12ced0736548966b2a1e1dfc38f96b702ba0d3497b96a11c7225f449689df03d602e43328d59039a36b26acc3db06ee0de41bd909513ba4a64270846113ca19748ad4a91ad6e543c548837506521adc1bd8cab02f60bcc6ac835b068935660bd85bf004617241ba801906f2256c132865304c6029c2224a9182ba5adc38f950f0efe0ca435b90770e96242c41192eb122a1f8c488888707b605ec0128019021604b490284b7096a063c14981eb01ee00dc036820b08220dac1bb8a911ab23aec1e1804d29a55b26b6485630abe278ab64c9cb0ac22702b5bc95f02f63d32a9dc5852a751e963d28062aa371b4ca8d891eacd7543c1bb837b2cd524f61bb83790cba198c230893cad2337d4b5b8e0692f31e1c1bb837b12f2231436986d52d22270ab63c8c11162164ab62c46d29c559ae36986d52cd5260e331866d130526ee1bb837b0da61b544dd56c386f20dec29c8e790a6123264648f1eaa1f172c2df85c90b8a543ab60c63701121112b5fce6709323922b5ec4991ccd5aee1ce8fe6ad7302446fa56b7893238426bfcd7f1b1a0f046d94455916221b445a888d2bc20e740e58454a66f1e1c99b56b5865a0ba4420565b86f20dec4608c1d0e3a596a4c3c37706f61b4c36a8986ad274b1c3b2942892a30cb44a8518d83e64632b2fc6652631545636a8998a3270ddc1bd86d30daa5a4a4f2c5850b0627927a6c4110b7e17241ba83790cb254524fbc329232526561bb837b132a4b5c4e7493986ee0dec36986d5127126ee4f292d713351de63bc88b2936f0cbcb2f498f9e9a12942468f7087b726ec271837506ee263c1ed89f7136d5abe1a583512d1a26024c7c98f09d61394b5756b3873a4852b2dc9ef242626a2ac1c78f0d1927de4fb89dc93c3198c33289d325ee26024ddc4e32b06263c4dd84e709de27824ddc9b109d204744dd49eb86f2596a4c7c4e3131e5acc4f389d909c6560c4d984f5023a27aab59c9d909c613c4ac189b29f2b105c7ca56b18f2a471ab57d6af1361278608e89e0ad5f138cac15261a4c251d2b56c66513a95aae4d3921313c95aa60f6815f0315537e38e87850e95263e1bb837b27b907860f0877a930f261c96b898e90275a344be48118066204a13ac2f504ea20448a353cb82d60c4a06ec18f03d60372328ce390ca148f6104803500de48f29add35b11ed4b8e10485dd0c2e4b8c10b4a9f8bc64f2a4dfc37506f226fc7eb4325864a2a7aa4dc78329bd33e601785dd19f14b963c192e4a02f185c20a864492bb0dd41bb87a912b93c4e2f78f1292bb560c4ae4e198bb6526a4dfce19082e405a4bcc6650cc625e497b89bead4f176c32290bf120d5a961ba837b1c9a3f5c739ce730936410ab51c26512b55a861bb83792abd570e27195c2ad3f07cc070569d8f261c3a95ac1f3256a1662b4dc1f3238147262b991c8ad3314ec3a649b5827a26d2934c55b03de1e0c27291c324d2165aa8ad515220138e61bb837924cd38d671a8e38ad2f196c45b8598ad2b0ddc1bd85810b0a161c4e989cf0a0e4f724dac37706f6141c26d499f86f20dec4cf921313695a4e4ce92d713cd5a4696b8992ad1f1054804568d84b6256a49cc93925ae2502b45cedb1d0e0a6474a56898cc647124a1c9430ac2156c4ee4943927e154c4a156878b7e172432c8694ad0b09dc162568382221afc902568186ea0ddc28783e0acff15bcb39531989ee4c62b3ec7a1026211bc260567b86ee0dec09e850b09b559e61018588acef0ca498252f78cfe59da907c39d241e13ac97b567786ee0de40698468aceb40f47e88499209927de1bd84f109ea139c4fb8f2d13cd59ce0b6929cace315742a289f2acdf0f247da52678ce611828e4d267239142ae06990aaacdb07dc09381b6acd7265c96b89d8acd3097c11d551f8e3a470c3bf86b71136547a823cfc923f2411ab33d2232bae06d20c8c19105992ede0fb92ca864b0cbc1924a9f864a2a7c5db550983ee5422b32c5611575058e0b191ea9d130c8cabf4e219eda3b2c1538fa0853b0a7415a8e38853b0a74718829f1c410a7614e82b71d11598e21990a0ac0715548ec56018a0e4472ad7c1ef0a864622abecfc52adf399c24d9026aa070c8c98251b38ab607bc8d954ed86fe0f4aa75c6230c4a1deaa5ed5512a054f1e2f193c6a8ff0abc1538fa8a84704248515401882a3d7a9efc7952add10160668404a78f00f4a11538b9da61bec76a528ba8fe413a065c3590196020c0f44f4d9e9a123c7ab516b8bea1b7c1dd513d801608ba85bd5af1c193cc621b938a812b01bc04a4c899d2e1be474d449189223222797c2f5278e08c2202c40521410bae1c982eb07213cb609e86df0a1a137278ec1f329d93c6e235914a9e3344f40024f13879e4a2ca004f0d8a46416a783c20121493a3e2fc90b904490236211808d1e113a16a758a089d0318bc294840c810b0214319823a9c6f1a9424345778a56065c2bb411985e60d12046c08d023238dc20895d6823304641b7808d083a109420883bd1e4a38dc78c91b10b9e16f47958f2727b23a0c2f78f2104121a746af838f2c061fbc3f588cb216d04662088425083a023408c8f270ba2) (ReplayFast.packedGroup 6 0x160ca87877f2cd60f6c462889110e63ecc23a493d87b60ddc7f8844f07824fc2409c45506ea0ddc7d896811362199e1ce8475936a276222ac37906ea204c7db881307b6543c4f1837b06f2007c4d2921313b627742a083611162226c8f5871d0a3a03d42c1877f2cd616dc46086690cce249c011836b02321ad435887eb0fce210c43f838108aa11d2409c9dd07b6543c4f1837b06f2007c4d2921313b615041b085830efe22c438e966b0b6e2304336897d0cd2199c1bb844f08a6204c7f8950f0efe008c493836b0d6a1ac43f5884307020e1c9f38031296e0974496481386ea0ddc7d846518d6a1ac48c345b786960d444094593936611b44cf43e98c6e109a1b0c7890b25008e011896306f2403c11fc37506f20dec7db8499200904661bc900e804708fc4b18411003e543c011837500320de41bd811906c2145c909967f135a1adc1f480a925fa3f141bf850f133d0d8608c823f1c72258c208950f06c21adc1f48023003216dc8f29235015116de1ba837b0afa06b4abe43e986ea19442db436193e60fa44eb411992c60d84a87801f06f60de449e921313521e241ed896308220dd4b6189ad0e2e1adc08c8fc4927b08fc71c8411127a250c4e885751289257e36a82e70e09251e2369026928b543c3c4896307b60dd44eb86b70e3a04647ee494387d2258c208950f0aea27cc35b9034927b27bc1f489d2847f258c00f837906f608fc4d5921313e224f44f4837506ee0de41bd84e113aa0fa47db837f2cf626e249ed50f12c608fc49e86b713f524f61bd902692771adc8134651882e3f122dbc37506f65a4211fc9630822543c697823f0d6e18fc81d423f847e258c208801f004600641bb837906f626b4909857d13e627ac0d685b713ae557c05545b786f20dec1f4900f1cae1274802423f92c61044a878d2f06c208fc4bb436188225b242ae8361128d08fe35b9562803f007c4b1418daa06463c8cb41198aae10543bc94fe803f04644bb950f003e17142ae818d047e16dc48b91930efe0f6c48b9507133a2444173964e84d3387c8bc8fb9083a37f211fd50f12ee04640c68f4d2cfe007c2e28269047e16deb46822484d31adc1ba86d30daa194211fc55d0d6e1dfc1ed9507122223f4a8b82e7133626d411f8998831b16dc0c6967304d106364a185b706ee0dec96b811912ee1574a8786b708221dfc38f818d069a0f6c011801912be59fc4a085851276230449e80af137d24f632e84110b3a24f4b43894492bf16dc08c8411004a15fcb61813b2ae64ab24a1c5b706f625dca87818d004a0de449c967f19ea464c48b895b0eca250a2dbc2cf023225dca8786b706ea16dc369865193763f141bc900f082216fc2e483e9082a2654328903a8b6f04644bb855d2a1e1adc20885bf0b920dd41bc85b720323f7420a865920b116de1bb837b25ae25dca8786b7023210441ed83750afa15d42db89eb036206b4b528cab0b3a0c8ca14895a8b6f38e42db896692771adc3bf871f1216541c3a5895b0fcb0c7489945b78aba1adc3bf834d047e273c90b95290cda226c4bf890b2a0e5a3211fc55d0e3e0dd41bc837b08da59647e790151136105448587468233543c4bb877f0e3e0d341ed837706f608fc08c967f0b6e27044e286b70b06151c3f292d713861b4c8ee846d2cb2410c44d88330b3a242c4bc88c50e8e272432e88418c6e1a523f2c5b7138225dc11f81192cfe2714a8783db13261b5442089b5138516de11f91c9023308fc4bb85b712b60c8ca87818d127e1adc08c83db06ea0ddc7d48f911f12143c6ba83c31275046608c85b792ee543c0c6893f0d6e0dd41bb879d238e50fc49d423f847e09a60c68934847f20ac134895f12c659cca8789770b960bcc01280230b920dd41bc837b0d6e154c48b91750fca5a34148823f1e6a3bf417a8fad0356110a134c37906f609a42ba8cf50eca543c4bb89c1138e245c4ad80250b6e250e09d9595255916de1bc837b04d215d467a87652a1e25dc4e089c7122e256c4c981612b2a2632134c53b2a1e25dc3bf871f069a0f6c2b887e50b6e59ac4ee89970b0209a22dbc53b0ae216dca87897706ee0dec41589430d9a496a4a1c53b128616043bf871f069a0f6cb634943922e5a341bb837906f6250c27089832d5a25ea4a1d6a3122f1c7c0fa8e889057172c2df85c90b8a25a22dbc7e512ee543c1ed882b0b6e279c8c989ef133a2106b6296572cb116de3f285b710572794a8789770efe1c7c1a683db2cd627744cb826990222734415883d118a19b44be968d064609a23f2d50f12ee1dfc38f834d07b60ddc1bd92d713ca1f94b3589dd1022273441588c50cda25f4b46832322e520ae45c859290230f6c97b96a11c7225f449689df02ca19948c047e586ee0dec96b89e52a1e25dc3bf871f069a0de435b87e513ce464c4f7965908da20cc80a8ff7118a113c4f089d31c7227d23f2c37706f64b5c2dbc9652a1e43944b343618a7659ccb38426985ce21020c6c97702f60de41bd818d0a76250c2a7856113b64a7429881d30eca169a0e6c20321490636548950f07b607344e6818d03de07b40f589dd12b624b44da879d238e09a44ec89b1165a277a0c6c1cd2d2a2a444e6966b0652543c3bf96b71ab225f4b46818d0cc6199c33483611522249c194950f0efe1c7cb5b841106d6245c3a590f92cee))))) (q (q (q (ReplayFast.packedGroup 6 0x649764993803247fa4c8c01921e119e600c86788467006411941438032050a4c6c01920f9051600c8144804f006401345cd803217324c3c203251126163029300930757c48e349818d7e154c3a541e183be07820c6c7850319254e0f7895292ff07bc972436383e20d8a49cc785127124d6197893488a707bc22946678942199a4bec6652b050c961ad8324853b0c7414e497b80ae3a3a4bcc4172c5d25de0fa90f492df175c9cc481b89d6206a495c16f125525a6287906e81cb041407248bb806a22ea4b3c5df265525962f1934292c7175ca1049618272427215ec42f057925763c88c6892b701e495944058cee1012067c019019d024e019809292ab07bc8c449538f064a124a8d5a901910a163728284929b1e0c970454d8abe15324a3c4a92b711dde2f98776928b1e2ca3c42d785ae20e24a1c5db0c8125068ed9113048d16260fe85730b1124fe0ea836880cb04f4032493d83e2564249dc1f12bc524e61919474923f595c48f49379f5a3a841518f04926b153ca6f4751803207fc09291ff25da0264075474f8ea21d4c3a7492f8eda1d9c19c926b062d24b619d90ba92570a0418d492780323bfc04f9258917f131c849482b862e0c4c318940e902706b403d9206902316c4a0947d9992a2ac42a78c8e8f5300ec07987d907091aee72690a92b8639ca1dfc3bf0f511ad690392fa8cd3411c709841d2021199e252848f1f91172e250849f09163f3a2e4c54927ed17166f68f9b030639022dfc57f0a6511d623a832d06562b1a23acbf7065e2a5a227c78f23a10f6e1ed8d6b07923e1a1edc3c3078235ca1bdc5df07090de63c890f286ef4ab429840a38db25b1200cc475089e0ddc00c83db0b9616fc2e485c506f20dec4b7896312d225dc796855303ea2594a669173116222dc18e895106460cbc44d865b12aa24d4909816b03ee049c4b3966d036611b42ba8089014646dc881892a88eb113c1bb83db0b9616fc2e485c504ce24ac4b1896912ee07c42a994d722e622dc18e895106460cbc32d8955126a05ac0fb8127036638e4044925f12c10dde4ad826306ee24aa229c5552a49113e08e801886ef0064b51968d07b6172c2df85c90b8a25744a6896f0a2219944b4912b02c90dd610882ef04c320743f7423f8f2e1e4c13541198696057c9e740dd8f06165a012c33b2851008e35e82e925a9007e35e92d4803300641bd8379003e26b490989f301ba008c4f6846d08ea27e411f83772d760982011c01908ea26d44fc401980320dd406e950f0d6e1aec4da80228033543c11f85870efe1c7406e86b706ea151c69680252bea242c35d8119089e230436a86d30032199c4da899886eb009406e950f0d6e1dfc23a823f0b0e007c1bb837906f626a4b579193242627bcafa8ff11216596c227900e804b0de41ba80250a7618dc06e85470882114a012c66900330374a8786b70d6a34b408c823f0d76113c3bf8587136a008c38e874b0032242c46086d32a29008e11f801f00460e74130402386f20decb5540198d6a0374a8786b71a5a046411f86bb089e1dfc2c3874b121623044da80dd0046007ca87802500321b34369920b134e270c13b80b1130e04b449c81111ccd1aee1bb8ff08d6b0374a8786b70efe11d411f8587003e0f6c1bc837b13525abc8c9921313de1c743a58911121623f4b2d95170cda2604b4682e704322672334c66908ea20aa334c31d0d6a26d419780dd2a1e1adc11f837506ee0dec40886688ccf0c7406e950f0d6e08fc1ba837706f64b5c33386bb2266256c19788119f8a3fc4813826109365af41ce812712811aee18e86690d6b44cc4ad466980460cb4197898d239224da333c37706f64b5c06e950f0d6e11d400f83791352279c909894713dd11d61bb837b08ea4b5c1ed859106ea2574328c3df0a2916de13b920a8b271c6c38c88be88eb007c4aa83db2a1e03744bb855306c222d447e88b90f1208fc2c3837906f6484c4a9834f0daa545c173968d12b6164c23a88c48b2709944c144e18daa0b94a8b44758e3a259a22ac605269d114e011801f06f20dec4d0921313890fae236836b8982071c8db423f86d6037400f950f07b60dd41bc837b07d608fc7e290270926126c81a96bf08a61dfc22a89a313a6484c1b089d10af222cc0d688f3088a18dcafa445587d6543c1ed837506ee0de41bd8e3908c6118427081dd03c619743b4876f0a7215e44f49573035a06bc22294290c6e256c9fc899088a70ddc1bc837b135a275c90984e113e611b44f6423f86d6037400f950f06ee0de41bd86b70d7608fc4d689d713f2484c97b96a11c7211844f98985125e27ec32e853d286207cc84491c087d70374011801f2a1e0de41bd89a11396271c90986b70aa615d481a436b86d60dd41bb8d7686d726d4130c0dd003e543c1bd9681137a164c49d40dd803e543c1bc837b2cd626944f192130efe276c2c1871d0b6e03744e692f71c7220444be89df13ba199484f860504c1037622a80dd04c35a044d840dd90260de41bb80dd1fca0f0480540dd9026543c4f1877f06f60de400f89a52426276c38e84550b6e160cb3580231382249c1b5837707d624f435a86b10cce3f9c28c8feb0ae624fc23a86630cd219b422989df0fd619444be826110865a34496838727ce0cbc01880dc88eb16dc1bd8379003e269490989db0e3a) (ReplayFast.packedGroup 6 0x413e4df83b49fab0c0485c4daf9b5e3f541e7904ea5bf12b4725528b9c9612c48ba51a98c4a1b9e39285cc8b1b163437385cc9cb746a46324d8b8daa0b946c54a5f8a8e31824f2c53d0aa6318a2a0c9e50a7a150452f47298e521732143c28706361cac2404e51a0761bec81b4dcda5b64a2a6e5c49b0962385a6d6cdad22b936fe6df8dcd093237126e0ce511cb52b466df8dcb082a3702562ccd119ae156c5624acd95a2154c56652d38df63fc41e48da28dd335947b483c91eb11b9637486e50b994b4600c92cb82e214da959c4cd233518be317877aa5431bb43bd529d8ef60c6c35386ec860f0c1c0f44faf980a0b9461f44d780aa135a7d3c07d01a93d267a4929d1f5e1bf47d3529d8df61bfc7d4528983ee06ca942c6fb1f113dfe6b792851f3926964d2870e9adb05240a581e887b70f6c6b68f7ea50b0f247c55283a9b23792940d0a124db57e46bb4f499e923d1437c8f40a4d7191c880482b80f220ac11b51e580ee029a6f8d1e51be1497e67586a705b63bf42e6525b80ee543292ccceb03d2050c726524f83ba075c0db419b834e066c0f444d189a217dc16f924d8a261bb2923c44d0c8d264603c899125293e3e8bc8e269ae70ab4990499180f235cc0cf8053132135b67c783cf1ad948660fb8820a42f1bec902c96f248e16aa8ffc5ef1e2d456e8ad8fa0a3eb010421e80aaa3d7133c1da4f178baa3c5a8f2c6fb1be5477673980aaa3b7269c0f451d181fa009a8e4c0e901ce07a27fccff926f546a61728c0895df2c4c5778af305ce2c128d3ca0714060b9c50b51978692529c1645193a3021fd28c7c1710a6946260438026a30f0064298518180661f5c3e0946aa2f30ab41588eca841f4d5c1074eb18e8a1d0c81d4095806a3ac401a8094837f185c0df5165a6f6128c3de515b85723902878d02f1cbe407c704902d21e23b0a88ac6a70519440e317840e86230c4411e50f99ece3cf43a28f6aa1eb3b2476287451d391f4600c8536823703cc0c1803314a21f4408d50f38d3a4c7a244d11923c21222878c0f302290ff60b883fd010d43060b9802698fb3b140c18dd48eab1d5463e4aaf8ab61504557416f82e605bc01344d789ae4a02859c083081942be4ca80eaa153075c90c4e3586ae04ec0f44e23804205d48578538936742ec82d4727827a07dc224814c88d338d44d98e2288031004393964108d124be13b8339125d42761ec88bea12b0c0488c508f8ac235623a7c6b70ac21d3a844c339226541f62f194c4a0ef092c042506380a6013c0f4504783ba4454836867708cd39de1e7925c923f01341e4891e9cdf177c8d34e539c3e393e0c981e89c97393c7298e6f0956392a729c493092a394a727ce4f1ced410633990a108ca468280ac08103d13fde370870e9f931c7c19492a09f7307ec0b5833b03653ece5a48b3d0c7e2d327c8c2b92ba13d3620584090c5e14d278cc6df0a121c4a677c5dd042126fe67789be8be333bc2f849cf99de273a065ccef01953c1667794bc9dfb33bca754e3799de38da5dbccef176d070e67781c29d7333bcaa24e8f99de46a2744ccef2b2d39fe6779436889333bc2244e7399de5542352ccef0d49393667790629c7333bcafe4e1f99de514a6efccef28811a9e67786a69ba333bc965499199de26426d6ccef25a535d6677924e9ae733bc8604d6b99de4592337ccef0cdd002667780088ef733bc3bd41e999de07a26acc77f2a0934be2329282999b33bc4df83b69957174c84786c693b34b444ec470d8f2a14143864ca7810a478264fc00d0ead31a65799483160131163f78b7d91964e7a5b2c15f2b5d2cb627984e917f52aee5f984ed17dd2ae6017936e956f042c0a64a9188461eba547c48d278d2966010823c94a3426c43b8eb8949b03c44f749fb80763c624fcc035262927d657f8b010a822c1a4f9c5e1054656c24f8c2b504221fcc3f888e111b21b242da9124915f0a9445749efa16600ec9db49ed99a233342a08cd693d713b466b49e996da15045b249e78aa614f45be49e594b2154c53349e380f2097c11b49e194a2150452649df988a150462449db93b6329c6568547193d276e4ed85530a7a32a24eec9d9195a329c2a78aba93b732942a08c9c93b327642aa959c93b32ae429e8ab68cab171c2de865493af004c9d849d587260e4400985b9076d274e05d924c93a31afc2b0874a87d724544198911111a0faa49fc6d929c524be497953505c21d9449f49cf8d2658b24e6c64d0c9e17324e5c1a510bd232646493228e130ac438447ab8bbe12ac20f873f0f5624224e4c4352909271e0938152938b37446f582a31bbd270e3c0863f261927063ce91f4937f0154a2149bd812247ea18bc1770e564bbc24283169377269c0da49b98eca49b24dac1f722da06ca4d9cea5054a39fa068c0d1004d26c60f9957e813f026404f898c91bb1784157935b275521fe43f88dc928b19b4ab541c18f16251417386d5038126b603b953693574bbca3b9212935357e454747518e3a150446088b101b9183e08f87508c1b1394ac545ab8c1e16ac306491f805a018a2f8c5f12bd51c8e48f80a28a3b5614b2b851c803300643914171803205c24d3c01924b1269600c92fe8893006422449a3803241024d0c01927ad267e00c9580933b00649da499b80324b7a4ccc0192a5d265e00c9432932b)) (q (ReplayFast.packedGroup 6 0xa42362c179137d16be36585af0d8955e615a8f3c84af01e412b547f9eda0a8c7484f758dbe3d8276ac6652389041608283189d3f51fc74f82ab1da93d067498f41056a3dd2a69c101051d31264cb8460986317242a994d2983f307c624431f863e0cb4618432b865631041988aa0a207112c222852922052ad62e3962e86570cb41958ab4985b56fc1dc4bb1976230b45eb5553856a55e28add15b1d39450634a91412aa556b6ad995ac87f3570c1fc966c9c8f1674723857c95873efc90e8ec48a9b1534561546ba8d63a0ab3fcfc505463c22234d21d1d8212647654233820208ca14ec29d08d159ee5b68b2f065e29fab3bc78d0f02334aadfd13b0be10fe621095be87530ea41fc85ccab7311948cd552b835206740f4545582e214e29abc1a5033207a28bac77326ad3f3e147952b1cfd392e20887ae82030404adc4e4780321dea6e0d1751c9612bc7e74ad195a2370420e84231c8d49262eb924904253916a2a85c71c895366082810129b20a2ab39c40d0c5f18ac31756718a46120a7fcc6191ff159b66fa841b1f6d3bf61ab86e11df9595eb2b8084a4631d74918566baa6e2ca28c4c9a7231159867cd8e0b03023982b2dcfbb092a3f12b2cce810ef529362588a4ca7370c2c9cd8290acaf4b0432353b5859a4ed4164564f8aaa154c55a46af8ee61dbc3578996ac83124c821562f8b7a194aaf5cfbd243a3b0a9b3c99708cd2c6e3b784668fbf2d645a98af714f61f7c58d4991a6ce2642526c2a514991c2624e8708aa031584a80402389d2008a4e8c33113a10fae2a383ea8f53126c3d449818f0626028dac1d7236904660f68118a93b108caf5444983ee11222b1c5590ac5257e3c5895e930b1e1c4c248af896222ba894c041293933963c38ce48cef07bc89444018cee1002ab9c13b2ae5204e21a88129307140c4c1550d8d565432b16c523085a16ec20680212bfb16f42434669882219a2930c1eb24c148f61b8923c8233160c08c55f186625a0aaf5c6192d4d57a619d9692aa3f1524a8f529f8f0e5982193c327253d54460fb95e8a98b5444a6255e38aba2b3aa00cabf0ac62b0a9ded3bd167149ae208926aa60750047b550e78d3e439a7c7cf8f260552de7d08f8109623902743d4b70889039616480e505990a7e15a829f1d0d5746ab3878318d5571e0a182e0ab87402470584171f7d3f3e24b92df1f9d55963bf95649f5f457c29c4c0f9f5e0b8c60755b9820a07a2967c52124aa43328c8ce61096240d22b1c55f0ac6334a0a0c28902820a2a8bad175251646447254abf8b224b3c55f55b195262ee41978bd6957f20542a98555157d56be3c187790b3156a66ce8fbf079e40c2ac1cb2916960ba457a558196962ca41738b0aaa6b39cc9db552d9652560ca96458d8b1a1deaa6ad51329a951c6583958115e54f0ea3893c2aa2754d4a898b3a92a70ca44a942fd865a0bf2a6ad4d5160153c6a788b34a73b00fc9ce559d968e0de4594440981061022acbc7411b454cae0b6932aab2b14942ba558394f20cac57a552faa5e560c5a384f51701560e27884f316954ef6544832f17110c8619093bcab030cbc538557f86f22e02a78d4f1170555f6091812b004d4cae0ef81e102d64caaa9bcb4d065e29e2a9ac32d06562a2a5b9d53516e62e042748b6e96e754dc2728b72aa6b2daca9a8b66aad704a40908026a9370304a4d556396a6562c59554d595e62c1ca6a8a70aabf16e44275483a906476453b54bd934e52f2aacd33f042d027e0a6809f2b0d5546594958b168d18365948b47168618345a05545a5de12149a14d6b99d635aaa9bc4f32a6b13b45b1552f96822dac27b8b66aa5b2ca4a408b46a2c345845b549b7950a26dc5bb54fb83324722971c37125c501561f18055029d4f1621793c4a98753eca6155298a8e2ddaa92c3c91aa554860b885328237125c08d551583b6021c0a14927924e06daa87c2770625538ea718d6caa1b0c3c0828290aa0f1caca7b4fcb81823f2a605c55b1555206e6208c4f1816317c40d8b98aa0b0a34a2f5503869216dc1a254ffa2ee4aeca75c01b0775538e4d68efea9b30d540f452f1807e387a557c02f25e11f663ec8aaf2ab22ad2a69c53d1595015602a813d077518ee3b3863aa98b0d141a48277063525060608940a97b05bc1a254b7881e14ac22554b1810605c42074709805a1c22a53ceb31d860f1c6a9548f855e4972a3cc5db09561cfcae35477931a009c0048150a8d71a7c76551eb937e47ac0f4546598e648a461954538a7648a2a21c1ff276e4612a20c6250cb150de9ca8224a86748a46494f8f9f1e45e68bc82af1ccd50c631390a0a8531b9417054238dca482aa09c1af08854fde0218a0aa7e30204a4753d786020a2c2e3942a93df12c44f753cf89a61dea672c7890efe3392394c0a101362682392c31b0e4a1ca21b0c8b906c14ede0948998935b00fc4d653b584ee0d124cdc6eb13351b9ea1190b88cdf19bc37353578eda4d5a183c3071d714ec67a586fb1f892a962ad8aa4a6fb3bf4329535ba33a1c3c3708224a6af18d437253438e565192995cefd0e593c663cb8f18a63f1a948ae531587f6428226bc4d708ba07a27fbc7971fed4c363cb919ca60326fc1dc52ff8042035297ecd6b1c994bee9be828ca5ef1b54a9652eda9a21202972c76d060a0b82970c50b2ca9) (ReplayFast.packedGroup 6 0x3a92b50c0911419296652c877aa9bb08641354325864a2bca12cc2592341094e129826a93bb42ccb5094dc8a7b14f44ee8bf2adc74ff4a43813b176d30b66168f6c97773a6c3d78f5697672f8c5dd83231765305e2728c16aaf307cc5114e21aaf2388415582af1d395b8681a82ab1f3555d6aba9577a8fe55daabcce212af23a42a3fc6fd0dfe40e2745d47f1d155b7e37d8ea2a0d341a47a156dd8bca0f929d8d1a90631369e9d88fc097bf2f7c6d3499d82761b944ce56dba6d20f7ab6cc5fd1b315b5e2be85a2ab670f247f549bd937a20f233dd0a108c619ec1dc5119ab66446281ed03d095e125472e4e1fa06a1be48184997932e428206cc0d91001171670f85c4a09b40f4810849d1cc140f67339027092e40d2654c549195139c6738904d093a40f2aa9d22102da554a7fdcffb1b613abe6cc8ec11fce0aec8114ead8aa62212566d5f908ca27622a0c541159931fe814902f092a407a4b2cc7f12ca3abc2e98eaca963077423394b0adab034423356d3acfe3a9ab68c35505114c5601380d1262959d634f82a32695596674e81871ba94d2e9a58210a09f163c82756419c92398c1e78d44a5ff01f402880d49c3f06140c38dc299bf1d748e04acd959a296a5d5cbab19ce151c66f4acd94d6151c5324ac5958a2b342aa856119cd1a9687d8e1f25fe04b2292c6a50a4937ce6f98f88ab731674b2c5557ab720f7a165c4850b960b2a564cdad1a91276684990a326d115364ec8ac90a99554e8af92210b861f42a5fc4c709094f3e263919a836707740eb81b28b1b452c3ba858ca77f555c9df83cb07a235e29dfcfc1079a367a8cfc605233d412622d83de99d333943c1878d19d1034606680d09f5b013c2334fa9a0723f141e78da29f4b07ccb444f95a2b64ff48324f8582023a3a7c1c6d5277d3cd655984e91559053e0d1814e9be73e546f941a38346065c0f44525a2ce14949e785ca9d9b021c0a24ea9a696085a6d5d00b079e364a6bdcfc12046126481c436d86da0dcc7dd449f893e3e12663c6ab258d0c3e0f4830f29a531fe4b285e10bae3f82621cea50f5e3e22617cc2f1e6a310a555cc851556153c63f45cb8d4a457a246c5cb0919310e7548eae959715742af8545159530be76d8ecd1d552f7e6d58d7b092a360a4eecbf10a7e2f6a2e5c5cb13ba12ac66349dd8b9659047eb453daaa62f7c29e8be08a9b27642a689dc8ccf32946218323185d127e333849f09423e22333cfa909563e0a2c6c13d09ba1d9c2c64315a176416c18a448dacea199c7ee848d20913e167d28fad094a3e1218ac31506261aa4a5f4ac993ba15142af8ac8acb7408481a84991f7d50060b6853294bf297c6334acf959e151c5644815a8022052234cac308d2596a2c6c76d0ee61632aa9c5510a8a2ffa49bc93720b553660dd915527f924de85d911885370a6c49b4f358956124c767429f8122037a14dc29f1db60a6c79a50b38c4e42ca7e3d4d90519331e24a8fc6936726cc9a249eb998e27ac669515ba2b6554c76582b71c4d5b3e8eb91bcad9b4ab467a56cb84ee16dc3b68314accb067c8ee50bfa17e19127b1c33915393d46b35860c862302041884a598c620c3452c8e8e9bfb006429c4c078a260f925d4cc0717520ba41718c149bef46ec6354dcba782330a6dfcdcb1b7d301e5d48c0705ca315a6e5cdcb1bee37f2619cc3318ee0ba45e44ce39ea232b2616cf4b09323d8a362cc2d003600743624cad942602445424c19957e59946564bab8aa614f46714a6998322c145e182e7175528fe5148a3f05d229a25d4cb05177a0b9c5d456c980fa35b262ecb3517020b9c5874c17982e0b8c62e4e5b937e07a466680cd004d306672d82e305d23062b5cc37f2d715b1e0f882fcad8b30cc6368a4518ee31bc0118bc8ad870d141609342a47f2c345b582e7165d486e4c69162981f155490d4bb9981e2ee280ac07d20292ee65828ba705ce2ee26bacd75247d43662d690d919dd5046a0887f0a8f7005ca3d56c18c2e47a2b5fc0a5013a2632b5ec1491ce64a52b5dc0fd1cfd5ade9a1808524253a167428b3c8e131bec2e98708a9d72ca458c83231699101620294ea95472a8c629854f18b15abe03d9140921312ac39f8908ad5b409424d8e64ad5754ac2bf47798f061de406e56a7a9c258a2b52d64d0ae931a69e189f518d1298e0f980dc92871864531490992862422ad8c2b51ead481e0d6920686570cacad856a380fe103285fd0bf070554560f19514ad4301fc0f45695a4ba3a427a8d58b14ee02445034f17a58e42ec20348118706204478b4943a17e250a7a7cf4b243a3a4269fcf51243a3a52687ce8b243a3cda054ce730151263e4c78f4e94c71774687821694c335a415c8d3e94af295c5318a6109d229a29c7c2c5271e0b32596c0130771298e27984e514c52aee5828b2d15755a4e8168e09084a40a299fd33f04254c0e9818f4aad1b3cdc3d78e8aad0f575c0a9426185e2098410b5683835a02b2b40c43f015951fe9e38f369e0351fc7804f418086387a74fce9f1e8159b602189a2ac5f08043cd836895772aec582466b8cd619da771cf6b1dc6448c6f24e3b9c7e38ec2548f569d6b06ac0564d559aaa0f2475a55c3a2be0b2291fd23f0b9956feb1c84448be31dec2f886ec82f3006c0bc9062ab67478482d4e3f894a129c71f46cb8202))) (q (q (ReplayFast.packedGroup 6 0x31d433282490aaa475ca66414183fe03ac06280c32b0e461488d8eff09c6098c9db81410a160a2ca06414183fe561c8c280eb018603140a08263018e079c77f8267064a4edcb1f90c923322ad41a491a4864b098c0ff80eb018e03140619587230a446c1338515276e57e41928c3525ae26a41a48314864b42e41a4844e8283138c0a0850b03fe03ac06280c32b0e461488d8eff04c650349db828b808647441a48c9b20ca0c94145414184c605040ff95870a1a3b7407580c7018a030c8c281e71dfe0d046bb8f508683010cb1c91d10b724664726414189c60504ac391852bae07fc07580c50186446c13193b72bf235dc5ce414183fe03ac06380c50186561c8c2911b1dfe099c13193b70a2a32844d481410682113e832844e994357e428a8c9b186a420c83392d70086459c18a91032989326e1a48312993331b464c8ca119361694651547198b2562c66950c1829200246b690c11d71462e67590a522da3932297c52f0819102e2e3840a9fbb41642118fdca2eb2d9cac58b2e8e1748fc62e958b22ea2ce20e0c1c12b162574385895514ed45d68c58a7683832c3c59a8b8103822d1c871cb7f0c0a2e02864d5dd1c99413e788828b96020a2c8b98af29e6717148ad8a708e472c645a08b0b16861c8c5a2429d86260a741928f159efe2bd2788d51328e126de59a89b71705028604d80a11319323e8498d7698f7107c54f4c3b9b46354c1518d5e889f2bbc2274c358232521a5ced5832a59206e9da834881830304ac58c05103630d45c98c3b15420d3ca4d40c1987a31ec5ce8ab1191e030464a4a31946252d2204c52b08113b7677f81e7209d355e8ba920a9aa3355c6a841198b860892060c0c102313ade8648eb70bba416275bc5e1219136266ae8edd0bb23b7a6b0cdb71db6438c82c4d5d8bae174c2e88ee09aaf35746ab83c71d6d35467fd8d511b123b4a6a8cd51054635841e48f109aaf355c6dd4eb79d6e400c1518f149abb0f141e88d511aba0a8c6c84d8985463cca26ac60509a9355681c90231d8e2434731444f960629c457a8af315a62c14332860503da113a6a8cd5507a20f146a845fd878a0f442fe8d888a6307a40808530a79b4b64b7a4c1f8d0a5302517c6d5145d0c7e18f8c1e954b1e0c2cd470b954a1c2a9cdd483166a4f3454252df950a2e0c1948b20a57f10442bf52a1815a069c8ee43818baa0e0294ed1e122cd008e0118cd893bf2eb436b8bfc8a7f277c2ab853ea517375470882b91b854a1635b92d4a22b5b4488a528199a6152c6644f4d815a00fcb3245339e9a14ca4a9caed14de2b5c4a98ae6a49701d406a5189965e52045b34d6b8bde41ca043d143236a021a631cd6b0449311e1ec846294cf1dfc3a34a6598c2152c623453f93be14fc6314a4faaf22f0a4f0c9e114ca462452749e194ce27828c4c54b14d544feaba8e211609299e2ab853f14cd2f8e92f942297c32f8c5f98c010aba2f825f1d13f17b6154c5f1513f8aa2155c5fb425584aa3e9a834d6e120d111ce3dc8472a0e7175cab6860a824706ec835812323110aee7f58d9d1d8a0aec8184ce18a7e155c66745458aa215142ae8ce09f5f0a9cad849f18e8227c278bd47f2949394e95f915a9a1f191c78b453181024e6a143c5310a760a1a083c485020d33a619d924a8c5b164467442598c5a096266ac3552539006600c8fae924f0ef494047518b061d420fcc1f9124d30c601f8e5293e317644f8477582ee541a2a0c41f28f114c61be928a89af1dd426b428786fa4b7a083c107050d11a62348657086e10f421f850b0a1e138c20883bd0a62096c10092bd06d22ad43b294d118623884b7b8ac31e9e5b945678ac50a821d0c37d92dd0b92334c66a934f173d30c62878411077a54e48b492c7023e0a3c83289f5158514c62348657086e10f4285928488d3195c23483d9085e10e42f2838b0a16143c271952319d614c412d821d04322ad4aea879f254114c631b826b27f608044cf814d156a57548af85311862343cb8096fe986354e4a6c906513ea343a567d13f18622b3a687cf671b3a40d48188feb1c163b1401586fb0bc24342234c50b0cae10441de8d0f04b6080455a907308865b6c783821f281a457c1fd93b71c4211a457d5701a5b2172454256ff95c22d9c5b4866525b24fe2839cd0f04022ad41b487690eca1d9c12d8657086641ccb6d56fd85265bb2839c50b0a1e3c1c905915f01fa5034b2896ef024a15e2687d6fd0cae09ac839850b0a1e10441de8d0ea0e7086c83954d58cbe19843f54d0fabba2ad4b7f879f04d60d6427194dd049e0944376877b1a1e0b34162950d1ad9343e5828d0f15de5352b7fcab505265374b765073a2d241cc22456fd8cae142c13584332aad5bee1578f36adf307cc44256f79c425982b7acb8316ee153c54246e38dc6459ab79d36907c55bc633f96efadce4c52aa9d5530b7a457ab76d15b290e4192b75d1a9258d5ba635b8a8aadcf0eacb6a4ea58ab62d9a687cd0f1f0e487475256e59f8a48747654ecd83b6078c7664e138dca54526b8d58f1ae1371e6e38e1b093a384a6f8d3150775083e01a820e9bc737c46f156619f02487474e41b9934e06e2145cb0714e2156c5804105851a041414545c58b8a5982b6fc0fd290e331c1445285a9ba4a12a8ad51505c14a16aab96da9f0f4a147c34ea5adbe) (ReplayFast.packedGroup 6 0x17949fd87248a5f368c81c83c91fe1132e81e904c891749aca32444f879237fa1abca852b1629da1a0d57f16710c96543855f16d10976a8c8b3683ff2bd45a68b0b02c22c620ecc4cb1b59035e9a68b3a813f33ac04f40c994d22ea455d84f3182d027e00c81ff013e049408f860f215e4b0c09c89ad1bbd027e00c81ff013d028624584a1204d006600c81d9003207fc0aa9587064a03240509222819300649df832503fe055412e82632b0e46d40a9803f027644248a1896104ce424c3888e4d2a7a0464a3b80a1271a03248af807b01ae3ecc7e6432583fe00640aa825d02765bca185c5dd23ce4c5a14ecd471d4d0786041852f03c10a2e2dc963882f30ed41d980132bb103ee24282c881d7597485c40c7a47e4622061d4f3203a2c1a060c3250aaa154c545401981860064060933301ce35b412e9329061607fc0a48307058a4bc2061c0fb04c6030c28985110032039c271825d01d5030e06182cd0186006406081ff22da4294073825d281e20ac2e38fc68187006406080c30a1e0d24073825d257a031a061c019018201e44d080410186194207dc13d2309030e06181ff214a05341a080fa81870f640614141877a323a07dc13d2125030e00c80c1281616ec12e940e8183030406180fb0a22143c1318149003200fc07384e303fe33ac0048e73004e087c5a08b0b16522d2c53c92f7169903ee060850f0a0e323c06085110a1e030c12e8263003200fc28380e703fe5174911940b2252026c2dc85bd0b4e424c92c915f0ece1d943b580fb29a24bc401381790b6e050437481c125a640e481881e7892a408a0e0d1611d5d050691f86e881870064061825d0182143c283801901ce031c0a040d7993230dc6068c8305ce4c0a063c72903fe053409c8137018e4cd48529093191e04648c5955d1b5a1704064829304ce035c16482911f6626ac2be8dc1155607020a0c0c10a1e141c00c81ff029a04e48b690a504ba098c0739093069204647e3829c818b536c16640c384ce1ca432b40c1803203149a480e703fe097467580c107be5b6c2278057027654d497840c199d609741318019018a4d2407384e303fe035c06080c3052603ac01f8149001239cc2df8d77051503ae0ff90a5029a04f40f340c399d607fc97890a5029a04f40a040c199d609741318019018a4d2407384e304ce0c741a4829301861434a708c8f2126032406094e3082210fc07540c183fe429406040ebad86150c56140c580320314075835707be039c0ff844f007e052473980090b7f015c013435786b20d5cb6d444f83fe42941a0c25d2db50c965c18561150903ae06283d9003251742858513077a039c0ff80d704c6097467583410292538c7398389087630c4a218047044603ac18e8293058a1214a789187089e4ef496c81c11ac21bec192444fa5b2359c75b8e9481d7006412e8341029233ac0ff80e7186239cca2182230526538c21d80c50712098c07583d928ba142c13380d7089e16fc1628485230e150a2dfcf8d1f5635c4750444f99d60064073825d068235b4a71843b018a0e240ff81491ce6042c131804128ba142c289808909c60d2409082c1004e355c111844f2d864882227c15904ce461c385844e8a872b3c96e85c9173e332c6598cc9154619944a0444f936e18b496c939a868301040ff918b0e52557a192cd610bb23b5c8298db2838336d476c8fff2b1e4152075d45d188d031e3949222818b00640ff80c7018a0d5c09d90a52332087c739803f23a1031613180c70a1a03ac0e0829301ae424c062828bacd63a747ce8d6f2b1e3e2a062c4e30032039c131825d018e143407581c103ce07fc0a48ceb1ce64edc0238d6d02b2424c08582930112099c06b8c8f1efe52eca2e9639225253c42e785bd2c7e2574a6880c483cf1ca491180c1191e59aa0e0c0c701d6143437782630032039c04484e304ce0c740e09383212635b40ac96c30af20aec56785c925ba079cb3b8cca83cf26dc4bf960328e1070618e825d04c6039c060c1ff029a04bc99a916d2126462caae80c90e5217042e19107244636b449385bf018103ae00c80e703fe07041ab80ea8383098c1a4850d04ba006407381ff19d605040a48c30828307fc8c587290b86488c7e38c8f20ca2bd2075c13b18624292063c1ff2b32052400c803f0a2a098c0738ceb186239cc8e48009276e266c02b80c3018e0b144d995ab0ece1dcc74781772cd61f642bc8f9a818f030c0ff9599029200646758e7304ce039c61893b700ae011c8e48159007e14544cd82930216098c04480d71aee3dfca5d96392252173c2de938f29e205dc31680c5818a2b3c7628aaf1b3903160c485550a861d1466740c383fe56640a4801919d639cc13380e71862472401f85151336098c18e81590216138cb6181c0803307fc00c850f2b0e48ac76e8511230a031c9fb8d772b0e46149fb81ff01d603140618263276e0d2493c8f1129ea104462140c78032143c28881ff2b0e48ac76e80eb018a030c8c28263276e031c0ff958724563b746bb8b4b2b062bd45a095cb0d7a2eea063c04323a20d2478890651e290066ac3918503fe03ac06380c50186446c77f84e30282468404292bb0b8216ec2e381e70a16551c00c91b10af2111a0f3c22703fe03ac06380b32236079c77f82672c723334adf926b1aee31cc5cd8aa918da)) (q (ReplayFast.packedGroup 6 0x141c540809f13fa07c445080e314de072c960839b29220f4a121c37f0f921f1c42d886929da0e6c230869507ce0fa20b1ca7f00b6027c4fe835714ee090c544816306a629e21abc4ef14fe019454280ed06ae18140b18a7886af1e1c53f8065150a1e741ab8a7b00b61a34472885b06c6471c53c436386fe13d41eb435794fe0194542835714ee49f453c83d504862a243c3860506c50f561ab8a7714fe0194542875d0cc6199453e8a6f25324b04232811d223a246cb008a8307360f9c54484e30a762a04236851c86c729fc0328a8506ae29dc93e8a7900b6027c4fe868d11ca23ac42d883310e6090c54484f507aa0e6c2378a7d0176472c54096e906c511be53f8065150a136448d960108c22a2c29d8ace86c7216c47e83d50e020e6c366949486af058c53c809f13fa29fc0328a8500b60474544835389ea181403587cf05ce0d5c537405b94fe019454287cd00b62a1c53f816314f2090c544860515161adc4c2890111ce0d4c53d863f0d110d4e4c2890111ce564c5378903112213d41a98357843229ca1a9c065150a028c9068a83253229f2121ca7f00ca1e220b1ca8b14fe0194542922b150225a453981632d622a220b1c065150a1adc274927d013e27f40b18a7680d7135449e405b94fe0194542927f013e27f453c805900b62a2c53f8065150a48ac53f8065150a01ac076c11d151101ae53f8065150a49fc53c8a8109ce16141328a770f0a027c4fe834b126624c435b86d3278229c40358a7d01760e7412f8a6f242a19b4437887510e244c444688fd10161d8c25f870113a61c6c38c846f0bfe180c076406b94fe0194542927f14f22a042738203013e27f426c806b14e6058e17392d480d74294090812921265b52032c09f13fa07cc2c8806b09c613cc27284f115122a0453c86df00ca04f489a839b14fa02ec54580c1289e198c7b08a8680d7027c4fe81f30b0224cc4988163150e2a2c3c18aa5116a22c445b88bd111a196c41f824314e60d4c53780b904ca29dc4508363247624e41738a890f2629fc03595fb150101ae015834f026a24fc36b80a30f5a11bc026806a86a7058c27b4243813e27f40f98a8b154a22f441f859106a6090c54486e10b6e0d5a121c35314ee027c4fe81f315162a9445e883f116244440b18a870b225ad453888ed04be29bc05c893914ea5b2c113824291db0c741ab43539556058e0b18a73013e27f40f994cf013e27f4896821914dd058e0b18a89013e27f40f994cf151622d447e809f13fa44b45378a7f0d6e257c12d8a7682c7027c4fe81f3299e22f441f88b1113621b445a888d0b2223b4539816314ee2a2c49c8a7506a62a04286871086a729fc0608a8b013e27f449f80a308d62a0c90992ef07ce15fc8e98aaf14f9058e04f89fd03e6533c45888bd107e23b453988b311e622d44468a8b06a61b7c540893f08d6270c53a871f02c5270e04f89c314f62a7418e886d13fa3d8c5388aa90e3a2a0c90983e707ee474c53e435395162a7418e879706a6027c4fe81f3299e22c445e883f11da29cc45988f3116a223426c877b0e2e058c7b18a711553260453f4163813e2a2c4e18a7b0f2e0d3c44d878d0b0229d4afd8a810db21b5c460839b0cca198c5378a7d21560f9c1fb8a8325b2058a476c78d09b204ec8cc86e111da080454e87971c724b941a382c1214923b604f89fd14ee51d42dbca77013e27f45458f11127216dc53a47bd8e1e1a5436d86dd139913de12f8a8689df199455444d9a9c22a2426c8a790f7a13dc2778a850f9b48ac54047bd8f9a2a1c33a8a6f0ce629f413389fd09b229e432e87bd150a48ac54096b310ea202c48e47bd8f9a2a1c33a8a6f04ce27f4a708a890cba1ef23e6d4e11512136453c865d0ee6494447588b910e6027c4fe8b9f0b4a50bc540839b25465254271816515091e2608e8a8489b31da426c91c71509136626c8ac114fa027c4fe80bb03e62e743c480e088af23b441e87cd10e6115c0704ac1889a13645cf8ac089b313645444b9f94fa19fc53780b9176e2e7c5424bb78cfe29bc3398a870ed2471c4008a78973f29f433f8a6f0ce62a1c32e877303e64c6453c9293150213b43ded12b1e391e265cf81f3173a44bc05d87890cba3c7495588b110da11641cd804d1e3a22d4446806f00561dcc49989312a862a0453f86d3176e025cb3e87bc976f3c74458911103e619742a8841d23822a1c33a891d14dd2e7e2798a7e973b02ec32e87730f8a196c43688b708b23c741cd84ed2a862a025cdc26514ed2b3e5578a809583027c4fe4aaf87ce0fdc541871d24c92aae1328a86938727f42ab878303e6166445b88e713862aa612d8a6e9547108c0adc03702b649024bed58912f926de2f0934a935b178410887f311c21b1c987869d1e4126ae7e18fb708323efa4d4c41f2d1d26860a982032cd905468ae915f020605424c6c2c1210525fe325875492c300bc870423b931a08ea4aec125023e009c4d396c8847b0524092811f03ee08ec00d807d0892430211dc23d0476033c5db42a5854a51b24a0d3691f5a0892487c90f078a0f446c8490fa0060f1c6dd47078cca1c1a415c74108ed1dae6af8f27079e3c22394c6b919a11c2e3af93ee8ca3152cabd8ac08c1f398c81c82b91d8d0e5648783948b9316e42de92fa8b4f387c814455fabba4fec9d84543abba) (q (ReplayFast.packedGroup 6 0x1d4621196ac87fb006c1fe46b58f061d4200cc0190d692b2600996e694bf1784b3a49e593ca297a187c6ab061d242620f8908863f0c7c5d94ac183924732557c71d2ac92aae1a7877f0daa1d8a0dcc1f703712aa6021907e95171e1c3c08c9695133b1ca928eb2950f371c5438e67092e385a543c495095e3712340d5b70d0238c424b8ece8d0312542578e288c4757ccae045f5a21621ba26ec6230d01136e26e84db0bea0eda060c06501823a945b64a8583ee26ea541c5e527892a0601780391a8929fe1e88d9294fb306440a4a7ba23a09aa185c9471ce106fe20e806f262e06fc30b841d097e153c1854a79a6d6219a53bc41d259d29d614b8f2a889f34e42278e0c93cf3fcc6d283c9207d26967f283c91b2524ee20e900a925b497c85c47d1841a4e4236dd0230ceb0f3c6cc462b8f264d6a0ffc1ff1695135e84c913c891753cc1aa445f835a5a02207c9e72a522e0a199c7810f1e0cca200d64d27850d565828bad05ce2f1a129d0cd00de4cba11ec71102d60d54288850d047a094c08f81251ada034420081af2d4a343c2428674880308f4288809f0a26094c0b583551ada575c0a484e303ee3d348358ce9063a418c4c9807f07f2558a129c23d0a1a1444289816b03ee027c377840f0916094c20091992d4a15d419d833d03621cac90996b72582034c26b8dd12d3a04dc49d4401813e103c31592c1047e08f4288825303ee103c3158575013e144c286848b08021b6c852845e8db716f44d2445f86aa08f4288825303ee103c31585750e564b0404f85130a1a122c90996572bde24b42008fc7051a117c00b877b0726269404f85e714ea09aa315c50d0c1b144c8494253813e07dc28985110a1a08f4207848b02d606d40db92ef0676424c04f81f70a1a144c12990ff0b8218ac852894084a7275c33d846124ce094a245c16b06aa121424585b709064574395934323e6170c9809656891712141aa95950aea148c18d846504b24c044df85c1234219ea12cc46104b2118a207c60d081e1434242823d0a22144c0b5835503ee47ac7448dad2c9a4d0c2e185bd27120c7419d965707221f446bb853b0362122a306c23d0a22144c286816b03ee42a46e88e35026e18340db8d0f0ceb484c2ba460d86aa05ac8f5831d06760cf433a85750e56484c32395050b7a0e44306467582d6599c6bb84cb1681103e0f19162847b08f40fb840f1ba25afc7dc85130a2214340b5835525124b3423f8a770cea15c474481371c6a1bbc36d87651277027c12090931b7a4b0412595051f1e2ad4a1e87c91aaa434449d8eaf0e1f395424e8ff08db738d436d460d9aee183236dc70f2c7e1b6c12595048ceb1e4c33a87bc94ef08f40fb809f047e46748c544bb813e13da207d0a9047b144c0b58355023e04946b680cf01a229dc2b881ad047a144c286812502d60d546b6811f019e0344207963f258d08f60a481f7097608f480a92bb0b7656fa53bc5130a1a04940b583551ada047c067809f01a2103c0a481f722aa013c782440f835606bcaf2807f010a5514207949f0b7658e253ac6db0dba1db41aa850d0a22144c4e6857f1cf215d40fb930114ea42ec28686dd0a221b6c4e6857506aa1db42bf81f70a2639e49808a7526861b840d7833d21523f1a53ac6292cae468c564410780424aec0834307813e28320efc1db03be0c1a539d0311b3a3b1473b8fbe94e33e1c79b4a6f9e7a3e7437d8fa094cf00d49bd49fd8526507c8ad49efa2b62c124e9c69d28291c861a685490e42160ca8d49c3835a21d24c2d0cf0fea1f043f6909b006a185c03783f3012e145c9ff495f813e5a0a4a0d0932582250249dcb41141a2c345b38b63241e2d6a49cc42f23f102a604f814b029202a2499c4b11cdd24c64bd909292070ac44f74901806a0abc1f485b523d123b62f0802f273121d60a5887491cb175c1c783c9188922862eb83c9112301344b04889813e047ca3d4875813e5af2437c09f04d5206621c86568ff7456486e47d58faa00123dfc06d0ff61efc46c8a9b012e0ca440c485b8ba2182491290c490b3186430b8eee908321046dd8d83079636c2420c841079a0f3c82848419fc20f447eb47d98e3e0ca48d947cface6008471b4245a3ae0912347c0d10d1d1f360fb8e888f9336243c4cd5d0bba40da36fc46121420f648fe460397862ebc5278bc10b2a2efa2ffc5dd267d16de00b801d276626ea2d4c391072616e4596451d843609aa27bc24f04d513be0ec81e889b303446b644bf806a4d649fa446f967e2ca4504893b16910fa62f082af1d510f5e996925510310f56b508b4e87a7487c7e843639bce386c1578dd686af322437f86fd1dbd0d4e8ae848c84871f6469f416382560112076cf111e91019653f8065150a03b453f8065150a058c543927f14f21e6426c84f5048629ecb2192271516141c29d856d0d6e2a0454186d30e3a0fac1a9424394fe01945428163150e49fc53c837f0822090c53e84f500b6590c2838a81073a0f4c42c88892b0a0bac6bc424386ae090c53d435794fe01945428163150e080c2d4850715021b4c3cc92270a7649fc53c84f509b24a645418a8b0e3a0fac35b83539082299a121ca7f00ca2a140b18a87040616a42838a810da649fc53c84f51736136402d8a7f02c62a1c0328a850f3249fc53c92270a76090c1bf82030b52) (ReplayFast.packedGroup 6 0x65c0c9816b032a05b489983c7195e0c7c7d040cf8162014428795d7024a047c09385070a2207dc04f8d6d01a2033c0d781ad22661b8c1fc8e171326257403f92c707b635dca7a8bb11be50fe602880cf035a047c092809f1ada0344058850f2bae14442838127035e44cc2b7840707f235dca7a95e71be50fe66578fa92d890f6e18f83db2d890f1e49089dd07f1033e04f8051023e04946b680cf123648d4135435f9b6e3b6c450900083471574a7990592032107470d414f927a54c4a1740518b46054c092811f029e068c067809f00a249fc53d414f82a6053c0d785a2829f054c89980510e2204ec0f18125024e49fc058809f04d6053c42785bd0ee25bb41258b0527964f0c7a4414f87ca0146a25856f06be04f4028814e86bf02c41e395d7277e0d7a1e3c35f13ce07dc2b784db016245249df839307220bac2dc8e310bfa3fd41e38da886bf04745a089e709be15bc29d809f138e41c41ad94f517720d7c2748c8d148e2f3c64381f1065a2aba1afcb051922292c64b832d03e21e141af922f29bd279e0a989e7024e137c1ad9071023a3b7a4f3c0b113ce575c9df49e783ee15bc26d80b12292279c9df44df89be054a4f3c39105d616e471889e689bf396c26f80b1024e575c76e907121264f7c1df8edf97723d9272dc4df1dbd1b8e4df83b489bf054c0d7913289b748848fe8dc6829f137c9ee86e32ca9014609e81f72186053c08f8125032e01440688e5b09b6170c8b34edf9dba0474a394edd83ee442276cc02708fa463a735c5dd23ce084a734c25104d50c2e734830b1cd6399a767c21d04d53ae62ee85d91d3539c603281ed03d6281a734c30b1ce2399c24a8e6899d75734017937897eb289c5fa8bbd26122f9200ccceb0031050e6758142991333ac6444c4399d6310a365cceb0d9502a667580a88f9b33ac3e647cf99d61f3a4aecceb12b93ade6758f4083b333ac0ec414f99d6053a298cceb0a61277667589dc94b333ac52c45cb99d6172a754cceb2b710b2e67582ca8a4b33ac2924ea599d65aaa0d1cceb03451a9667586a49d2733ac7c24e8f99d65aea362cceb0d89066e675819a9d1333ac8ee4e5b99d6396a2f8cceb0be139fe675931e9ce733aca69435999d60d62080cceb020139be675952a9c9f33ac9be4e4d99d63f3a723cceb26ad18be675862e9c8b33ac8f54e3799d653ea718cceb260135b66758d6c9c5333ac97e4e1f99d6486270bcceb20c5379e67591c8999b33ac66649bf99d626fa4e7cceb139d070e67581c29bbf33ac75c4dd799d63a3a6e3cceb1d1137166758e7e9b7733ac7394db599d639322c7cceb0b1d208667588208d4f33ac353400999d600223bdcceb0ef507a667581e89b670934aa64db18f3236b62b692269b4b0f44a5944ef99d613ba6c8c3e32815360e67582251c9a03a49f24d718ab607bc91c910f266133a62568ce895f32c1457a8b0315f2169457e4d61802a425a6aacd61153a35526b0cd610dc23fdca818d67847a0d0a6b0c13b233235541008a9d058205326abc09f29b93556370809f2d3a537222bc1f10cc602ec22b893c8643019406bc32101ad351e7b3903505761bec81844d999d6047c092819709b119be3b6866e8e174c64302870a935333ac0fb91da8503005c14095c6932f0ea44cb482d856600e4416441393524034209903284b34b0404282589a4710c4b1048ff848223fa687c7ff267133a62558e66925b24b49b44ce1813e3a125cac34b06a22e52667c49d27510f561ea806486af0d5c9c58e928dcf1b9c2df4ccb92c61fcc47082ad0df612bc39f85ae99671fcc47089d2994758e42de931a8f43022c3d0493b885a24ea650c5d525190e3615e91450719326e16094a0928f1bec78f446381a2118a24bc41d092d23ee26388fa8cfb10748664385870a2114465884911c21b1c2d9867c91f759c40109632892f185c037912524aa23ea185c30b128e12bc24b90429933403c81d841d1c21322692d91c9254131d61338a08805b2a04713802d1aa52d6657b833116b1050e04c819302864722639c665048d0afe94882be8e2b10eca4241159c1a109415b84112072045473180431fda40c48d895d72c5a0f64763902320561a742478c730fda1fcc43b88e120ba1c547ce4c738bb24fd238ac1af131a023438a93c8822b109415b841127c604547f690312056408c1ec962d072104569f184a9084a0adc81890230a463b1c82d811501e2023249dd62d109e005400b8e448c1f013497a43a58fda1fcc3d188e1074a16cc83d42b79276402c20a8fc1056e3b1c20880411a46183c8159129077a0f646398e63035a02a2639cd9f1fda01342ee92f31ed1183e15b90391d8e17742089223077a257c731860f0952367c239c03911d24c8423987f4988b0b3c11242b7a01610648184275856e03c434f8274803304f473980189887069c0ec819a986b027c0564c31813e521260cc2d311021fdc47444918fea00e415c8490927724ec70647d186e61f420dfc5dd037d077e0ee81de90eb33ac43a49c399d6270a60bc5db202d2efe2ea9568976f33ac7a64771824e5b8a2a8c55119c10c3e3b8830e9767027c4c84255809e09525d6c09f28dd2e7e31491a2973b00fc0538b9b833e33ac72743599c8e15fa119c359046520462e8881096b70a4c7ca4b2dad860d22567c5db217d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13e444b8895119e23c436043c1882e07146958d310e7e073c6788d2508420f0468b44218b0a159443d841110f20bac8458ced07b24c8c6884417838a34ac698873f039e33c424a84ab094212bc68b8d0d1a3633dc1e0ccfb19da0f048d895d70b7a142c8af43c1805e10442188d150c2e39aa1c0c1ab10e9073e0e28d311a560e0468f8cfb084a073c67b84af070b060c47482b92325073e0e78d1b0e7e105c68684211a2e0e14688839f87b2328a0e7c4211a2e12840e788ad115222ac3fb88db11ea433c45d892505360a4c6848cff212a34021c2c5871a4a0e7c67643819a62071469584211a2e0e0468d8cfb09f63434211852519ee03fc1c28d151e1a59c468084c7054634441e0921c870b17642c384db070913ee2108d17127613ec68a45258842345c1c08d1b0112160c2c2858106fa12c429885232c6a33021c0c5251a1a108c25283811a4914962108d171276345467d84fb8b0e26bc43387f70f8610742108d17006a23a486793510a4a33da210c4211a1a177c68a85fd1a3e16dc68d848f10f621e444a842d0b0a160417583bd09f517f621285648b6f10b42db45df8b0e26bc431887d10f6136c67d45b79a4a0bac6768cfb077a0f641c788551a21108601b84208adf148c64e4525852605ec55444db935e219c3fb85d92c4d108621191b887eb1bec480439fa83a0e3a0e7c4252c31071669881c508420e7c6868cf1077a177c4bc81cf1a290e7e21083bd038a34c41fa83d919e234946768d11073e215c42987f710c2136c9f48cf72c3e33ea26dc411085e584c68a43f588420ef40e28d310b0a16046788d1b07ea104421784391a2a347cb0984a12c2a218a1facd1b0bca10846988a831a2a136c1fa86f91a490fd61de85850b0213e4449909b07ea162c67f44db89524fa467b442189b634342108d310bbe17f41c284ab1a3e15bc67b84210bfa34c42ef8385093225e42db8d170a4a19a455a931a87830f0469245258d261a4429286699a4a0f0468845fd838a33c22dbc42109b607142db8d30870316142c086f9079613e43db83808b6f33c46868d1b0bbe12941c24421884234522b7c4db08420714698853199e2345468685df09620e1226dc421038a34c42f28cf11a2a136c9928d1e89b7160c2c0841b2c26218c454963919ee12bcb084421838a34c467881cf127234320e7cd250842347c219938919f6073c258849919ee4f6468b41cf806e073c68884db0fe614c226dc5850b0221f444b887b1a2e23ec68d86f9079613e2210c03712ce21343fb853119f5105e2c1858112ce108425588a6870b105cb09885d27cd0dee2ef8384839f0f041bd90d5073d07160e284db1a62073c2b78657082210fc67f8d1f1a2a12ac1fa909b1086165683e8cfa8adf195c21e8d0c839f49bc0e2d34919f6343469284db19fe34c401e81c5039e34541fa88670fee14c64b78d04839f099c9b2843728a202b20e2c2670b02284c044825f039e071407087c5222234343498d051a6234943b08581055e1bec9bf8d11123a015c9ad8ba089b74af412f8d310c6e022404f84db0a6201e48fa86291a1a468c69795f719da33dc2588cfb1a4a0ae473b45318ec2161c0e281cf0eb2160452a91571975136e95e809f011218dc3b085870b0607140e787590a62195c21b846509b6294c8ab8cb88a63097c95e44dbabe61cac04f91e11e8e5a0225ec4152c2d0c3e3b6830f05c1122e240915d0ade4eba241c0b9235e102e458911118e50fe638f8c2287b7522c581405380a6087c298429b8e7e12844f9423b82da01440fb9651047656ac8fe846684770ee422e8820839b4dc424041b7856e40da0b4d60f0f6501f6028857503ee01f49f48167a2da06d203ec1f702ce06dc08f8125236216e42dd823b02d201f471a824b1b6906de0db80510aea07dc0da92e103ba1f342654167836e01442ba81f702ce07340da951107b2411a0e6c16700a215d40fb8127236216e42dd96a320da387c6b68e350e2236d412d840f16e62bbc7b94167836e01442ba81f702ce05ac0e64167836e01442ba81f702ce07360da8125133e05541ec8575081e351a0d1c5130e21059e028857503ee027c0b3916d024e46c40ca85bd29b2121c207829b15ee2bfc5838af1160228040d181f31e5a165457e41b780a215d41be81f702f6027caeb839307220bac2db80150b9e16ec2de8487081a1a04543840f0cd212fc80840cf82d60cec0db40b189162ea2028c4db07b6033c02885070162027c0e6856f02da4b24a84891b0eca3d1c29a807b276609ac8ae92c108150736028850703ee136c06783f9039a42a46e343f98162195a0e6c0b100a21444283850f019e0f6c26d8483039a12f40bd8fb307f22d0416681b11b810fe60ab94f507f2412c3d48fe2839b07dc05880510a0e143c06783db09b6120c25e85fd208e06d429d80b100a2143c59e80510a1e033c283851109c607dcada94f5039a4b3439145fd81620144283850f07b6136c24184bd220231b46378c7108da17f2241c4bd07260bac8fc8017090617f67d99024897b35dc26f84bd0725137e6bb82eb2b75136e06781f704be136c3cc86950ce2462a26dc0b103ee4e54067825f2315101e37d938112dd0fe6733964129e90f6e028850f078f141c849431f8ede3a0485040cf80a2143c28880b103ee049c0a495d7019e) (ReplayFast.packedGroup 6 0x42c40d3946f21760b34621928719ea2d6c4dc8e7307b63e7c7948ef91cca40ec13a900c8133010405780a9015e46c42de805b033e02640208e8910f2275c0f181d92a4102be91180af02da010402d93410b7a026443c80ab13ae4ecc8f0952100ea45742778503034a07ec5ad82cd27862f847cd409982da039c074809909de513458d8532815f010405680af2a66517407380e900ee4b2ca9086a909dd0e1621a9008863f0f24731423b9c6e0694744405b87b247e411d805b204a0f64175423b87b2131c2d4405b80b60f6417583910b720e4c00983b9098e3b041ec922305d6275422683910b720e4c00983b9098e409c26694a3002a575c6de8e0704764014aa5845b063e3aa4752431f9c0e224c2658385204108ee4d788670fee29e44748e6c80b70f641c885b90726004c1dc84c705d6409c1ec82eb072216e41c980130772131c7cb83d905d6575c1c885b90726004c1dc84c71cba0f6491182eb2bae0e442dc839300260ee42638ec11b7a431c3f9882f0e82225426680150b76173c4ea8e071b32125c0c09005105a0cdcaa5845b081a0bcc1ad866720420c7c286823b00b5199e21284af0ccd225e01c82b326c5225615c82b51c850e1672e8ec1070a409a449d021084a381a440c2c1290d21fe1578a7481db456c16680ed160921f61f296430cae10e42d1440f881e27a45b340a181424084247903490f70b040a948798082348a04dc09b1d9d215639f8f9a90a714348ae47498e924312405c5dd097d134640584d08dcb1794313885310aa1b949b4486387b2054a147c50b2499033e0fd80ce827f0c04a15807927ae171c83a828f294239cc00b813f1bce272a430cd670691217601b8031007a34d242bc85722f2298242bcd4d289234f242ac42f0bca0af4a2089ce90a7097c15e4849a172466a3edd0330e8240d23e7d01f205e127472f47cd8a5a1f3a3e5c4ed02c91f0e37c8039057223a49b787f30b66238477447b7892a50123d6c39b07c51ea65bf958b166d1d86052809d0ec11dc671c8c628ec7013c92547618502009a3acc759079a0f2c6dc47599fbe0f446c047238bba23a439f941084df53d46068bcd184e09bc795470d8e7e17fa371c41f1d891a3e6748c7a8d0300bcad146699f3e3a746f689851f2518ae0fb95988bfb0d0c337945e8bbf42a4b1e45d990fe19122eac87721e50b4e01c82d28b6f368c39f8da088ef489c28a42d391d21fd43eb87ed10ee0ae423b82d30a9e42b2209c4131355112610d84488b2b05240a58dbb10ea2e74027899280a7013c029458f807e087c0a390b91b7647422c3c29727a233ba2c2c4cd0be1160e06f85818f9605922b7d64129920accaa4400380062aaa2b2c003183d14fe00192568a63000c84f452980063072293c0031185149600187ac89f7000c3ed44f980061d8a268c003123112f600188c68917000c462447d800623020b3c1f702cd10d6a938af6884304944d443c1827626a21d2cf771d2a0a8c78142df9506189c9ca938907be0f9402b869307820e94a1682df139e14a48e3857485bf133495986ed08ba0b7c0f48e6f11f10f0612f862a874b1a4454183df00ae1a4c13283a50781105e29f8a6487832a0c31383e507be4e54289850b2a8e11741e08d6d20da42cc9f88b2c878345b40228a8506920d148cb82c9276a0c1466a43a584ce2a0c1ef86912712099434983e5015a4d9479881a52bee066422e81e909a243ac1a182c902763a4a1c3c09f142508160018135069e22d4458888d0f5a53e449f41cf839e325455885611901073eb278c0b19090736348825f0f26099c9ad87bd13ad06161e785d5055212b40c289fa838b027c5ce4103879e038a00cccad16a5000e0e781c51a6234ac67883a50006006468684a50962346c67b803f035a027c0548ced102610446828cfb1a2a585c85a88ec803334c40e78cf1074a000c020843b072633ec692810319ee06b400c41038b0e12a468d83d919da3444a0e961e8033073c6788003074a010421d83931a62040c68b893b2162161c2c080ff22be02a400c868f04061c44aba8cbc82071264247849d1a1a346c67b8041087606b40544003874a073c67881c51a5634c40018d0d0206345c43d887711de22043fb869d0082160c67d8c191a4a417467b8d09035a263467693751a01040e1d281cf19e2000c686843b0082161c2c185850b0224ec1c98103196a3324661847d0d1d040e0018d0d074a073c678843b008234941c98d310b0e16140818cb10a061c3465b8d1a820742c421d80410726260c0e6915d0916149c08182050b1d000e1d28d31038a34ac2ec81cf19e2160c67d803d0006345c1e083871086426c25e8d15086a15ba1e0c0031a2e105468a852326aa171c8b38cf711d21fd442584170782105468a93550b8e10449dd4417882a34542088523222e254447d8d1b287633b2001c03d0b0621ec8dc80030822306468a935f19ed0f060bd81ad036233dc6848741115e34043568109288a3c3465284151a290e9669881c51a56347c20b83a51a1a107cb0c88a9109216521d2cd1f082e07146958d310e7e073c67885870b0a01041e08cf709f20e4c67d82b91a4a108468d83d919da3444b0f804d074913e6208843109f10f0668f8417038a34ac69883c11a361cfc2108d2489f3229468a442199da1be42c2858107a2)) (q (ReplayFast.packedGroup 6 0x56e08f8125043e0f04068899300d2086409384f902b653cc20a415b843e264c09283c100fe165427186371932027c10f899300d2042c0bd815b0e512516b6792e88e532cbc50385532df1056e31b8d4b02b513e62718637024e042c0bd82e903ea13e45f294f30aa622142c9cd4b154513e60fa82e909c6049c085809f09f2165c50d94f30aa6245ca6b8885116200dc21191111ff2251227cc4e3024e4ba44589111237a2b4a210c09f023e0494064821f0782034410c80b1024e01440fb8a3f08422c145e98be917862e3cab3959f0cda46f41a58bfb2222201c369883509f21cdca3a442180a2049c04f8a3f0192086410f811f024a0f040688421197a31945d091bd065a1e144fd442185d22cd21aac12700a20d542108bf329e63842210ce1129e61ca21aac4e3024e042c028809f0f2210842cb94f306aa380470e8d3b1bba07d4983836f0bde1744000820b148228743da86f50b263f2a2cbca2714ba0ba451c442189c6042c0f983551c221d0439f8597117a20fca3a8c57082b1ae45de4355a9e6154c7008e1d1a763814442804d0ba210549cb40c980fa02c4093810b00a207dc04f8bb9143e2ea4534959f03e61e4406480eb29e6154c44282e386fa0f7a075c3551bee0b8c1748c1a80fb07dc03e959f01d501f603e842102923d940288b7280fb01f40a48421823e049402b8421233501f62e48125024e07dc83889a317522ac408f812523364da423296f100f6100c03e4ab187ca1726058812700a214543aa90711dbd02c61de80b101d7424c09e8ab081630ef409380511aee58e42de80eb0a2a1d5483881d91eca521c6a880b081d70ef46bb96390b72575c093805103ee04f4884844909c603ac6da85c9032a05ac0b6906515de31a2075c13d023e049c10f80eb13264ab42b8929a9563047c09280572bf21086068842092330ef48848918955f4b6c6e68f648f231e44ae849478a1e4f32185c48d27ee0c2a3d5c5410b6a1eaa405c6fb1d95039e21d80e68e27107440542d3892a0b4a2cac09f0b291b762ee90c48cdf1d94337413982720532340c5d3128d18be36e871283c318bc0f043fd802a0ff2140c03d0d01077e010828083a7074c0ef41d583c607524c2c01d15911f3e3e790f088030c74200490f883a2612343c711227d1596343856483b3243c7fd40a9807e02a20eac1d503b12aae10f81f8950f0d241a2830505912a1688a82db01d129ee15c8f7a8b5318142d449c58992273a14cc9c510fe0a646ec4a798aea285a53ac575140129ce50b82e51405299691891de94c3155cab04a558f065092328cacb0ca22b1a49fc065127e32a465248a58d6e2292529d4af23ed27ee889947493df0804acc49e9865e025a4f3d57522e1277612d822493ab1794a2089cf04ca097c2fb85e52882162c9f4884f0026089416d82c928bd272e32b86930d221794132825f27d2213c0098015257619649ca8625044a497c164945f139506ee0dd8f329397456c57b431f863e3952284c1bb0a1126ae03c954e933f4f1c71f8f6492f30ab41538e4085630ac41578e2e847318a4a2b82388817102c0b24951acb629ca49fc5610a9e327240ac5632bc62052301c603177924e62e183b89233424c1df42998532373a482c76d25ca0b841608e8e9203553435248f99c763d9247ac87f1e0123be01a8d3890bb217469b8d4f0056374a463c5790885171606880270b8a42823dec7930f79140e2f78ca0874b140c1d248c5813e33f2461c1f11149171604181e88a13171403243bb876e14241dd46e78dce0182460c50f00a25b5a243c4870fd522be28b9352915b2cdc1338a069153029402248a78f161e1c59b48a58f0a591ca6f40c3818651f244ac46108c603f435748938bde4922433c2cd1e921c444f7482d94de2c123d0ccb311d10e563d0882d22662a7488587550402055409c87a12216054c8da800906d21da41ca482d82a6010c9df482b8036268a1cad3bf2ab60e5498a94468f43096cb179133153a027c5048b4716922b6ca9784968d831fcc3f788e111961b042d5860b0e761cc435446cf8bc20abc37e931311d91ac615786fb298d1aa62f585ed0a7d199e30f853e8be74f3c2639369270a119226ec5f309b916a62d486671e8a0ab4751466785520acc74b45a99c7a39041538e2c8aeb0244032454b813e11a229ed5cf1ec914cea798e668a0721fcb454497a25a0592243c6cf0e321ac43bf847d28cd10d6a5a8f4e881b25842f08eb91ef906860ca81a103d10e1601d803912090a265698b0114024d3c581427580a20192087c033021e1e8211dd31111d1050e6ce95b32061026661a81432b1a02620fcc289198e0a320a1cc35008206ac0d2823b03c64d042de8099067a0b24080829105b20b22074c77b060a371204cc0e70132488c020805b268216ec61a80e9035607e413a906503565b7c0a1859484eb351c287853c83f3468c5d940e9986a02649a085bd01ce010413a80e9090e008400e81f9015503a604c93410b7643fc91180e7186a09d49278c4722b6132c0744275986a02649a085bb21fe16f40739223008206640d2823b03c613bc62390ff09963e3c074c38517e22f6c2a58bf6815f02bc73240e7a44602642878574815f456c7338e271c8220ac72e4099813e026402080af03c63222057c879013230d40d881ad0082) (ReplayFast.packedGroup 6 0x49c0118265024a05ec10f920b0b2a264c4ae83c100fe57a49fe8ab5018602c681d900f1d961c4c708407d80fa047c092812703ee070c068801f02920cec6ef8195035606bc0288e17132601fc13283671c9a545442492af081e351a03ec01f0676049c0fb802300fa567c092812703ee070c00f833b032a06bc1b38db51c2e1ddc71489930b9644ec03f952080fb4da4061852f03fd008e00f81f7153a096c6aa8797032a58fc714401f803e008c11e81271aaa0d0c72940238046049c583402380fa052422480b100fa138c0118127013e0324ac58bbd14462e345e285530905032606480b1003e01f42868023047a047c093805103ee027c3c98dc5233246742718db52b1605b430140c9a9c2007a058c127003e08f49e1407d8e22007a029d1431b69008e02881271601007e08f8125024e01440fb809f0162008c06484e30292112403e9567003e014c0c6837717a628a45e18b8f29e6567c5fd86d325aa29a410f83c1134e264c4ae80d100fe2fa47e587170e3a1c7c5ff8bb526860a0ca7b418d89c6049c028809f031a2ef45118a4f171a53cc2a994d701720b543bc88b1063a1c5c3ae871d0e3e44445e08baf049205b4938418d89c60de40fa80512ace138c08f8125024e027c173818d03ba03440278fa703f2165ca798553122e0b543bc8a21063a49ea0fcc1f915c225145f241f983ea53cc2a9891729ae0b543bc88b1063a1c5c3ae9111258e24745c5418d8292138c092812700a207dc6b689a91ba205b410f8ba513ea0632029c01f00a201f4ab380c902921124271811f024a049c04f8c01178e105406883791352087c075401f80a201f4ab380c90292112427180230162049c08f812503ee027c16b959f00a6007c0fc8c5914862e6462f86bd05d246ec10f83c101a2251462742e983e645fa0fcc09f00a2049c06484e300fa07dc05880230292112416b959f00a60ba400fcc6719a629ac210801f19b1014e0fb809f00a2049c05880230192138c0a4844900fa0b5cacf86b900a607e417e81f1142507e605880c909c60ddc028807d2ace05242248023023e04940938b9718b61b4c0fc821f0782269c4c9895d01a201fc626866d065a242cafa8c612d9a4ab4a7b84850b8e16f4a11432d972e0d4423e85290e3a3094630934320ce1dd20fcc6d314d23024973951680a701f435c81f7013e014409380b100460324271814908920b5cacf9567065a0d542a9805314761b4c0fc8a2d143e4b9c27041f9813e28741a8811f024a087c1e089a713262574068807f146e19b40fc874711e612f20fcc7170e3a1c7c51e840d1465014e0fb809f00a2049c05880230192138c0a4844900fa0b5cacf832d06aa154c35c9567023e049408581f314c60b543bc88b5063a1d6c38b888711fa1c1425a829508d63cac02981f915564b1c1e0899307f201fc711435580a201f4ab380c90292112427180b1024e047c09281f7013e0d545ca8ae118a228e45d486d303e6087c1e089a713262574068807f18963c7433688b108fa1ad4294871718a63084206d4f720ce4d0a16bd4f509f20b5c206832d186d13e66208c9505d30ba41bc440d85ae154c1968a351726298c0f988b10ef244443ae891c865b07d417e42d7987a5b1c524407d8192138c058812700a22c1403e8c83187e324c64b832d235501f60938b0500fa03240a484490b2a047c02881f7013e567c16b826b0d221a4c2e583df27d62a0ca0081b9150a0e945d589ec8373049409381f720ca06e48aa960685af01f406480230b2a05a681d90371c1e36847f7815b8ba6501a029c1f700a62572064c07d03ee44241f185c8804701f4058812700a207dc04f80c90046056c838815522123d940978abb14ae05a427c81f3081a33146288c112d6a1b5416b440d89da315c2068c1489f331546098cc303e21036a4b930a82d353cc7ae8d691ef617440b4802f1d3505a602690d100c613a40b4415b8046032403e80b1024e138c2ca815b06ee53cc7ae8d691ef637ac026802b00c61ed43f7838f1d350dde093805103ee027c6408bf319a2315452d959f1b95056e2718023019201f4058812703ee056c1bc8355813e28e45de8c57186e07cc35c959f22fe31420adc637024e53cc7ae8d69009a103474d4023819202c4093805103ee027c0ad8023188231645e38a4318ce567c35e81f322fe317a011c15b0162049c02881f7013e0d546008c9519a629acacf802286ab056c02881f706aa138c279910913d50d56064837882b70324058805103ee325c6358cd719ce567c66e84e506f10326093811f024a014404f80c920e2086410f84e30b2a0f04068815b06aa10843c88377082a13e45368c6b17463844155920889f31af470844219802319c1748ce686ef056c04f811f024a032410f83c101a241c4271821900a21e441bb8cbf14da25145d14377813e049c064821920e2138c08f8125043e0f04068815b00a21e4420a8355132601fc034813b0162042c0fb817b05d21af46208a432b3e07cc27c88850a762794aa98376882b2fb4515894517210d565fb8cd705d231620adc09f0192087c4c98125078201fc08f80d100d241c44ae859509c6086403e80b1024e042c028817b06aa10843c8815b160a105427c85931d5a315c196958a8b2707d40f98a4089f318dc2c94415a9e61d0439f917318ad))) (q (q (ReplayFast.packedGroup 6 0x13c604f823e88f74d84273847b058a4e3c65389b289cf1214162441d9bfe3fbc20e8fe489cb18fc2ab91be89c34c0c03d95ca8157010405544c39ebe37947b5890f1d2107d60f881f5142513062ee9558896f238c8434385870a389225ac6650f0e1a3223bc11d01c611dc11e9677141a2db458e8b670e3e07cc12d8ae10cca06546aa8b0d069e138c2868aa516c622c436c847c88ef01945b6811d16ce038c12d8ae10ab61994506912b235d11b605992b488d7007c8b144598ea61d743464449803e2632210c01f1551071e26381c6841b08241068e82882b143c43e440daa9210167428dec87f340c40a1939f1fd50fae2f291ac862742ec85983128783007c4da43b38b6e36721cece271caa398c4508d4486ff35bc7ce83d11f310dde182834286d72c945c487d917010d7e37a85ed26dd02366f0808d1e510d563b386e108ed0b0e00f916e84934c5c1c7903682bf0474124962502bd09265a68355023a027c2a3824928e63cd419782c3148e322c35b88c28587294c8e142498e3a09245508ab3155a1b4c1f595371ab1092604f824923860b0c4518c3f149620fc3c2832f28e90d5628394950ece192a161d1c3113e2234051889b1216221c23686b72a3e24d425a831d0656566c602810b04ee0b0a124cc39191607b419788a482bf027c88e960109c62d3438e8249148e30a46458aad03d642243bf815f2be22f3a124c71d06aa057c55986d307d609221aac46d0e3a46dc44d890b0493145c899831d1ab2092455943278cc61e349554325921e402a188c63106210c5e3cb95fa846f08dc7ea936885ab09449b4425d8642543c78841cbaaf619420e3c3b3076a170cb0d41b98a161212099c0fd003e04b2081d10f13ed038e5c380e300ca01445bf810316e22da42728133166e1ea40fb801f0aa60c8c591823d170a248c1bb413382062dc45b480e300ca01445bf84e502660cfc19d8b0316460c9c5c3413382062dc45b480e300ca01445bf84e5013e285454e8b850da63c7445a88b1111a226c0998b55037215c45bc8b8708da13942a9836a83732a745c2805116fe007c5b4810316e2033c0ff8b2302da43945bc4133813e28540288b7f003e2da420883c122d1038e5b4809f142a040c5b8817b01c62d541aa81c716fe04cc5c383c124d206e46b88b79063a0c5c59141c7813e28540718b5502f60c940e3879d238e027c50a80e316aa05ec056835516d2040c5b88b4906fe139c0e596871bf1072e5a480e3013e28545aa817b015a0d545b48511170a5ae46f2805b25a638320e3cb8702f62cdc12e89bd23ed038e0718b868267040c5b88b7f09ca05ec12e87a881c7104404f8a1503d6040c5b8896d12d6071c5bf9239116a22dc45e888d0cb620fc8fb8b3706be2e1416a81cb026a04c4099969f01c62c44047808b21de506c3d2435fa47222f441f91f7166e22dc32d88b311e6443445a8887111a1e0c0818b7116d213942b0809f142a07ac6aa8a9d16220c741fc86d702221afc4e89137129a52b425b871b0392023c56783c301c50b560818b7116d22dfc9348b7909ca1b4c35b84c309823f241cd846b16464bbc909842d07ee2d74af083df1691071e5b4810316e2071c16a8b3723ee20e441e888d1066470c5bc856d253259e44c38b5d170a57845a442d5a4fa2d2408e8b850fca2da40818b7109ce071c04f8a150da6547c5bc929916ba522405d839d1116223c4798871211e1d7422c41c784062da404f8a1502062dc409781c7026a2c446aa8b8505aa2cdc3ce9133063a547c6d68b7885ab1dfc2b0832f156e498214fc99726cd0436b4b829e8207040c9158b7e82072e1c081855316d1040e5b48b87081a019408182d5170a13cc08642d5881a3c6459b825d245104362858677117a20fc8fb910b166d040e20680650f06027c50a81f3027a12e45a484f10b3622c445b88bd1046196c41f91f7166e08040868b0307f2101454e8b11170a1b5435b90bd029a096c0858ae9110a02e4081410d8f0607cc2cd88b311e6443445a8887066227441af81110d7e540408682d516ca1c6438d888508f2176c2ec440d803e04f48b14405a17209b413b92eb16450fe64b6896b160619ac19c8b2287832e1c2c8857f1cf207cc29d87830b3222cc47983c1170a2a747b7823d063a2c0c591871f13010f0600f81f30a761e0c2cc88b70cb60f04581833f25120224b4f80b904b62ba21e0c4f3003e07ec6c58377a14a2c421afc33103710d562ba8b5486a729d457b432d9d9248747e142fd9e0223d4a4642e986ca09aa16bc3df0bca0af4a91846085132afc40a8a7c850714a4471426f8dda393a124cb4d16862d2c5a0951f168907fe00f927683f347dca5791ec83731e0c56092b6832f027c0554195803e054a0c6d0a504be5b6a092c01f02cd047e2e0840481a30764a5394bb13e23dfa050c0a118fd0326a7087bc80fb351ca5d873f0a5d008e250848f2041007e00f825b00fa007c011839520e25bca011c07d03ee008c838805326d216e49d14023803e0cec0d7807d024e008c08f81f720e24424953805326d224642e183e106a609ba03ec07d0192007c271812704ca014404f80d12dfa2c0c5808a01092e2b4a068c07d003e03249b4859509c6049c011826500a207dc04f85c31b6a065c0b680c30372103c1af8288819307dc00f83690ece) (ReplayFast.packedGroup 6 0x426c0368035063a00447e1865701c6104404b940926f605ec06b8fbf226610cc96f8fb72d36198c9b940719d4e3f1445d87ef11961fcc47087ed213200d42f080111f863d2c15386830d263f046d383ef0c0e16ac2d885b3077a3f4c84986c32bf60c8c1328b3880bb416c7dd40119af2017400886191d4e177401780e11bea084c3f687f521321ee4118800b00d201c47c093ad283101c67538011005e17747a582130fda42648a380bd0c3208b4332823100e201a43f9882f101a1e8c02e80e11bea00fc68582a7066606b478480fd1a4e091c2df91111a1e3ec20d6c2a7046201c4007822d1e5e09c416886a1031f134412340e19d4e00bc00885dd224102f6753802f00ba004430c85dd042617fc67c87ed0822426454d82311bea01a405e826701c502f675a92071f021d147df405d8022186475385dd1c9200e46bc8f4b055a085c3f687f50fe242643eb87b911b22a6c118822d228e002c00780bd00ba35cc08981eb01c21f143e3911110d231cc32286430aba10a2008c2f3031e00440d68fbb268a0b3c7538fc51c9223a43f9881f05f106b67538fc5121a3922008cfc51d4e3d2c157818f05e618642ee82091a1603f400892a7268a0a44160836d0d2e3e0417b874119de26dc3f687f111b21354aff4011831e00446fa803f1f8a3a9c7a582af05e6186431b82f527fa0a14841807b035a02742098af685eb3f147538f4b055e33bc3f888d90fe6207c47082cf007e18dc1608f81224a104417a81ad1f7e104cb1d807b1f76266c27342f59e963f1417a80a91f790bd675382af0dfa0bba0c7cea71e12063c72480390bba0a8410b87f311c200446fa82f51f020bcc7e2869f20f63efc0d882c9068d063e753818f053700bc6bc418f802237d417a8f8103560bcc1a280111bea0bd47c08ea70356019401f810b0bba3d2c14b82170fda1fcc84d88e11f8a1a7c43a8fbd223a0a6c37e8fbf031e1b1c8e787dd091e3edc44d857f2a1610449a944d5a9aa1462008c0111f8911c616793691f62247c6bc42a3859e4da2008c2a31e1200447248ea7006a022417986190bba18dc6858f4b055e085c89187ed0fe61fc484d88e1103e23644928fbf08e23e0417b87412bfe199428c95a509aa3eea28cc6f30dee1bec298447185824a9c1678ea705f33d2c1578da705dd0a8e0368ea7006a18642ee820905461a7c10b91230fda1fdc120880d05f20db47dd87e90fa21a8c2f4804718890be675382a324a63e040088e49006a177410b87f111b224947df81af00ca1fd43e082f9011218dc7a58471031607ac2b38a6688e300d42ee82a3042e1fc446c89250fea1f04891869f24a6022430c86370fba1f843f1911111ce245423885190c8a159e208933b220114663328aa7096b24749bd44718bba085c3f988e109821b0c37d84b480233a9c2ee8619006a01b415c912308e2090447487f111b224947df87ed2136022431b80111e121356786905b1f6e440445740119d4e23a43fb87f50fda0ae4085826d00220b244a740119d4e0ae440680f127720b3c34f820900221fa402385e9044911c6753890d1f751146786892084e73f1434e8f092da603dc13943ef9f623f046bb889287db474c95491ae86831c444f341c7868256743858b352b2213541a0417fabfa0e5a049c09300be024c015806f0bc2085c3f788cb0d02005421c84110bca05fcb1c8a0b099639540098017098e24e48ae417f8df6178410b87ef11961a043f6909b077a0f6455c8feb0b6216cc1f9854707d1024e2f085e51c7a58e41ec8f690056085c3fa87b9274e3d6202fc015082201bc049802b0bc2085c3f788cb0fe623843f6909b0bca18dc02f93ab0df616d42d986990d36165c30385af07e20ef43c086632c7233cc29f405f812600ac2f082170fea1ee402f8e6301eb1794b1c839f077a00ac86e8fec80bf024c01585e1042e1fcc47087ed10ee426c0378015087210442f28e632c720ef41ec8d212062408c7f6851914a23afc3db869d009a0fbc23880f50c3e1bdc02f845082370f640e340939b46005420d8439012635142578d9c8127005420d88571aa60fb421c842f012605fc6a28d9d023636620bfcd971a860b4c6ca4093802a10f420d8dbd10ae354c2f082170fea0fb421c842f0822138c0498d971a86060c8c040939b3a35140378dbd10ae178410b87f511561f043eb87ed2136060c0498d131abe416c28b83ef0ad6159c39d817e8837354c6b283ed0bca58e41ec83bd002a10e421784111b4600d42f082af042e1fb43f9909b11c2106c6c78d8d1b0a1bec037936f0b6216cc1f993ab0a8e1b0a20dc0350d62367a1f6c015087a34e21f5c51707d9005600a83eb212216dcb6c43eb802a02644e58d9d1a72106c5418d92802b4fa400a85b71d8e3b2c7608e910e12389a00ac5b70b8e4fa402d809900290e3681c9023093a398a00ac9cb002a15d42f2884f002647e41f58657272a189412f822512d2352200ac5e5109e0054854838c8b8f4fa402d91f9077a4e4c01785d71f1e08543f788cb273e16ac7ac86fb1fe116de2f2884f002e16dc9c4915d288227122dbd1f90bca213c00b86550a1645722cbc5d7157216cc3634593879233aa2bac5751cea411448690568aeb15d420d8e151b920b4c70e4575a036396416990128aaf1c3c7f344f98e2255d4279c2fd1609)) (q (ReplayFast.packedGroup 6 0x7c021821b0432505c2de888104960e4c0d6825b04a22cb41a28121262a05fc18d95f90eca4f744bf402380460684271831d013e007c0d881bf221648ac5a5838916d6285c59c8b81157a47520dfc023034206b40d885bd0242138c8a191b50086457c0df83e319060e4c3aa80a10ada07020dfc5b90086007c4c6809f00ae466c2df83b9071206fc9b4920b1c6a18ec17441bf88ca100c4608b72836306b40908043003e2634b1c91b1036207548af827b037e466cb78936883ab007cb1c84e322863e8c88583e30086263485c936904961c941a241b1a36258e409084e3008606c49ee90a3075a0ebc8a5858d0b7e089416a876d046a0ffc31a41b1a36258e40908043037e17e40d841bf89c60f8a0d8c05723361abc6f841ad8086007c4c684f28343138c388402389c6010c011844909f1008e160829327d618dc18e81ad00463b1c7b48f272062367c34f84a10d9d008e160829327d618dc18e85d300463a44a358e831d8a354c250930f19561e9c00088f711e217ac3d888cb03420bc2011c5d305820a4c9f586370362008c3058ab9119e357c6ce88e10d3e12849d541b18ba6340c6b28f672b9a128436040238526008c34185ab269206c4469402385264d2401188f703631fdcae688ef12dd008e2f785b327d6179431b80432756128401193e91fd603fc55a95d500ae574c01341ad9b4640e47658f6d005e2ae4ae685d704c217ac3fa87ef0f72232c00081a1abbe16aa011c48f00464fac812419d8ba64c4caf6413f813e217a095c72f0a61038644490de81af010c09940bd8c0a2d3204bcda12b2e35ba038cef71df61be4779401180ba3f0c75380711bea4c5c3f6909b00223edc22291010c2e06fc037871307e6436c7df4011802241dc772407180223b9475380710526025c7c0813f2cfd025e7d78ea680e3004477280970c6601c405e81b101ae231472440d782163a9c6bc802f12ca00447728f4b1b4e465c1ad8260817b00447728ea71f82025c319807100f201747e18fbf08824e747248fc519963d2a038cea700ba3f0c7c08d79005e3edc03893631f7d01c67c0805d1f863edc30b80bd082201747e18fc100e20f6c7e280d71f7a0f949df87110df22d2a06bc9c3059902f6753805d1f863f046bc95cd0fe223648928fc4812f00443fe8ee480e33f040088ee51d4e1a0c1338d79012e0bcc12f808500e202f41808cfd1e12392407882a12b9a1fb43fa880d0f7211c413840bd80ba004477286831d4e35e412f80851f863edc30b802f1f0217fc3a08fc4812f1a0c0088ee522a6278c038c05d1f863edc30b8ea71bea4404413405d9b4e0384038805d1d4e3d2c0088ee5017a035c582809707de092c11c827726d1038614d8ea6812f3d2c05e80d71d4e0044772809f12ca025ca1082171c9233f442e409780223b9405e805d1e96035c58283391f8225943f788cb01c21a0c04b85e90c0d03860088ee5013e092c13540d780223b9475382a7052e3e041808f08817b0044772862922f501c602e8f4b00223b947538fc51b4e0abc58280bd2be601747e08ea71e96369c0088ee51f8a0abc58280bd2466096c4b280710b7a16e4314885d042a1fbc46580970cae1cb4311857122e20d147c040bd861a0c2416240978c521a0cb34825f0b56006c8bb83bd076e35da038c07110ba5754341825f080e48cc2f4866e80e30c4431480792be6256cb34855e80bb5384b1f8fc11d4e3d2c0088ee5173e027c02e823f257a4aec042877b10ba006c850916b1f6235dc3588fc480bb00441258ee480233d2c7538fc100e21bbc7e282af002239244b187f3103e02f404b8f4b1f823a9c0088e4912c61fcc47087ed101a01c437789651f8a0abc3d08fbb00ba3e040de8f09054a4c3c17984af068e0d0c7df81fb261a067412d8db4817b0b3c177409780220b247a58ea700e21bbc4b28fc5055e39243d08fbb02121c443568852802301c40088fc32c7e01747c08227012e0b3c07080ff017a1e4c1b38ab501ae5412070cea700e21c4407086ef07de3cb430640e180ba3e041c0885c812f01c40088fc31f8a3a9c02e8f81044e025c1608f0901ae3eec07b829b27a5035e38880ff017a1e4c1b38ab522ce075459681a10256265427b40bda9c257ec2e5409780e258fca7086ef1e963a9c02e8f81044e02f4784945f012e0d9c18b85cb1f7502f603880111f86538407e8d55051a44543c98ab4812f09b414b945f0d460d6c407881d05d901c67a58ea71f82369c7e282af160a259402e8f811af257343f687f30fde203447088cb0d023ec402b85f900e23eec4e987b71c923efc16081af1e1209cca0182cf05e6089412d834480e300447e18f4b1f8a369c7538fc11af20abcae687ef11961a047d88b0500e20ef41f285ab098e1a0c2428ab52b8501c645f93bf169501760088fc300e237d47e28f4b1d4e0a9c18e8da700ba104432b8267039a2e245828743059a117c7df405d9d4e00447e18f4b054e3f04af687f311c21fb484d90991b4e01c46fa8fc5012e10dc21f8fb71f7e4fcc9a9963b1e12145c02e40978cae07345ab40719d4e3f142f080111e960a9c01a88bb0fda1fd43f987ef21321f0447088cb00e23f4c8a3822b0b6216d430e8fc11b4e1b0c30387810e861a2c47588e310d6444421384b480e30bcc0388ea71f8a22ec3fa87c10fda) (q (ReplayFast.packedGroup 6 0x12e4991406d812639447b5404781ea010c71095d7082258e42e78a0b01ee111c07c8047207640cc76488bb030e1fcc107882f00da0cd403e8ef8808f008c07b80f51c42575c20896390b9e011c7658ec51d8e596405e82f3066a20bc41888db11ee19242da86c302ab1bec74840bd8046010c71080f5141603dc0238ec52cb2575cb1c85cf01f2111c20891531cf60f5c0158d52808f575c0218a0b2c72173c07c844708224c5c8f487f30c3220bc02390351df6061c19a807d85e6454a023d3170fe620bc47087f511561fb43d195d7082243648f486150c2616d42d896390b7a26dc02380bd00f9011e20884e300860e7c8af91670972145c296929b1db2011c0aa90311fd618141d14155830e0cd419b8569069a14641bc40f9882238446ea8e0f19de1fc446c86490b6a4a0c4db40f78b2a008a07ac0431c42575c20896390b9e282c6b78fa11f3a3a747cf95cd0fe2236407a80f71f3603e46f68431210a3e4a07ccf9d1f3e0fd479e40f7882210ec2168ded2d823e4a07ace9d008638846b78f9d2b9a1fc446c87f50f821fb484d802f14163e7c7d08d072bae1044b1c85bd0b9e042c39f8f9b087610b43348ded1f2615b4389852100de5814866916703d63e5c28d869d03164b8c3ee85ed0ac903467108f6b1c1e403476484bf006a0cbc1304093936e1a7470389b7006a16d434e8e6b2049020681d8e11201e5b04765407da07240c4b1d902280cf3ac43ed40238d0e0b1407e95750e22010c1cb85cf0b7238841c9807d1ade3a7479e8f991f423e741bf802f0d62320c7c582610942008c0338155040650ca03ed5750e221a1c16280fd00860e4c1cb85bb0b7201f4273936101020b1407e804300ae0edc98a83f70ede0b54a779685221645c2040c687058a139c95289b30496423203ec39308220e5c2dc8a0b004601f47578b4b2ab6123c0ec407d81a2320a011c057159a0edc1fd85be8013004402f8023001240bc7b2804314160e5c1c9902d205655d43888ec30b7210441578b0505823c8c34f807d1c124c5c4fc83f50fde1cfc4659029085a366c803868109b63fa4226949880fb3b0c816843b20521cfc4db4009870258e42de85cf0b72010c50595d700460c74085809f003e05244c682fd00120774027824f1262089416790b905c2079428a915f0d9a1db43b98355085a15b4230825500fa0c6c04940098086007c4c682fd0292052cb1c85bd0b76173c5058023063a042c6b681c300120b3c85c82e103ca087c849915f0d9a1dcc4cc817102de52c4040807d0127024c5598c831856322c87b8c9081271ba41ba8a8880fb0bf40d0928301b200ac03e86e915124b4ca5d95bb0b0e3c9a03ec0f712c2003402693d31e1d00260a580092c7216e4aeb804300fa015c1db82d5262901f602195d72c72173c2dd801f131a35b450582fd034201f4049928281b3367c37d8d64812710449f880930dd22a2496994bb006a3bdc6cf912312860364958409396821adc5a6407d8086575cb1c85b90b9e16ec2de801f131a35b40a5800901262d2c021801f131a0bf40d095d72c7216e42e785bb0b7a35b40a580090126008c18e86e91512113c10880350fe60984470835b2b1601f42838c5c80fb58e42de85cf0086282caeb851522be3abcad2807d0ada4582049c2fd14161bbc2868853023a424c0d08eaf02d2024c1128047003603e407a8d47039e12544d68a8881eb0bf40d0842d016603d407bc1ad1cf503d64b08d9f1ad6361a059ca89089e243c4d2900a8127086c12d94bc80bf004402180f707b202cc20d9349003e263417e81a100be3a447598ec71baa1bec0ad405fac164d249f5810b0bc200bc10b87f50f72024c7b48e0d2062402c02f80f503cd024e2f0802f042e1fbc46581b101263f943408f5e83634a0c78f8dfe835b0834748946b1d663b1c75e86fb06de17bc2e98621251d05fe1278224825b072c49f40b381ee007c43a801101ee0f640598293034204840a5850f0a26007c04f8023008604b40bf81bf035a06c421696d50aee1dda0dfc1490296032c10d956a836306b42168399081216e46da41ad8182351a0bfc31d08c606b4223817e835b06b45af8b81142e02ecac58b3904ca038c12d840b15d506b626192831ca21bec1928ec68343368c7f88ecb0b2640e2096c0b30292143c285801f05820f64170827b0eda457c096417f8afe0a246a3412d808603046a3857f0af210b410f945481670f6401180430266027c00f850f029604b40e18021016605fcae3863b049e0bf40718b011402102c569417f803e052c04f8043038643ec12782250d4a16e42e18c4923620e641fb93cd1a8d03de008806100463d9468c902b077a010c6cd83e30bf203dc31b85e527d621f48148ec30dca175c968902f2aea1c444768bab0d8103de0088023205640b42e883e31b363d9468c83bd063a042c81795750e223b0c01782af11da4dbc1af8b050fda1fcc3f785eb05824264406887711c2232c79185ab01ee16cc2cb86c30aca1cfc44184b281ef0abc1cd869d07d21cfc39787390a4e12f4a0186a3111a209444e80f7059e1b5c23c9369240223fc901406180ae0f8a011d577004606840bf83bd2c72027c27180430b7217940d68053044a4da410182e900361d5431d8060835b179404f804321de537431d8449241505fe27183bd2286) (ReplayFast.packedGroup 6 0xddc49840d184be4da2030c06104be1a4c348864d0c9e0f7cb6d85f917c5018693f81a108722a0c8f0806104ca08141a2832101a106860d08205887a10e409241a1a79a01841ec84391a8d0186541838b0c9e10f4326806082cf17e4348869304be24b2030c6930d2201841f185f904be173411286a7217253fc709409787b2025a064d3f70037059c00d82c9040a179434980c907c61c442fc826504be25eca7f85fd10ce03b4b7593c2819300541ec80c90186068200dc167041a19342f2942304be059c10282c904624cf499295f9003611fc1328af51e220d247bf401b82ce08c4afc820505924cf499285e50d26099411a801b04464aec2fe8508846b318c2358af51e222a1c7bf4231841a10bc32685e524ce1194b1e81e328524da2106c2c9002a13e20b3c657087a10e40b3865708720b2421e81bb068e45b42a142059a6641941be805f27ed068e0b4814b0e2105a60d18231233202ccb3c809f041a005c01480430082054c854814d22da138c286847f29c258fc1648d332126119c0b48bcd144a2f3c5ea8bd3174e2f2c54984cb03d6533c05d83271b8e0f9c1024169834258fc28680b30dde050c54486e90bc2085c3f988e10f6e56ec4298dc70d2e14dc1f482bd0e7e05a2106c23101660df43778235072e282c2dc85cf0b7a0e94388850d047200741dc820d20623d9c81a8ec51fd6011c7928e61206623a41b785ef0d3e00e43f684070fd618e41f442398e2202cc1be86ef10a6011c113423584621c4411a8021072e0df40239426846b08d427183970b7a02ccb3c837d013e214c02382fd099627d423b8b67177a1004ac5423586fa011c1644231834607640a98513016605348b68231036a5afcb334231a152429405981530a1a12148b68231046a1bbc7c78226846b02ccb3c93cc846314d497786ab0d95089e73090351d8a40840f3c5e10f4102ce0d187110a1a02cc11390a929c2079c233842d00b5089eb1c95d70b7210b4a708cda81674c94288850d22520df43778179008e02cc10f81fa816744a41be9325008e36f428681790dde02cc7648eb30ba243446a940b38bae14340bc912906fa1bbc0238dbd01663d648688d64816744a41be80471b7a175c28681790dde02cc6ff820fa1a234e2059c51122520df40238dbd0bae14340bc93250dde087c059820e843f10b449d82eb1d5d083e7f790d11b4102ce6de839d055a02cc48794c71fc907ee70690371ed2398c8058ec7055a243a0f3d0a119b60a2c85441e5810a3bda0ecc37d008d075636a848a83970f3c00841c3899239fa0e0c741098106fe7d484b12c8106c60088493095633a4813931b287d06b620883d1035a016c20e893b09bd06b620891f112760bac80f4187885a40320b8ce65204a0b4c819415b8d6e45320aaccdf2b5d048e3c788a7167103e631f8a64816302c407c80d10e2103e60588a6f27d63e6c00f8987158903de03c80f5813e4a52058cd6f1d3a00bc79e8f9d1f3e0ef41c787ef119602040588a6f249102c66b7802f0b6617ec1f48fa08103174442885fe8017011c00480110016020405880d1017a3e7a068cd6f269237b40158f3d07b23e2c7ce83bd1d3a1ac47d040b1810202c42898046816302040058047001200441ec83bd008602c42f293e9013e4d24b0584690c9a1a4c34880d1139a03d4162899d04be17dc1118a5908f6048ca9089471a8d03d6132801f1e21034634886930b861a9c16282652786097c8d49456816343e487a82a7016240dc6d08ceb1fdd02c61538745206236742c98fea8103002c0238009002202c404080bd80ce21547d040b18e222a0c2f2804301ea55d41f180610bf24b4482d80a181422daa04bc0610bf2466c23282248103019c7cf406d84c611da005c04700120044036800b27d63b248168f9f0162020405e8e0e81034fac81d85d727ea1fbc46580351a520ef439e87330df2492435485aa80170044004804700da02040588097017a1eb42e893eb0a760ef4021801f0016341c7a48ded1d3a3e84015931712c254fc397873924921fd43f7804b01b617ac2f68899119611f429385ab116222348938501098a13fa005c5d10e823b2c708802f049225843fa87ef00161f0446580d101eb0b1427c40d18e82174484182932aea3db42d582610c7e27a205ec43b12bd025e9f5809681634fac81b8f9d01271d0481c40819f321d04817407d8c323baa036c0110012011c036807d0e8240e42e883d91fe24fac04b83bd11223b2a03ec07d07b235bc7ce8f8b0b263a7203ec043052604cc832406da7d6010c7cf806d052604cc79482951ed501b61ec93eb1fde368481b85931d91011e00480110086008cb1c95d7141616e42e785bd0822388407a804700ce10ec216806d1ed63944068406d80ce10443a08ecb1c22403c0588cef006a243c0bd83290fda1fc43df859f0ada426c77d9167135e409c22693db1e56571466681a0808f004400480f50046010c71095d7082258e42de85cf1416011c21d842d010201b403e8dd51d8e3af430b806f224a235446d909b11c20fcc28b91671d820554ad2407d8022002401180431c42011c50595d7087601b4208842d010258e42e78cef0fe2236432485b50c2e26dc853900a80db010c50595d70876104421680812c7216f42e78ec9206e08443f687a31b4201b41cf915f1fde))))) (q (q (q (ReplayFast.packedGroup 6 0x23643f687a30bba00d404085ad0c86367c2088115056e16c430c804d0742491c77b423586fa097c3418005046a108c4138a910c2e18646d5808529cd08d611c8061206e39946d083cf046a090c1568f6a848739941be800524ba48743a884a70822441449088fb205908e611c837d00c200147d48a91207508d611a8004847f018413295f92c56057a11cc37d00c2179c31d85e3000a08e41de93bf1aee4fd4afc85f90fea5834339884b12ce56a426c918306b108e601a80610d062a4481b92171ed508d62f180610d064fd454887ef206e2df47f74231a8d21d5a111cec9284239920f2c6170c32079480542159d9243340428ebc841f0a4c0614005800a38420f6c3f1089a551a002cdd5000a0abc6f240059a7200146ea82231a7207b43418dd5000a0df425296911c12379410788ed1bfe1fbc45f88cb077a383494185aa83db37940028dd50bc60df442e8e11055e085c3f788cb0fe6207c0f68e0d25064c7417782a31bfd07b60f68e09000a08542528e10842b37940028e091baa34e41e6948f1c21083e1e1860e83db07b437780051baa178c1be885d042a37fc1078e0c842b07b41208de51a7200146ea85e306fa38346b1824b00ae17e410c8ddb0776119410a8e0f0c320e3c4b084d70fd908566ea800506fa189c32985bd1c22523c25596910be6382a0f6c2151bca096c002837d1c1a358c10c95810462370c589800506fa358c7068de51a72375442e8e771c224a0cb4881ed01fe131c70596712aad08c669c80051baa4c9c2588e10842b00141be825b042a35dc0f08de4842b0b8c00241ed855e12ac1bd4005802a382470880050df23832002c1ed1c1e08546e18e111baa23a43fa87d72516005470484a9268e03c46f0800502f6003c3f988e111321fb484d84911c0e37d42d7873f1c1624ec701848520b612e428b84fd2c0a164495f41ed842a370c00a8e091c22375447487f50fae4a2c2549347001e00143f988e10fda426c2f08df520be18dc0308de50dfa09842d786c703da1e1419785b5057a4a5c70183f30822195a10ace11001237b46f282ab002a382437e800b008e0ef46ea89b70b6641cc70640159baa37d47068231002a0a4c06b928a802b38347088215002a37d2118ce11042a37d414c8015802a370c02383d91a72164c6ff4215877a011c6e188e91bea417c3fa87d70572333c703909d089d00567088df50f863824118849d095e381c70582151c1e10e400a42319c22175c2398d38842b37d482f84af1c1624ec70183710c2e085484e8dfe842b08543f685d7041217bca6386b30fd508960308656844739dc70642218e3e423a0f1c1e102be21ba0f0c2192b010776369828282bf057cac081dd03c21d54aa841e1827611acb35415f98ea057c12f8ada82bf0184b0695f900a207741338b291686019459f8b4b0cda1e2c5a081e11b622d14390815e83c32ca40288e852cd648220eed22b165256040a3966b039e48a45a34147828e11aa066c29306923882030c0cd00c103b66bf8ffd079e59ba066c3bd019a35dc99280cd077a35dc99e844f0dd2050c297811f01da2a220e6cda51b0e0f146cf411f877a50e4023831f1a8903b61568183095e1f54474406181da047c0308439087a1a4c13281cd09c60494913966b2aa10736076811f00c206ce1be804702a5047e07693e9002a054a076c011019a1a0c3498691023e104407682931f1e0bf471080fd150906862e18221290d03b690e8d531d8e00c4076411f819a0f7c133811f039a02b40b3c051003e18aa08fc0cd07be097c00882670d06217408f8e85003e07dc8528139286d047e6ff8d391c1a1fec5df40eda43a47fc75940d1802230b4b4a40cd81da018406880cd272a0f6402b954681db57e4066c0d1019a424c266825f0d2609940b389cf22ee4da432785e52d3a03b408f81a12ae62a1a08fc0ed212613342fc94a30ce6099c166915b160a42a4b1e830f03c207dc056825d06a6378a076c5f9294619cc1338905176e03b4b1e81dd003e097420640ed8bf2424c26686732a9607846b640cd8d260344339826524e60184271825f26d203343b680ed241604ec93f9503051215fc834904f04f24ed4094814b0b8903b6076963d03c611aa076c67300c24e24066876d26560344b4e825f26d20b7c22e80ed023e35b48ad411f8c4a1db41328b0514de4f0c87590ff078103b616282d908d5033612f93690ce645dc1328061271249cc3bd877105b6033416f8313058a41949e1882c819b58f40ee80cd0636047ca2f8f95278603b208fc2c5059255f41a240eda8be20b2068c22304620894076806101a2099cb6e83e50cb22a0c08f963d23ea06cc9f5906a846303b48cd422581da466c1118061272a1a4443e80d10d265b741f282650b165104541963d03ba35d490883210af615347cd40ed84460e9c7ba887d00c203441338edd015a15fc144822504ca03b2112d38904ce4fa413282312cf60c84112848d0c8e0c52118c49f07aa37ba112d67b06424a742464223a126097c349869101a209940b395f926d22764498864f0bca45dc37589cf044603343e6963c84474efc11186eb04ce1b9cb11893729d2058c1a0840484470b34af3886681a3097c111909301a22762111c3e500c22752106c53d0485034626982651dba540c06841a1abf219cc132825f0ef6) (ReplayFast.packedGroup 6 0xf6006802d000a08d40308d5d00764fd43f788cb0fe2236400880950d06209c86285ad007a16c46ad860911ca0f447738ef300b610b477a873f1df500f686686dd1dd500b602b803b001a025402a803d005a00443478071a3224f1a016c03d005a018400680951aba26e41338683008221e40388619042617fc3f687ef00ce02f41d990991196524c67c86090b5614dc20885eb0156026403485a70b42099478b822f082e0d744f040719c663bec77a8eeb0c2e1064391403d801a02540308d5d04ce1a0c01e8011008e002c0048879016201c430b807c80e317fc321802f11be368c3fb82b52bd900f6006803d012a0184133868300e218643d785ff08223ad405e40719df63bd420f873f1021015602b803b001a0254133868300aa270cb41841108760044a308845108e232c46c86dd00e216aa02ac057001a099c02a8715290a392c0084055805a015c01d800d012a01846ae89b904ce1a0c8ad95a10fea1fc442588d900aa00441c1925d182e1044a5b80ad258e020403d91410f360b349e14081802255047c8900e80ab0254006802d22b656843f788cb00c23574133868310f210ec07380ab015a275c9cf86090b56020403a81a70bd23d243a0963d1fe201541db40578076099c1de805710f244a41de837d008e00b400680950d0602bc06c900f206a368c42c841919f1036615c80d91dea36744a183d10822026481440d985721c342da823a815f00b400680950d06399c72b8e610c2e1c3202bc0af012a539c30c8056815f09947c7801f0199015e0068011007a025413386831f52539c48481c1128656a4aa48411290900ee00680610c76099c01d807904ae0214b1480db077a015c0088d77277e424c7d495a7124e00f41e79369117e08dc06c82af03ae163c6a08d9903ce02ba02bc3bd265201e41be89ab0156011c02b80ef03221ba49698b0481df53f48ad40db8076018403c93290c760214006826701b603bc08780411356015c12c87631322486a02bc0570ec24da2087c00d00c2099c0088441243a58747c740ef80f202aca378011007e3e3c90e40db8076018403c940f0b8202141338411015651bc0568413007e069c8c5403b801a02540308d5d0d06001411a801127ea1fc43f788d9119619f401d81150c12002c2d88645010a395c0008d928077021401d4059839a556a01dc00d046a0ef4023868300c2357404a800527ea1fc446c867d0fea1f0400880351372395c6c9805911ca3f9402d841100763e4c15981810461016653f90068077074c03082670d06016c2088447104e184482080da801b01844dc8267001a097c6a9803b030e0044004818d077a2a241e88ec300b607b4223805903a6177c06dc17902364bfc26785391c8a39bc2cf857880b302540f68ebd0c2e0034002806f06e2354c0c683d11d86018454481870022016c208803b0012389c18e802b04be35743418e7b219a29dc129820b11aa016406d817d021e426484d84a315c2451c1f983f101de03c40e8882921d907b6006818d1512061c0088d5307a23b0c02d84110076002471380050056097c04a80611aba1a0c216808518fa1d2473d418d8076061c0048e27002200346a9800104be02540308d5d0d060634304885b119a39ec46c8214831b061c01d80091d2200442f78eb310c608fa0c3c00d1aa6001404a80611aba1a0c1be922d079e241ca4e8843108a39ec84d88cb273e182483b8e911d6616c42f48ebd047e015c03781ec801b088c0068e271d22018413386831aa600eca0c80091d6a01ec1be8187006247fc2208eb313860f9411f403b9d3a3a4404a80610c763b2cb4e874104710036748806100760044006818d08220a743cd96ae807700ec085843b04850636111810b00c23a4401d826706fa0034208829d015a01ec8a081a70f2606340af400d9aa6088c0308d5d272e00344818eca80773b14111809500c2357413386831d961cfc01d801110f23af430b8419048e190476085d511a900ee765810b00763e3c3d542478e7e185c20c85410c82004446b88cb273e16ac75986f9213a3b0a111c09500c235744dc82670d060ef45448d5329920f3c1e88879008e3b0c75e8e2700b644a430b84111d8a3b2c39f864111aa21dc8798ec1098e502c2de92ec830f0df404a806104ce0a7440986e2812b01847648061012a09546d0409580c236840308f6b04ba175c1de804704461fd43e08e65055a098400894bb030e0254002418780c209741de80471cca0924130409580b6104401c8231030640cc216900d012a01640c380f301e2091a0c3c4110462060c819923d030d0956130825d0022018434188e51fde0f6402382551cc90986030902d04ba00442eb863b0d0636841e882651ed63d84b04815f11a61fdcae68223054e002400580b084bb018412e83cf1b41097612e803d00c21a0c81d8e51240909760308f6a84ab01846ae8ec904aa3fbc02692f31ed50956271806107b20994afc823f2c1a5672124c3bd29760f3c45f8011204a039c81982d32075091e81294bf1e51090e04c815284731bec5c4411386fa01843418f6b1c7a002c08a400182160014015823911a21f5c3dc8063000200340488f8f022508e620880611aba1a0c2d5939f04723a4475986ff00b63b0a11ccd5d021600144b0926301223e3c64f4115800a4c5c3f788cb0fe2)) (q (ReplayFast.packedGroup 6 0x5384030886f1fee0c5c4a0403786ce03a2010c021006e01bc7c782fd01ae3ea2037cf8f05fa035cad382af299100de0108061160a038c30280c32071008657a8021044a00dc7c782fd0226388201bc225086e10cc09240218042096c066402180420184437891b29ea073c81a402180c2038c54582250822006c2268439087e10cc0088005169653d401b86371eda34b481c900f0c021bd403783831086426c1f8861b0ccd007624295ac803700742f280110042006cade8101044a104490e8ecb1c4e088c76384b106f504062f281008037007401085e50022006c2de9487044a10440e48ff7160a088c90e8101877a49b2010c01d00363e3c2de9487003604147c780fd00c2355c16d821906ce1374074401d8036041403086532a46089455a8627294206ac1b38365003a00847c7401d80c2041400d8ab503560d9c1b294a10ca6189c1129523003a008674794870226076c0f4825b03d90076030810500362ad40d583671c9e089420895230ca6090c0dd84390022070c00c801d051a3bf411c8b04803b041400d81ab06ca008400e82530201070e08481c283770184082801b03560d9c72786530c4e090c0dd84c9091106ee2658afa835704141128349040a006c082824300c2089432986270692044c7c795d529de0c742718011035615cc82d801922e906ae22180892232132c0e8411381ae06aca0941058486018408285130a95041608285e5022504160308ab50036090c32995d527f6041412a8113264a58e499e81ba84ab01842a58efd043213c2089ce212bf2095202bd0a515dd006e02b811304860144283801b01920bf487d83b504ab35dc57a40578036032400882fd044a104402b8af484a7096c06a4113803657e417e80c91aee090c27180610c6e038c0898bd31f4a2f2a02ec22508220e945778d3e8037090c289822508220ef412180610a960bf45828223243a0174004801a848713e4030823f04862ad4146424980c22ad2123d19b07c5090e07e815283b701849fd95dd03b60b749d883671c9d08fe03090ef1aad08e690f8222846f089421994a8846b46340b24231890a457c16341c980c2355a0d8d5a729923ea4ad482af0362487a0c4c18903924ad2117c0610ca6548ca18422d82a6068c1f042239d8e087e4058e90842b0d4405c84fa8417082c10a8e9505523a8210ac2b3055a3d0a105ce2b12f238f204fd5bd05020e1204ac09f0129020604f8080801f027c00741f5813e07d20fdc09f05d107b604f890083cf027c53941e5813e29e20ebc09f1ce1074e04f8e6883a3027c5fa41cd813e36ca0e0c09f0a3906de04f846e835b027c51741a7813e4e1a0c8c09f0d49063e04f947a831b027c6714187813e5b120c0c09f234d05f604f93e482f3027ca0c415f813e4792053c09f014d035604f80d48237027c4944115813e28aa089c09f1449043e04f8a1881e7027c50040ef813e281a073c09f142d036e04f8a0281b3027c50240cf813e27fa05ec09f141102ce04f8a108163027c50740af9d1a0ae47ab40ad8a8a154494040ab8002038a04ac26b019e4ca2049c6b70da613a49ea408198f231dc5228c6f18da13a4942407da2a248da038c79f0be1015e3b59641149a3ea202ac639090d00f6149921d1aa500ee00f9168806b027c161400f801e01a486580a6805b2cd459c8d7d165d0066ab7849909623972006c0711d89000612f8061000240dc006801903ca00047638061206e1a0c67c8d9e803301840009037056e0184000903704ce109420f8e0d10f20042006c0011ed240c47638265001a0a4c15382ad1f3a4fb4731400d84ca00047638061206e17744dc82670d0633bc3f687f12132236400c900b010a3bdc30c8643005a3e740068a07065e0c8c03292c714090036000826500c240dc7638cef0fda42642ee87f111b2006480580851dee1a0c30c8643005a3e74006878303e6166445b865b006a0c8c54d923b045900d6006826500c2000481b8ec719de1fb484c85dd0fe2236400c900b010a3bdc34186dd0c32190c016878315b202e495b92b500ca02241e0402d800240c40309037001a099c341831d139248a400288ad15365a9c38f8b3913622cba006c2650002097c8188f6900c200343cc960d0d2a19c493f811d2c86141c101815f2aaa35dc1be8047231500660308001206e1a0c1f381b7219900365738b8304ce284c59a80011d8e018481b800d000a08d4008800b0166317409d81fb22c610b400c400d8f0a022404992088003097c00680950d0600b411a80110002011c00583bd02290006006802d000a08d40308d5d27ea1fbc46580110d0600f420880011a8a239472a805b1cbe0f44b048112800300b40028095007a1094208868300c23574006823527ea1fc446c867d0fde232c3f69099002200d402a85ff00762a6ca2d834d0e3e00046c98d9d127636641b980f3094602fc17583bd0c1216ac2f585ed0efe063a000c00d007a1a0c472800107a20ef40168005012a00f42128411001a08d40308d5d27ea1fbc46580110d06015c02d841d07f23d64969821e80af47c4b49893b0f9d0006006802d046a0004008403b882200340168235002200ec3418d5b11ca3b9c02d8ef307a2000202ac02d000a0254212800d046a01846ae803b27ea1fbc46580110d0616c430c86091ab63bd41de88e50359) (ReplayFast.packedGroup 6 0x474028906f2bae48ac88e93bf0afa5604040822509c102060a8808107c6575a040c3dd023a0efc59581e30101054632587690f2a466c0a883ab0b46054c0b391b52141059e5a782030a56117420185231c6a55ac4d08aef131d05460b383b9030a170c2dc8203169e0e440a886ba830b059c1dc85c30b72466c32587950eca43a45a7915f2c8a19ec201956b277e30cc4c741678406004c41541638efe1c742a7874b1222242c47e847d0d0a1c0a0a2d3e103460f92093c50f205d048ea79903882270004437406d84ca01b2083c329044104163418122815b02b44ed41018a16442a076c415003502a600f80a880c3018440c40e9a23a006a071c01b230503864fe8d3281a716143bd40cd857208ea064d0b700220f3c87e40a5ad7e066a02ec87d003501161a781d4807b00447d48d7b093219d200dc01b008a142c022801b0a1a00f4032805d00e307bc0f5838680bb00f4060806101c618dc02e8b41168e2d2c5a686b702a90176022803d0182138c030863700ba2d9c8718b81170601be35b903880bb038c31694cf23823b5492288b30eba18144798aeb17121d3412d93bc808b011400d822500c2017403783af02a655ac03880a5087a0af404340a587ca0172038c0612dba4fea037c3e300bb0174388803d008a0a4c11284112bf201bc2f293bf047e4da416a824f04b6478c0f09663041901beafc801b00c217d403086532a46006c112824f04b6598c3cf8e4f09a60c2c01e963100dd00f6022803d067a563201ec04500c200f4437833f044a01c421f953880e30184022803d10de0cfc1e0403d808a00f410c8061156a4e3a01ec061043200f455a8045035206bc038824d0d960b22038c225007a10e421981af087e006c03888a91d9901c601e824f1cdd00f6022801b007a049c038403d844a093c12880450036032405285cf007a033423383b1134e387a066c0450526006c25c8225082257e40088d77243a354c7638eb3043e2322052c0450526006c112841100c2194c313892708860044052809d1e9e2b0c0a281c5243a391c6a98ec71c4e0614b3040c9887a0492038c50b02a5006e00d804480bf0ce41b383650d890176aba80590e222d2a018c5812d3d006e0308ab500ba01c401880610a26152c19c833f00be21d4094801a80bf080407490a91e0e1b2a00dc03100ba01c403085130a960cfc090801b06fa017a00dc01b044a231c1ef919b0756412498a40718e22006c240822500e210e4aba80a080e3006c4e38579091a01be38893cd0b4e2daa02ec01b090200c4149801b044a1044030805d0a2a1bbc3cb8f6f00da3d8c1008579279a1b140b480ed00e22f7c0178c2e80bb01749fb815280bb01bc3aa82930036089420881670af24f3402e406f8062006c0308f6f00da15e4185403180c200c4437405d891a0172018c06100de00c43778d5704960a4c1128411212603240088d77243a3acc7638f131aa503260308ab5003608942f2843901920e5c00b95d50522351caf793cc80df00c40378513048d01c6038921d1dae30bc1bd8eda80e33aac7ec94c71f6901be03780610382093c55a801b077a0a4c1128411053e11942f283fb086655f49e68ac280df4f84018c03100c21e7c14982250822424c55a95dd1aae1bb472785e51aee560421a403180620184aee8ab50f3e50346ab85e504dd00f6052816280630894069867f21420fec0308ab5053e17942dd89852582006c1f280710a961cb419e956b150d006e00d8225006201bc01e8045019a0fdca0640cd80c2577455a94d10eca1dbcb1f854b05960332037c03100360894030806f01c2466c8f1886f03f60404112801b007a0fdc221887500c2478caee918a82030cfc02240e1803600c401e83de80df0f9401ec061156a0af42f295d529a100c600d8061156a00c4312862729a100c601080610ca617948498293044a10440088d77007a48740188eb31d8e088c281405d87a63b4200dc0e1044a01bc02e91e3003503861128571087210cc29d80610c6e2ad4aee80e300ca0384603836b16e604042a5824304620332080c637068a096c4a9866500c2339431b93f90d162e0c59081dd16dd0386112857100ca018407195dd156a10e4219863702020dac07084e329c2576c66d8d77168e02f47d28b3e81c3054c8af80e082031bbc28a957481d30b2402240e1a286453c29c40cda2865b746fe405d844a018455a857108660174909827d2b8501be1128061156a15c4219805d020e484a02ec72b02ee457411b8534808b01bc121802100c203342a580450036577423281fb2315011612180210036018432b82d7019a152c1ec806f156a0ef482483a9086e0fdc21980452dde03843b69139060a077c69996db04b627d402e40e18486008400d80610cae0b5c1ec904900de10dc02296ef20ee10cc1d583a7156a01c4b6d81fb125626ec1a3407184b6086403840cd8486144c010406f8042090c2898243004201842a5806f0036195c16b8ab526360f64070801f08860fdc22e93cd1ada326c1d2895080df006c03080210cae0b5c55a824326360f6421f81af0866231c909834680d72f5c601811500d62f1a010c2430042144400d822500c20084a7095dd00de034cb3180cd0bca08ba066c0610042090c00d82252bba01bc9609093062e104455a84e3002206c4af3955080df))) (q (q (ReplayFast.packedGroup 6 0x4579911d0a1e2bd40558afb00760474582860502462c1a000c03b013602ac07286ef000203cc01d808b17fa02642878983011e2fb2045c0e5012a0194074800101e600ec19791f7107a20dc41d887311e6239c04e8b4f17ba26244c58561211e056c3a7898323f602d43ae87190e36116431e808b0176490a04ed1f7106e23cc41e8833065e00ec000850f238e261c3b3856d013a056c28f8f1b17dd027607991f71076239c41b88f3065e1bbc01d800117e22fe4a79908f130640bc22c809d17cd03a604a800101e600ec8f780e91532260c54a40e9812a0004079803b08ae0b9c4b48a8c81cb02ac3698095000203cc0f8834b06b600ec072893d107220f441a88fd0fc603a40758a9708ea47bc2878b4f0486471c4c387690a7615b453291fb17e2058c04481f92d5215941f3810b034e1b7c22240eb8da613a4a8b40e981e6039449e8839111a12e4000803b17ee143c27489690f5a277a072c6ef000200ec07480e5013103a6000835b007625a491f40e58dde00ec00094f309d2049a05ac0f303e206d407c8bd8812b014401d40018076026c01d80010dde48ac0e8400186b600ec0288f11012a02ac0798b4d0c0a1bbc0f8835b12fa2e445fb84f500020864075409581561e3c07980b528ea20e441d88fd11ce025430292510ebe2bec37794f309ea1c0204ac0b50dde02ac079803b00a22a4c8f78bc9253202545e840b586b600ec0288f10813b138c37f808f8f5a053a02bc63f0c7203443c687e90fce1eec432805725724ad405a87d280af46bc45b865b116221b40f9808f27424db4a1793a7225d00ee57d80e915a603cc0768b0100760c748ea809c807703a4569809d160203b405580f3235e22f441f80e500ca0d6c49e805700762c1202bc6ef003e07dc02b40ed81da2c02074cb0101d203b62a98b0681d303cc0558483160103960728b010aaa02ac07981ef225a449a072cad304b62bcc58081ef0156155489388bd107e05ec0728f1123a9039657991f7022903462fd8661274903362aa86b30df646fc9d2865f21a500ee11e93c328a600ea04ec25b15e5026e08e8b0481330d6c4b480ea812b153ca7a88c280e70f347a940679b7e1d4400840618f5e004202fc01f2ca501260768185007201249a485e5264a58e42844049803600e48998021052601241128d7708223d3cb3081e30b1259aa024c02100720a4c024801b22660b1416694bf008e0df406890930a0a078a024c01b007244cc0248a8302261194afc4049804257e414982250822006c01c913302260044232845d08b641e4162905b299200f601e921e8073006c31b831d007203a448d853b00c2089421989c10ada0124010833900ce141c02f40679aee02ac5a68b190f024c1448988e70d1619743318461167d012601c801b0a1e03a201cc01b082a008414982250822061400d80390022012490e8e91023a078a024c01b078e35da01cc021044a044c18e863706fa4d2421c8a8302ce011c23281b701ca57e40a180650306047a007cc73123a0122005c37d013210c42089349001e403c81d86170072002c7658da3005e39aa01cc00f1cce3b2c01c800f1eda399c9a4903b013210ec81a8431201e104402080891d961e2444b94210fda426c033813f04960252033cecb2076185c81a8efb1cd601cc9a98547025501567329025206e36843848f6a801f02641be800f0016002443a8e21033e064c70b8187160d003e04c843b001e42047138ec50e7e12bc5b6400f813210c4208843b00824d2427182090f12026c0078067286a34748048e61206208441b8861700721fb49ae8e6b0d0a42740a18feb057617bc358805480cf1cfc0338e57210a237c3fb8f8f19dd019e39f8039019a16d4735400f8f1202247328d29201a40cc81b84af00720ae447480ab0fda1fd43f9909b0fae238404e80670f021cc4007812b0b6a197c0ce86f10a7d04ae18380ab07e60fc428b9309081e246c597409d815634a42d786c913e61e1c37885b50d363ca429f905b0cc60faa04dc09908764d240b8809908764d243c48431082202ac04d873f013a185c5408e6a813b395c169900481370824a1a8227204234748048e6104221e1c1b9869d0c2e00e43f694d50fd639ac2fd86d1025501e60898079013a026c1a283490e4a0c1413f86790365061602e818483b74bac4fb826d2ae100060008b0480d709040894001800201aa0eac001045905160008144812b000404a4169800205a204dc0010135074e00081d283a3000457c41cf8002355a0e4c0010975070600081c0836f00040db41c58002438a0d3c001034d070e000862c837700043cf41b580022faa0d9c6350b9903fe23180ff1129068e00081a2836345e41588ee08323052c0218190821b1564086416d950e206c66a8344815b14ec14480ad02da07fa03fc07f01a90536101814c835730d472384cf212506a621d8c3483373d4c74b8f79152237a20c3c875013a55f2072c249003607f40da821901c906160d98225003606140c384330b45061e07482250492006c221856d277e1c440f18b4111f2459c4c74185844a006c21f85a282cf4d240024151857238f20a6c13b029a02049158051023a05448378243223a168caeb93bf2b020cac0c395cb18623cf2040c08102a302a4aeb922b00a200146478ce08103168c10181291346) (ReplayFast.packedGroup 6 0x404003802b0062138c0ca80650ab6120c07384ed016100c60038665092e00940808031060e00cc19c833b0002005c072806480670c1c05883c1009a019493480b28063039c08080b10da6001c1a8819521de3d9403281e703de000435a8339009a02ca015c10116ea2e2408784ed092d000e0038665020249f41de835100061e340198b2716ea25cc5c48975021e1b4c27680b903e61f2c01880e9046a22c4114802b08fa012c17d81310a4900ce003927d00061e34332810106a200cc58f80d9164a13b43e581f30da622c476a847d0e6a120a019c00700de04040198065003e11ac8b680450a76530cb5f805e808b2dcc38f878d0cca02240f980f701b60d8402240898f1a199406e88b1222214a448e81ad01cd00ce38f878d03de156c194815d14c200cc0a9810b12a900ce0ae83290ab607bc1a884e30cee476445888b3117a208c88692eb05fe062c08580f10066518c0978525042a02fc08d916480df080409d90a521de11ac08584e300ca030433b81ef0205000e3328101000604ec235806501822d9c5c18b8116422dbc35b87812a75000e5908b83070e2c3c05c871f0cca2e04001880718e5001e003811324fa02240558adb15da18140378ae08113001c08e8aea800f044c5738007010a2b6c18b8ae309d6355456a80ab012e04d436c9275073608040b48d76810b3554289936903a9001e0038ae680fb007c04e406380924092003c00715d9015e19f800080773d9400b8e3c800f033c575811300ae02ac04281f30f0601f401d8165238a5a2445a88b3116e1d7444688f30cb6239c344860501160224b4f80df016e001c031846b0f6604f43d18ad515c61ffc36b408b8782049418e9698810b138c0ca403b80fa007c04e87830c7e2b7456b8ad502c2000419f9539078214ec01d80a480fb007c783405780ca044c02b800115d6156c0f987830156252c8d780d1116222cc45c882311e601f456b8339125e2b5436a8ae10d6e435c04281550d0a1cdc022408581561adc0ad90d715ca181485d8adb010a0404b25407d8ab61e0c38f83291ae2447c3ec92eb0e964a7c8734057811602ac57581f30ab60cc403e871929ca18f435c92f915ba252c4a48ae500ae0fb456f83f7201d0246783801721dd022e055878301d64adc00380b70122156c0c481f314aa22cc434863f09ca0554215808b26ee24ca04bc0cf03e607ac13a8ae6806f1adc066402981ea388200bc01f21f6025c27180170bf2424c055806524561434038802913ba2bbc0e34029802e025c849922b00361334afc88bf018616540a490b9039e03f406b810d006e58dc22240178186104404b800101aa00a402180ff1682005c61d96d312ca0e0c42687bb01c62d2c35e8bbb10fe437475d40e3a332038c5854017812e03fc5a0801f21f6019406a8043002e030c20881490002138c085811916961af408f81cf05b600045a586bd015602f410c8adb0cca02e4205891d168e20148998817063a0afc3d78fc4823f2c2c1728bba8233000427185111aaa2d1c1468b0b2996170c4ee8b2881ff03540218a310001038e00f8065017a07ac5a080ab00861654271850d0a222d0c5a3878d0b3622d4459888d221a028c2298b4516324d0c0bb80e3039a35b206ac13301fd030e04b801f0b2a001467095d70002569ca6482af1f51025e00f80650a1e03fc0dc81190ac6025c06a801b0a26165400080c30afe3f741b141198a1e025c00f80650a26042c5a981c30afe2d643ef8b6525de2d4207fc2fd0001035600080d705f9025e04b80d5049e046206ac097003e43ec6b0859501aa093c287801b1ada3a1c2e0954681ab143c00f80e2812f143c00d8595023e035404b844a81ab007c06a804307120f640c8842d01fd035608f801f21f635842878595068e15e4071817701a9047e089801f21f63584287859502960da43b280c1023e15e409080e30246035606a8d6c8243010c210842d28a9047e83480008233007c0a58eb6822f03b408c80112992590408b86da823303b42b7411581da48ac0a040ed811e0ef40ec407f877a08041b4825b22660e543b4810d022a007c01a8149024204a428a811903b201fa056c0ab17122e0c087845515d901fe00d8201023e02b42bf8123088a20844df807e815b03b405695a88247006c2bc857f0a56111208fc3b10b8904661de811503b235da08ac3bd226627ba086ce21000103e653d8e3c81ef2e040f980e681eb00247c740f397122ce40fc8b7a81db006c22540eb83e60432074c24502c903960888532809b42ec042964a80971e94025804d24e901ce6b280731ec902ee3ac8dae816b072c81b40a7858a4194000409d804a3ee204dd089000102660d88e9902a23df2027c04f1d25021e043956a812f0df40044095859234cc0004075867e01d2027c04f02fd01d601a8f8f000100d600f888920c200fc00f815f014e01d41008e35006a16e412d8d82806b007c43a803f014e01ec03a815f0e2208044108e35186a44742088293006a2dcc9df95ea806b00fc1cb80971b2100960128339006a0cec0c790de80ef096c08c40359e0e009419d817d06720004699830504b60d9c631402580ee05ac0128765063200d40474077811e03d407b8077012a0c6202ac055207502563b29648811f456c166800081170f2c1e785828077022423640018076)) (q (ReplayFast.packedGroup 6 0x501c00a4011832a00141ab800102260d1459c81c100ca02ac5c480e7049608748f78b5707ca0e2c1c4816f10f61c92007c0051d8500360e380aa80133a74002c0490056003400280a7012a179c00f804c800b01240118009001e0a4c002800d002224c2011c005001e0a4c01980118482092ca1e40098056001487e800f052601ba002c049000a00ac00480bb155e1c441f28b4a8013008c00484110152003c149802b004e0044011800908220014017925d220256d449088fb0932018a017c00d014e104400782931eaa3c2c7ef8dfb1fc61a7c37d88dd136e15747ed81af0afe14440f240278046002420880a9005e003c149802b02ae085c3f788cb002200240028027216e56d43408fee804f00bc00782930056055c10b87f50f7200140cd80271eb50046011802b001200141de800d297203242fc89312946093c5cd8874801300ac002800f05260cb4002802b0169001601d8011082200bc00782932b421fd442587ed2132008c0048e19083e001401f8035175a257c0cb811300d201ec12094591dd9001601d80048023004401583e50076008c0078293243a011a01dc01100564efa008c0230b2a00ac00880c9000b00245488004802300ac0308011005601cc12581cb1f3a00343b594e724a60012008c0ab004600ac0068381002218fc85b95b52b92023437d8a5e8023003c01582930076003c0158293077a35dc45f803d002100ee90e80108073092c003402d8156001c33280b9123a200488884b7171100ae1be80098046003400480a6804f00bc9d34023801a0252007c00105fa00360068023011e003c06b4023801e00040068f8f00861122009c0ab004600ac584400f801a004c007800b0329003e009800d0082009c0d4813f0016003c10c87110b4626cc06085a70141009e009800d0016003c0424023815600ac0168b3a8027003c1e0800f011e03f4006804300ca068c0098027010a096c125821b1366474404383e7004646c42de938f217603cc2be812d0b4d008e02180232de20ffc1f183890b1a466a013d0ef039d004e006800f011e068c07e804309c6052c009807904b6093c10d82511ada4744a8681730466375c2de92c50375004e10c8067039d003e01c82c102a6003405582930f1208443fa87b9058209b40058dbd002635940138339067e096c03280071e0e4da4374800e804f004c1498113001a092c120800b1dc5004e160803b004e0d9419c825b0025009e01d82c10526044c0e081d3004e0cf49a2800d0496002c120800500aa448c7198efb121a3bc2013c00d049609040e4800b09c60a4c3c482110fea1ee4160831d00ea0f642878005031a558c1c5917500fa042482d83fd004d01f60058005287a01541c685572246247c7194075843a092c120800d0392002c149878904221fb484c82c1063a0d14179827f060601d4288923f040648ac277816d0b3a132a03ac4e32aa250f4002822b1dee38cc77d8ef90792332c4868ee71dea17cc778403b85823c1c0e74013a152462c2e186ca801b01d412d800d0432020c0008013037a042c00b8e9f0e2200ec03e8a8f15de4f1c2528f70810701d410c82510436092c12d800d011226cc048808b2ad6020c388898f07ca0782041c01f01fa042c03a8219039235b40ac817502e6020c6eb877d012e142caab409780ca02f4594959b168a1524930408b812201d410d825b039255ac9df807504a2022a048c00d011d0226149807504b60034044896504221fcc470809124ba025c00f967a812f35bc7ce8f8914e2165a048c08900ea02ac10c82510436096c0e4800d077a55ac00f81d701161c4408a923f2a5e071a045c1490296032c493408980ea02ac10c825b001a02240a984e316824f842878b67060e2cbc91f8976811335dc0a983bd117e045a042c11300660e5203ac08526d20034089807507c20e52042c07521de044a03ecfaf2df63e2203cc11300cf44cc0334075801a01ce089913309c6019e0558113000e2a74019807f003302f424b8b46802700044bc8d651c7a0acc79b8f9d079e3a2cb46899f093612b4208822511423cfc1058f3b11f63ce2006c00d0582005c1f2800d0582068400b81330026006487789dc80330034160810b002e00ec00c81cf037a56044c78b408077000442082af1aca00ec1e880728033003416080170e2100360a98019002200349e387af082230c461a8287033206943568075039213ba007c665001e200c412800316324bac5a64019801a00440338001037e487c2088c35067e0062033c85722f20f3c07c401983920ef40df9439243e10440d5400d8092004400685e3077a027c10993c70f5e1fd4425806708a20062033cad1126609a2006c00d0526215c8bc80211c7a026415c80af1bd62a441e78f7a801b054c01c80790022487492e8ce9001a4404786806680f300040088079037e42dc90f4079879e032454f8d4101f6131ca1f94ab12e101be0088d772439017e055818118ba562c8cf8b38809b30d401a803f02f2057c03d80788097096c001404584b6001a019c003022500c607783870302303c183402b83ea25dc5c18b81161e2d9c35b8f8280070214055927d000600ac5c1807d00ca2e040808b6f0da61e04003866516e600c40008091161e0b9401d811116cd00c60808b6f000e0d4419c8b67009a54745bb402b8006) (q (ReplayFast.packedGroup 5 0x2407386b909c601141c380ab017a597c383933700e2079c058814700c9002600380450006001c00280bd04020c5c0b48c8e800b001c0258007000a011401f80070002005c2718045001200140558497170216a45a34009800e2a74002c00700960014a978007008a02e400280ab092e2e044008b46800b001c00283670c5e0d946aa803500890016003836502d20c5c0368001002e0052000c007001244740038009040e143c000803b029a04e4a318077026e00ba000c0070012141c287804501561994899805700ca026c08e800117122d345938b6d16ea1e1c2d2872116c1000600380090a0e143c022913300ae019404d811d21260014055866503d62474404880322221f8c41288f311c6002c592800116d5002e05595931632041c5a04005800a02f2004c007008a000c003800d008a003ca97802300160022007c711001b001c00680450006138c05586650012002c01e807f210e015c01688eb00ca0e1c45c8071299d003600380450006080427181690a1a323c004400b81560714302849701cd002600c80aa800f004c0058051000e003402e8008801b004c003800b00a248ac84980590019002e0078007003e065400d800980160024aba93bc803f001c0a2800f802654bc003800e80271c44003c0070a1e006c00580330072073c287850b0a26004c00f808e802702ac08284e303ae0194018801318ba48fc8be88b5116622f444688f3107e00ac5848b3916622cec0518107166642ec58b402b80ca138cac591f7162a4ef2003c043000e141c0288041001b075c0f18b2916962d345a08b432cd6024a003c04300d602ac271801b008e00ac0768005063a073c0e0805b2126001c20881d700ca031c018800d18ba017c8ca85551672255c4ac87c901a200da015c0430056011e27181e32b39010e021850d0081010e288850d09c655447a8823d29d500062b080008083424c002402d848200b201fc2410109008614980208003076c00040038482000a01ec241015900ce1208032802f0a4c00b403b8102000201ac24100a500be0628000800b001454440078e4e001a015c0052991009e149834680470014769401d800a3762008c0051cf9002e005829310c20014089821916263a42005c00b0a26004200ac005003a0252008c71100170004008800b067a044c0e781d30a1e08740dd801f012a07dc027400b802200040e7834503a6143c0dd8015001621d404a8a8704fe034c1ef40158022044c28781bb043a092c0e981c1068a073c00080150bce008c1608725025205ba011c34500020254543827f051e1dea00ac005022609046c4837d07b2088ca1e8ec71d66) (ReplayFast.packedGroup 2 0x700064474001850f0002000c0038021002e44cc08e805100ca03840138099041e004417980251cce007408887f90051000e0038005008a00cc08780070002001400480e70d72000c0228387015602f4b2f933700e202c476e8064800700140878007008a000c0038001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31980 : (runProg 6 (evenMask 217) (s31980,get4 s31980 0) p31980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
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
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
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
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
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
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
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
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h68 h76 h82 h84 h86 h88 h92 h104 h106 h116 h122 h126
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R (R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92) u116 116)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u83 (R u65 Z853 65) 83) 113)
  have u19 := (R u83 Z917 83)
  have good : Claims4 f s31980 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3536,(R Z7793 u122 122),(R u1 Z3 1)⟩,⟨(R u79 (R u76 Z790 76) 79),(R (R Z4785 u22 22) u86 86),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1911,(R Z5583 u126 126),Z1911,Z1911⟩,⟨Z2658,(R Z7008 u122 122),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z237 65),Z3706,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1273,(R (R Z5082 u22 22) u86 86),Z1273,Z1273⟩,⟨(R Z2130 u106 106),(R Z5770 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2855,(R Z7219 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z446 65),Z3862,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1478,(R (R Z5336 u22 22) u86 86),Z1478,Z1478⟩,⟨(R Z2268 u12 12),(R (R Z6423 u40 40) u104 104),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3092,(R (R (R Z7571 u40 40) u92 92) u104 104),Z3092,Z3092⟩⟩,⟨⟨Z688,Z4356,Z688,Z688⟩,⟨Z1733,(R (R Z5413 u22 22) u86 86),Z1733,Z1733⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6846 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3266 63),(R (R Z7690 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3587,(R (R Z7819 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R u84 (R u83 Z952 83) 84),Z4814,(R u84 (R u83 Z952 83) 84),(R u84 (R u83 Z952 83) 84)⟩,⟨Z1942,(R Z5656 u106 106),Z1942,Z1942⟩,⟨(R u49 Z2719 49),(R Z7040 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z286,Z3739,Z286,Z286⟩,⟨Z1296,Z5138,Z1296,Z1296⟩,⟨Z2148,(R Z5799 u106 106),Z2148,Z2148⟩,⟨(R u49 Z2930 49),(R Z7244 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u76 Z488 76),Z3884,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1503,(R (R Z5359 u22 22) u86 86),Z1503,Z1503⟩,⟨Z2319,(R (R (R Z6641 u40 40) u104 104) u116 116),Z2319,Z2319⟩,⟨(R u63 Z3140 63),(R (R Z7612 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z709,Z4480,Z709,Z709⟩,⟨Z1788,Z5504,Z1788,Z1788⟩,⟨(R Z2501 u104 104),(R (R (R Z6867 u40 40) u68 68) u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3317,(R (R (R Z7717 u40 40) u104 104) u122 122),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,Z7835,(R u65 Z68 65)⟩,⟨Z1129,Z4857,Z1129,Z1129⟩,⟨(R Z1971 u104 104),(R Z5716 u126 126),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2774,(R (R Z7121 u40 40) u104 104),Z2774,Z2774⟩⟩,⟨⟨(R u15 Z320 15),Z3767,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1320,(R Z5173 u106 106),Z1320,Z1320⟩,⟨Z2212,(R Z5838 u106 106),Z2212,Z2212⟩,⟨Z2986,(R (R (R Z7272 u40 40) u82 82) u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z551 79),Z4168,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1547 u86 86),(R (R (R Z5375 u22 22) u86 86) u106 106),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2351,(R Z6738 u68 68),Z2351,Z2351⟩,⟨Z3195,(R Z7638 u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z727 15),(R Z4596 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1821,Z5537,Z1821,Z1821⟩,⟨(R u113 Z2530 113),Z6893,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3378,(R (R (R Z7751 u40 40) u104 104) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3665,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 Z1218 88),Z4890,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2024 u104 104),Z5743,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2811 63),(R (R Z7154 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3823,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1390 u92 92),(R (R (R Z5320 u22 22) u86 86) u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2241,(R Z5865 u126 126),Z2241,Z2241⟩,⟨(R u127 Z3051 127),(R (R Z7292 u82 82) u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4284 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1630 u24 24),(R (R (R Z5396 u22 22) u86 86) u126 126),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2367,(R Z6813 u68 68),Z2367,Z2367⟩,⟨(R u63 Z3244 63),(R (R Z7666 u92 92) u122 122),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4668 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1868 u68 68) u116 116),Z5555,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u49 Z2550 49),(R (R Z6964 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3455,(R (R Z7767 u116 116) u122 122),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3542,(R (R Z7799 u40 40) u104 104),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4789 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1919,Z5604,Z1919,Z1919⟩,⟨(R Z2670 u20 20),(R (R Z7017 u40 40) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨Z247,Z3716,Z247,Z247⟩,⟨(R Z1282 u81 81),(R (R Z5086 u22 22) u86 86),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2135,Z5775,Z2135,Z2135⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7226 u82 82) u122 122),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z452 65),Z3868,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1482,(R (R Z5341 u22 22) u86 86),Z1482,Z1482⟩,⟨Z2276,(R (R Z6507 u40 40) u104 104),Z2276,Z2276⟩,⟨Z3096,(R (R Z7590 u40 40) u104 104),Z3096,Z3096⟩⟩,⟨⟨Z693,Z4385,Z693,Z693⟩,⟨Z1750,(R (R (R Z5417 u22 22) u86 86) u126 126),Z1750,Z1750⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6850 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3270 63),(R Z7696 u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z35,Z3595,(R (R Z7823 u40 40) u104 104),Z35⟩,⟨Z1037,Z4822,Z1037,Z1037⟩,⟨(R Z1946 u40 40),Z5666,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2733 113),(R Z7047 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z295,Z3746,Z295,Z295⟩,⟨Z1300,Z5148,Z1300,Z1300⟩,⟨Z2152,(R Z5810 u126 126),Z2152,Z2152⟩,⟨(R u113 Z2955 113),(R Z7251 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z3987 u22 22) u86 86),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1510,(R (R Z5363 u22 22) u86 86),Z1510,Z1510⟩,⟨Z2329,(R (R Z6645 u40 40) u104 104),Z2329,Z2329⟩,⟨(R u127 Z3165 127),(R (R Z7616 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z713,Z4500,Z713,Z713⟩,⟨Z1797,(R Z5514 u106 106),Z1797,Z1797⟩,⟨(R Z2505 u104 104),(R (R Z6871 u68 68) u116 116),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3321,(R Z7726 u122 122),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3637,(R Z7839 u122 122),(R u1 Z89 1)⟩,⟨(R Z1155 u19 19),Z4864,(R Z1155 u19 19),(R Z1155 u19 19)⟩,⟨Z1975,(R Z5724 u126 126),Z1975,Z1975⟩,⟨(R Z2778 u22 22),(R (R Z7130 u40 40) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u79 Z335 79),Z3793,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R (R Z1338 u82 82) u92 92) u122 122),Z5183,(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R (R Z1338 u82 82) u92 92) u122 122)⟩,⟨Z2218,(R Z5843 u106 106),Z2218,Z2218⟩,⟨Z2990,(R (R (R Z7276 u40 40) u82 82) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4253 u22 22) u86 86),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1552 u86 86) u126 126),(R (R Z5379 u22 22) u86 86),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨Z2355,(R Z6746 u68 68),Z2355,Z2355⟩,⟨Z3199,(R (R Z7642 u92 92) u122 122),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z732 15),Z4612,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1828,Z5542,Z1828,Z1828⟩,⟨(R u113 Z2535 113),(R Z6898 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3394,Z7755,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z194,Z3672,Z194,Z194⟩,⟨(R u88 Z1228 88),Z4899,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2029,(R Z5751 u126 126),Z2029,Z2029⟩,⟨(R u63 Z2823 63),Z7158,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u88 Z393 88),Z3830,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1407,(R (R Z5324 u22 22) u86 86),Z1407,Z1407⟩,⟨Z2245,(R Z5872 u126 126),Z2245,Z2245⟩,⟨(R u127 Z3062 127),(R Z7460 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4300 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1655 u92 92),(R (R (R Z5400 u22 22) u86 86) u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2372,(R (R (R Z6828 u68 68) u92 92) u122 122),Z2372,Z2372⟩,⟨(R u127 Z3250 127),(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4684,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1873,Z5562,Z1873,Z1873⟩,⟨Z2594,(R (R Z6979 u92 92) u116 116),Z2594,Z2594⟩,⟨Z3465,(R (R Z7777 u40 40) u104 104),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3557,Z7804,(R u1 Z18 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z4794 u22 22) u86 86),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1924,(R Z5632 u106 106),Z1924,Z1924⟩,⟨Z2700,(R (R (R Z7021 u40 40) u104 104) u122 122),Z2700,Z2700⟩⟩,⟨⟨Z262,Z3722,Z262,Z262⟩,⟨(R Z1287 u81 81),Z5104,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2140,Z5781,Z2140,Z2140⟩,⟨(R u88 Z2889 88),(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z478,Z3876,Z478,Z478⟩,⟨Z1493,(R (R Z5349 u22 22) u86 86),Z1493,Z1493⟩,⟨(R u76 Z2287 76),(R (R Z6575 u40 40) u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),Z7600,(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩,⟨⟨Z697,Z4408,Z697,Z697⟩,⟨(R Z1759 u106 106),(R Z5430 u126 126),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2454,(R (R Z6855 u68 68) u122 122),Z2454,Z2454⟩,⟨(R u63 Z3274 63),(R Z7704 u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3604,(R (R (R Z7827 u40 40) u104 104) u116 116),(R u1 Z39 1)⟩,⟨(R Z1048 u22 22),Z4836,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1957,(R Z5679 u126 126),Z1957,Z1957⟩,⟨(R u113 Z2744 113),(R (R Z7052 u82 82) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3758,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1304,Z5153,Z1304,Z1304⟩,⟨Z2156,(R Z5817 u106 106),Z2156,Z2156⟩,⟨Z2966,(R Z7257 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4125 u22 22) u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1519,(R (R Z5367 u22 22) u86 86),Z1519,Z1519⟩,⟨Z2342,(R (R (R Z6651 u40 40) u104 104) u122 122),Z2342,Z2342⟩,⟨Z3183,Z7623,Z3183,Z3183⟩⟩,⟨⟨Z717,(R Z4564 u106 106),Z717,Z717⟩,⟨Z1809,Z5522,Z1809,Z1809⟩,⟨(R u49 Z2514 49),(R (R Z6877 u68 68) u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3328,(R (R Z7734 u40 40) u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,(R (R Z7847 u116 116) u122 122),(R u65 Z127 65)⟩,⟨(R u88 (R u83 Z1162 83) 88),(R Z4875 u126 126),(R u88 (R u83 Z1162 83) 88),(R u88 (R u83 Z1162 83) 88)⟩,⟨Z1990,(R Z5732 u106 106),Z1990,Z1990⟩,⟨(R Z2800 u126 126),Z7135,(R Z2800 u126 126),(R Z2800 u126 126)⟩⟩,⟨⟨(R u79 Z344 79),Z3799,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1345,(R Z5192 u126 126),Z1345,Z1345⟩,⟨Z2225,(R Z5848 u106 106),Z2225,Z2225⟩,⟨(R u63 Z3023 63),(R Z7283 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R (R Z4260 u22 22) u86 86),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5385 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2359,(R (R Z6755 u68 68) u82 82),Z2359,Z2359⟩,⟨Z3203,(R Z7648 u92 92),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z741 15),Z4632,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1838,Z5546,Z1838,Z1838⟩,⟨(R u49 Z2542 49),(R (R Z6905 u82 82) u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3412,Z7759,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3684,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1256,(R (R Z5074 u22 22) u86 86),Z1256,Z1256⟩,⟨Z2104,Z5756,Z2104,Z2104⟩,⟨(R u127 Z2837 127),Z7163,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3843,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1420 u12 12) u20 20),(R (R Z5328 u22 22) u86 86),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2253,(R (R Z6075 u40 40) u104 104),Z2253,Z2253⟩,⟨Z3073,(R (R Z7468 u40 40) u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4308 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5405 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2383,(R Z6835 u68 68),Z2383,Z2383⟩,⟨(R u127 Z3256 127),(R (R Z7677 u92 92) u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4700,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1894,(R Z5567 u106 106),Z1894,Z1894⟩,⟨(R u113 Z2632 113),(R Z6989 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3491,(R (R (R Z7781 u40 40) u104 104) u122 122),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R Z7814 u122 122),(R u65 Z23 65)⟩,⟨(R u84 (R u83 Z948 83) 84),(R (R (R Z4798 u22 22) u86 86) u126 126),(R u84 (R u83 Z948 83) 84),(R u84 (R u83 Z948 83) 84)⟩,⟨Z1932,Z5648,Z1932,Z1932⟩,⟨(R u49 Z2707 49),(R Z7030 u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z275,Z3730,Z275,Z275⟩,⟨Z1292,Z5109,Z1292,Z1292⟩,⟨Z2144,(R Z5789 u106 106),Z2144,Z2144⟩,⟨(R u49 Z2914 49),(R (R Z7236 u82 82) u92 92),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z483 u12 12),Z3880,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1497,(R (R Z5353 u22 22) u86 86),Z1497,Z1497⟩,⟨Z2300,(R (R Z6633 u40 40) u104 104),Z2300,Z2300⟩,⟨(R u63 Z3125 63),(R (R Z7605 u40 40) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z705,Z4448,Z705,Z705⟩,⟨(R Z1763 u106 106),(R Z5463 u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2478 u40 40),(R (R (R Z6863 u40 40) u68 68) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3298 127),(R (R Z7713 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,(R (R (R (R Z7831 u40 40) u104 104) u116 116) u122 122),(R u1 Z43 1)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z4852 u106 106),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z1967,Z5711,Z1967,Z1967⟩,⟨Z2755,(R Z7106 u122 122),Z2755,Z2755⟩⟩,⟨⟨(R u15 Z308 15),Z3762,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1308,Z5160,Z1308,Z1308⟩,⟨Z2189,Z5829,Z2189,Z2189⟩,⟨Z2978,(R Z7263 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4140,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1527,(R (R Z5371 u22 22) u86 86),Z1527,Z1527⟩,⟨Z2347,(R (R (R Z6724 u40 40) u68 68) u104 104),Z2347,Z2347⟩,⟨Z3188,(R Z7634 u92 92),Z3188,Z3188⟩⟩,⟨⟨Z721,Z4580,Z721,Z721⟩,⟨Z1815,Z5532,Z1815,Z1815⟩,⟨(R u113 Z2525 113),(R (R Z6881 u68 68) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3357,(R Z7747 u122 122),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z148,Z3652,(R Z7851 u122 122),Z148⟩,⟨Z1171,(R Z4884 u106 106),Z1171,Z1171⟩,⟨(R Z2002 u40 40),(R (R Z5737 u106 106) u126 126),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2804 u86 86) u126 126),(R Z7149 u116 116),(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩⟩,⟨⟨Z354,Z3813,Z354,Z354⟩,⟨(R u83 Z1381 83),(R (R Z5316 u22 22) u86 86),(R u83 Z1381 83),(R u83 Z1381 83)⟩,⟨Z2236,(R Z5859 u126 126),Z2236,Z2236⟩,⟨(R u63 Z3037 63),(R Z7288 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z618,(R (R Z4271 u22 22) u86 86),Z618,Z618⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5389 u22 22) u86 86) u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2363,(R (R (R Z6763 u68 68) u82 82) u122 122),Z2363,Z2363⟩,⟨(R u63 Z3235 63),(R (R (R Z7653 u40 40) u92 92) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4652 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1846,Z5551,Z1846,Z1846⟩,⟨(R u49 Z2546 49),(R (R Z6916 u82 82) u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3420,(R Z7763 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3699,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1264,(R (R Z5078 u22 22) u86 86),Z1264,Z1264⟩,⟨Z2109,(R Z5760 u126 126),Z2109,Z2109⟩,⟨(R u127 Z2847 127),(R (R Z7190 u82 82) u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3854,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1464,(R (R Z5332 u22 22) u86 86),Z1464,Z1464⟩,⟨Z2263,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2263,Z2263⟩,⟨Z3085,(R (R Z7472 u40 40) u104 104),Z3085,Z3085⟩⟩,⟨⟨Z669,Z4336,Z669,Z669⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5409 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2397 u106 106) u126 126),(R (R (R Z6841 u40 40) u68 68) u104 104),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨(R u127 Z3261 127),(R (R Z7685 u92 92) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4720 u126 126),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1900,Z5572,Z1900,Z1900⟩,⟨(R u113 (R u83 Z2636 83) 113),Z6996,(R u113 (R u83 Z2636 83) 113),(R u113 (R u83 Z2636 83) 113)⟩,⟨Z3517,(R Z7788 u116 116),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3538,(R (R Z7795 u116 116) u122 122),(R u1 Z4 1)⟩,⟨(R u79 (R u76 Z791 76) 79),(R (R Z4786 u22 22) u86 86),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1912,(R Z5585 u126 126),Z1912,Z1912⟩,⟨Z2661,(R (R Z7009 u40 40) u104 104),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z238 65),Z3707,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1274,(R (R Z5083 u22 22) u86 86),Z1274,Z1274⟩,⟨(R Z2131 u106 106),(R Z5772 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2859,(R (R (R Z7220 u40 40) u82 82) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z447 65),Z3863,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1479,(R (R Z5337 u22 22) u86 86),Z1479,Z1479⟩,⟨Z2273,(R (R (R Z6465 u40 40) u92 92) u104 104),Z2273,Z2273⟩,⟨Z3093,(R Z7574 u92 92),Z3093,Z3093⟩⟩,⟨⟨Z689,Z4360,Z689,Z689⟩,⟨Z1735,(R (R (R Z5414 u22 22) u86 86) u126 126),Z1735,Z1735⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6847 u68 68) u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3267 63),Z7692,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R (R (R Z7820 u40 40) u104 104) u116 116),(R u65 Z30 65)⟩,⟨(R u84 (R u83 Z953 83) 84),Z4815,(R u84 (R u83 Z953 83) 84),(R u84 (R u83 Z953 83) 84)⟩,⟨Z1943,Z5658,Z1943,Z1943⟩,⟨(R u113 Z2727 113),(R Z7042 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z288,Z3741,Z288,Z288⟩,⟨Z1297,(R Z5141 u106 106),Z1297,Z1297⟩,⟨Z2149,(R Z5800 u106 106),Z2149,Z2149⟩,⟨(R u49 Z2932 49),(R (R Z7245 u82 82) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z491,Z3885,Z491,Z491⟩,⟨Z1504,(R (R Z5360 u22 22) u86 86),Z1504,Z1504⟩,⟨Z2326,(R (R (R Z6642 u40 40) u104 104) u116 116),Z2326,Z2326⟩,⟨(R u127 Z3162 127),(R (R Z7613 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z710,Z4484,Z710,Z710⟩,⟨Z1789,(R Z5508 u126 126),Z1789,Z1789⟩,⟨(R Z2502 u104 104),(R (R (R (R Z6868 u40 40) u68 68) u104 104) u122 122),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3318,(R Z7722 u122 122),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R Z7836 u122 122),(R u65 Z70 65)⟩,⟨(R (R Z1150 u19 19) u24 24),(R Z4858 u126 126),(R (R Z1150 u19 19) u24 24),(R (R Z1150 u19 19) u24 24)⟩,⟨(R Z1972 u104 104),(R Z5718 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2775 u22 22),Z7122,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z328 79),Z3769,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z5174 u106 106),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2214,(R Z5839 u106 106),Z2214,Z2214⟩,⟨Z2987,(R (R (R Z7273 u40 40) u82 82) u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z555 79),Z4176,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1548 u86 86) u126 126),(R (R Z5376 u22 22) u86 86),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨Z2352,(R Z6740 u68 68),Z2352,Z2352⟩,⟨Z3196,(R Z7639 u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z728 15),Z4600,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1822,Z5538,Z1822,Z1822⟩,⟨(R u113 Z2531 113),(R (R Z6894 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3380,(R (R Z7752 u40 40) u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3666,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4892,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2025 u104 104),(R Z5746 u126 126),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2814 63),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3826,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1395,(R (R Z5321 u22 22) u86 86),Z1395,Z1395⟩,⟨Z2242,(R Z5868 u126 126),Z2242,Z2242⟩,⟨(R u127 Z3056 127),(R (R (R Z7427 u40 40) u92 92) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4288 u22 22) u86 86) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1631 u24 24),(R (R (R Z5397 u22 22) u86 86) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2368,(R (R Z6815 u68 68) u116 116),Z2368,Z2368⟩,⟨(R u63 Z3247 63),(R (R (R Z7667 u40 40) u92 92) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4672 u106 106) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z5558 u126 126),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2551 49),(R Z6971 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3456,(R Z7768 u122 122),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3543,(R (R (R Z7800 u40 40) u104 104) u116 116),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4791 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1920,(R Z5607 u126 126),Z1920,Z1920⟩,⟨(R Z2671 u20 20),(R (R Z7018 u40 40) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨Z249,Z3718,Z249,Z249⟩,⟨(R Z1283 u81 81),(R (R (R Z5087 u22 22) u86 86) u126 126),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2137,Z5777,Z2137,Z2137⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7227 u82 82) u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z459,Z3873,Z459,Z459⟩,⟨Z1490,(R (R Z5342 u22 22) u86 86),Z1490,Z1490⟩,⟨(R u76 Z2277 76),(R (R Z6541 u40 40) u104 104),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3097,Z7595,Z3097,Z3097⟩⟩,⟨⟨Z694,Z4387,Z694,Z694⟩,⟨Z1751,Z5419,Z1751,Z1751⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6851 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3271 63),(R (R Z7698 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,(R (R (R Z7824 u40 40) u104 104) u116 116),(R u1 Z36 1)⟩,⟨(R Z1044 u22 22),(R Z4825 u126 126),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z1950 u40 40),Z5670,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2738 113),(R Z7049 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3747,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1301,(R Z5150 u106 106),Z1301,Z1301⟩,⟨Z2153,Z5812,Z2153,Z2153⟩,⟨(R u113 Z2956 113),(R Z7253 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z502,(R (R Z3988 u22 22) u86 86),Z502,Z502⟩,⟨Z1512,(R (R Z5364 u22 22) u86 86),Z1512,Z1512⟩,⟨Z2330,(R (R Z6647 u40 40) u104 104),Z2330,Z2330⟩,⟨(R u127 Z3166 127),(R (R (R Z7617 u40 40) u104 104) u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z714,Z4504,Z714,Z714⟩,⟨Z1798,Z5517,Z1798,Z1798⟩,⟨(R u49 Z2509 49),(R (R Z6873 u68 68) u122 122),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,(R Z7727 u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,(R Z7842 u122 122),(R u1 Z90 1)⟩,⟨(R u88 (R u83 Z1156 83) 88),Z4866,(R u88 (R u83 Z1156 83) 88),(R u88 (R u83 Z1156 83) 88)⟩,⟨(R Z1976 u104 104),(R Z5725 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2779 u22 22),Z7131,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u79 Z340 79),Z3794,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1339 u82 82) u122 122),(R Z5186 u126 126),(R (R Z1339 u82 82) u122 122),(R (R Z1339 u82 82) u122 122)⟩,⟨Z2219,(R Z5844 u106 106),Z2219,Z2219⟩,⟨Z2991,(R (R (R (R Z7277 u40 40) u82 82) u104 104) u122 122),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z604 76),(R (R Z4255 u22 22) u86 86),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5380 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2356,(R (R Z6747 u68 68) u122 122),Z2356,Z2356⟩,⟨Z3200,(R (R (R Z7645 u40 40) u92 92) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z735 15),(R Z4620 u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1832,Z5543,Z1832,Z1832⟩,⟨(R u113 Z2537 113),Z6899,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3395,(R Z7756 u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3677,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4900 u126 126),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2083,(R Z5752 u126 126),Z2083,Z2083⟩,⟨(R u63 Z2824 63),Z7159,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3831,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R (R Z1415 u12 12) u20 20),(R (R Z5325 u22 22) u86 86),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2247,(R (R (R Z6002 u40 40) u68 68) u104 104),Z2247,Z2247⟩,⟨(R u127 Z3063 127),(R (R Z7461 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4301 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1659,(R (R (R Z5401 u22 22) u86 86) u106 106),Z1659,Z1659⟩,⟨Z2373,(R Z6829 u68 68),Z2373,Z2373⟩,⟨(R u127 Z3252 127),(R (R (R Z7671 u40 40) u92 92) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4688,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1885,Z5563,Z1885,Z1885⟩,⟨(R u49 Z2595 49),(R (R Z6981 u92 92) u122 122),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3467,(R (R Z7778 u40 40) u104 104),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3560,(R Z7805 u116 116),(R u65 Z19 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4795 u22 22) u86 86),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1929,(R Z5634 u106 106),Z1929,Z1929⟩,⟨(R u49 Z2701 49),Z7023,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z269,Z3725,Z269,Z269⟩,⟨Z1288,Z5105,Z1288,Z1288⟩,⟨Z2141,Z5784,Z2141,Z2141⟩,⟨(R u88 Z2900 88),(R (R Z7233 u82 82) u92 92),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R Z480 u12 12),Z3877,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1494,(R (R Z5350 u22 22) u86 86),Z1494,Z1494⟩,⟨(R u76 Z2288 76),(R (R Z6576 u40 40) u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R (R Z3122 u92 92) u116 116),Z7601,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨Z702,Z4436,Z702,Z702⟩,⟨(R Z1760 u106 106),Z5454,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2475 u40 40),(R (R (R Z6856 u40 40) u68 68) u104 104),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3295 127),(R (R Z7705 u40 40) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R (R Z7828 u40 40) u104 104),(R u1 Z40 1)⟩,⟨Z1063,Z4838,Z1063,Z1063⟩,⟨Z1958,Z5708,Z1958,Z1958⟩,⟨(R u113 Z2745 113),(R (R Z7075 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z300,Z3759,Z300,Z300⟩,⟨Z1305,Z5155,Z1305,Z1305⟩,⟨Z2158,(R Z5818 u106 106),Z2158,Z2158⟩,⟨Z2968,(R (R (R Z7258 u40 40) u82 82) u104 104),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4127 u22 22) u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1522 u22 22),(R (R Z5368 u22 22) u86 86),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2343,(R Z6713 u68 68),Z2343,Z2343⟩,⟨Z3184,(R Z7624 u116 116),Z3184,Z3184⟩⟩,⟨⟨Z718,Z4568,Z718,Z718⟩,⟨Z1812,Z5523,Z1812,Z1812⟩,⟨(R u49 Z2515 49),(R (R Z6878 u68 68) u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3351,Z7736,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3645,(R Z7848 u122 122),(R u83 (R u65 Z128 65) 83)⟩,⟨(R u88 Z1165 88),Z4878,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1993,(R Z5733 u106 106),Z1993,Z1993⟩,⟨(R (R Z2801 u86 86) u126 126),(R Z7136 u122 122),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩⟩,⟨⟨(R u79 Z346 79),Z3800,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1363 u19 19),(R (R Z5313 u22 22) u86 86),(R Z1363 u19 19),(R Z1363 u19 19)⟩,⟨Z2229,(R (R Z5849 u106 106) u126 126),Z2229,Z2229⟩,⟨(R u63 Z3024 63),(R (R Z7284 u82 82) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R Z4264 u22 22) u86 86),(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5386 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2360,(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),Z2360,Z2360⟩,⟨(R u63 Z3232 63),(R (R Z7649 u92 92) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4636,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1840 u40 40),Z5547,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2543 49),(R Z6907 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3413,(R Z7760 u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3686,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1259,(R (R Z5075 u22 22) u86 86),Z1259,Z1259⟩,⟨Z2105,Z5757,Z2105,Z2105⟩,⟨(R u127 Z2840 127),(R Z7166 u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3847,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1447,(R (R Z5329 u22 22) u86 86),Z1447,Z1447⟩,⟨Z2254,(R (R Z6141 u40 40) u104 104),Z2254,Z2254⟩,⟨Z3075,(R (R Z7469 u40 40) u104 104),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4309 u22 22) u86 86) u126 126),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5406 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2389,(R (R Z6836 u68 68) u116 116),Z2389,Z2389⟩,⟨(R u127 Z3257 127),(R Z7678 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4708 u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1896,(R Z5568 u106 106),Z1896,Z1896⟩,⟨(R u113 (R u83 Z2633 83) 113),(R Z6991 u122 122),(R u113 (R u83 Z2633 83) 113),(R u113 (R u83 Z2633 83) 113)⟩,⟨Z3493,Z7782,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R (R Z7816 u116 116) u122 122),(R u65 Z24 65)⟩,⟨(R u84 (R u83 Z949 83) 84),Z4799,(R u84 (R u83 Z949 83) 84),(R u84 (R u83 Z949 83) 84)⟩,⟨Z1933,(R Z5652 u126 126),Z1933,Z1933⟩,⟨(R u49 Z2712 49),(R Z7033 u122 122),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z277,Z3733,Z277,Z277⟩,⟨Z1293,(R Z5114 u126 126),Z1293,Z1293⟩,⟨Z2145,(R Z5796 u106 106),Z2145,Z2145⟩,⟨(R u49 Z2917 49),(R (R (R Z7237 u82 82) u92 92) u122 122),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z484,Z3881,Z484,Z484⟩,⟨Z1499,(R (R Z5354 u22 22) u86 86),Z1499,Z1499⟩,⟨Z2313,(R (R Z6635 u40 40) u104 104),Z2313,Z2313⟩,⟨(R u63 Z3126 63),Z7607,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z706,Z4452,Z706,Z706⟩,⟨Z1765,Z5464,Z1765,Z1765⟩,⟨(R Z2479 u40 40),(R (R (R Z6864 u40 40) u68 68) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3299 127),(R (R Z7714 u40 40) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3617,(R (R (R Z7832 u40 40) u104 104) u122 122),(R u1 Z44 1)⟩,⟨(R (R Z1072 u81 81) u86 86),Z4853,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1968,Z5712,Z1968,Z1968⟩,⟨Z2756,(R Z7108 u92 92),Z2756,Z2756⟩⟩,⟨⟨(R u15 Z309 15),Z3763,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1310,Z5161,Z1310,Z1310⟩,⟨Z2203,Z5832,Z2203,Z2203⟩,⟨Z2979,(R (R Z7264 u82 82) u122 122),Z2979,Z2979⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4152,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1529,(R (R (R Z5372 u22 22) u86 86) u126 126),Z1529,Z1529⟩,⟨Z2348,(R (R Z6730 u68 68) u122 122),Z2348,Z2348⟩,⟨Z3189,(R Z7635 u92 92),Z3189,Z3189⟩⟩,⟨⟨Z722,Z4584,Z722,Z722⟩,⟨Z1817,Z5533,Z1817,Z1817⟩,⟨(R u113 Z2526 113),(R (R (R Z6882 u68 68) u116 116) u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3359,(R (R Z7748 u40 40) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z154,Z3654,(R (R Z7852 u116 116) u122 122),Z154⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4885 u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2015,Z5739,Z2015,Z2015⟩,⟨(R (R Z2805 u86 86) u126 126),Z7150,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨Z364,Z3814,Z364,Z364⟩,⟨(R u83 Z1382 83),(R (R Z5317 u22 22) u86 86),(R u83 Z1382 83),(R u83 Z1382 83)⟩,⟨Z2237,Z5860,Z2237,Z2237⟩,⟨(R u127 Z3045 127),(R (R Z7289 u82 82) u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4272 u22 22) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1606,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1606,Z1606⟩,⟨Z2364,(R (R (R Z6786 u40 40) u68 68) u104 104),Z2364,Z2364⟩,⟨(R u63 Z3237 63),(R Z7658 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4656 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5552 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2547 49),(R (R Z6939 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3445,Z7764,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3701,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1265,(R (R Z5079 u22 22) u86 86),Z1265,Z1265⟩,⟨Z2121,Z5764,Z2121,Z2121⟩,⟨(R u127 Z2849 127),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3858,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1467,(R (R (R Z5333 u22 22) u86 86) u106 106),Z1467,Z1467⟩,⟨(R Z2264 u12 12),(R (R (R Z6207 u40 40) u82 82) u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3086,(R (R (R Z7473 u40 40) u104 104) u122 122),Z3086,Z3086⟩⟩,⟨⟨Z671,Z4340,Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5410 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2398 u126 126),(R Z6842 u68 68),(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨(R u127 Z3263 127),(R (R (R Z7686 u92 92) u116 116) u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4728 u126 126),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1901,Z5573,Z1901,Z1901⟩,⟨Z2652,Z6999,Z2652,Z2652⟩,⟨Z3521,(R Z7790 u122 122),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3539,(R (R Z7797 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z793 79),(R (R Z4787 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1913,Z5598,Z1913,Z1913⟩,⟨Z2664,(R Z7015 u122 122),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z239 65),Z3708,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1277,(R (R Z5084 u22 22) u86 86),Z1277,Z1277⟩,⟨(R Z2133 u106 106),(R (R Z5773 u106 106) u126 126),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2860,(R Z7221 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z449 65),Z3864,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1480,(R (R Z5338 u22 22) u86 86),Z1480,Z1480⟩,⟨Z2274,(R (R (R Z6467 u40 40) u92 92) u104 104),Z2274,Z2274⟩,⟨Z3094,Z7584,Z3094,Z3094⟩⟩,⟨⟨Z690,(R Z4368 u126 126),Z690,Z690⟩,⟨Z1736,(R (R Z5415 u22 22) u86 86),Z1736,Z1736⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6848 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3268 63),Z7693,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R (R Z7821 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R u83 (R Z969 u81 81) 83),Z4816,(R u83 (R Z969 u81 81) 83),(R u83 (R Z969 u81 81) 83)⟩,⟨Z1944,Z5659,Z1944,Z1944⟩,⟨(R u113 Z2731 113),(R Z7043 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z291,Z3742,Z291,Z291⟩,⟨Z1298,Z5143,Z1298,Z1298⟩,⟨Z2150,(R (R Z5801 u106 106) u126 126),Z2150,Z2150⟩,⟨(R u113 Z2952 113),(R (R Z7247 u82 82) u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z496 76),Z3886,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1506,(R (R Z5361 u22 22) u86 86),Z1506,Z1506⟩,⟨Z2327,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2327,Z2327⟩,⟨(R u127 Z3163 127),(R (R Z7614 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z711,(R Z4488 u106 106),Z711,Z711⟩,⟨Z1791,Z5509,Z1791,Z1791⟩,⟨Z2503,(R Z6869 u68 68),Z2503,Z2503⟩,⟨Z3319,Z7723,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3633,(R Z7837 u116 116),(R (R Z87 u68 68) u82 82)⟩,⟨(R Z1153 u24 24),Z4859,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z1973 u104 104),Z5720,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2776 u22 22),(R Z7127 u122 122),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u79 Z331 79),Z3773,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u122 122),(R Z5176 u106 106),(R (R (R Z1336 u82 82) u92 92) u122 122),(R (R (R Z1336 u82 82) u92 92) u122 122)⟩,⟨Z2215,(R Z5841 u106 106),Z2215,Z2215⟩,⟨Z2988,(R (R (R Z7274 u40 40) u82 82) u104 104),Z2988,Z2988⟩⟩,⟨⟨(R u79 Z556 79),Z4180,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1550 u86 86) u126 126),(R (R Z5377 u22 22) u86 86),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨Z2353,(R (R (R Z6741 u40 40) u68 68) u104 104),Z2353,Z2353⟩,⟨Z3197,(R (R Z7640 u92 92) u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z730 15),Z4604,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1826,Z5539,Z1826,Z1826⟩,⟨(R u113 Z2532 113),Z6895,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3392,(R (R (R Z7753 u40 40) u104 104) u122 122),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3668,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4894,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2027 u104 104),Z5748,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2815 63),(R (R Z7156 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3828,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1398,(R (R Z5322 u22 22) u86 86),Z1398,Z1398⟩,⟨Z2243,(R Z5870 u126 126),Z2243,Z2243⟩,⟨(R u127 Z3057 127),(R (R Z7446 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z643,(R (R Z4292 u22 22) u86 86),Z643,Z643⟩,⟨(R u88 Z1646 88),(R (R (R Z5398 u22 22) u86 86) u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2369,(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),Z2369,Z2369⟩,⟨(R u127 Z3248 127),(R (R (R Z7668 u40 40) u92 92) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4676,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z5559 u106 106),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2573 113),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3458,(R (R Z7769 u40 40) u104 104),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3553,(R (R Z7801 u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1922,(R Z5610 u106 106),Z1922,Z1922⟩,⟨(R Z2672 u20 20),(R (R (R Z7019 u40 40) u104 104) u116 116),(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨Z251,Z3719,Z251,Z251⟩,⟨(R Z1285 u81 81),Z5102,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2138,(R Z5778 u126 126),Z2138,Z2138⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7228 u82 82) u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z465,Z3874,Z465,Z465⟩,⟨Z1491,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1491,Z1491⟩,⟨(R u76 Z2278 76),(R (R Z6543 u40 40) u104 104),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R Z3118 u116 116) u122 122),Z7597,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z695,Z4388,Z695,Z695⟩,⟨Z1754,Z5420,Z1754,Z1754⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6852 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3272 63),Z7701,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3601,(R (R Z7825 u40 40) u104 104),(R u1 Z37 1)⟩,⟨(R Z1045 u22 22),Z4827,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1955,(R Z5671 u126 126),Z1955,Z1955⟩,⟨(R u113 Z2739 113),(R (R Z7050 u82 82) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z297 u86 86),Z3749,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1302,Z5151,Z1302,Z1302⟩,⟨Z2154,(R Z5813 u126 126),Z2154,Z2154⟩,⟨(R u113 Z2958 113),(R (R Z7254 u82 82) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4024 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1513,(R (R Z5365 u22 22) u86 86),Z1513,Z1513⟩,⟨Z2338,(R (R (R Z6649 u40 40) u104 104) u122 122),Z2338,Z2338⟩,⟨(R Z3175 u126 126),Z7618,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z715,(R Z4512 u126 126),Z715,Z715⟩,⟨Z1799,(R Z5520 u126 126),Z1799,Z1799⟩,⟨(R u49 Z2510 49),(R (R Z6875 u68 68) u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3325,(R Z7729 u122 122),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,(R Z7845 u122 122),(R u1 Z92 1)⟩,⟨(R u88 Z1158 88),Z4871,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1977,Z5728,Z1977,Z1977⟩,⟨Z2782,Z7132,Z2782,Z2782⟩⟩,⟨⟨(R u79 Z341 79),Z3795,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u122 122),Z5188,(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R (R Z1340 u82 82) u92 92) u122 122)⟩,⟨Z2223,(R Z5845 u106 106),Z2223,Z2223⟩,⟨Z3018,(R Z7279 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R Z4256 u22 22) u86 86),(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5381 u22 22) u86 86) u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2357,(R (R (R Z6752 u68 68) u82 82) u92 92),Z2357,Z2357⟩,⟨Z3201,(R Z7646 u92 92),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z737 15),(R Z4624 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1833,(R Z5544 u106 106),Z1833,Z1833⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6900 u122 122),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3397,Z7757,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3680,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1235,(R Z4903 u126 126),Z1235,Z1235⟩,⟨Z2084,(R Z5754 u106 106),Z2084,Z2084⟩,⟨(R u63 Z2826 63),(R Z7160 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z406,Z3832,Z406,Z406⟩,⟨(R Z1416 u20 20),(R (R (R Z5326 u22 22) u86 86) u126 126),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2248,(R (R (R Z6003 u40 40) u68 68) u104 104),Z2248,Z2248⟩,⟨Z3068,Z7464,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4303 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R (R Z5402 u22 22) u86 86) u106 106) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2376,(R Z6830 u68 68),Z2376,Z2376⟩,⟨(R u127 Z3253 127),(R (R (R (R Z7672 u40 40) u92 92) u104 104) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4692 u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1892,(R Z5565 u126 126),Z1892,Z1892⟩,⟨(R u49 Z2596 49),(R (R Z6985 u40 40) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3488,(R (R (R Z7779 u40 40) u104 104) u116 116),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,(R Z7807 u122 122),(R u65 Z20 65)⟩,⟨(R Z888 u20 20),(R (R Z4796 u22 22) u86 86),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1930,(R Z5636 u106 106),Z1930,Z1930⟩,⟨(R u49 Z2705 49),(R Z7024 u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3726,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1289,Z5107,Z1289,Z1289⟩,⟨Z2142,(R Z5785 u126 126),Z2142,Z2142⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7234 u82 82) u92 92),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R Z481 u12 12),Z3878,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1495,(R (R (R Z5351 u22 22) u86 86) u126 126),Z1495,Z1495⟩,⟨(R Z2289 u106 106),(R (R Z6603 u40 40) u104 104),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R (R Z3123 u92 92) u116 116) u122 122),(R Z7602 u116 116),(R (R (R Z3123 u92 92) u116 116) u122 122),(R (R (R Z3123 u92 92) u116 116) u122 122)⟩⟩,⟨⟨Z703,Z4440,Z703,Z703⟩,⟨Z1761,(R Z5457 u106 106),Z1761,Z1761⟩,⟨(R Z2476 u40 40),(R Z6857 u68 68),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3296 127),(R Z7711 u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R (R (R Z7829 u40 40) u104 104) u122 122),(R u1 Z41 1)⟩,⟨Z1065,Z4849,Z1065,Z1065⟩,⟨Z1959,Z5709,Z1959,Z1959⟩,⟨Z2750,Z7096,Z2750,Z2750⟩⟩,⟨⟨(R u15 Z302 15),Z3760,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1306,(R Z5156 u126 126),Z1306,Z1306⟩,⟨Z2159,(R Z5819 u106 106),Z2159,Z2159⟩,⟨Z2976,(R Z7260 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4128 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1525 u22 22),(R (R Z5369 u22 22) u86 86),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2344,(R (R Z6714 u68 68) u82 82),Z2344,Z2344⟩,⟨Z3185,(R Z7629 u122 122),Z3185,Z3185⟩⟩,⟨⟨Z719,Z4572,Z719,Z719⟩,⟨Z1813,Z5528,Z1813,Z1813⟩,⟨(R u49 Z2518 49),(R Z6879 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3352,Z7737,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3649,(R Z7849 u116 116),(R u65 Z129 65)⟩,⟨(R u83 Z1167 83),Z4879,(R u83 Z1167 83),(R u83 Z1167 83)⟩,⟨(R Z1999 u40 40),(R Z5734 u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2802 u86 86),(R (R Z7138 u40 40) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z349,Z3810,Z349,Z349⟩,⟨Z1364,(R (R Z5314 u22 22) u86 86),Z1364,Z1364⟩,⟨Z2230,(R (R Z5851 u106 106) u126 126),Z2230,Z2230⟩,⟨(R u63 Z3025 63),(R (R Z7286 u82 82) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R Z4268 u22 22) u86 86),(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5387 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2361,(R (R Z6759 u68 68) u82 82),Z2361,Z2361⟩,⟨(R u63 Z3233 63),(R Z7650 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4640,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1843 u40 40),Z5548,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2544 49),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3417,Z7761,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3688,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1260,(R (R Z5076 u22 22) u86 86),Z1260,Z1260⟩,⟨Z2107,Z5758,Z2107,Z2107⟩,⟨(R u127 Z2841 127),(R Z7167 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3848,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1452,(R (R Z5330 u22 22) u86 86),Z1452,Z1452⟩,⟨Z2256,(R (R Z6142 u40 40) u104 104),Z2256,Z2256⟩,⟨Z3080,(R (R Z7470 u40 40) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4311 u22 22) u86 86) u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5407 u22 22) u86 86) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R Z6838 u68 68) u122 122),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u127 Z3259 127),(R (R Z7681 u92 92) u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4712,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1897,(R Z5569 u106 106),Z1897,Z1897⟩,⟨(R u113 Z2634 113),(R (R Z6994 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3495,(R Z7784 u116 116),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3582,(R Z7817 u122 122),(R u65 Z25 65)⟩,⟨(R u84 (R u83 Z950 83) 84),Z4802,(R u84 (R u83 Z950 83) 84),(R u84 (R u83 Z950 83) 84)⟩,⟨Z1934,Z5653,Z1934,Z1934⟩,⟨(R u49 Z2713 49),(R (R Z7035 u116 116) u122 122),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z282,Z3735,Z282,Z282⟩,⟨Z1294,Z5127,Z1294,Z1294⟩,⟨Z2146,(R Z5797 u106 106),Z2146,Z2146⟩,⟨(R u49 Z2920 49),(R (R (R Z7241 u40 40) u82 82) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z485 u12 12),Z3882,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1500,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1500,Z1500⟩,⟨Z2316,(R (R Z6637 u40 40) u104 104),Z2316,Z2316⟩,⟨(R u63 Z3127 63),(R Z7609 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z707,Z4456,Z707,Z707⟩,⟨Z1770,Z5469,Z1770,Z1770⟩,⟨Z2492,(R (R (R Z6865 u40 40) u68 68) u104 104),Z2492,Z2492⟩,⟨(R u127 Z3300 127),(R (R (R Z7715 u40 40) u104 104) u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,Z7833,(R u1 Z45 1)⟩,⟨(R (R Z1074 u81 81) u86 86),Z4854,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1969,Z5713,Z1969,Z1969⟩,⟨Z2764,(R (R (R Z7111 u40 40) u92 92) u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u15 Z314 15),Z3764,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1311,Z5163,Z1311,Z1311⟩,⟨Z2204,Z5833,Z2204,Z2204⟩,⟨Z2981,(R (R (R Z7265 u40 40) u82 82) u104 104),Z2981,Z2981⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4160,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1532,(R (R Z5373 u22 22) u86 86),Z1532,Z1532⟩,⟨Z2349,(R (R Z6731 u68 68) u82 82),Z2349,Z2349⟩,⟨Z3190,(R (R (R Z7636 u40 40) u92 92) u104 104),Z3190,Z3190⟩⟩,⟨⟨Z723,(R Z4588 u126 126),Z723,Z723⟩,⟨Z1818,(R Z5535 u106 106),Z1818,Z1818⟩,⟨(R u113 Z2527 113),(R Z6884 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3372,(R (R Z7749 u40 40) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3661,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4887 u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2016,Z5741,Z2016,Z2016⟩,⟨Z2806,(R (R Z7152 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R Z375 u40 40),Z3816,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1383,(R (R Z5318 u22 22) u86 86),Z1383,Z1383⟩,⟨Z2238,(R Z5862 u126 126),Z2238,Z2238⟩,⟨(R u127 Z3049 127),(R (R Z7290 u82 82) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4276 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1627 u24 24),(R (R Z5394 u22 22) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2365,(R Z6809 u68 68),Z2365,Z2365⟩,⟨(R u63 Z3238 63),(R (R Z7659 u92 92) u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4660 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5553,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2548 49),(R Z6945 u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3451,(R Z7765 u122 122),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3703,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1267,(R (R Z5080 u22 22) u86 86),Z1267,Z1267⟩,⟨Z2122,(R Z5768 u106 106),Z2122,Z2122⟩,⟨(R u127 Z2850 127),(R (R Z7201 u82 82) u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3860,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1470,(R (R Z5334 u22 22) u86 86),Z1470,Z1470⟩,⟨(R Z2265 u12 12),(R (R (R Z6208 u40 40) u82 82) u104 104),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3087,(R Z7485 u122 122),Z3087,Z3087⟩⟩,⟨⟨Z676,(R Z4344 u106 106),Z676,Z676⟩,⟨Z1712,(R (R (R Z5411 u22 22) u86 86) u126 126),Z1712,Z1712⟩,⟨(R (R Z2399 u106 106) u126 126),(R Z6843 u68 68),(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨Z3264,(R (R Z7687 u92 92) u122 122),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4752 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1906,(R Z5576 u126 126),Z1906,Z1906⟩,⟨Z2653,(R Z7000 u122 122),Z2653,Z2653⟩,⟨Z3524,(R Z7791 u116 116),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3540,(R (R Z7798 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R u79 Z794 79),(R (R Z4788 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1918,(R Z5601 u106 106),Z1918,Z1918⟩,⟨(R Z2669 u20 20),(R (R Z7016 u40 40) u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨Z244,Z3710,Z244,Z244⟩,⟨Z1280,(R (R Z5085 u22 22) u86 86),Z1280,Z1280⟩,⟨(R Z2134 u106 106),Z5774,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2870,(R Z7223 u82 82),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z450 65),Z3866,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1481,(R (R (R Z5339 u22 22) u86 86) u126 126),Z1481,Z1481⟩,⟨(R u76 Z2275 76),(R (R Z6505 u40 40) u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3095,(R Z7587 u122 122),Z3095,Z3095⟩⟩,⟨⟨Z691,Z4372,Z691,Z691⟩,⟨Z1737,(R (R (R Z5416 u22 22) u86 86) u126 126),Z1737,Z1737⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),(R Z7694 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3593,(R (R (R Z7822 u40 40) u104 104) u122 122),(R (R u65 Z34 65) u81 81)⟩,⟨Z1023,(R Z4819 u106 106),Z1023,Z1023⟩,⟨(R Z1945 u40 40),(R Z5665 u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2732 113),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3745,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1299,(R Z5147 u126 126),Z1299,Z1299⟩,⟨Z2151,Z5807,Z2151,Z2151⟩,⟨(R u113 Z2953 113),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z497 76),(R Z3946 u106 106),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1507,(R (R (R Z5362 u22 22) u86 86) u126 126),Z1507,Z1507⟩,⟨Z2328,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2328,Z2328⟩,⟨(R u127 Z3164 127),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z712,Z4492,Z712,Z712⟩,⟨Z1796,Z5511,Z1796,Z1796⟩,⟨(R Z2504 u104 104),(R Z6870 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3320,(R Z7724 u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3635,Z7838,Z88⟩,⟨(R (R Z1154 u19 19) u24 24),Z4862,(R (R Z1154 u19 19) u24 24),(R (R Z1154 u19 19) u24 24)⟩,⟨(R Z1974 u104 104),Z5721,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2777 u22 22),Z7129,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u79 Z334 79),Z3774,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1337 u92 92) u122 122),(R (R Z5177 u106 106) u126 126),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z2217,(R (R Z5842 u106 106) u126 126),Z2217,Z2217⟩,⟨Z2989,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z557 79),(R Z4188 u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1551 u86 86) u126 126),(R (R Z5378 u22 22) u86 86),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨Z2354,(R Z6742 u68 68),Z2354,Z2354⟩,⟨Z3198,(R Z7641 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z731 15),Z4608,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1827,(R Z5541 u126 126),Z1827,Z1827⟩,⟨(R u113 Z2534 113),Z6897,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3393,Z7754,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3670,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4897 u126 126),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2028 u104 104),(R Z5749 u126 126),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2820 63),(R (R (R Z7157 u40 40) u104 104) u122 122),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u88 Z382 88),Z3829,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1401,(R (R Z5323 u22 22) u86 86),Z1401,Z1401⟩,⟨Z2244,(R Z5871 u126 126),Z2244,Z2244⟩,⟨(R u127 Z3061 127),(R (R Z7454 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4296 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u88 Z1647 88),(R (R (R Z5399 u22 22) u86 86) u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2370,(R (R Z6825 u68 68) u92 92),Z2370,Z2370⟩,⟨(R u127 Z3249 127),(R (R (R Z7669 u40 40) u92 92) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4680,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1871,Z5561,Z1871,Z1871⟩,⟨(R (R (R Z2593 u82 82) u116 116) u122 122),(R Z6978 u92 92),(R (R (R Z2593 u82 82) u116 116) u122 122),(R (R (R Z2593 u82 82) u116 116) u122 122)⟩,⟨Z3460,(R (R Z7776 u40 40) u104 104),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3555,(R (R (R Z7802 u40 40) u104 104) u122 122),(R u1 Z12 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z4793 u22 22) u86 86),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1923,Z5615,Z1923,Z1923⟩,⟨(R Z2673 u20 20),(R (R Z7020 u40 40) u104 104),(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨Z258,Z3721,Z258,Z258⟩,⟨(R Z1286 u81 81),Z5103,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2139,Z5779,Z2139,Z2139⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7229 u82 82) u92 92),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z466,Z3875,Z466,Z466⟩,⟨Z1492,(R (R Z5348 u22 22) u86 86),Z1492,Z1492⟩,⟨(R u76 Z2286 76),(R (R Z6574 u40 40) u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R Z7598 u40 40) u104 104),(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R (R Z3119 u92 92) u116 116) u122 122)⟩⟩,⟨⟨Z696,Z4400,Z696,Z696⟩,⟨Z1757,Z5427,Z1757,Z1757⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6853 u68 68) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3273 63),(R Z7702 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3602,(R (R (R Z7826 u40 40) u104 104) u122 122),(R u1 Z38 1)⟩,⟨(R Z1046 u22 22),Z4832,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1956,(R Z5673 u106 106),Z1956,Z1956⟩,⟨(R u113 Z2743 113),(R Z7051 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3756,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1303,Z5152,Z1303,Z1303⟩,⟨Z2155,(R Z5816 u126 126),Z2155,Z2155⟩,⟨(R Z2961 u122 122),(R (R Z7256 u82 82) u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z512,(R Z4048 u126 126),Z512,Z512⟩,⟨Z1516,(R (R (R Z5366 u22 22) u86 86) u106 106),Z1516,Z1516⟩,⟨Z2341,(R (R (R Z6650 u40 40) u104 104) u122 122),Z2341,Z2341⟩,⟨Z3182,(R Z7620 u116 116),Z3182,Z3182⟩⟩,⟨⟨Z716,(R Z4561 u106 106),Z716,Z716⟩,⟨Z1800,Z5521,Z1800,Z1800⟩,⟨(R u49 Z2511 49),(R Z6876 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3326,(R (R Z7731 u116 116) u122 122),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3642,(R Z7846 u116 116),(R u83 (R u65 Z126 65) 83)⟩,⟨(R u88 (R u83 Z1161 83) 88),Z4872,(R u88 (R u83 Z1161 83) 88),(R u88 (R u83 Z1161 83) 88)⟩,⟨Z1989,(R Z5731 u126 126),Z1989,Z1989⟩,⟨Z2791,Z7133,Z2791,Z2791⟩⟩,⟨⟨(R u79 Z343 79),Z3797,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1341,(R Z5189 u126 126),Z1341,Z1341⟩,⟨Z2224,(R (R Z5846 u106 106) u126 126),Z2224,Z2224⟩,⟨(R u63 Z3019 63),(R (R Z7282 u82 82) u122 122),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),(R (R Z4259 u22 22) u86 86),(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5383 u22 22) u86 86) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2358,(R (R Z6754 u68 68) u82 82),Z2358,Z2358⟩,⟨Z3202,(R Z7647 u92 92),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z739 15),Z4628,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1834,Z5545,Z1834,Z1834⟩,⟨Z2541,(R Z6904 u82 82),Z2541,Z2541⟩,⟨Z3399,(R Z7758 u122 122),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3683,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1236,(R (R Z5073 u22 22) u86 86),Z1236,Z1236⟩,⟨Z2087,Z5755,Z2087,Z2087⟩,⟨(R u127 Z2834 127),(R Z7162 u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3842,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1418 u12 12) u20 20),(R (R Z5327 u22 22) u86 86),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2250,(R (R (R Z6004 u40 40) u68 68) u104 104),Z2250,Z2250⟩,⟨Z3071,(R Z7467 u122 122),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4304 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5404 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2378,(R (R (R Z6832 u40 40) u68 68) u104 104),Z2378,Z2378⟩,⟨(R u127 Z3254 127),(R Z7673 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4696,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1893,(R Z5566 u106 106),Z1893,Z1893⟩,⟨(R u49 Z2597 49),Z6988,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3489,(R (R Z7780 u40 40) u104 104),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R Z7811 u122 122),(R u65 Z21 65)⟩,⟨(R Z889 u22 22),(R (R Z4797 u22 22) u86 86),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1931,Z5641,Z1931,Z1931⟩,⟨(R u49 Z2706 49),(R Z7026 u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3729,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1290,(R Z5108 u106 106),Z1290,Z1290⟩,⟨Z2143,(R Z5788 u126 126),Z2143,Z2143⟩,⟨Z2912,(R (R (R Z7235 u82 82) u92 92) u116 116),Z2912,Z2912⟩⟩,⟨⟨(R Z482 u12 12),Z3879,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1496,(R (R Z5352 u22 22) u86 86),Z1496,Z1496⟩,⟨Z2295,(R (R Z6631 u40 40) u104 104),Z2295,Z2295⟩,⟨Z3124,(R Z7604 u122 122),Z3124,Z3124⟩⟩,⟨⟨Z704,(R Z4444 u106 106),Z704,Z704⟩,⟨(R Z1762 u106 106),Z5460,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2477,(R Z6859 u68 68),Z2477,Z2477⟩,⟨(R u127 Z3297 127),(R (R Z7712 u40 40) u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,(R (R (R Z7830 u40 40) u104 104) u116 116),(R u1 Z42 1)⟩,⟨(R (R Z1070 u81 81) u86 86),Z4851,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1960,(R Z5710 u106 106),Z1960,Z1960⟩,⟨Z2753,(R (R Z7100 u40 40) u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z305 15),Z3761,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1307,(R Z5158 u106 106),Z1307,Z1307⟩,⟨Z2162,(R Z5821 u106 106),Z2162,Z2162⟩,⟨Z2977,(R (R Z7262 u82 82) u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4136,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1526 u22 22),(R (R Z5370 u22 22) u86 86),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2345,(R Z6721 u68 68),Z2345,Z2345⟩,⟨Z3186,(R Z7633 u92 92),Z3186,Z3186⟩⟩,⟨⟨Z720,Z4576,Z720,Z720⟩,⟨Z1814,(R Z5531 u126 126),Z1814,Z1814⟩,⟨(R u49 Z2524 49),(R (R Z6880 u68 68) u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,(R (R Z7741 u40 40) u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3651,(R (R Z7850 u116 116) u122 122),(R u83 (R u65 Z130 65) 83)⟩,⟨(R u83 Z1168 83),(R Z4883 u106 106),(R u83 Z1168 83),(R u83 Z1168 83)⟩,⟨(R Z2001 u40 40),(R Z5736 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2803 u86 86) u126 126),(R (R Z7145 u40 40) u104 104),(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩⟩,⟨⟨Z353,Z3811,Z353,Z353⟩,⟨(R Z1366 u19 19),(R (R Z5315 u22 22) u86 86),(R Z1366 u19 19),(R Z1366 u19 19)⟩,⟨Z2235,(R (R Z5852 u106 106) u126 126),Z2235,Z2235⟩,⟨(R u63 Z3036 63),(R (R Z7287 u82 82) u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R Z4269 u22 22) u86 86),(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5388 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2362,(R (R (R Z6761 u68 68) u82 82) u116 116),Z2362,Z2362⟩,⟨(R u63 Z3234 63),(R (R Z7651 u92 92) u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4648 u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1844 u40 40),(R Z5550 u126 126),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2545 49),(R Z6913 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3418,(R Z7762 u122 122),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3697,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1262,(R (R Z5077 u22 22) u86 86),Z1262,Z1262⟩,⟨Z2108,Z5759,Z2108,Z2108⟩,⟨(R u127 Z2846 127),(R Z7169 u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3849,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1456,(R (R Z5331 u22 22) u86 86),Z1456,Z1456⟩,⟨Z2259,(R (R Z6143 u40 40) u104 104),Z2259,Z2259⟩,⟨Z3084,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4312 u22 22) u86 86) u126 126),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5408 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2396 u106 106),(R Z6839 u68 68),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3260 127),(R (R Z7684 u92 92) u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4716,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1899,(R (R Z5571 u106 106) u126 126),Z1899,Z1899⟩,⟨(R u113 (R u83 Z2635 83) 113),Z6995,(R u113 (R u83 Z2635 83) 113),(R u113 (R u83 Z2635 83) 113)⟩,⟨Z3496,(R Z7786 u122 122),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3585,(R (R Z7818 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R u84 (R u83 Z951 83) 84),Z4813,(R u84 (R u83 Z951 83) 84),(R u84 (R u83 Z951 83) 84)⟩,⟨Z1941,Z5654,Z1941,Z1941⟩,⟨(R u49 Z2717 49),(R Z7036 u122 122),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z284,Z3737,Z284,Z284⟩,⟨Z1295,(R Z5137 u126 126),Z1295,Z1295⟩,⟨Z2147,(R Z5798 u106 106),Z2147,Z2147⟩,⟨(R u49 Z2921 49),(R Z7243 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 Z486 76),Z3883,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1501,(R (R Z5357 u22 22) u86 86),Z1501,Z1501⟩,⟨Z2318,(R (R Z6639 u40 40) u104 104),Z2318,Z2318⟩,⟨(R u63 Z3128 63),(R Z7611 u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z708,Z4476,Z708,Z708⟩,⟨Z1786,(R Z5489 u106 106),Z1786,Z1786⟩,⟨Z2493,(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),Z2493,Z2493⟩,⟨(R Z3316 u126 126),(R (R Z7716 u40 40) u104 104),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R Z7834 u116 116),(R u65 Z66 65)⟩,⟨(R Z1075 u81 81),Z4855,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z1970,Z5715,Z1970,Z1970⟩,⟨Z2767,(R (R Z7117 u92 92) u122 122),Z2767,Z2767⟩⟩,⟨⟨(R u15 Z317 15),Z3765,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1313,(R Z5164 u126 126),Z1313,Z1313⟩,⟨Z2210,(R Z5837 u126 126),Z2210,Z2210⟩,⟨Z2984,(R Z7270 u82 82),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z550 79),(R Z4164 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1538,(R (R Z5374 u22 22) u86 86),Z1538,Z1538⟩,⟨Z2350,(R (R Z6736 u68 68) u92 92),Z2350,Z2350⟩,⟨Z3194,(R Z7637 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z726 15),Z4592,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1820,Z5536,Z1820,Z1820⟩,⟨(R u113 Z2528 113),Z6891,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3375,(R (R Z7750 u40 40) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3663,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z4888 u106 106) u126 126),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2019,(R Z5742 u126 126),Z2019,Z2019⟩,⟨(R u63 Z2808 63),(R (R Z7153 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3817,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u83 Z1387 83),(R (R Z5319 u22 22) u86 86),(R u83 Z1387 83),(R u83 Z1387 83)⟩,⟨Z2240,Z5864,Z2240,Z2240⟩,⟨(R u127 Z3050 127),(R (R (R Z7291 u82 82) u116 116) u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4280 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1629,(R (R Z5395 u22 22) u86 86),Z1629,Z1629⟩,⟨Z2366,(R (R (R Z6811 u40 40) u68 68) u104 104),Z2366,Z2366⟩,⟨(R u63 Z3241 63),(R (R (R Z7660 u40 40) u92 92) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4664 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5554,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2549 49),(R Z6959 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,(R Z7766 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3704,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1268,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1268,Z1268⟩,⟨Z2125,(R Z5769 u106 106),Z2125,Z2125⟩,⟨(R u127 Z2852 127),(R Z7216 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3861,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1471,(R (R Z5335 u22 22) u86 86),Z1471,Z1471⟩,⟨(R Z2267 u12 12),(R (R Z6323 u40 40) u104 104),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3091,(R (R Z7487 u116 116) u122 122),Z3091,Z3091⟩⟩,⟨⟨Z686,Z4348,Z686,Z686⟩,⟨Z1723,(R (R Z5412 u22 22) u86 86),Z1723,Z1723⟩,⟨(R (R Z2400 u106 106) u126 126),(R Z6844 u68 68),(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,⟨(R u63 Z3265 63),Z7688,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z4784 u22 22) u86 86),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1907,Z5577,Z1907,Z1907⟩,⟨Z2655,(R (R Z7002 u40 40) u104 104),Z2655,Z2655⟩,⟨Z3525,Z7792,Z3525,Z3525⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31980 ok31980)
