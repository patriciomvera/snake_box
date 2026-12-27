import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s31922 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 1098981670956531748) (lf 57349)) (node (lf 10847144907794593103878) (lf 131948911886360) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7315496973) (lf 9150485886046581620800) (lf 7315496973) (lf 7315496973)) (node (lf 66528305913909) (lf 115461875818578) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 24740957921293) (lf 100066497314840) (lf 1062957275608350762) (lf 24740957921293)) (node (lf 8929043885775664726162) (lf 1080949679992438812) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8191327264458147414166) (lf 16643981396) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9298289549712696230074) (lf 129757338239080) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 83417800140907063963435012) (lf 864791194952532022) (lf 972885284268736572) (lf 83417800140907063963435012)) (node (lf 103916399648923) (lf 927843783054671916) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827035) (lf 990873288258060308) (lf 1827035) (lf 1827035)) (node (lf 17249018049) (lf 945863683283238924) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506840682645) (lf 1135043456478969976) (lf 121506840682645) (lf 121506840682645)) (node (lf 17248559293) (lf 9150404814656219037748) (lf 17248559293) (lf 17248559293)) (node (lf 16846250155) (lf 122608701227050) (lf 16846250155) (lf 16846250155)) (node (lf 3522871) (lf 8117414150532183326740) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335431) (lf 3178869) (lf 1062968266563715108) (lf 1335431)) (node (lf 24741897609229) (lf 100060658843672) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583948873) (lf 109956800544840) (lf 7583948873) (lf 7583948873)) (node (lf 1117027414004498612) (lf 134153572876383) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 85771571798148) (lf 837759151358033948) (lf 9002857882564526833714) (lf 85771571798148)) (node (lf 64325524332597) (lf 9150422815860589019164) (lf 64325524332597) (lf 64325524332597)) (node (lf 12691900403601495359512) (lf 105015977697340) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141304224719085) (lf 765688905285795852) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282159251) (lf 105564055699520) (lf 108864805339206) (lf 12282159251)) (node (lf 33539064504349) (lf 981894675969933356) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876163) (lf 13154902052) (lf 1876163) (lf 1876163)) (node (lf 3457297) (lf 1062926485121990668) (lf 3457297) (lf 3457297))) (node (node (lf 270351) (lf 79170474704912) (lf 270351) (lf 270351)) (node (lf 98530627489893313900199942) (lf 98961684267060) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104396091621) (lf 107764085678130) (lf 139104396091621) (lf 139104396091621)) (node (lf 3547567) (lf 7969939277134040809492) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3441021) (lf 118753161838630) (lf 13221666949)) (node (lf 11142328850567594819598) (lf 1135012667535654936) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020455122562727954) (lf 13825065036) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9150697582724241866934) (lf 1004423676739420234) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892968591) (lf 102265520603180) (lf 972880879511109688) (lf 13892968591)) (node (lf 134152566751380) (lf 10469670940) (lf 134152566751380) (lf 134152566751380)) (node (lf 138003407855819) (lf 122608700981260) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056879) (lf 1062926485121449996) (lf 1056879) (lf 1056879))) (node (node (lf 6107144219) (lf 138551552344140) (lf 1098999268511744092) (lf 6107144219)) (node (lf 95509714830349899516968988) (lf 136347495596076) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7852630117) (lf 129757338239012) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 6567806583544469602324) (lf 3408159) (lf 3408159))) (node (node (lf 1826971) (lf 109960827043856) (lf 1826971) (lf 1826971)) (node (lf 5973286983) (lf 9150449851752004452406) (lf 5973286983) (lf 5973286983)) (node (lf 16040943791) (lf 14966882360) (lf 16040943791) (lf 16040943791)) (node (lf 3342673) (lf 129749620146212) (lf 3342673) (lf 3342673)))) (node (node (node (lf 109960827551876) (lf 837759150552727568) (lf 846770192461004842) (lf 109960827551876)) (node (lf 1466419) (lf 14362001432) (lf 1466419) (lf 1466419)) (node (lf 51133264076821) (lf 16912449612) (lf 51133264076821) (lf 51133264076821)) (node (lf 140754200477912) (lf 990910671653404760) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 10403094675) (lf 878300895061114926) (lf 1098987168514752568) (lf 10403094675)) (node (lf 66524279136309) (lf 98961147199532) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718556701) (lf 105013292875796) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023663) (lf 107761535221772) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569877) (lf 14362632278) (lf 1098989367538286666) (lf 51131384569877)) (node (lf 1564735) (lf 109962840309806) (lf 1564735) (lf 1564735)) (node (lf 13282196226605860044900) (lf 122609640030246) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309867) (lf 9002812830075578630164) (lf 3309867) (lf 3309867))) (node (node (lf 105563922071696) (lf 85767007469592) (lf 105563922071696) (lf 105563922071696)) (node (lf 129207314800843) (lf 864793388674187322) (lf 129207314800843) (lf 129207314800843)) (node (lf 7718199347) (lf 1004413780195098684) (lf 7718199347) (lf 7718199347)) (node (lf 3539291) (lf 1062947375842476068) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548869) (lf 3342697) (lf 118760409858084) (lf 548869)) (node (lf 58827831894059) (lf 11677319192) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405532717255) (lf 1116998268757835840) (lf 131405532717255) (lf 131405532717255)) (node (lf 112434528969722038816768052) (lf 118760409915480) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 80999653353768227677749252) (lf 10939432984) (lf 972870984980430890) (lf 80999653353768227677749252)) (node (lf 33538930286643) (lf 6715425576528734748700) (lf 33538930286643) (lf 33538930286643)) (node (lf 1777753) (lf 131955757547606) (lf 1777753) (lf 1777753)) (node (lf 68726792364093) (lf 1099008066416705644) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 99516339626131) (lf 1080963977066709046) (lf 1098986073835339836) (lf 99516339626131)) (node (lf 138001394393243) (lf 1135009369000722476) (lf 138001394393243) (lf 138001394393243)) (node (lf 876645) (lf 1062930883168428052) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 1062957273595084812) (lf 3187075) (lf 3187075))) (node (node (lf 103914386137229) (lf 819734300642705424) (lf 103914386137229) (lf 103914386137229)) (node (lf 680003) (lf 9297996781644673400884) (lf 680003) (lf 680003)) (node (lf 59930564993069) (lf 972882534281707562) (lf 59930564993069) (lf 59930564993069)) (node (lf 3440955) (lf 891820488291565588) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335443) (lf 3375481) (lf 134148204068900) (lf 1335443)) (node (lf 59926403964941) (lf 1116992771199516696) (lf 59926403964941) (lf 59926403964941)) (node (lf 5167980561) (lf 7896134315027861192776) (lf 5167980561) (lf 5167980561)) (node (lf 8121147479) (lf 1004418178912763974) (lf 8121147479) (lf 8121147479))) (node (node (lf 3154239499) (lf 107212853379100) (lf 1062957276145221682) (lf 3154239499)) (node (lf 33538661720085) (lf 9150449837458353291292) (lf 33538661720085) (lf 33538661720085)) (node (lf 16644776150) (lf 1004384090159480844) (lf 16644776150) (lf 16644776150)) (node (lf 141304224653501) (lf 107761535057932) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14429905047) (lf 1135012670153392192) (lf 111063828594762) (lf 14429905047)) (node (lf 68723570860061) (lf 113254932774956) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 122608834625572) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 801722100888141844) (lf 3293461) (lf 3293461))) (node (node (lf 778267) (lf 7379508356586416799760) (lf 778267) (lf 778267)) (node (lf 118211393167559) (lf 1135006070466052148) (lf 118211393167559) (lf 118211393167559)) (node (lf 138554573168874) (lf 972875382422962226) (lf 138554573168874) (lf 138554573168874)) (node (lf 3260743) (lf 9002956945263654748180) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1171591) (lf 3383707) (lf 118760409858086) (lf 1171591)) (node (lf 131403384971407) (lf 1117002666804314136) (lf 131403384971407) (lf 131403384971407)) (node (lf 1089990970954113218) (lf 119852807913548) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528306077753) (lf 1098989367538212938) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731956877) (lf 10939433004) (lf 1098981670956531768) (lf 9731956877)) (node (lf 31339772796951) (lf 131951865233436) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029675162) (lf 972882532268441612) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974943) (lf 882798994848563212) (lf 974943) (lf 974943))) (node (node (lf 10537361547) (lf 1080977167783411747) (lf 7969939304621831503942) (lf 10537361547)) (node (lf 103916399665309) (lf 14630469676) (lf 103916399665309) (lf 103916399665309)) (node (lf 15906676933) (lf 93464864047142) (lf 15906676933) (lf 15906676933)) (node (lf 3178789) (lf 8117333085738890510356) (lf 3178789) (lf 3178789))) (node (node (lf 1564815) (lf 113259361976336) (lf 1564815) (lf 1564815)) (node (lf 119310502125765) (lf 12214435894) (lf 119310502125765) (lf 119310502125765)) (node (lf 8855513644349823500462) (lf 122610042732600) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277139) (lf 107763548373028) (lf 3277139) (lf 3277139)))) (node (node (node (lf 5033517067) (lf 89619862028304) (lf 972870983906426922) (lf 5033517067)) (node (lf 92487031319406406334308386) (lf 16107044888) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 48934106587207) (lf 13825114190) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615675) (lf 1062968272133914712) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161207443) (lf 1135014320159031342) (lf 1098989367538040888) (lf 14161207443)) (node (lf 35737953542169) (lf 12080021548) (lf 35737953542169) (lf 35737953542169)) (node (lf 12839492372788972978204) (lf 81370236256276) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1958079) (lf 990868890009927692) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736280084) (lf 14631329882) (lf 9002984000946279481426) (lf 85837127663781805736280084)) (node (lf 516143) (lf 11677630510) (lf 516143) (lf 516143)) (node (lf 13282196226605860028488) (lf 122610311200806) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3359023) (lf 909808493555810324) (lf 3359023) (lf 3359023))) (node (node (lf 352291) (lf 1116978477548142616) (lf 352291) (lf 352291)) (node (lf 981897982089117834) (lf 109963645616186) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443662515) (lf 1004423675799896124) (lf 16443662515) (lf 16443662515)) (node (lf 3277149) (lf 108856349229092) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260781) (lf 134153572876324) (lf 77978150488493595035746308)) (node (lf 129204361715851) (lf 98961147199512) (lf 129204361715851) (lf 129204361715851)) (node (lf 1071978770998051014) (lf 1135012667535818816) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104664576181) (lf 122610312052828) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 81000834017453136398098436) (lf 1335320) (lf 9003074050948594499626) (lf 81000834017453136398098436)) (node (lf 33538661834789) (lf 98966515908636) (lf 33538661834789) (lf 33538661834789)) (node (lf 66526426882121) (lf 136354072559706) (lf 66526426882121) (lf 66526426882121)) (node (lf 114852675792889672121417788) (lf 666609714423037964) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 98966516703378) (lf 927848738104918074) (lf 972880880585080892) (lf 98966516703378)) (node (lf 9224227824150619963546) (lf 105558753935404) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942187) (lf 12818104356) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 7969903243938975268876) (lf 3318163) (lf 3318163))) (node (node (lf 6936696433977169445004) (lf 1116971880478343184) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1728707) (lf 105565196386356) (lf 1728707) (lf 1728707)) (node (lf 68726792233005) (lf 93465468461098) (lf 68726792233005) (lf 68726792233005)) (node (lf 3277117) (lf 107762072485908) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1409392645) (lf 3473785) (lf 846770192460890150) (lf 1409392645)) (node (lf 59927477723149) (lf 12482723864) (lf 59927477723149) (lf 59927477723149)) (node (lf 1513252360850833424) (lf 13422461000) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 16712130791) (lf 108858631249990) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301985295) (lf 1116982328255512604) (lf 9002956961756329164850) (lf 5301985295)) (node (lf 93091568025198314593337380) (lf 109961632350236) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1794139) (lf 122604942049292) (lf 1794139) (lf 1794139)) (node (lf 139104127525053) (lf 76972793561100) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10330428900450345598996) (lf 13423370312) (lf 115461875105874) (lf 10330428900450345598996)) (node (lf 35738221912093) (lf 622636) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925283) (lf 118760074313764) (lf 1925283) (lf 1925283)) (node (lf 3490073) (lf 945837291111481364) (lf 3490073) (lf 3490073))) (node (node (lf 1319067) (lf 7084369458605781860368) (lf 1319067) (lf 1319067)) (node (lf 127008023109831) (lf 136351522422836) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211023) (lf 1062947375842844722) (lf 7584211023) (lf 7584211023)) (node (lf 3195211) (lf 9002983966861419020308) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13355901063) (lf 89619861889040) (lf 118754235842598) (lf 13355901063)) (node (lf 1974447) (lf 136347495530520) (lf 1974447) (lf 1974447)) (node (lf 8929206034056095482002) (lf 138546787287116) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950812216) (lf 990907373118521426) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10805715085) (lf 119859854393388) (lf 118760409858104) (lf 10805715085)) (node (lf 93696104730989123407757334) (lf 810743593928343596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398294605) (lf 1004423672578670604) (lf 51133398294605) (lf 51133398294605)) (node (lf 2105591) (lf 765688909446594572) (lf 2105591) (lf 2105591))) (node (node (lf 14698111123) (lf 119859854393428) (lf 9002983994349209714758) (lf 14698111123)) (node (lf 139101174472885) (lf 16912449580) (lf 139101174472885) (lf 139101174472885)) (node (lf 7047274567) (lf 105015977410598) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 882803393432010772) (lf 3309861) (lf 3309861))) (node (node (lf 2214830097) (lf 131951059927056) (lf 2214830097) (lf 2214830097)) (node (lf 118760746303684) (lf 1116992771199762486) (lf 118760746303684) (lf 118760746303684)) (node (lf 13577380161132323242088) (lf 129749620613176) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3424599) (lf 93465468026916) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13624254603) (lf 10939924496) (lf 1098971775351849002) (lf 13624254603)) (node (lf 100617462112403) (lf 1135043453861691416) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804250415315) (lf 136353267253326) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599019) (lf 1099000919121363032) (lf 16980599019) (lf 16980599019))) (node (node (lf 7748434236364146507923) (lf 981891933230809140) (lf 1062968266563715128) (lf 7748434236364146507923)) (node (lf 11511308765289750364184) (lf 900819985864507436) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 14832844956) (lf 107764958527508) (lf 14832844956) (lf 14832844956)) (node (lf 8658067521) (lf 882808890453360652) (lf 8658067521) (lf 8658067521))) (node (node (lf 86322065875085) (lf 16107462768) (lf 990910672257384536) (lf 86322065875085)) (node (lf 1564847) (lf 138550143057966) (lf 1564847) (lf 1564847)) (node (lf 7181262891) (lf 129757338239014) (lf 7181262891) (lf 7181262891)) (node (lf 3195187) (lf 81370840236052) (lf 3195187) (lf 3195187))) (node (node (lf 29140078338053) (lf 100059182366744) (lf 29140078338053) (lf 29140078338053)) (node (lf 6241755211) (lf 1135009369000935482) (lf 6241755211) (lf 6241755211)) (node (lf 16846315699) (lf 1062972120223285308) (lf 16846315699) (lf 16846315699)) (node (lf 3514795) (lf 6979780644) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 111057654333476) (lf 1335429)) (node (lf 1053937981793255562) (lf 1116991671687872536) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8781650092016033906830) (lf 136352327729216) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104664461493) (lf 129755526979692) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 702640716170477700) (lf 810737553593761820) (lf 1062947375842525234) (lf 702640716170477700)) (node (lf 64324987412517) (lf 9150404801462079504412) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972287513) (lf 138555109113976) (lf 48933972287513) (lf 48933972287513)) (node (lf 139105067245789) (lf 7969660049559096819724) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1237015) (lf 1080966176089964602) (lf 1062952873401057340) (lf 1237015)) (node (lf 35738222026797) (lf 1135012667535654956) (lf 35738222026797) (lf 35738222026797)) (node (lf 106994141370981130044981282) (lf 12818251812) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326221) (lf 972854492306014220) (lf 3326221) (lf 3326221))) (node (node (lf 8117414155484147122316) (lf 702640712344371216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026930679425286276) (lf 900818887158333492) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 110016824881924623630434348) (lf 105015306289202) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3440961) (lf 7969885233938512265236) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1220741) (lf 3219847) (lf 1098976173398310950) (lf 1220741)) (node (lf 1433647) (lf 981890277923356696) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 8855419050058031251528) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880247) (lf 1004418179181199434) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222795) (lf 98960543219756) (lf 9003001997752602951730) (lf 11745222795)) (node (lf 134702322573461) (lf 10469605404) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510733439179) (lf 105012756152332) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513899808129212) (lf 76969572352012) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10330573028833030774806) (lf 622659) (lf 118760409989208) (lf 10330573028833030774806)) (node (lf 68723570810925) (lf 13825065004) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 122610311200804) (lf 1876069) (lf 1876069)) (node (lf 3473693) (lf 1062930883167944724) (lf 3473693) (lf 3473693))) (node (node (lf 1826977) (lf 102264245534736) (lf 1826977) (lf 1826977)) (node (lf 8486430125394151096454) (lf 864791189114060854) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194343) (lf 105015977410616) (lf 16175194343) (lf 16175194343)) (node (lf 3211601) (lf 93461307244580) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1187973) (lf 89619861700624) (lf 801734195918815274) (lf 1187973)) (node (lf 1974465) (lf 1135020364117164056) (lf 1974465) (lf 1974465)) (node (lf 64327672045651) (lf 14630469708) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153058410315284696) (lf 1062964968028889170) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 5570207763) (lf 136350381572140) (lf 134153572876344) (lf 5570207763)) (node (lf 1107989974220161174) (lf 819754091852234796) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 51133398229021) (lf 1062926485121916940) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056439) (lf 882803392895139852) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 136350381572180) (lf 8707836091368343273546) (lf 1286173)) (node (lf 1135012671898730676) (lf 100067235512366) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 16577781959) (lf 122608834625574) (lf 16577781959) (lf 16577781959)) (node (lf 3309863) (lf 7969795161945964691476) (lf 3309863) (lf 3309863))) (node (node (lf 4362346513) (lf 810733698323546136) (lf 4362346513) (lf 4362346513)) (node (lf 99739700883462732043010058) (lf 136351656640566) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1990771) (lf 107764756766780) (lf 1990771) (lf 1990771)) (node (lf 3293529) (lf 846774590507466788) (lf 3293529) (lf 3293529)))) (node (node (node (lf 13624369291) (lf 1134996725959720976) (lf 8707709972986590625834) (lf 13624369291)) (node (lf 102816619585683) (lf 900805692213264412) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164807) (lf 14630469716) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315707) (lf 1062972122370768988) (lf 16846315707) (lf 16846315707))) (node (node (lf 46731190542357) (lf 1080971125033140276) (lf 1099008059235991608) (lf 46731190542357)) (node (lf 94905178124558541550665770) (lf 1135007169977434156) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1826911) (lf 1004413777510744084) (lf 1826911) (lf 1826911)) (node (lf 17249050873) (lf 8707709956493916209164) (lf 17249050873) (lf 17249050873))) (node (node (lf 121506572230797) (lf 16912769148) (lf 1098997064119681112) (lf 121506572230797)) (node (lf 96718788228421268288241696) (lf 819754093328646196) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726059) (lf 105014769418282) (lf 15906726059) (lf 15906726059)) (node (lf 3391797) (lf 7305757411287486660628) (lf 3391797) (lf 3391797))) (node (node (lf 10773348927598900822020) (lf 5100634136) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 51132458688525) (lf 136351925076026) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727329415221) (lf 122608835657798) (lf 68727329415221) (lf 68727329415221)) (node (lf 3260771) (lf 972880879511109668) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 90117) (lf 3228009) (lf 108864805060644) (lf 90117)) (node (lf 10847144912192639614982) (lf 136347495268376) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59929625468941) (lf 9298059838636526469184) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727329300533) (lf 115461875032146) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 42333143965709) (lf 102265520603160) (lf 8707755008982864412714) (lf 42333143965709)) (node (lf 8929061900174174208146) (lf 1116978477548273692) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798002144061571222) (lf 16912449620) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 134148204068959) (lf 2072701) (lf 2072701))) (node (node (lf 83418980732527781374738436) (lf 107214598209590) (lf 990899682778251324) (lf 83418980732527781374738436)) (node (lf 138001394393267) (lf 12482723884) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827031) (lf 1004423673115541524) (lf 1827031) (lf 1827031)) (node (lf 17248952513) (lf 972885281047511052) (lf 17248952513) (lf 17248952513))) (node (node (lf 103914654638221) (lf 702640708586242064) (lf 103914654638221) (lf 103914654638221)) (node (lf 1153027620231151776) (lf 7084387492795500675124) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15772246187) (lf 909820589593149482) (lf 15772246187) (lf 15772246187)) (node (lf 3277113) (lf 846758100785922068) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1204363) (lf 3277173) (lf 1098997064119549988) (lf 1204363)) (node (lf 59926403964965) (lf 100061195714584) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302198289) (lf 13422395464) (lf 5302198289) (lf 5302198289)) (node (lf 1135041812513980596) (lf 134155385471092) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1171471) (lf 864780749122306076) (lf 972885283597647922) (lf 1171471)) (node (lf 31339638464533) (lf 7379562406379015110684) (lf 31339638464533) (lf 31339638464533)) (node (lf 136903762043081) (lf 13154902111) (lf 136903762043081) (lf 136903762043081)) (node (lf 141304224719069) (lf 801717702841630732) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429642899) (lf 12886237248) (lf 1062958376864809030) (lf 14429642899)) (node (lf 68723570860085) (lf 13422362668) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876131) (lf 13154115620) (lf 1876131) (lf 1876131)) (node (lf 3490065) (lf 1098955282677825548) (lf 3490065) (lf 3490065))) (node (node (lf 778273) (lf 9664036880) (lf 778273) (lf 778273)) (node (lf 98531217785703672605851654) (lf 12080218164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1135039063399416036) (lf 122608701292594) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3162439) (lf 8117513229723985657876) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 3506557) (lf 6979780646) (lf 1105927)) (node (lf 11745452175) (lf 109956800512024) (lf 11745452175) (lf 11745452175)) (node (lf 102158438020456222074355730) (lf 1080977167783411788) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2039929) (lf 111057654505546) (lf 2039929) (lf 2039929))) (node (node (lf 7600842263877932630150) (lf 105564055535660) (lf 990895278289027128) (lf 7600842263877932630150)) (node (lf 134153036538004) (lf 1134992876326518812) (lf 134153036538004) (lf 134153036538004)) (node (lf 138003407855771) (lf 891789698409218060) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056863) (lf 6567806579146423091212) (lf 1056863) (lf 1056863))) (node (node (lf 3959644179) (lf 113262784577614) (lf 129755526299752) (lf 3959644179)) (node (lf 106115557187765) (lf 138546787287084) (lf 106115557187765) (lf 106115557187765)) (node (lf 7315693605) (lf 134148203995172) (lf 7315693605) (lf 7315693605)) (node (lf 3440927) (lf 765693304271880212) (lf 3440927) (lf 3440927))) (node (node (lf 1237135) (lf 79170474967056) (lf 1237135) (lf 1237135)) (node (lf 7047028807) (lf 9298023804341949300790) (lf 7047028807) (lf 7047028807)) (node (lf 16040911055) (lf 108858027065400) (lf 16040911055) (lf 16040911055)) (node (lf 3162451) (lf 801734195516096548) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1138699) (lf 864780748316999696) (lf 107763548487722) (lf 1138699)) (node (lf 32439284441139) (lf 1080981565829988376) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327403610133) (lf 1117024657037197388) (lf 64327403610133) (lf 64327403610133)) (node (lf 140754200461528) (lf 1004423677678944344) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 12013707411) (lf 107214061338670) (lf 972888576092618808) (lf 12013707411)) (node (lf 35737953558553) (lf 98961684070444) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718491165) (lf 122605478920212) (lf 68725718491165) (lf 68725718491165)) (node (lf 2023647) (lf 891789696731381772) (lf 2023647) (lf 2023647))) (node (node (lf 51131384569869) (lf 14362894422) (lf 9003074068540780544074) (lf 51131384569869)) (node (lf 532543) (lf 11677564974) (lf 532543) (lf 532543)) (node (lf 13282160193960349040712) (lf 118760074313766) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375405) (lf 846758097833099284) (lf 3375405) (lf 3375405))) (node (node (lf 1335331) (lf 927827290380009496) (lf 1335331) (lf 1335331)) (node (lf 120410416439435) (lf 105565599039546) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577896691) (lf 1004418178241675324) (lf 16577896691) (lf 16577896691)) (node (lf 3178845) (lf 1098976173398310948) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 90119) (lf 3178861) (lf 120959433146404) (lf 90119)) (node (lf 90068884532266470469812234) (lf 819754091852234776) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 113813078204559) (lf 113262583201856) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434676543674628493180980) (lf 122610043617368) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 81000834017446539126980612) (lf 13086916632) (lf 8707836073776157229098) (lf 81000834017446539126980612)) (node (lf 31339638579237) (lf 7084360458003596869660) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106603593) (lf 136353804124246) (lf 48934106603593) (lf 48934106603593)) (node (lf 114852675792889672658419804) (lf 666609713080860684) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 99516339626117) (lf 1135007172595253302) (lf 7969885255928744820796) (lf 99516339626117)) (node (lf 7010609527555859234970) (lf 900825483422728236) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942181) (lf 1062972117538930708) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 1098986070614114316) (lf 3219847) (lf 3219847))) (node (node (lf 121506572181645) (lf 864770297587499024) (lf 121506572181645) (lf 121506572181645)) (node (lf 1614019) (lf 7379562419573154644020) (lf 1614019) (lf 1614019)) (node (lf 68727060930637) (lf 972870984376451114) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473723) (lf 945863683820109844) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 3408249) (lf 1099008059235991588) (lf 1597587)) (node (lf 33538124849165) (lf 1135007169977434136) (lf 33538124849165) (lf 33538124849165)) (node (lf 7583932433) (lf 8043708267617806041160) (lf 7583932433) (lf 7583932433)) (node (lf 8121147447) (lf 972886377539240006) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301723147) (lf 10940022812) (lf 1098986073164251186) (lf 5301723147)) (node (lf 64325524299813) (lf 9298023790048298139676) (lf 64325524299813) (lf 64325524299813)) (node (lf 136354006221000) (lf 76972189581324) (lf 136354006221000) (lf 136354006221000)) (node (lf 139104664527069) (lf 891789696731217932) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 963870385950048390) (lf 109964249694280) (lf 1062960575888064586) (lf 963870385950048390)) (node (lf 35738221977645) (lf 5637767212) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892515) (lf 111057050353700) (lf 1892515) (lf 1892515)) (node (lf 3375385) (lf 81367618846740) (lf 3375385) (lf 3375385))) (node (node (lf 188431) (lf 810727102864588816) (lf 188431) (lf 188431)) (node (lf 127007486189767) (lf 117659824472116) (lf 127007486189767) (lf 127007486189767)) (node (lf 138554371817700) (lf 1004423675128807474) (lf 138554371817700) (lf 138554371817700)) (node (lf 3293511) (lf 8117540251321749930004) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1237127) (lf 3408255) (lf 134153572876326) (lf 1237127)) (node (lf 1071961176664260750) (lf 5637767192) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 981902380672499858) (lf 688204) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528305946681) (lf 1099000918181838922) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9731956877) (lf 13086916652) (lf 108864805060664) (lf 9731956877)) (node (lf 31339772698647) (lf 136349911810076) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029609626) (lf 972854491702034444) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 909407) (lf 7305676342096147333132) (lf 909407) (lf 909407))) (node (node (lf 12550643867) (lf 1135020368882270286) (lf 9002956972751445442630) (lf 12550643867)) (node (lf 139100906021045) (lf 1117012562409111596) (lf 139100906021045) (lf 139100906021045)) (node (lf 16443547845) (lf 105015306240038) (lf 16443547845) (lf 16443547845)) (node (lf 3195173) (lf 8707628896098669903892) (lf 3195173) (lf 3195173))) (node (node (lf 1826959) (lf 9664364560) (lf 1826959) (lf 1826959)) (node (lf 13490512069) (lf 1116992771199696950) (lf 13490512069) (lf 13490512069)) (node (lf 1974385) (lf 122610311200824) (lf 1974385) (lf 1974385)) (node (lf 3342675) (lf 891806189405683748) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9597722763) (lf 107212048072720) (lf 990885382684344362) (lf 9597722763)) (node (lf 92487031301390908245950482) (lf 16643981336) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038939215151126) (lf 117661569302606) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255332411) (lf 1062968266563772504) (lf 8255332411) (lf 8255332411))) (node (node (lf 12013756563) (lf 837768497676632116) (lf 972892974139195448) (lf 12013756563)) (node (lf 66524816023605) (lf 1135006070465789996) (lf 66524816023605) (lf 66524816023605)) (node (lf 12839492372788570325020) (lf 122605479067668) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 9445859000902036996286) (lf 76972793724940) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127663781805736280076) (lf 1080983768276009050) (lf 9003002015344788996178) (lf 85837127663781805736280076)) (node (lf 1581247) (lf 117659421818926) (lf 1581247) (lf 1581247)) (node (lf 1925227) (lf 12818645030) (lf 1925227) (lf 1925227)) (node (lf 3408175) (lf 945837291111645204) (lf 3408175) (lf 3408175))) (node (node (lf 417827) (lf 1134992876326060056) (lf 417827) (lf 417827)) (node (lf 1053955576127045770) (lf 12482871354) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577880275) (lf 103361073111100) (lf 16577880275) (lf 16577880275)) (node (lf 3293533) (lf 111055640920100) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1106053) (lf 3309933) (lf 972886377069330468) (lf 1106053)) (node (lf 129205167022219) (lf 98961684070424) (lf 129205167022219) (lf 129205167022219)) (node (lf 999912930287337614) (lf 117660629778496) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104933028069) (lf 13154902120) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 86321394720907) (lf 1597464) (lf 846774590507515954) (lf 86321394720907)) (node (lf 33538661834773) (lf 9297969746852769595420) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106505241) (lf 138553095848026) (lf 48934106505241) (lf 48934106505241)) (node (lf 114852565098911132447113276) (lf 6936642381429482881036) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 98966046916740) (lf 107214866645050) (lf 8707836083671761879100) (lf 98966046916740)) (node (lf 9224227823600260169882) (lf 12885426220) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876611) (lf 122606955348004) (lf 876611) (lf 876611)) (node (lf 3350935) (lf 909804097522712588) (lf 3350935) (lf 3350935))) (node (node (lf 8117288054694580748428) (lf 6641530507245635469328) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125907571875973) (lf 8855301945472603127860) (lf 125907571875973) (lf 125907571875973)) (node (lf 110016824881924623630630988) (lf 122606955855914) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3350935) (lf 1062957274131955732) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 1062942977795899430) (lf 2483134469)) (node (lf 11068532865973856059428) (lf 1135009369000722456) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1513271052682756112) (lf 1117002666804412488) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 16712130775) (lf 122608834904134) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956875) (lf 1134996726765027356) (lf 972875383026942002) (lf 9731956875)) (node (lf 93091568025198314593337364) (lf 927827290380402716) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133398278219) (lf 765688908842614796) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345131228) (lf 1062926485121433612) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10330573015638421454868) (lf 13086916684) (lf 1062964973934575698) (lf 10330573015638421454868)) (node (lf 68723839311917) (lf 131948912148524) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990851) (lf 118753631862820) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 972858889278357524) (lf 3375389) (lf 3375389))) (node (node (lf 1319063) (lf 819734302656217104) (lf 1319063) (lf 1319063)) (node (lf 127007486173319) (lf 138550545711156) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584210991) (lf 1062972119552196658) (lf 7584210991) (lf 7584210991)) (node (lf 3244363) (lf 990873288862040084) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1187975) (lf 10939293740) (lf 1098997064119549990) (lf 1187975)) (node (lf 12953444497) (lf 138546787221528) (lf 12953444497) (lf 12953444497)) (node (lf 51133264076883) (lf 981902372551442508) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643749955258445145505848) (lf 1004423677276291154) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1319057) (lf 1335340) (lf 120959433146424) (lf 1319057)) (node (lf 135801968418967) (lf 819750793317302316) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725718605909) (lf 105012756545548) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105583) (lf 8707628891700623392780) (lf 2105583) (lf 2105583))) (node (node (lf 12550627467) (lf 1335380) (lf 1098987168515031110) (lf 12550627467)) (node (lf 139101174472861) (lf 1117024657037197356) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047274535) (lf 13154902054) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 7305712375291212873748) (lf 3326245) (lf 3326245))) (node (node (lf 4362346525) (lf 136349106503696) (lf 4362346525) (lf 4362346525)) (node (lf 1663051) (lf 117659958689846) (lf 1663051) (lf 1663051)) (node (lf 16175194349) (lf 129757338239032) (lf 16175194349) (lf 16175194349)) (node (lf 3178841) (lf 1062942977795899428) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11476787339) (lf 13087408144) (lf 882808892466626602) (lf 11476787339)) (node (lf 133602945179827) (lf 810733698323677212) (lf 133602945179827) (lf 133602945179827)) (node (lf 119311441748119) (lf 138552290541646) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980599003) (lf 120953259155548) (lf 16980599003) (lf 16980599003))) (node (node (lf 1220629) (lf 12080930868) (lf 1098997064119550008) (lf 1220629)) (node (lf 1531963) (lf 100060658843692) (lf 1531963) (lf 1531963)) (node (lf 138553297944732) (lf 107762072412180) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034801) (lf 7969840193544191967244) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914386186389) (lf 16107724912) (lf 8707854113463434182744) (lf 103914386186389)) (node (lf 1581121) (lf 6863008549512073887796) (lf 1581121) (lf 1581121)) (node (lf 16040960235) (lf 134153237332006) (lf 16040960235) (lf 16040960235)) (node (lf 3227955) (lf 1062930883168108564) (lf 3227955) (lf 3227955))) (node (node (lf 10773132750418740527108) (lf 102258474057752) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7315497035) (lf 117660227125306) (lf 7315497035) (lf 7315497035)) (node (lf 16309182643) (lf 1098981670956818492) (lf 16309182643) (lf 16309182643)) (node (lf 3162467) (lf 129749620293668) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 972892974139195428) (lf 1597573)) (node (lf 1053944578863022218) (lf 1135006070465789976) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5302231113) (lf 138551351017536) (lf 5302231113) (lf 5302231113)) (node (lf 1135043461982863588) (lf 129755526299743) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 79174300680324) (lf 878300893853155356) (lf 1098976173398360114) (lf 79174300680324)) (node (lf 64324987412501) (lf 7379535384781250838556) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526426865689) (lf 105013293342740) (lf 66526426865689) (lf 66526426865689)) (node (lf 139105067245757) (lf 666609717644263436) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3691192343) (lf 1116994973108994106) (lf 1098981670956892220) (lf 3691192343)) (node (lf 35738222026781) (lf 109956263641132) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892581) (lf 14965735460) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 8707836057283482812428) (lf 3375377) (lf 3375377))) (node (node (lf 8117414157133615890572) (lf 85771570872336) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125357547602052) (lf 109963242962996) (lf 125357547602052) (lf 125357547602052)) (node (lf 110016824868412175078228012) (lf 122607492333618) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3473729) (lf 8117459186528457113620) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1613957) (lf 3375485) (lf 103358120001574) (lf 1613957)) (node (lf 25841409253391) (lf 12885426200) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438020456222141603906) (lf 131954818023496) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781975) (lf 972888576562495562) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706443) (lf 107214463729708) (lf 1098976173398753330) (lf 13892706443)) (node (lf 134702859460757) (lf 1080949679992700956) (lf 134702859460757) (lf 134702859460757)) (node (lf 138003542139091) (lf 1004406080392364044) (lf 138003542139091) (lf 138003542139091)) (node (lf 9335178535360133824700) (lf 107761535074316) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10330573028833030774804) (lf 1597516) (lf 1062968272469459032) (lf 10330573028833030774804)) (node (lf 68723570810909) (lf 1135020364117164076) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315726437) (lf 6980100132) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 1098959680723779604) (lf 3490077) (lf 3490077))) (node (node (lf 1269911) (lf 864770298930003984) (lf 1269911) (lf 1269911)) (node (lf 8486466154191170060422) (lf 864791189650931766) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194319) (lf 122608163455032) (lf 16175194319) (lf 16175194319)) (node (lf 3244369) (lf 3758407716) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13490069637) (lf 810737552788455440) (lf 6936777505910978658346) (lf 13490069637)) (node (lf 1974417) (lf 119852807913496) (lf 1974417) (lf 1974417)) (node (lf 51132995624981) (lf 1080983764853276748) (lf 51132995624981) (lf 51132995624981)) (node (lf 140754200477940) (lf 1062972121699680338) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 3422740499) (lf 136352529055788) (lf 972886377069330488) (lf 3422740499)) (node (lf 135252682399894) (lf 837768490630152236) (lf 135252682399894) (lf 135252682399894)) (node (lf 68725718605853) (lf 1062972117002059788) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 801717706465624076) (lf 2056431) (lf 2056431))) (node (node (lf 18143888187405) (lf 138549404860500) (lf 9002983996548232970314) (lf 18143888187405)) (node (lf 1135012671898730652) (lf 102266258800686) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 135255904018630) (lf 111063492804646) (lf 135255904018630) (lf 135255904018630)) (node (lf 3326247) (lf 8117369114535909539860) (lf 3326247) (lf 3326247))) (node (node (lf 10805813393) (lf 819740897712504856) (lf 10805813393) (lf 10805813393)) (node (lf 99740291179273090748661770) (lf 138550679928886) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7852679251) (lf 122608701374524) (lf 7852679251) (lf 7852679251)) (node (lf 3359067) (lf 107764085309476) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13624500363) (lf 1135014318145765392) (lf 891820489767960618) (lf 13624500363)) (node (lf 133603213598867) (lf 85767007600668) (lf 133603213598867) (lf 133603213598867)) (node (lf 118211661586583) (lf 1117012562409111636) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250203) (lf 1098999263142862940) (lf 16846250203) (lf 16846250203))) (node (node (lf 29138736029701) (lf 1135006073083625524) (lf 891820490975920188) (lf 29138736029701)) (node (lf 94905178124558541550665754) (lf 864793387331960876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 1004418175557320724) (lf 778331) (lf 778331)) (node (lf 17249050865) (lf 9002857861673805905932) (lf 17249050865) (lf 17249050865))) (node (node (lf 121508719730843) (lf 16913031292) (lf 9003074076237361938520) (lf 121508719730843)) (node (lf 11806492703664705601568) (lf 819754093865517108) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040943819) (lf 93464864161834) (lf 16040943819) (lf 16040943819)) (node (lf 3359031) (lf 7453331363877431509012) (lf 3359031) (lf 3359031))) (node (node (lf 88255274414894044026257412) (lf 113254932512792) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 59928551710733) (lf 138550948364346) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727597867093) (lf 111063829307466) (lf 68727597867093) (lf 68727597867093)) (node (lf 3309923) (lf 990895278289027108) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 155653) (lf 3260777) (lf 111063828348964) (lf 155653)) (node (lf 1400875) (lf 138546786959384) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 105558754033728) (lf 1695823) (lf 1695823)) (node (lf 68727329169461) (lf 122609640964178) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 42334217707533) (lf 105564055535640) (lf 8117477213021594533930) (lf 42334217707533)) (node (lf 8929061901273685835922) (lf 1134992876326191132) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061472918) (lf 1117024657037197396) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329366109) (lf 134155384815720) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 83418980840614172431630340) (lf 12215148598) (lf 107764756840508) (lf 83418980840614172431630340)) (node (lf 103916399583387) (lf 1080966172666970156) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827023) (lf 81370840555540) (lf 1827023) (lf 1827023)) (node (lf 1157563659344281792) (lf 990899679557025804) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 121506840682637) (lf 79167790186512) (lf 121506840682637) (lf 121506840682637)) (node (lf 581699) (lf 837768492375031860) (lf 581699) (lf 581699)) (node (lf 9224444023324234301610) (lf 1004413778987139114) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359035) (lf 8707709960891962720276) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335435) (lf 3309941) (lf 1062970465587003428) (lf 1335435)) (node (lf 33538124898317) (lf 12214255640) (lf 33538124898317) (lf 33538124898317)) (node (lf 7583948817) (lf 1117002666804346952) (lf 7583948817) (lf 7583948817)) (node (lf 1135043461982748852) (lf 909835982755938374) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 3154255887) (lf 89620667269148) (lf 990899682107162674) (lf 3154255887)) (node (lf 64325255864357) (lf 864776895999770652) (lf 64325255864357) (lf 64325255864357)) (node (lf 136354006221000) (lf 120959097626716) (lf 136354006221000) (lf 136354006221000)) (node (lf 141304224719037) (lf 76969572335628) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12282159239) (lf 13087801408) (lf 972888583340490826) (lf 12282159239)) (node (lf 33539064438813) (lf 1080973869248479276) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925351) (lf 14966882340) (lf 1925351) (lf 1925351)) (node (lf 3178773) (lf 9003074034455920082956) (lf 3178773) (lf 3178773))) (node (node (lf 221207) (lf 95667175669776) (lf 221207) (lf 221207)) (node (lf 98531217821732469624815622) (lf 113261777895476) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1135039063399416036) (lf 1004413779524010034) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3211591) (lf 945837292588253204) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617434119) (lf 3539325) (lf 129749620293670) (lf 2617434119)) (node (lf 16040452267) (lf 13422362648) (lf 16040452267) (lf 16040452267)) (node (lf 120410953375891) (lf 1117005965339246668) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528440295481) (lf 122609103339594) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1187857) (lf 109962102112300) (lf 103361072824376) (lf 1187857)) (node (lf 1499191) (lf 117658213859356) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 1004413776973873164) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007727) (lf 765688906225369100) (lf 1007727) (lf 1007727))) (node (node (lf 6107389979) (lf 13825761358) (lf 134153572876392) (lf 6107389979)) (node (lf 106115557187741) (lf 14362001452) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852564517) (lf 134155384815652) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 6936741465019331723284) (lf 3490079) (lf 3490079))) (node (node (lf 1564823) (lf 9664299024) (lf 1564823) (lf 1564823)) (node (lf 57730333745223) (lf 109963377180726) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911023) (lf 122609103093816) (lf 16040911023) (lf 16040911023)) (node (lf 3195219) (lf 93462246801444) (lf 3195219) (lf 3195219)))) (node (node (node (lf 2885787659) (lf 878307490117713936) (lf 891806189405798442) (lf 2885787659)) (node (lf 32439284424723) (lf 14630469656) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327672045589) (lf 1135039055815114828) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056315) (lf 118754235899992) (lf 2056315) (lf 2056315))) (node (node (lf 14161191059) (lf 11678277678) (lf 111057654333496) (lf 14161191059)) (node (lf 66524816023607) (lf 963869282075574316) (lf 66524816023607) (lf 66524816023607)) (node (lf 12839492372788973043788) (lf 1004396185324437524) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 2023615) (lf 909804095509299212) (lf 2023615) (lf 2023615))) (node (node (lf 85835946946058649289785356) (lf 1135024766928781398) (lf 8117540285406610391122) (lf 85835946946058649289785356)) (node (lf 516155) (lf 1116988373153185838) (lf 516155) (lf 516155)) (node (lf 13282196222757368004680) (lf 122610042732582) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391789) (lf 107762072092692) (lf 3391789) (lf 3391789))) (node (node (lf 303139) (lf 981870486713761816) (lf 303139) (lf 303139)) (node (lf 129206509461643) (lf 9150449853951027707962) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846332147) (lf 972880879981101116) (lf 16846332147) (lf 16846332147)) (node (lf 3195229) (lf 103358120001572) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 155655) (lf 3195245) (lf 13154189348) (lf 155655)) (node (lf 102816082649227) (lf 864790088797028376) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532717199) (lf 12885590080) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104933028083) (lf 120959433957468) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 81000834017453136398098442) (lf 117658683621400) (lf 8707854088174666743850) (lf 81000834017453136398098442)) (node (lf 31339638579221) (lf 7379508363183486566428) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526426882133) (lf 138552827412566) (lf 66526426882133) (lf 66526426882133)) (node (lf 114852675792889672658419772) (lf 6272559594774731063308) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 810733704834072708) (lf 1135014320695902262) (lf 909830485801779260) (lf 810733704834072708)) (node (lf 9224227824150620029098) (lf 105558217064492) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876647) (lf 1098959680724262932) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 891789699013197836) (lf 3285391) (lf 3285391))) (node (node (lf 121508719730837) (lf 79170474541072) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630403) (lf 864790089602433076) (lf 1630403) (lf 1630403)) (node (lf 68727060930605) (lf 1004421475568648234) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506491) (lf 972885281584381972) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 801734195516096550) (lf 7158066364012550996100)) (node (lf 59927477723173) (lf 864793387331960856) (lf 59927477723173) (lf 59927477723173)) (node (lf 7583899665) (lf 113263120072776) (lf 7583899665) (lf 7583899665)) (node (lf 7986667575) (lf 1004421477447696454) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154239495) (lf 13087506460) (lf 9002902918560800620594) (lf 3154239495)) (node (lf 64325524299797) (lf 900805692481929244) (lf 64325524299797) (lf 64325524299797)) (node (lf 136354006221000) (lf 122604942032908) (lf 136354006221000) (lf 136354006221000)) (node (lf 139104664527037) (lf 972854491231846412) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 31338296188949) (lf 963880284506996808) (lf 972892981387001938) (lf 31338296188949)) (node (lf 35738221977629) (lf 117653516156972) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990891) (lf 122609103093796) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 846758097832935444) (lf 3424537) (lf 3424537))) (node (node (lf 778263) (lf 810727103401459728) (lf 778263) (lf 778263)) (node (lf 113812943986823) (lf 119858847760436) (lf 113812943986823) (lf 113812943986823)) (node (lf 138554573168868) (lf 97863514972210) (lf 138554573168868) (lf 138554573168868)) (node (lf 3342663) (lf 972858890352525332) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1630343) (lf 3506559) (lf 972886377069330470) (lf 1630343)) (node (lf 1581231) (lf 119852807847960) (lf 1581231) (lf 1581231)) (node (lf 1089988771729391762) (lf 131948912214092) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66527500640313) (lf 972892974609006674) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1187983) (lf 117658683621420) (lf 111063828348984) (lf 1187983)) (node (lf 30239992635415) (lf 138548935098396) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956382669815962) (lf 1004421473555382284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138689183988937637950) (lf 7969759128750899150860) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698127515) (lf 117660831105108) (lf 8117540278809540624454) (lf 14698127515)) (node (lf 139100906021021) (lf 16107044908) (lf 139100906021021) (lf 139100906021021)) (node (lf 134156258156740) (lf 12818251814) (lf 134156258156740) (lf 134156258156740)) (node (lf 3227941) (lf 801722101290909716) (lf 3227941) (lf 3227941))) (node (node (lf 8191210140627507527822) (lf 117657408552976) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14564270279) (lf 113261912113206) (lf 14564270279) (lf 14564270279)) (node (lf 62129856946281) (lf 6980100152) (lf 62129856946281) (lf 62129856946281)) (node (lf 3359063) (lf 972870983906312228) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10403029131) (lf 963859940119330832) (lf 93465468141610) (lf 10403029131)) (node (lf 92487031319405306755432466) (lf 16912449560) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 103367511432038939215052822) (lf 119860592590926) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255135803) (lf 1062972122102333528) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161240211) (lf 98966985932852) (lf 990910671452045368) (lf 14161240211)) (node (lf 66524279119897) (lf 837769590141796396) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103053766813) (lf 846758100181942292) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067577) (lf 1062926485121597452) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127663780156267462668) (lf 1135026963804553306) (lf 1098993765584797778) (lf 85837127663780156267462668)) (node (lf 1564859) (lf 131953073193006) (lf 1564859) (lf 1564859)) (node (lf 7315742795) (lf 129755190755366) (lf 7315742795) (lf 7315742795)) (node (lf 3506479) (lf 972858889278521364) (lf 3506479) (lf 3506479))) (node (node (lf 1400995) (lf 95660598984728) (lf 1400995) (lf 1400995)) (node (lf 1053962173196812426) (lf 1116994970222952506) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880243) (lf 122608163815484) (lf 16577880243) (lf 16577880243)) (node (lf 3342685) (lf 118753161838628) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1138821) (lf 3342701) (lf 1062958370958917668) (lf 1138821)) (node (lf 837765199679471754) (lf 12080021528) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1071978770998050958) (lf 119859653066816) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104933028021) (lf 13154189407) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 86321394720901) (lf 138549404860440) (lf 972875381952938034) (lf 86321394720901)) (node (lf 64325524299827) (lf 7084369465202851627036) (lf 64325524299827) (lf 64325524299827)) (node (lf 66526426882073) (lf 136355548954736) (lf 66526426882073) (lf 66526426882073)) (node (lf 114852675792886373586534460) (lf 882786900220477452) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 810733704834072708) (lf 12483584058) (lf 9002983988851651575868) (lf 810733704834072708)) (node (lf 1548349) (lf 1080969471201902636) (lf 1548349) (lf 1548349)) (node (lf 942147) (lf 105015306240036) (lf 942147) (lf 942147)) (node (lf 3244301) (lf 945832894541742092) (lf 3244301) (lf 3244301))) (node (node (lf 8117414157133615939732) (lf 7084252365015470014480) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125357748953282) (lf 9150449850652492824628) (lf 125357748953282) (lf 125357748953282)) (node (lf 110016824881924623630630956) (lf 1062972119015325738) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3375425) (lf 1098986071150985236) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483200005) (lf 3539321) (lf 97860293378086) (lf 2483200005)) (node (lf 11068532865973856059404) (lf 900825483422728216) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1513271052682723344) (lf 117661166649416) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 16712130743) (lf 1062958370959122502) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956871) (lf 1135014318951071772) (lf 8707836078174203740210) (lf 9731956871)) (node (lf 103915996995733) (lf 85767544733724) (lf 103915996995733) (lf 103915996995733)) (node (lf 104576584825608357357961242) (lf 1004396184787566604) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513900345131196) (lf 1098955282677268492) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 84628054252200188107210772) (lf 622627) (lf 1098993770953605202) (lf 84628054252200188107210772)) (node (lf 68723839311901) (lf 136347495530540) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990819) (lf 122610042732580) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 990873288056274964) (lf 3391773) (lf 3391773))) (node (node (lf 1319055) (lf 100065222246416) (lf 1319055) (lf 1319055)) (node (lf 8486466157489772093634) (lf 102266795671606) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449731119) (lf 1098983324385181746) (lf 7449731119) (lf 7449731119)) (node (lf 3293515) (lf 8707854076080038838292) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13490069639) (lf 89619861536784) (lf 134148204068902) (lf 13490069639)) (node (lf 16174669969) (lf 113255335444504) (lf 16174669969) (lf 16174669969)) (node (lf 64327403610195) (lf 14362001484) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905775554777) (lf 115455701016658) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1204243) (lf 1597484) (lf 13154189368) (lf 1204243)) (node (lf 104465887019158) (lf 864786790262095916) (lf 104465887019158) (lf 104465887019158)) (node (lf 51133398294557) (lf 76972794044428) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105567) (lf 9002776796880513089548) (lf 2105567) (lf 2105567))) (node (node (lf 14698111115) (lf 1597524) (lf 9003074066341757288518) (lf 14698111115)) (node (lf 139100905971869) (lf 1135039055815114796) (lf 139100905971869) (lf 139100905971869)) (node (lf 6912794663) (lf 13154115622) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 7453286327881157722132) (lf 3162407) (lf 3162407))) (node (node (lf 2214797329) (lf 138548129792016) (lf 2214797329) (lf 2214797329)) (node (lf 50033081294923) (lf 119858981978166) (lf 50033081294923) (lf 50033081294923)) (node (lf 17248952557) (lf 134148203995192) (lf 17248952557) (lf 17248952557)) (node (lf 3227993) (lf 1098971775351734308) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13624270987) (lf 1080953530431176720) (lf 7969840210036866383914) (lf 13624270987)) (node (lf 102816485367955) (lf 819740897712635932) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804250415303) (lf 14362001492) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980598971) (lf 122610311299164) (lf 16980598971) (lf 16980598971))) (node (node (lf 29138736029715) (lf 13087703092) (lf 1062970465587003448) (lf 29138736029715)) (node (lf 33539064487979) (lf 12214255660) (lf 33539064487979) (lf 33539064487979)) (node (lf 138553297944732) (lf 122608701046804) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034753) (lf 8117414146134136815628) (lf 8658034753) (lf 8658034753))) (node (node (lf 121506572230805) (lf 16644333688) (lf 9003002018643323879512) (lf 121506572230805)) (node (lf 11806208975238779568160) (lf 7084369478396991160372) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16846266603) (lf 134155384815654) (lf 16846266603) (lf 16846266603)) (node (lf 3277107) (lf 1098959680723943444) (lf 3277107) (lf 3277107))) (node (node (lf 10773348927599370608674) (lf 105557411594264) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 5167996941) (lf 119859250413626) (lf 5167996941) (lf 5167996941)) (node (lf 2007157) (lf 108864806051910) (lf 2007157) (lf 2007157)) (node (lf 3195235) (lf 134148203675684) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1098993765584617508) (lf 1138823)) (node (lf 8633913991695749628042) (lf 864791188308672536) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583948877) (lf 9150666030031676768320) (lf 7583948877) (lf 7583948877)) (node (lf 9298276040563618513076) (lf 129757338959980) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 85771571798154) (lf 819744752848519196) (lf 882808893003497522) (lf 85771571798154)) (node (lf 33538930286629) (lf 102265050841116) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526426767385) (lf 105015306608690) (lf 66526426767385) (lf 66526426767385)) (node (lf 139105067180253) (lf 8707529812508821061644) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5838675991) (lf 1135009371618508858) (lf 9003074060844199149628) (lf 5838675991)) (node (lf 68723839311931) (lf 109956800512044) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925349) (lf 103360468844580) (lf 1925349) (lf 1925349)) (node (lf 3408145) (lf 9002983962463372509196) (lf 3408145) (lf 3408145))) (node (node (lf 270363) (lf 810727101253910544) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 8855337974269622157364) (lf 1630279) (lf 1630279)) (node (lf 110016824881924623227781164) (lf 1004406082942500914) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3506497) (lf 9002902902068126203924) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 13153796134) (lf 10000375941)) (node (lf 61026049810471) (lf 1080969471201902616) (lf 61026049810471) (lf 61026049810471)) (node (lf 102157552558725185994768402) (lf 136352864600136) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781943) (lf 1004421477716131914) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222791) (lf 100066497314860) (lf 9003074055346641010738) (lf 11745222791)) (node (lf 103366241173652) (lf 1116978477548535836) (lf 103366241173652) (lf 103366241173652)) (node (lf 138003542139083) (lf 107764958461964) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872510601273245884) (lf 972854491231862796) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1269787) (lf 131952334995532) (lf 1098997069488488536) (lf 1269787)) (node (lf 68723570745373) (lf 117653516222508) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852597349) (lf 14966128676) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 107762071945236) (lf 3522845) (lf 3522845))) (node (node (lf 1269903) (lf 105562780467216) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 105565330604086) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194287) (lf 13154902072) (lf 16175194287) (lf 16175194287)) (node (lf 3260753) (lf 13153648676) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1646725) (lf 878300893047848976) (lf 8707664936990316838954) (lf 1646725)) (node (lf 16174817425) (lf 688152) (lf 16174817425) (lf 16174817425)) (node (lf 64327135158293) (lf 16107044940) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058410315284696) (lf 1098993765584724050) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 5570453523) (lf 138549404860460) (lf 108858631045176) (lf 5570453523)) (node (lf 35737953558581) (lf 864790088797028396) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718556749) (lf 1098955282677751820) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056415) (lf 9002812825677532119052) (lf 2056415) (lf 2056415))) (node (node (lf 33537050976269) (lf 138551552344148) (lf 990902975675990090) (lf 33537050976269)) (node (lf 1135011022429913244) (lf 105564793733166) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 66528037642313) (lf 122609103093798) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162411) (lf 801722104512135188) (lf 3162411) (lf 3162411))) (node (node (lf 12953329821) (lf 864776894657298456) (lf 12953329821) (lf 12953329821)) (node (lf 99740291233316286277107722) (lf 9150666024534118629430) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7852679219) (lf 1004411581171810364) (lf 7852679219) (lf 7852679219)) (node (lf 3391835) (lf 972875381952888868) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7453250302387237781643) (lf 89620666875928) (lf 990899681570291754) (lf 7453250302387237781643)) (node (lf 6863008549520194945170) (lf 85767544471580) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804116066455) (lf 1135026961187029076) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250171) (lf 1099000919389798492) (lf 16846250171) (lf 16846250171))) (node (node (lf 46732801155093) (lf 1135014320561684532) (lf 909834889485434940) (lf 46732801155093)) (node (lf 94905178124558541550600218) (lf 900822184887795756) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 972858889748545556) (lf 778327) (lf 778327)) (node (lf 17249050817) (lf 891820487754694668) (lf 17249050817) (lf 17249050817))) (node (node (lf 88521223348365) (lf 1117024659922944112) (lf 1098999263142936668) (lf 88521223348365)) (node (lf 11806492703664705568800) (lf 100067638165556) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943787) (lf 107764958707754) (lf 16040943787) (lf 16040943787)) (node (lf 3408183) (lf 7748479269057321205780) (lf 3408183) (lf 3408183))) (node (node (lf 30239724199943) (lf 5637505048) (lf 30239724199943) (lf 30239724199943)) (node (lf 7315628109) (lf 9298276008120105762874) (lf 7315628109) (lf 7315628109)) (node (lf 68727597867061) (lf 111063828521034) (lf 68727597867061) (lf 68727597867061)) (node (lf 3342691) (lf 103361072824356) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 286725) (lf 3309929) (lf 115461874925604) (lf 286725)) (node (lf 32438747504683) (lf 900815587817930776) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214727) (lf 12885524544) (lf 5302214727) (lf 5302214727)) (node (lf 112434676557187077582389300) (lf 118760410701912) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 42334217805837) (lf 109964249595928) (lf 909820590197129258) (lf 42334217805837)) (node (lf 1482805) (lf 95667980976156) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 119861129461846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366077) (lf 1099008059235991647) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 83418980840616371454885892) (lf 13087719478) (lf 1062957276816310332) (lf 83418980840616371454885892)) (node (lf 138001394393259) (lf 1116994970222805036) (lf 138001394393259) (lf 138001394393259)) (node (lf 843877) (lf 122605479460884) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 107761535614988) (lf 3162371) (lf 3162371))) (node (node (lf 121508719763613) (lf 810727101253746704) (lf 121508719763613) (lf 121508719763613)) (node (lf 614467) (lf 102266661453876) (lf 614467) (lf 614467)) (node (lf 1941613) (lf 1004418177033715754) (lf 1941613) (lf 1941613)) (node (lf 3391803) (lf 9002857866071852417044) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3252619) (lf 129749620686884) (lf 1597579)) (node (lf 59927477723179) (lf 1080963973643681816) (lf 59927477723179) (lf 59927477723179)) (node (lf 7583932489) (lf 927851480038883400) (lf 7583932489) (lf 7583932489)) (node (lf 2023543) (lf 1004413780866187334) (lf 2023543) (lf 2023543))) (node (node (lf 5301739535) (lf 89620667334684) (lf 107764085751858) (lf 5301739535)) (node (lf 64325255864341) (lf 105563585773596) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564376776) (lf 666609717040283660) (lf 14564376776) (lf 14564376776)) (node (lf 141304224653533) (lf 846753699786424332) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14429642887) (lf 1080971125838446656) (lf 990902981850005578) (lf 14429642887)) (node (lf 68723570860077) (lf 1117002666804314156) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990887) (lf 108858027065380) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 765693303332306964) (lf 3277077) (lf 3277077))) (node (node (lf 221199) (lf 7084360451406527102992) (lf 221199) (lf 221199)) (node (lf 98531217821735768159698950) (lf 12080283700) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957302051044) (lf 1004418177570586674) (lf 131957302051044) (lf 131957302051044)) (node (lf 3227975) (lf 8707809040083765051412) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 107764756480038) (lf 4765048839)) (node (lf 16040452239) (lf 1080973869248479256) (lf 16040452239) (lf 16040452239)) (node (lf 133605361344659) (lf 117653516222540) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528306077785) (lf 1062972121162809418) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1224996691971784716) (lf 10939367468) (lf 1062952873400696888) (lf 1224996691971784716)) (node (lf 31339772796967) (lf 119857237147676) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 1004418175020449804) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007711) (lf 6936741460621285212172) (lf 1007711) (lf 1007711))) (node (node (lf 10537361555) (lf 13826023502) (lf 1099008064604766316) (lf 10537361555)) (node (lf 139101174472891) (lf 1117010363385823276) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443613413) (lf 105014769303590) (lf 16443613413) (lf 16443613413)) (node (lf 3522847) (lf 882798995385434132) (lf 3522847) (lf 3522847))) (node (node (lf 1826967) (lf 1116971880478769168) (lf 1826967) (lf 1826967)) (node (lf 7047159881) (lf 9150485880549023481910) (lf 7047159881) (lf 7047159881)) (node (lf 16040714415) (lf 118760074313784) (lf 16040714415) (lf 16040714415)) (node (lf 3227987) (lf 846770192460890148) (lf 3227987) (lf 3227987)))) (node (node (node (lf 5033271307) (lf 89619861962768) (lf 909820588183715882) (lf 5033271307)) (node (lf 92484965266054652776169490) (lf 1135026961187029016) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1761367) (lf 963883575726997582) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 122610042863704) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013723795) (lf 13087653934) (lf 1062960569982206008) (lf 12013723795)) (node (lf 66524279136281) (lf 981883680853491756) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839352759550854397980) (lf 1004400583371014164) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 1958111) (lf 972854491232010252) (lf 1958111) (lf 1958111))) (node (node (lf 85837127537679366701088780) (lf 14631067738) (lf 972892975212986450) (lf 85837127537679366701088780)) (node (lf 516151) (lf 113261375242286) (lf 516151) (lf 516151)) (node (lf 13282196226605860044872) (lf 120959097602086) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3457325) (lf 891794094777892884) (lf 3457325) (lf 3457325))) (node (node (lf 319523) (lf 10469212184) (lf 319523) (lf 319523)) (node (lf 1053962173398212802) (lf 9298023806540972556346) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16443662547) (lf 990895278490615868) (lf 16443662547) (lf 16443662547)) (node (lf 3244381) (lf 13153796132) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 155659) (lf 3244397) (lf 129755526299684) (lf 155659)) (node (lf 129205167055019) (lf 900818886352863256) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405532684431) (lf 1116998268757901376) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905641320629) (lf 120959433171036) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 81000834017453136196747268) (lf 117660831105048) (lf 1062942977796407338) (lf 81000834017453136196747268)) (node (lf 64325255864371) (lf 810733700471226396) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106603545) (lf 131956025983066) (lf 48934106603545) (lf 48934106603545)) (node (lf 114852675792889672658288700) (lf 6567707499954620760076) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85771907383428) (lf 864793393975787578) (lf 8117540273311982485564) (lf 85771907383428)) (node (lf 9224227824150620029082) (lf 927847081589604396) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942183) (lf 1099000914557960212) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 8707754992490189996044) (lf 3293443) (lf 3293443))) (node (node (lf 121508719730829) (lf 9663873040) (lf 121508719730829) (lf 121508719730829)) (node (lf 1663171) (lf 864790090139303988) (lf 1663171) (lf 1663171)) (node (lf 62129722466349) (lf 1004423674591936554) (lf 62129722466349) (lf 62129722466349)) (node (lf 3522875) (lf 990899680093896724) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 3449251) (lf 93462246801446) (lf 1089541)) (node (lf 59926403915789) (lf 981886979388424216) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513271052682756168) (lf 8855365006862502707272) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 16712130803) (lf 1004423676470984774) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301723143) (lf 1080953531236483100) (lf 9002920932959310135346) (lf 5301723143)) (node (lf 64324987297813) (lf 900805693018800156) (lf 64324987297813) (lf 64324987297813)) (node (lf 16644776136) (lf 105012756004876) (lf 16644776136) (lf 16644776136)) (node (lf 139104664395965) (lf 990868890009763852) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 48932092846101) (lf 13423108168) (lf 990907379896516690) (lf 48932092846101)) (node (lf 68723839311925) (lf 119852807847980) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925315) (lf 122609640030244) (lf 1925315) (lf 1925315)) (node (lf 3473689) (lf 107762071928852) (lf 3473689) (lf 3473689))) (node (node (lf 86441664369572614215221262) (lf 98965710602256) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023060679) (lf 131953475846196) (lf 127008023060679) (lf 127008023060679)) (node (lf 1957999) (lf 122607492726834) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 8707836061681529323540) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355835527) (lf 3539327) (lf 1098987168514752550) (lf 13355835527)) (node (lf 1433745) (lf 622616) (lf 1433745) (lf 1433745)) (node (lf 1089990970752647314) (lf 136347495596108) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 113643749955258445950943288) (lf 1004421478253002834) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1187981) (lf 119857706909740) (lf 115461874925624) (lf 1187981)) (node (lf 93696104730989123407855638) (lf 9150666010240467468316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 990868890211549196) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 8117333081340843999244) (lf 2105595) (lf 2105595))) (node (node (lf 12550627475) (lf 119857706909780) (lf 972886378143219782) (lf 12550627475)) (node (lf 106115557138589) (lf 16643981356) (lf 106115557138589) (lf 106115557138589)) (node (lf 7449944167) (lf 14965735462) (lf 7449944167) (lf 7449944167)) (node (lf 3260709) (lf 6936777493816350752788) (lf 3260709) (lf 3260709))) (node (node (lf 2214830105) (lf 119856431841296) (lf 2214830105) (lf 2214830105)) (node (lf 14564270277) (lf 12214501430) (lf 14564270277) (lf 14564270277)) (node (lf 7584194665) (lf 14966128696) (lf 7584194665) (lf 7584194665)) (node (lf 3408215) (lf 990885382684229668) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11476770955) (lf 981891930814890000) (lf 1062942977796014122) (lf 11476770955)) (node (lf 102816619602099) (lf 1117024657037197336) (lf 102816619602099) (lf 102816619602099)) (node (lf 119311441748167) (lf 131955220676686) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599027) (lf 1098997064119607384) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161436819) (lf 963877534721294388) (lf 118754235842616) (lf 14161436819)) (node (lf 66524816023577) (lf 864791188308672556) (lf 66524816023577) (lf 66524816023577)) (node (lf 16913244378) (lf 1004406080929234964) (lf 16913244378) (lf 16913244378)) (node (lf 8658067569) (lf 1098955282677432332) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663781805736230924) (lf 1135026965952036954) (lf 9003074072938827055186) (lf 85837127663781805736230924)) (node (lf 1564855) (lf 136351119769646) (lf 1564855) (lf 1564855)) (node (lf 7315742763) (lf 129749620613158) (lf 7315742763) (lf 7315742763)) (node (lf 3162419) (lf 990873288056438804) (lf 3162419) (lf 3162419))) (node (node (lf 1466531) (lf 98959536521240) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 113262180548666) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315731) (lf 1062952873400983612) (lf 16846315731) (lf 16846315731)) (node (lf 3318163) (lf 120952453529636) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 990902974870536228) (lf 1204357)) (node (lf 1053944579064422562) (lf 1080962874132037656) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071978770998018190) (lf 131954281152576) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136905641205941) (lf 14966882408) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 702640716170477700) (lf 89620667007004) (lf 97863514652722) (lf 702640716170477700)) (node (lf 29140480991253) (lf 100066027552796) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426865737) (lf 138554572243056) (lf 66526426865737) (lf 66526426865737)) (node (lf 139105067245805) (lf 7748299120674179547148) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 98966516703364) (lf 13087752250) (lf 8707854098070271393852) (lf 98966516703364)) (node (lf 35738222026805) (lf 1116998268757737516) (lf 35738222026805) (lf 35738222026805)) (node (lf 942115) (lf 122607492284452) (lf 942115) (lf 942115)) (node (lf 3293453) (lf 8117540246923703418892) (lf 3293453) (lf 3293453))) (node (node (lf 8117414157133615939724) (lf 702640711807500304) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 109964384813188) (lf 9298023803242437673012) (lf 109964384813188) (lf 109964384813188)) (node (lf 110016382146554406048989228) (lf 1098971775352168490) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3408193) (lf 7748524305053594992660) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1155205) (lf 3187075) (lf 107764085309478) (lf 1155205)) (node (lf 11068532865973856010252) (lf 105558217064472) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1728595) (lf 119860189937736) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 1098987168514957382) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892722831) (lf 98966985670700) (lf 9002983983354093436978) (lf 13892722831)) (node (lf 134702859460787) (lf 981870486714155036) (lf 134702859460787) (lf 134702859460787)) (node (lf 104576584825608357357895706) (lf 860285394758287372) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345000124) (lf 765688905285812236) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10330573028832560988180) (lf 1335372) (lf 990910678431400024) (lf 10330573028832560988180)) (node (lf 33538661785629) (lf 138546787221548) (lf 33538661785629) (lf 33538661785629)) (node (lf 8929278100447367282850) (lf 120952655151140) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440925) (lf 81370840072212) (lf 3440925) (lf 3440925))) (node (node (lf 1564833) (lf 9150404794865009737744) (lf 1564833) (lf 1564833)) (node (lf 7896134315035445444742) (lf 7379562420672666271798) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194347) (lf 1099000916571226162) (lf 16175194347) (lf 16175194347)) (node (lf 3178833) (lf 1098959680724336660) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1646727) (lf 734172510832263184) (lf 1099008059235991590) (lf 1646727)) (node (lf 1581201) (lf 13825064984) (lf 1581201) (lf 1581201)) (node (lf 48933972369429) (lf 1080981565829988428) (lf 48933972369429) (lf 48933972369429)) (node (lf 141303956283609) (lf 122609640210514) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3422724115) (lf 131952334995500) (lf 129755526299704) (lf 3422724115)) (node (lf 135252682399922) (lf 11677319212) (lf 135252682399922) (lf 135252682399922)) (node (lf 68725718605901) (lf 122604942589964) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105535) (lf 801717703244398604) (lf 2105535) (lf 2105535))) (node (node (lf 14698373275) (lf 131954482479188) (lf 972888577166475338) (lf 14698373275)) (node (lf 864795044787683484) (lf 98967723868206) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 16040911047) (lf 14966882342) (lf 16040911047) (lf 16040911047)) (node (lf 3211559) (lf 7748434233061047418900) (lf 3211559) (lf 3211559))) (node (node (lf 4362346521) (lf 85764859985944) (lf 4362346521) (lf 4362346521)) (node (lf 99740291233317385855918146) (lf 131953610063926) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 140753663541484) (lf 107764958855228) (lf 140753663541484) (lf 140753663541484)) (node (lf 3277145) (lf 97860293378084) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11476885643) (lf 1116982327450206224) (lf 8117414162626811232298) (lf 11476885643)) (node (lf 133603213615283) (lf 864776894657429532) (lf 133603213615283) (lf 133603213615283)) (node (lf 119311441649815) (lf 1080981565829988436) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846315739) (lf 1062970465587028060) (lf 16846315739) (lf 16846315739))) (node (node (lf 29139004497941) (lf 1080962877555081268) (lf 129749620686904) (lf 29139004497941)) (node (lf 32439015923739) (lf 1116992771199516716) (lf 32439015923739) (lf 32439015923739)) (node (lf 16913244316) (lf 1004411578487455764) (lf 16913244316) (lf 16913244316)) (node (lf 8657969217) (lf 846753702739410956) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914386186381) (lf 16644595832) (lf 1062968266563846232) (lf 103914386186381)) (node (lf 11806492703664705601592) (lf 7379517383576880857140) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906726091) (lf 801734198536060970) (lf 15906726091) (lf 15906726091)) (node (lf 3375413) (lf 882808890990231572) (lf 3375413) (lf 3375413))) (node (node (lf 10773348923200854310916) (lf 109955994976280) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 59929625469003) (lf 131953878499386) (lf 59929625469003) (lf 59929625469003)) (node (lf 66528306159701) (lf 108864805265478) (lf 66528306159701) (lf 66528306159701)) (node (lf 3228003) (lf 107764756480036) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1204359) (lf 3539313) (lf 118754235842596) (lf 1204359)) (node (lf 33538124898341) (lf 900819985864507416) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302231057) (lf 9298276011418640646208) (lf 5302231057) (lf 5302231057)) (node (lf 1135043461982863540) (lf 134153573490804) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 85771370446980) (lf 878301993364799516) (lf 7969840214434912895026) (lf 85771370446980)) (node (lf 33538930286613) (lf 8855274910680699322396) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691900403601495457864) (lf 12818571320) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 139105067180221) (lf 76968364376076) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 5838921751) (lf 927848738507571264) (lf 972886384317235270) (lf 5838921751)) (node (lf 33539064504365) (lf 963880277192015916) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990885) (lf 122608163455012) (lf 1990885) (lf 1990885)) (node (lf 3440913) (lf 990868890815528972) (lf 3440913) (lf 3440913))) (node (node (lf 270359) (lf 79169937834000) (lf 270359) (lf 270359)) (node (lf 98531217821735768226848834) (lf 9298059832039456702516) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139104396091627) (lf 107764958773298) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522881) (lf 909808495569223700) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 108856349229094) (lf 13221601413)) (node (lf 11142328850567594852366) (lf 1116998268757737496) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438002440724053245970) (lf 138551887888456) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577650871) (lf 990902975072010314) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706439) (lf 100060054863916) (lf 107764756480056) (lf 13892706439)) (node (lf 134153036538034) (lf 113260167282716) (lf 134153036538034) (lf 134153036538034)) (node (lf 121510733373595) (lf 107761535541260) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056891) (lf 76972793577484) (lf 1056891) (lf 1056891))) (node (node (lf 3959660571) (lf 138549404860492) (lf 1062970471492714588) (lf 3959660571)) (node (lf 95509714816837451367415836) (lf 688172) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7047258149) (lf 129749620613156) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 1098959680723795988) (lf 3359007) (lf 3359007))) (node (node (lf 1564827) (lf 9150449830861283524624) (lf 1564827) (lf 1564827)) (node (lf 1646665) (lf 8855301946572114755638) (lf 1646665) (lf 1646665)) (node (lf 16040943823) (lf 13154115640) (lf 16040943823) (lf 16040943823)) (node (lf 3293521) (lf 118753161691172) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1646737) (lf 819744752043212816) (lf 9002812842170206535722) (lf 1646737)) (node (lf 131954281660560) (lf 136347495596056) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327672078421) (lf 16643981388) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905708437720) (lf 1099000918718709842) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10134659219) (lf 138551552344108) (lf 1062958370958917688) (lf 10134659219)) (node (lf 31339772813337) (lf 900818886352863276) (lf 31339772813337) (lf 31339772813337)) (node (lf 51132995575837) (lf 122605478903828) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056383) (lf 846753699786588172) (lf 2056383) (lf 2056383))) (node (node (lf 51129237020685) (lf 981902379597906006) (lf 1062960569982451786) (lf 51129237020685)) (node (lf 1135012671898681500) (lf 9150449847353957941294) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 108807751488355205487820872) (lf 115461539381286) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3244331) (lf 8707664924895688933396) (lf 3244331) (lf 3244331))) (node (node (lf 12953329809) (lf 900805692213133336) (lf 12953329809) (lf 12953329809)) (node (lf 99740291233317385788735498) (lf 7379562422871689527354) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986896947) (lf 909830485197799484) (lf 7986896947) (lf 7986896947)) (node (lf 3490139) (lf 990889780730806308) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1155085) (lf 10939105304) (lf 107763548880938) (lf 1155085)) (node (lf 8929061901273753084066) (lf 10469343260) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798002144061571270) (lf 16107044948) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846119099) (lf 129749620686943) (lf 16846119099) (lf 16846119099))) (node (node (lf 46732801187861) (lf 837769597188259894) (lf 945863686504464444) (lf 46732801187861)) (node (lf 103916399648939) (lf 102259682132012) (lf 103916399648939) (lf 103916399648939)) (node (lf 778319) (lf 1004421474092253204) (lf 778319) (lf 778319)) (node (lf 17249018097) (lf 909834886264209420) (lf 17249018097) (lf 17249018097))) (node (node (lf 103914654638229) (lf 1135039058432458864) (lf 1099008059235991656) (lf 103914654638229)) (node (lf 12953559201) (lf 8855256909476329340980) (lf 12953559201) (lf 12953559201)) (node (lf 16846250187) (lf 107763548807210) (lf 16846250187) (lf 16846250187)) (node (lf 3424567) (lf 7969840197942238478356) (lf 3424567) (lf 3424567))) (node (node (lf 56628540203047) (lf 360472) (lf 56628540203047) (lf 56628540203047)) (node (lf 6241755149) (lf 109964048269376) (lf 6241755149) (lf 6241755149)) (node (lf 66528306045013) (lf 122609104093258) (lf 66528306045013) (lf 66528306045013)) (node (lf 3178857) (lf 1062952873400696868) (lf 3178857) (lf 3178857)))))))
set_option maxRecDepth 524288 in
private def p31922 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x187a909c51d0a3e1a02908c0ff02d1483e37e86b8a41b16cc1b480a5047d482e3788378a413028437c86eaa40f0e34282850307791dbe41b876ea40b48142c6858f18c14816598858b16a1480e29b860d0b4547f60778450859f0d9c16751ef80e20fa28f3c14d02920fa28f2c5030b5a00b40a381cca3b71e543b4c8490ed11cd641f8734814319c43378536813b027400a80a0a35701c41f550ef8ce613b435c44158a0a030420a50eb80e20fb286dc03d239a00b2820c66d028a0bea3e4c5b70dd51d76280836d0cfe1baa3aac5f301de0a020cdc5e30a6e18c43104199833206c40cd470d8a7e07e21d2c555008e0e92385c2ab045a07ea064c0c921dd1c2601e81890219198e33a86ea8cbf198c368865e8a2f062c04f4515818a026a0fbc80f0e9903268ed90f30a46148428f851b1b8e032400e802300c607dc28785110a2e176c2ee90eb212a43442a48fed21e2479c28a90e300f601c48348ee7006647bc3a487090eaa1d7410582f320820a141628203008e436c1e583bb08f611e416d4515819243442a490f11fda479c8ed90f303ee176c87585150a22018c01185390a42147c22784b107e6173c1ee91ab0b2d0e5e0c780a083ef07dc878854921a107de7f685870192476c29c81e523ce15340fb83870ada0e5c1e590db07e6173c2a885970a32202c41b87f2872f15b41f991e483ef438c82080c900e23b9c019807b20d215bc2c391db0a9a479c0f280150a7214842a9918f0e921c243f98519070a0e5a064d1db21e614e429185210a3a1c2c7f681e523fa43442a4803b21e200b40648f6d006a480c820855303ee1d243a787090e1a1fcc3e483870ada14623e4c7c921c5480e2ed85dd21d603bc84a47c98f920fb2064d0410a3a476c879870b1fda47f4291852121a200ec01680e3212a03540f285dd0a72152487880c90e921c243b7826d05e6480c834821d04721d542a98201008e0e5e86d83cb072d480e7f681e523b643cc38585230a4247f4868803b005a038c84a85dd0a72152487880c90e921c2407290eb0fe60e242b785190aa64102064c1e51b8e37249008ee703ea08b406490c0a4030794019822f03f547fe0c684f4a3fb148c29082af05323db484a803901c600b28fdc03723f147de0f282ab043e07ea8f9c56f0452165a064d1cf0312473406480968e1747dc7f680331dce1c2c8f990c08e1741040f391db21e614e47f682ab21a21524878870b045a07d2407c827101d47de8fb904103ee43428f9c04b0092004c6e38dc923e5473e0c191cea3e7033c04b818302ee07320fbc1e723b643cc29c85230a3a15247f690f103ee07e4111822d053247cc83451f79fda007c021804d21b643442a490f10e921c243f9875d0eaa41040f38551070a004c8ed90f30a72148c28f8203058a47dc834856f044614642ee9095050a0bcc10580651dce47e6067809aa3ef013486d855120821d2438487550086079c10082390a46147410c470b809a436c29c83c30e1547d6343860a90030564087470b8e961c2c400804d21b615442e78562a3e7086c86082ff212947c63a8918ea3b7152c86847c98f92119422e90ed097243aa3e4c7c91046476c305868521d947be29c918ea3db18fc09482d8a3d71d248c751e98b9e165a8f2c54921e23fb48f390ef0a72146c03183870b9e47942cb91ab07b5479e111822f20d201bc77351e5804e007420284070772436a3d7c7af106e1d228f1c18b021d478622e80d9020d477e2a282af03f5477631f81290905476e25884b921d60e242ed80d908811c9e3a788170e4d475e09c865310671cc43f88832822f19cc2644111822e005c088459d80de025a004c3f3001116661c791d68a1316742848598a3b3473408651d78b0601ec1f551d58cfa0c328e9c50d0ac547460868023239a473e0688096a39b038406f81cca39711f432051bf8aa6001c2b291bf0ea910562e38414a39314142e38418a363089c7e746bd87160e5a35dc6bb0d9e1af28d0c1ef05724682004c009000646c23adc50508291c4e389875aa38f1d643d5c7ef0f55471641b87aea3870e2c1cd47a38e121e8a003c0070002154c10051c18f4646fe41b87fea3530e2c8d451bd906e1d728ddc7a50f6146e638687c8a36f002400091b58aa20e8a8d9c70b10011dd638687748f4b1c2c3d251b18ada0f6a8d7c7b3104e1f1a1ccc38b07311d863888760a35b166c8d5c7af106e202a3abc8390ead46a62a5839a8f6b038c08a47118e221ed23b9c8370ea91d7e3b988270ebd469e2a98564a34b039408a4721903a1c822d6c123024e00b22d4c5ad0a3a16a25e0c125024200b251fc673029a13221bdc36306f528a602980590059189604080c68c3f189428f861e943b28a451f82ed05c2287251fca2917820b7c51f4a2985d60b741748a28a347468c19583171605468e5f1831f1625468607185e90501467e0d981bb032d467686983f92199466e0a4814d07d9466686683fb21ad465e0ba8181039946560da81bd032d46461e39104a31f07940fb518da31e46348c89001051642828c7d18f05420a2414e8fe2a3271b5c367814b061d464614782a51fb146368c6918fa31e0a541558fd6a31f3fd4148909aa31b3f9484982992191462e2108c40a31310a420d89c8a30f109c20e8c2ca30b00fc1cd5183807a04528c0c05d0059) (ReplayFast.packedGroup 6 0xc4294ac6d909054a4e09f831b02d5499619a9264a52315e410b528f8a960e62946c6f125170dec348928990461e5a943c20705f94a168d9880ca50700fc35e52818cda0f5425b527f86f21cc409c527d97820b6a93dc67f099949e627b84caa4ef18b408f846ca4eb00f404c427b8cf2053c13d83128fb71f6c39952738e6a1d0239ec73d108949c6766822f211549be13c82d4a4db0eac29b45bd8b7a175a935c549072949a690b837aa4cf047409c52658de20dea931c14d099549860fb859aa3bf20643b4878523be08fa92fc1570cfe132a92ec3a9082548f607c8168a45f074c90dc6f706f5485e391879c846f0dec11b87670f35482e038809ea40719cc26551f78d7e0dea40fc79f103d1cc6398879ca3bf069c17e51d18fa211aa8e7c073236b01ec3ad4b078092012c0e647fb835e1fea427c5bb082d21362dd85d690970ea4242484981de17cc14142338eca08ca423c013003e045241fc1ef245d20f601e91d09073151c9014837a4922c1a312c1d10c4912d627d84b4905f0dc491e482787f6486a3e4c6710f910e6e1c7839a903b0d8c90547f183ca485a3f7c38523691f7e01a91de8f4315148fb470d83ca1c321efc037239d099e0f5826683e707940f9437d86c60df211fc369047d0e7e1c383de86cf0e141cf42d186ce0b42101c1e7040508060f3820084830da412043db870e0f6a17cc36505f107e60f281f883eb07940fa41fb83ca07ea136c1eb04d909a60f5826886f30d8c1bc437786c60dda1bac36306e910fe1c4843e87430e141d043a3870a0e8a1d3c385074d10ee1c4843a88870e24221443d871210f225bc4fb096d1d0e3d087428f3f1e843cf478f8f421e3a3c0c7a10f0106be3f881ae8e771fc439d47938fe21f7a391c7f10e451cc63f887308ea71e4c3a947198f261c62008c7ef00211fae3f787ea8fb31fbc3ec47bf8fde1efa38bc7ef0e2d206e40e881a8ecf20743b347d1905e1f42411c83f10791f7641f87dc8f0f20fc3c34779907e1de23b2c83f0ec91fe642487f88e1f212438747db90921f6a3e6c8490f991e1642487848ef721243bd4817902e208a3f4c8170fd11f5e40b87d68f23205c3c84783902e1e0a3f3c8270fcd1eee41387ba8f67209c3d94715904e1c523dcc8390f711fce41b87f28e0f20dc38347c3906e1f0a366c84f0d991ff642586cc8ff7213436647f9908e1b3228cc7f90a311fde3fb85188feb1fd428c47f38fe614623a3c7fd0a311d163fd8518835f1d140d747438e8e06ba39fc743035d1c3e39f81ae80231c3c00847078e0e0042385c1e50a821c2a92dc04123850bee1b282fa85fb0d9417e446b89fa11aa236c4fd08d9462e213918a87b30e1c1ec43dd870e0f721ebc38707ad11061c48440a4a707b4929525187164942926c501249948fe1b6923e822f140408b522586d648928c2c38b2309489e1b69226a46b0e4491a52198ae248628f3c38f23cd47be1c791eea3fb17cc8fe50eb871e43aa900c543240141061b29040a3570e3c8d543a5870a0e928eac36d23a928fe2768a3e84970dc412544198a0a106210ac1ed042908660f68218842f07b410b5259871e4612262c50109890e561c5839487df0e3c1f743e9871e0fa21f3c38f07cd104e28284128823141420844178a0a105a16bc36f05ad0b6e1b782da88930e44224431386da0c4a186c36d06190c2e1b6830a843707b410d427d83de09f2140c1ef050111461c8845088970e4422543bb871a0eea243c503090d121628184848907140c24142d586de0b5216cc36f05b10a160f7828484ff07bc13f428383de0a0a10ec1ed04390ef61c683bc87730e341dc43b5871a0ed21dbc38d076d0fae1c783ea87db0e3c1f6444f8722113a23fc50308fd1206281848087070dac1c144cd8a021332264c5010991131e28084c689971404265519b871e466a916c3912459487e0f6921ea3bb140c8ee475583de1d528f6c36f23d9495e02091a8a48b0634088472d905e1cb23a0c741035d412e922904a8eff20bc3bf525582960642929c24300e60862412c729104949462a4839aa49f167c2d08536a49b055408b524b83de19d43378284817b02f405c802ca493492422a84631f154926896845d1f19491e33984ed0d6d11361c8844ca48b41242318f3ca487074c18d813f02d1490622e912ea2631174898473d8f421cf225ac1450cda10e425a523f8cea0c3291ec20f061948ee24d848d14c148e62dc85b70a6d20b6417882c960f3e5489e845722692a8636886d90d6511362f9844c95072c1c5548aa106322a0a915c5030c760ebc242444d81de1132583d22b162e0c6c5835237807a1672187c36d061d48d6072844ea467115c69a83cf1a4948c628184a8a45f0a14016820d02a60c42916c5010a061122135c1eb04d548ae192833117c92d2e5a38439169548a61c880e50899489e33a830e8f931bec3e452258dfa0e0a911c3910899465e37286e3232d0c461b68310a4430db433a8310a43f160c03d821a972b17142e08536841707a4032820a9703127461a4a1d892a124c61e4a199e0a3c241fb8efe941b0ffc1fa9126941728745058a0d16ea0bbc5c04a0d85c60b9c5ca4a0b943a286450582e51419487636c86cf0cc1486e1fc913ea43307a4034820aa42f036401a82af08ba477c39381048e531fbc39452158d5e)) (q (ReplayFast.packedGroup 6 0x1b5c2a48d6b0bae35b435985cf0d1231926a3c3cb07291a266428d67020a33849a586850d12351a6afc0611ab7007404c4d518ea607e2642cc851aa5351e6a882bb1ae5344601e8caf8316482a642c10519c21ba40e486d70dca010492b925b24a235cc28e86bd1ada35ac2eb85cf1a2210041f98caf1ab646ac875841709720f246af8d630cb211543238c849a230414670804124a235b46b585cf26d2496c29c8d471a224d2c1438597102a1d4c0fa53738e921d443a691c50e2e203c1ed808b084a165a9a8c643095d352e03387510e2e023a1cbc55106cd041608283971ae6354c6a585491ada4da428e84651ace351c9c58d6b0e9a203c22e8d5f1a2215142e7859708020fcc6578d5b268f12e48754d4b820a0e5c6b98d5308c64d346b14397820a4e24688803526960a1c36f81bf072e352c6b38d530a964e2c3a887290202057c26a8caf24b2132c5324d4b9a96152c6a94d4d809a0eea6a5cd53269a4e249a58287072e344401a938b0ea21ca408081050dae1b946b184571aa6357c5f2854b0bce32bc0ae8d510d5e198430d43979a9a04bc9a88d62820b4e246888035072e4d2c143836f27161d443a78729102e04149c68d4b1ae6353409782e305de358c5e88617268d352e1cb934b050e352c30482ef1a994d1e9a68d529a8f34441b6836b26e64d1c6a88d47044608846b68caf0d62063c1ad538b9a2200d49c5938d9a2214fc6b5538b9a224d2c9c0c28703f14dfe357835aa6b7191c231860897cb152c8c24b5f8e9e205c30343979a9a2d7c1cb937e96bf2d7c9ad8d5296bf0e5c1b58b16872f35ac9a5836d0dae1b941b8836b26e64d1c6a88d47072e338415d8d4d1ae6196c3248be5040e2d7a1cbcd11268e351c1108caf044635b49b98d511ad614fc9a58287006a00dc06783971ace07e46a6874f102e4e046b985472386354a9c0cd110a7e4d2c14386491a96119430453479a224ddc9b893469a9717749c08d4aa713036406b8d5f1a964e1e1b6836f270b03bc2f98284a70715dc2d1538186da0dbc2ec85db050a03bc6af537f86de0dac57782e713e94df61738a40a6d315bc9b48d468e2b07cc38a808aa6e73444116821f26e54dee25c84f4a6f330741738bbea6ef0db41b89362a6eb2c5c1718af6a6e735b46a3937186da0dc4948536f83120d5a9b6c5e904fd4dae032808ea6d30db41b8856b0ada087403d8d5a8e2b1c543a653678316460a9b2c6830b514d8e0378214a6c3152c1ca535f806a04149aec72703f14d6e36b86e526b3196c9a78660a6af0dc41b5825ea6ab11bc914443f8bc2037421f535381ca044a9a5c36f06d63534505934b0dae1b9433093519aa64d3e2a5934d879e0e525bbcb77141e0b8c5c5534b86de0dac6a68a0b0dae1b9432d53498c12205c3a753479ada08bc65753458bce48d299ac49526694d0e197881ca6830d9433487f8a67f30ec616842513813d1e01a8f46a54317c4950533d8da2121299dc1bb099949b63ad841707c249b299cc1570cfe1322059c0b3016a00b290bd21706f94cde09f866905f50b46316811f05a14cd608e862908d51d1e3a98746a6672f04016827105b1436e03781ed21b54816999920516994cce9028c970b223172998d33121ee192c8bf53318c8e193487c4b81892a126c63a4a1d943a29ac522849114c1287650e8b8119154cbe5a78b23093a27fa996c16102c63a62995c58d0d294ca60948486a64f18a432853259432209c89340e981da03a40e65323a39a4c8601c810ea63f274c20f8c70a5171bc433384d725154c761b6814b03994ade05f85bb256d4c6e0a58310a6330b8c535531783ba48928dad1b5262e4be2962c2190b7e4b1298bd1b5262b017c97fd2ff18bd4c4e64a89d3084a31c2988c5c70182105a96dc11f25b54c3e20a80c10b8e487c125530d82fe4732985c28725c64632984c2fd06f61e1c3cb530780de4c02982c25f260707741a99224a60315e410c52ff992a109c61e51b584b646d2954c34d25514bf614c9070a36b096412889d3183246d4638841f18bd46d65b780a503b22d3c37d85bb0bae161c2cf8c5f010a4bf43b18bf90cea052c91092f5236a08623b1c20706321d8a97ec315069a2fe41038763846a1d8c3b387690f3608fc360837aa5f34be44e952fb8296489a97ccc950856317a97bc5e90c4148460a084d524214bd60de925306214bce01b8096a5e31cb409852e9a5d2054413e52e98eaa4ba413f52ef81ee073c0b452ed8cce1a42975cacb09c6317a974c5f109914b9e01c8060a5cb048416a52e381c609f2970c12909094b7e1c8838f098d4b760a58194a5b718b416752d98d9e1b4c26592d7837a1d6a96ac73d02d51cfe396873ea5a71cf434752d18332065c01c8055255d4b3e05b85bb0752105a966c03f24a14a8e1b692a2a59700e4583802ca59300ec35e52c78e5a1e641be52c58b061d6a961c55907754b061278218a57f038c95ec03902254aee28e852d0c414ae612d85a8a56f0eb420b52b587520f423c9c6db0bad059e07c8166896f1e4c25b52b386f605ac39d879c8bdb17b432052b1828e052451451e5812a4792957c147029200b2956c11b02714aae2f39228a553052c91052a78da21b6435c52a58c6e1baa951c679061e4a862f686eaa53f16d411f529d8aca4a6e8d9874aa533160410e52978cfa) (ReplayFast.packedGroup 6 0x278c51c94630dba1b54281850109e213bc4f28a4d149610e472b922d089a51442f38daf1a0e3a1435a829b06aa28424f2c50109de13c474086dd0daa385c0578e4507f6335c0c78be50d6902be280850507d20f9c00a851d238502ae05580af0e0d278e2808a65289239144f194630a0a51444f284391cad278e2808505289239144f18a6714b20f5452949e3a892391451c86b113c64b3470b49e594960f5452a49e39bda341c0dc81c10a02141466b819102ba27844f283d513c54a26944868c9b9f0bfc1ac4d938a0614048fe4d3d85fe0d5a52dc0e302252096412860a947339d436e86d51472296c35b8d3d06aa14044f38a6509aa297269eca391d0a373ca328a1494b739d46c9850114c928e673a85011a7a285451c8a5b13ce299426d8a6c94b7140c30a8611245a12a472b8e6708a6297251ccd3d142a39d436e86d50a0606e40e0850128d237b41c18197032a0ae4a28830f1cae28e430a86b909521a247338e4508a612cc52d4a398a02364c51c8a2f063a299aa34c50106aa29946c9ca6d09a6297269ecdcf050e51a469e829d05460a2c6f68d071b5e06242f480e319ae0a0c17f8d93044227faa35c5e90c4551a669e82871b9e0a8c0888d06a8cf02c494f5465854a34f2a31c50314c151861e69442a8bf1bdc1bb545da5121a3aa2dc0e508a1516624a8baaa8af1aac27754518a061404a2854558bce48b2a29c19109e15146072844aa89f190c25451fd872247f28ffc6b123fd513615781f8a897190c91854498a021414a23c57707cd511628086b109dd510e02683b6a88319fc0ab8310a44f0d2c913543f8dfe1982331c6fb0cc5338667089d2a6b714f49ad543d85e6086aa1dc04704014f3603383f9279950e611787dea86f1e1c17d537380ce15b49b951f18e2e47c2392c7c30e4950d637085d6a78f08bc9e354338d6250aaa18c647093d50be156815d23c150b633984c4a85715e42d554298af2169aa13c53f231d50962bb83eaa8470abc38654218b060fb29e3c53b278e507e94d918ea3d310048f4541d8ce61baaa0dc4af28261bfc375541989de053427b541789de13dca0ac14d0999504e2578633094d4e262b685cf2711504617f8282a817019c2b6940a89eb1a0c0ac84f4a7a34f443e5540f8ade08a4105540d8cea1ad2a05c3fb07b535466a887caa813119c32184aaa80b1b6436894038c321ad29f3c07900f60c42994c63f26514bde02683bca35b019c2b683fb235a0f6a706c2b925ed381ea0281f89beb12e491a4a899a424e1c5448d9f197a33c401a829701ae383470394031bea1d249d981f89beb04143b9876f04d6143c2ec85e1040638040238df5006e033c23793e72445501e2a285dd03f209aca02c76f0e91500e9c393ff9b3e04149bfc2c71b79383665e93871b3e4ffc678836d06d6118c2308e1f26fe38329ffccf1020a0dbc6de82c7025e288a959c1d325654dfe0c7937ea6bb00dc04f4107a6ba041a544ca891bad32e63558cb78a8e188a544cd21270e06dc0df93ff196e064414882bd020a2a241638cb8a803018c10e53ff9a424e1c15e9401043e4ffaa00d3871b3e0a441b6937727f235f2178c2c705e14ffe9bb8d7ca7fb15dc2d553fb863a2b729fcc2f515b54fde3cf8834a7eb1bd49f9c651106a1e7c1be53f18dea0df29f7c03d27db03940874b758a3a14b430d4a8986da0dbc1b58b7316ea0c6c54453eb8aa6384a9c3cd2127664e1a9f4c01727cf008c04d53e58ade165a9f1c03700c24f8600e809a9abf00dc6af53df802e4f760118098a7b7005c011809ea7b30b9c1778bbaa3eb11742ed91f4a70f4e1c70953d783fe08243f9539b8a3e4e6a8f1c03d23c54eae3248608a70f09841b6836f270e0a1c9719391055e33c29c3d3871c020e2465e81050aa609840f3836d06de0dc49d5827d25c609fc9c880d5004633c42ec852d006a117410e870d1afa1d243e187f3088215bc2b884b11c321a246fd53ab997a4f5c38681f5006a33c49bb82b527554f5e65e874b236600dc082855327ae158c1df80cf078637d40268060a7af172c9eac37106d6033c12f53d3850e4f463a9870ca79f08bc8c753cd89660f729e5c2870e194f260fb8596a78f15442e783c30ac546ee65e82211af946de32685648013101c00491bb236d4f162a88562a78714ec2a883c30b9e158c9428596a783179c91153bf976e0b9c60053bd80ca019c6be938b1bf54eee15281f8a7731eac3a253b785ce0bbc57753b58a4a16aa9d9ce130a7e34829d8c2c327460afa9d7d1b30ac14eb62e585a8a75735f410f8dd6a753151c30d852d0b454e9e28d93a58a4a169a9d1c36d06de4e860718284a73f20cc09a539d8aee46aa9cdc52d0b554e662a386ab0c354e5e296861ca72b004c00f8112a7271ab4311539186da0dbc70f936d1b3d4e3e15b8dd681170194045538da366158a9c5c36d06e2160c03d821ca7130fcc2cb5369a536158a9a5c56f0fe535b66b68c549aa714fc1518d52a53b29446b5cd6b179535ce3a481f89adb317c24a8a4e956f12cc55b4d6b85c60b9c6044d67a3721ea26b1c53f1aa74a743864ce1892a27324c4c98905ca262a642c0110ea131968c48c2d083e2702344c57721d504160828ce1190a359c6a980410d120ff49288d6c8d1304146708d530082470c0828ce11aa6495c64286df0dd2))) (q (q (ReplayFast.packedGroup 6 0x3654a2885929b2b34a42a98d651a9e04bc37186d50cc219345354d298aa61544a308d5899cb00f408947758b261dd492b8d24996b01bc10c4c4d8a8e4e4a5afc59300122d7a3bacc4d0eea164c0048cc1007a0a1c08881130312038c654cca905160a746ce4ca99b760a446cd47758b26278c92b853f28a2071c371946f1c0a355c16d8dc12342368c2f080dd058e09ac3b887750eae1d3c101800103f131dea2c8a14989b495c2c947f78a9236522c9c0091952164c68592cd19e9164e0048ca90a02141465a8cdf03ca34a44f1853f001232a46728c4d1a1e31dc1c387f7101e0fcc2e785930d0a33d4a328d0299cb15b42b78cf9149a33926cac03f073134a60048ca917ca33d265cc5010a0a47ba65ad1ef19f131de28185010bb6177467d91fd19cd316e3ff855e985732d45268cc496bf296466041e983d214ec9a54b419c8e12cc72d481584b61692105c023002a043a004c20b001202bc692420b8012278c5a08b5f102a342c615820b28a2396a615c5531ae1082e280850503ca14fc5268b4b1856082c2b583e6985729345a580330a7e47aa105c389237a1fcc10585e10bb60bcc6d98d071d1120560048b4116be278c2b78a4d169614fc8f480330a7e20525afc009149a2d7c6724815902a1d4c9e74b5f949a140428283e70a3a496c6c04b4b845e08846ca4b41a8920022531c4231671295611582ab1c2d204e2038cd68c13202c8e2940a80132954615860916be2d0453183fb0ada019c00489e30a7614045a586830b36204c38b808f02b213c25a5ca55185618245af8b4113c614ec0048a6300ce0fec28084f302b2023c38c88152711298e00489e3168214ec6968b4b279e278ca3894511c7214ec37386d50a061d2c8d980391bfe299c2a5934f1c4e0e6471e85d7077e11a42e78a630abe126c63b4b4ba8a238e44f1853b1c96176c4f186d50a061b8c2808dc50cb61924152918f16964d22004c0331a5a00cc5a089e3001234925a0cb41006635025a0c9e316821d24a138d4096832d043b9876f18b6278c0e386e31a82374c16d8d711a5246842a98203058e36ca62dcb4128a2396c0e386e3001a374c6a082db1ae234a48d08db305161784163826a96830a1ca288e5b13c6374c5a082b91a8236cc70b80dd0bc21d243b7826b058e35c25a0cdd313c61b543718e890cb6192474494511cb648c4736845516812d7e3048a551856316c5af8df1045635025afd4511cb6278c65c8501031a279474485db09e61a0c6a081110a7a0a1c6e993cb0c922d7a4f2c18d0a022792694cdd313c61b543718e890cb619241528bb098b708bc69683fb0c12278c37386d518b532e60198ddb1a8234b4004ca671a520f0c00446099856295465c86089bb700cc6924ce38aa6158a65cca590a02349411591ff1bb5182652a8c2b0c1229646924609a8a21404a2b8a591c46278c3048a591c0a368c06e85e10532385c3a4876f04d6355c1638dc08c1329646928cb914b2182265cc5e9057232e2304c9e30a7e00cc8c7874f102e364c36a86e30cb614fc28185011c4638146e085db054a19245a58608985733e46718c2a94a706e40e0850114a533fe2808e810d5e13ba671c3f5080e31ee2828c40985730ac67b4c5b8bae315e2e78c5c9857299c67a4a559c8a29546818cf9185633d2626c55319c530ae68789e30daa1b8c6158cff0cb2191c62d4c2b989a33ec25983cf1856299c67b4c2b8a0214141e1840718553136916851f269929567228c4d28a6395c52a944528a21b5437185010cb2315ca2584b308a631eaa25ce5f18b7117c6404c578a0239c4727845918ad29566268e4528a6395ca28944b0a0229547388e5f08a6316a52ac9e30c8e393c22c8a549caf514472b94511c72392c22c86dd0daa0ffc9a685490d66391c3428c50a8e3154c6ae5453989a3914a2954618a061414a30545393c637fc71194530c923702a37c5531aad514e71194511c0a116425986d50dc6196c2808c7a98b712cc63c4c57896631ea626ce41189a29647084c4da8a2394c4f186e70daa140c2808e7907f6175c2e78c5b18ae10e46264e459c8a495c70894531bfd51b628084d518b1514e1fc94550a0238142598c589ceb15e42d24e6794ce38ba52ac4b314a9395e2818e391c7a39042298c7508d2299c7134e4599f2340ca2a8cfb0966140463c945519f6114c67a934f19fd38ce019918e9c2f14fc01981fa9a0f17a407182b90505278e6838e6713c6385ca2a8e57015e391473a8a671c6539d623484071ce93a16640850317013a065f281b90382140492b94529ceb140c2828c6a9a0f385c9a789e299af011c2aa83a293c7278c70b48258bb620948f049e393c6341c66b83f508023914a248e809a0f519473a8d071d0a1b7436a92cd1d021acc3428c82a8cb00fc92893b4a8c748b428f91c293c7385c68389e30daa1b8ca228e670cb2518c24a8c80a8c7140c62a54458a065112683ce850a065194683846328c551a63d9940aa8cb3a1428194511cae1154a31ce67288b0f3c25353b58dba1b5428084ef09e2063c35a4c7d89661a1463e4a678a0614145334ded8a364ed26d7c50128ad299e02683cb076d29662a4925a94ab140463c4a5389e251140c8444b802e112a526c5010a0a01ec2c183ee947317a414149e58d5e13ca4f1c9e30d0628e428084ee93c7) (ReplayFast.packedGroup 6 0x642a7ec1bb062553ee2b985a4a9f3052c1a4826f061d53de0f782d6a93f15f465a4135a93e04d2a7ac6db0da60d5435a47fd8fba1ff2a79c79d0e76490aa78c5730b4d36562e18d94a9df09dc18754ed8dda17ec32854eb8dd21b9c8e6810e94ef0cec53b54e981fa18049cf408d8aba0232a73c03d021d539636986e10c1e196a9bac391071a11fa4f7d3b726e9236e46c88db0a6d235646988d50a6d0236172808c812302444f789fd01fe275aa71c49b13fd53862f38620a9bf0c7433485fb0d1d53761a686b4a9771214a5d847ea9b701cc10c54d9a4461332a6bcc23093a317aa6ac4cd0376121aa69c68f02d31cf40b454d1823a49fa3a0c7870e81533e33482f893f727ec20d89f8a99b533417782eb13dd53364fa82ed15b9532e19a8a7ea99303e40b654c789da498a9cfd39f0ca1531617f821688d72d8c20f8b66823f047c2354091a98a024453954c581ee03e457154c38da61b8432d54c1868e0d4414154bf9876127464a4bdd85de0b8c5ee54bd8842109c59454bb8246113aa5cc26f244d52de0dd82d8a96b046ca1e54b3899613140a89222a9631cc4447446d8c5211b2a57c4d1182952b62a88d62a9574734095473f8e7e04d2a54c0eb0399475e315811b23ad529e17482e315b146668cc8ee0a94b055c0a7844e906704e44198650a94704a416d548d803e0182a1dc55528755226a448b4ea1673eb414b90b2a3e303aca46408b806647c40454003806647c400152d582824b5497654a18f5e0f720b7c2ff058105b60b6819d02dd500e01a918e82771b6c3699402826f04ec0cf8136a93f06940b4549d85fe0d6a514c14f1451526ea4d82ed05c2289aa4dcbdd05be29ba60eca3d05da3072a4cc349013d504615b9410a4ff075c93f548780da521aa4bc03b00c151d6a3a900ea92b524464a549382ae0c4aa48ca69093631faa47c05108ee0eeaa46c3010505522e37685fd0ca1356e0098d5aa8ff51fc57b82dd162d522624a8b44a90f05dc04b53dd807a4f723acc7590f560e92a38c01528e1521659382ef1615520e17289f0a9031b4c37086170cb551fe17082eb15dd51f60718280a8f7063c04e54798c9245ea9eec18927ba0432048c0fd14f90236315865280070244001808ca8ef052c1874b09a8ee0cbc18b8b08a8ef2bec1918b18a8eb1004754547380de026aa38c01d00c151be0738280a8db00dc04d546583b60642a31c04d077112de37884b6a6e70fcc9b954078af60fb29d5c53d275539162a18e44a78f00cc9e351f5855a47d2995c299280d47a629d91e8a4771bbc99551ffa47647fa9e7c033279d309e01a8c269caf151c72b466386da198aa1cc1e5287150be018942ea71314ec9c45281828a4a02a2cc12505b5515e26f946ca66f0ca499b5453869e4c5a932c1d324c920be33e882e8fbf07943ef4a3f8a0228faa28c3c3200551360f781ed28970d641af814b0625209622e8824a88b12e41f652d183b64b42970c63f25c10bc614582f0a87b18ac167533fa76a4cfaa05c14d09910ede02883b6a79706ec0d98192a76b4ed4211842d18dd4ed64e4842113a14e4e2ab83b8809f013c0e65189a31227142118c40a6974d2c4e8842713894d2e216842918b94d269a48f5905223cca9a4c2a905263f7205ac1db016a0732083c0d7020d08062a98200a6334a84141488f83ae04d2446c88d111e14da4c1c1d303b2075c4c152938c8635b2919c7e70f8d322e27e8c8aa45b10e426a8fa2a3ff29ac2478c8aa3d7098c1594e858b0601ec27683ec9b2b16fc29b4d758db61d6a6b8c5e90c35359603c84bf07d93586037821a9abb1be432c48438cea09bc1a5830f03760b5225bc4d70cce4bb49458843033a12da6acc1dd0705355e0e9929299630b9498c4c4387e6101c6214825806a0abc4124c7d8bba09aa619c2af0536345a225c5030a02112ca31443f88d210fa083c035020d30a60c492368f9b1f344144c27854607e2304cd570c1230a46b28593001232c4a288d61184e4d3c6ba84591aae51946b44c278c12164c0048cb1184e355c6ba94511ac21b7436a8501197251949668d5d1ad235c43598c7c984f355c614934f1ac918266ab8609185235946ac8505078602bc6ae8407079e309a614cd59078a36546ab8c330a06141400485931962514465c8d611aba11a42038c289b2b36546ac839d09120f426cad1eb19623a146ae8d590a0a4b346b88d950b9e101c63751eb9d0a35746ac80090c1247aa742cd5909120e7405783d0986700ec3048d59078a122436a86e3251e19647428c32a3d714142038c689d0b35d43238d648c13355c304851f0a9648b47428d4508ba34ba742cd590c12147c916854b1d0a15249da80af23fe11746ba46099ab24d341ca803b24a2461405791eb0c12118c22b91ff28aa35d2304c53f1c7a33343048e6ca3ff14fc6638e391cb6182620386091c8947ae9198d351a5e118ca2a8d449d0b3a1473e845d1ca53a16232845b1cbd3a069b481f89caf1ab42d24e45845e4e22713c06f019e062493a4d599ab2299c6ab4e17806a51326f8c3bf0731374e3b781eb0fe609b42b5943c9b8b06240884d958dce1b542eb4d4f83160442694c5531a5235946ca8009196237146b08d4f08aa51bc5f28d749a9f154c6a78d291aca193437186d50cc2374a6edc18b09e1374e7428a5e9b8b)) (q (ReplayFast.packedGroup 6 0x125c35e8273026a2fa2139d4f705ae4ac415c8190826b53d4308835502761b4c36d86b921de1ba437386e1155a04240ba81cd025652ec2ab94631b2a434451891b4811b2fa436d86d30dc212bc24b86bd29d627eca8b8a81062a2a0c3cc882d011a1acc30c8611056e0b5c09a92ff159e54b46ca918a811b1b8418a8a832a2e125c26786af0582153409a92ff03de2d4c04682731b292a0636d86d30dc21ad409d82bd155a18440f782db294636541db910b15022a7c5818ab893f7125c25786db0da61b841a592270d6a1ae409d82bd0c2213c40f794411b2a16649c989fb2217442c88891131de64f1c7fc5485a1ee08bc7f852798786432a556c6db0da61ad415e861124f12a66173950693f72a6419889fb2a6652f458d49fba33252144f789fa9533276c8cc9533155a108455949db93b62a627ffcfff18bd53fea7f82b925f552a660c951b14753ffe527849b18953ff677b822f1ff92c1677c907904423ffa444cb8111112c0e18d833115fd2a7ea9c8b03222610047794a81960a2a0418c8a9e93b70bbc4ed4135826a30f25a9c6e1062a0d2c54187950ed2462c5b68bf718de2d341039466952f03e4530408d8f3220b4a9686f5152e02345a9858f179132c65e28d57187904d66188ab118462c8c09a8a44950752a454186f506f52f666588bd905de2892a42d48513ed559629f808a959f2b3c4ba4497aa3a291452e849714d5558e37b837caac30b941778a20aabb5574254555f97ae0b8c534555da9aa13c2aadc0e3021d55668c591871845555ea8e8a3a8263096c098825700be2fa660b8c07084e2ffa518c2ef05ca2202098c25b026215cc2c385a72902017c37084af1462528c50e80c9236a0bbc5f44a318b5e46d451881d717d3293c522842714d128c637a84af17d203241be881f146154b662e8ac9169a29a45b68bf7010e0bbc1038ec4a7e71bdc2e853158da61b84921c6150cb545362a98d62960b0cc418d8b0496070cc418d8b029aaf1bd4321862b19624fca045c22101152fa617782e514492b3e49786f512e2023448241318ae6096c2d3948102624c52541d4a9159e2f649138a8324363252567c37506fa1bdc567413180be1bd4a54825b0ae6169ca40851b0b0e16bc09883150d620dec3cd881b17d20bbc17289e7144a12bc51886e128b21bd412d85af29460eec6ab8a45229a0f0c8b84be9a9521bd4098831506f61e6c40d948104b616bcaa28a31a92254742e8855d148904c637a94a90c321b6c36986e10d6e133c09882ef05ca0b0c51280f3244e279c5f4837b14621e725f4c331063627ca518c73b1462490c4f341318c32093c12d952d016e5204291851f0dc204c425780c929462872098c13101a649e415f4a978f3a1cec3cc882d17d22d4c54b80872aae2fac1038b6282631bd4a54837d0f321dfc39680d30261555e3cb87650f3220b437a8b53066208d40438c231792023462e4131849e096ca8086e90dce28a416182bf039a03cc1308119287a04c45124d579aae17442ae8c3109be308a6abcc7f09be31725f4c6f5152e355c5da8be9011a2fda54bc6f5152e2ac40468ac896a71bd457a8b23011a2d32567cacf06622d4aaaac55d0ba1554e4fb80f9163954ce5998331157552a60eb81d313cd4c96992831d066a2a72992cbfb06362b320b4c669027e05a43484a9995320b8c4f45279a9520a125ecccb117b142560a892788f1f3db47f6829721291df63be943c843b1ba4373857d043a54cc03981cc8f030d9431582e104c61b343c0878f143350f40d2c1a505f5209e50c9325104e100c8955437808e080a91ec4e124791df6a1b877caaa30ea424355478dea551a5b3c0a7014a2d9a3fec4d10ff9553620f8c6ea64f4fdc993499583ae073c4ca49bf9ec6424c14b8fe4934f043c15e4991aa9a28d24c5c0ef089d261e4c38991137e0bb44c5499185d20bac4c849879762269c1778986936f09bca5b830e936300dc0304989936e262417782e7136126de4df899105c626daa8ed51d093a126c618554f892a2daaaa6c2ed1715535636d86e129a9552e94d81f493b7277417289daaa933ccc0198e98aa8f1bb460d54a98dd21b9c07394a89453054c514553380ee54caaa2c4af0191550e01a8f8caa831bd41bc5501871a54025f1caa717c60ca460d553f992a29a424a8c88aa7b17a41405501871e5404a9dc0b7082554e620e8abea6f3289c1728a3c97bb2f749bc5537a8b24cca859d0b3203d54d650580c8aa6715f410e4c1d983a2e4aa96c51b2a591de63bc8796aa6329141778c3ca9af535c527504d8aa64132a97c2ef05d6283aa96c51d0b9154ae27184db18b154062949500aa5315ec1f5406d80da01ac0e65527807e025aa92c57d04314b6e13192daa3a301dc0e64437886e4742a91c9e701fe2852913c26f296e489aa90c013003a027aa8fc02b005209ec91c551d9902126461e551b8936303209ac49b0dea0bbc09a5519803a0ee2a8bc57d042d04d619880f909be04d2a8ac04b025553a624d94e8aa270d2413b9476aa230cb4908550fa5ee0f42a86c2df15dd542ea2084f0aa13149c29685c88ffb13fc940866d0ff904d60e783790f321e74396873b0269541e08d862b273d54161748bb0a9ff052ca7f55038c3a4632a69c4e129a5538e5a794e3167d540629785c8a9ff1b6c1a4931b293e) (q (ReplayFast.packedGroup 6 0x13f422180d501b24c846794e37997e328c27c8d23006638dc22e932319e538de2ed8ca309f613e427e843b0f961d4ca118cf3007247349c0810c8e4b176c65185230a4213ec27c84fd02b2076c0e692af005e00e46798d2308ba0abc21d872523c1375628d8d4d28c6013465185230a4237544d880b70126076c8f24e21818a26c26eac0cf1abd365e0c5818f19e647d46ec4d678bb613ec27e844301aa03648f18cf29aa313ec27e85db08b23544919843a9aa313ec342845909c9350e22e82af1b2e00d46a84d0d80e200b2400c0390bb613ec27e822f00664f3c3a487510f861c5c221800f01aa20040474cdd8d0a1392250d5bb09423882657c7c30fa5128601d91c31d0612846578d0d0a3a1524743840107fa0fcc66e8e7b1c924d1c72e92c9079e0f2c7378e3708ae0e5c6b38d9689433a0c6ea8e212b7632bc68684fd1a860f3c1e58e6f1c6e04bc326839709421f5c3d44d439c4200ec6ea95bb195e343427f93fb1d0e173c29d842f1a861f02ae1c06b00e21d6aadfc4ff09f615b41eb439789fe13f41cb4d438ea6309c6a155bd80ce0f62addcdf11c4137ce21980c500c137c61df92c89b2f13ec27e80d9087932be7418e212b7632bc7248df30f6e13fcade8e870b9e365c6f8842eab7b3884add8caf1c9213fc27d84fd0a924b346f88cdd00ce0f643d88d470f4a0e5c71b4df389fe13ec8e283d707b215b40338e87259a33726f8ce21008237c26cbccaf1c9256ec71084ff09f615246a18e870ada0f5c3d891c50f72202c21993891c8a0314111822d19ba365c6148df2995f388402095bd14b23a1c0cf95bf1a861d2c9e78caf19b956f6add8e2100820e2c27d8e7b2b7a3a1c0cf91c30a3e148c74185cf079e39bcae18c49246a114c72e55c39cf613fc7378c4b1882317422992b707c63974ae0c0e5005956fe1df95bb09fe1ee421785cf1d0556f652c8e20ab7756f4add8e48ab7b38841f995bcab7756fcadd8cdcab7f388420095bcab77388403895bb031639ec1fe95bd94b23a1aaddce210082027a1eec56d07b9473e2dd91cf260156e634385410b2956de2128ba4ab6b319461155b38c1a184c6ca55b186de18d4375542180f6508235dc3550d7556be319865aab5b0064012809aab5356a415782991ea156ae31d8484ab533cbc14d8fdaab4f17bc2f586eaab4b17942f186eaa64f076437a932706f9568e0e8833d010205aaad0c6750625567e0ec959d86660deaacdc1d906320dea6e4cc8d063a2fca6e3cdc91b8e0732accc7350f2e0dd2acbc6310c5e14daacac6f92b27504c32d55918e02561aac7c6ff249e18bc306865aab1b18ccac5c3a91096070c20b488f823a18a437a837d0f321cb43e8882d111e4cd422e865088db047424a846cab134c3c12f5587869e3562ac2c3e30831560e1d49310ab0318346ae557f947e14d40149222aafb0d2498d55738ab21baa9fdc54907314c2651f867325561aca5f0c323065e2f82393c1d906f5040601a81f90e4e0402934c1d924d2031a601c5e708911e1e3c38b8b06662e7a3c3c32b0672300a3bec51b0a4a1692167cadb27f62baa0d3c1d1067a020496a419f80821af20cec19f033a1df20d2c7990f2a1dfc3c281a5059d068618c82070dee16cc3c3823f0342069c98447878ed61da43c3879505fa067490d46098c12278a642cc8503e54c961c6957297c74c945f14ab1987e2ffc19a8ab0a4f349e486a48258a8a20928fac54123e94fbe0c593ee932b07544ca557b8c6a528aa5ac2e729694f3e2a193ceaa2719e4a8954c78ce6531aabcc63f29454bee1a692faaaef0af435682c0aaeb1ac435582c2a91352244ff55738aae14da895d12b08020fcc77f5571a1ae1004770556b845e3f128ffc3f321991c560198714970347fc6408b8114b92c167538b04a41700dc9054ec99d9208bc1148fc89d933b241118ea89d4f55ac753508fa04e423c790512b9e120fd4895556b8462089c1168ea09d4f55ac75382231d8d55ae117956aaadf01349c9518ba46a13b49f64273a31609ca398c1390e620dd2ab4c4d918f13c0622e8f00aa6754cc10f822b1d913df62ed8f7c97bf2f7cab44b3daada3f141148ea493fb2c744fe8493167955b67f98eed044241baab5c22904623f1a5efcbdf1f9a08a47565569a1163c6c11090209e2310041f98f10aacf10746385559821e0b02a9cc615095d45ae22b846122d53e8e231845f08aa3e8aa99cfc9044a3aa2a96cef31ff2088483a524da49a5092a8dc1df2a0f0d4491255018a9253c2a7fc2c32ab60afaa7ac53f22fd53ae29f8543228552f686c845d219d520e2ed860aa62b401c797845d20214bfe61a848f148949c630c927082771b6c36986b5027649c63089238a4c324bc885c937084e25c2444d1ff1111423e110908e97bf088c93849598a8614ec80f4889911225625a9c21f22252bf61179260931717cc4c5471580ca088438a4acf80be12ba556c54303f12a7e83182231fcd2a6e30c854c826b04d45518b0b064a2f7a541c46f094d2a061778a4e93f71b6c36986b5027627ea518c9ef13e927ee3088d94811b4c54046441baab230ec139cc5d083631ba09ac13506620c6c57e413594f20c6454d408d84b6093ca8080cd011904c64f794831405023612d824f04ae04c4370805300b2017c06780d3011a0d54a7a94ff095e) (ReplayFast.packedGroup 6 0x18c21d80990c8e12242a4859506ce0e4c61e459589fe13f46358c8b0a9b16ec28ac6ff0bad0e4e25083d700c610ec04c86470912152427f83cb06ce31c42dd884f0bae070c99e43678dfe18cc32c409980c612841eb83930b9e317425085390a3a0f5c03183670726026432385cf07fa0fcc3e28e3f019e51ec6ef822d0d0e0aac8fd806f1b0615bc2ca8811101a205c8d986070a1e157a04cc6470b9e00fc27f84e7019e10bc1fe83f31a6e34aca3d807121d6347404c868709da325a21dc515087634ca28ac51d06ce0e4c2e7803f0876033c28a83fd07e6398471d947b00e24d1c6f280991c9a1a1c0ac818b104a33f228ac4ff085e308c3db83cb0f460e5c715443b88760d9a273c7bf100e15a2272c01f021d10ee01f8431879e1af21c9c54906ce4a0c1e78e6b072610c43e943938726117c22a84631cee39649f78d08872713f4a184367a59210ec2e7854919b234fc1c9815909f60f2c71a83970f5a1ea43a987e909ca0d9c1e78e771cd6117c27344e587fe0d9c73b443b8726152429c84ff259210ec21787b70f7e1e8c403839709ca38d41e48e6b0c8e15a2272c4ff085e1edc3d183970742023c1e58d26887710ec20083a0887734fc66c83ff1cee0d9c3a484318f460e5c1e58e3486cf29541b38def055e063468443938a9213fc1c98d3f1956173c200842f0f6e1e8c1cb8d270796308a1c9c5490a720e4c01d8cd90b9e1af41d0c3cb079e330c6658551072e191c3d18c5a8727152429c808f07261d2c8d98dd11ade19248d343938a72023c2a48367050e0abc14c8d09074236c21b3c0330e19023e27f85cf080208bc21787c10f721efc3a9880d100e48042cb85090a1a17f42af406387ae12840318cd506ce39cc29c85491a76023c73f8401086201041c98d0508ca3082218c4011aa2395434284fb0d7a10c43a887eb09ca117c1e78e6488634804a1c8287234a34121b3c5390a9234ec0478e7f06ce4804a1c8287053234146d683a180821ed21b3cd3b0066152473f822f080214e43a4874d26e61e8c3e1880f1c8600ec35e85491cfe14e427f84fb09fa0f2c718836707421434287800d0b36110c341937b1ca9023e0198e7f045e100427f84fd02b210c4739843b0e921d443d18717011e002c1d0803b1c6213a61e586bc887700cca1c870b1a0a06346f5443182b200cc11784ff09f61a148d684e91c861fb438c875326d61c2c6c88deb243e0d3459b406387ae00fc69d85491cfe147425084fb087605642a685151ce61a1421884e900c601c43f18e43238a0f7228ac18f1cf637ac3438c60886313fc27d868509d21f943dc8515086115360ac83fd07e639cc72193470316063c72a8d051bd61a1c412443b87ae00fc2a48e7f09fe13ec04f806300e2390c2b683f3073e1ec43dc87e708610f5e250843b07ae1534392851f1c2a348c3d08cbf07ea37f49918dd914aa1d243a887a30e521f641cb8cdd1bee38247418e03285e33cc9aa80c5009a4d961e692e6a6ab348c70a8dd914aa1d443a788170f7e0aac392853909fe10d42e593650bb6181c3248dbea6471c9470a8d230f4232fc28f85390d6216a49908df58b960fd46fe84ff0e921d443d187bf0fb20e5c21a8cdd1bee021470483cd16451e863d08dd91acf033ca3d47a19a46033c27f84fb013a47ec0c5806300e201bc6798dfd1afe00d42b887a10f5e0e7a1ebc43b094215341eb8dd91bea359c65f52cf819e02726fac3d71bb2348c70a87250a3e29543a487510f4647143ec83971cba37dc6fe8cdd1bea38226b3cd231662087c6bf83d980de47ea1ebcd230e4a14e427f84fd0d620f5c1ec8cbf28f62cb458d8b29259e16a21ecc6b109fe4c843a887bf26450f5e3588d230e4a13fc1eb8dfd0b52172c21787b70f860f6465f82211afe166412891ce87b314746b343d78d621c9428e84ff09f64d5472e83d707b232fc2b880631afe0864a3d82550b514d5635884ff0f621ee4991d3ad085d4c860199233a77636fa743c5cf1c291f566cb8dd5013211743ea4d67a68e359c7014df5879a308a66ec4fd0c8e127c231845519e637d4701443b887638523f3c0c501391f5601e8cf28877383c250843b07fe0fc465f8dfd0f8b01c48fd443b9c1e1c9428f84ff09f613f466e8e1b08763824323845f093e1f543dd87e68877147c3928e0f19ba386c27f84fb09fa3a1c70185db08b210ec3e287c70f721f9e3f393209d0f147c3928e0f19ba386c91984ff09f63a1c2378df7072e1ea43d387e90f764c86272842f0d064eb2919c51f0e4a383c66e8e1b0a3a13fc27d846519e648d49aa8df7072e1e9c3dd87b3086210bc2e592331bfa497c72e83d9197e01a46b08d7ea4671c9428f93551bee348c1cb87ad0ea6031407291f5197e29546ec8039257a4fb41aa85a8a3eb01c401e809aa3c701c404d4cdd89fe173c6a8842f1c061edc3de87a30fd20e5c66e8df708ca117c67993551c113a1e27e8c469d0712e423784489cf713ec2768c589cdf1ac42d44e5d89fe13ecade42698bba0a641344e3789f631e266ec4fb19b9375627d84fd0bb610ea392c3bf0a3613ec27e8e1507860f1c6fb8e09009a35342378e030bb61c94030802f007233cc691845d055e4f4421d4725877e38541e18df7078e38246ea851b1a9a11bc7019463009a523c29c80b70e4a034c71b4e4989f6))))) (q (q (q (ReplayFast.packedGroup 6 0xe3c2f389370a6d1f96031854b0a8e175c70d8e091c2a0f1c2e78c3a8133018c2dd87e50a96151c04c84090fd20f44408cc3b1d0e386a3f2c0630fca179c37093750b7e170c40885368133018c2a58a831bfa382470a83c70b9e0262541c06314ab151c2a58e1a904b018c2a3854b100e386a3f2c6e10fca1f5a408c9370b7625c4930842b00be21c2403c3f31bf9201636986d12b152006293852b07621faa3fac1510059022619e8b3880c7018c04483d71c291fb61ca87e88fd73654208841707c2070cad585368fd338241e08df68fcf06ec0e18d7509991f9636d84092676120a3ecc1bd081613323ebc48108fe070c37084168fab0eac2e184168fa7323c2138c588f8302dc4e787bf885231623dec41108261b843ddc1c3090d1ede4b88871085624da3d7c67309991ea64978871085224da3d2c92f10e210b44b847a1898a131c36d92d68e4b48e4a0d4719a6e6480233bc15724f517de4a98c3112aa14442dd8c7f084e312a2cbc4fd18e9145e1a883828a270fc4707451188221d6c23783b1037a139c2664509a9aa1042273c6770cf614da250c5bb0eb5127e2c58e76886702dc20b439b80820e621cbc6e10812121a0f5c2e723da2f52047c0190052043a044c4a109f602242e7839b03d60e5c24f8ca3011e0fcc2008dfd197e033c219847509ce14241d483e1186e10a44e7450989fe13e48c495b518de128c3e48c69263e17ec63944e788ee328c27c91ab21d6102c25f81cd030a0272219cdfd0b0e10cc8d5840909fa31d464485950bae17ec37d8c8c886713fc27e83a107c231aa1d0c4fb09fa321a047c49f072e07ac1cd84a1011213ec27e808f197e139c6fe83a10f6e1ef43e188170866380c2ed8dd50886365c22e80d529ce33ca219c46f0f410e862e784ff085e10cc1df83a089cf173c27f95bf01321ec41df87b908660e860268e20811f127c044808f1bfa56fc8e2880b1c8a348a047c49f0942022429e83a1011e348a1d0c49f03d60e6c25080891a460e8467988010e490e861d0804d077e173c27f94390ea21efc6f943a1845e173c29e8015007233cc15794390e921d3440791e927ca142428685110a2635fc3438dd9243e0bfc6d080d71ba50e5e24f81eb0736128404484fd1c1e0ff46a88e0308de31520f5c0890b9e13fc0f583a1093e383c6fb83fd072e165c217449f8a2e0e6a21ac3fd0802470c01f8cce87430e6c03183a083d70e6c03181eb07430f0c1d041eb8736018c0f583a1a69a37da0f5c0890b9e02641cd84a10a7a018c27f83850aa20e5c3d487a70f461e9440b91b90f761ffc21784350abe100406281eb269a380c6fe8cbf00e21f520f5c53d269a37f465f84b9268e262c71b856b1b4217dc0f587f48737128404485cf0a7a018c27f83a1093e02641cd8551072e1e9c3d588070f76157c217864708021f4c704439b9bee389401d839a893f0f0c1e38e2a874312841d087af09fa382470183c70c8e115438c849e8743128404485cf0a7a13fc3e083c70c8e0e84273842e874302242e787c1078e026425086470a7a0ff420083a11bfa383c65f93470a5a33743eb88050ad10e8604484010b9e1f041e384a10a7a018c3ec83a107291f6603191848fa7461466547c19c121ebe0318d468f4313ec27e84b918a51c9670183cd1505145e031934c8113145c0444719995e375238bc5770a6d165e3dd87a68a2f018c1ebc03b23850e7e1ff8cd886cf174c37540898112386c1b3839f197e348c1eb87c10ea6145a1ebcd230a2e1ebc6518063094213ec27c84fd0a2e1d243e183d71bb208ac59883f507fe37f470785770b4e174c2ea8df50bb24a84ad38da11c06037422143d787ae35fc03482211bfa2cc42bb83ff0b561ac470743d789fe0f5a28bc59709410f5ea1494330b96383c1ff842e873f018c1eb85a70b560e7c38b85bb0f8a531c28b84108e2f13fc27d91ab298e31b21cfc5cb09fe027406284350f6e471412a93071afe01a49058dfc80d313fc27d80690ae20e7a1ebc4ff09f615ac2ba85770af237f46bf8069073e1ec43d287b9072e37dc96785171bfa531c1eb451789fe13ec27e8c87075231b21ebc4ff0b52172c217843507e20314707947b1bb24c6c1eb83a9167231cc1938bee87af13f45f98b45064e32321b3c4a10112386c69183671c12191c32f8c3c86cf12841eb8e030a2e33cc1b387490f460e5c5418df68a2f039454192bd1bee0a1c1cb87ad0ea6145c0198cbf0e17033c9f145178a7a07e21ebc4a10a7a13ec27e85db0a2e33cc1eb8df7072e1eb43d487532372110c00292328a2f14f46a143d7809a12842ed806309f613f401c80610a2e110c06a83d68a2f1f2c3a9870a87af00e40268061071a328c27c800501ba36840f780b307ae392408693d30f950f5e1c681db255e0734a47825b2749022603184a109f613f41df83c3078e0e546fb8e09009a348c5418e030bb60f5c22c845d1c1e33cc01c8061018a145c08781590316063465f8dd90066165c11587490ea21f0c38b8443001e022228bc0390bb613ec27e80d50046110c3e587530b2e145c65f43d787ae37543e58753009a0efc030870b8b2e033c65f45978a7a4c821ebcdd50f961d4c01c8cf306ce348a031c3d71be2018a21dc28702210e4e1df86bc86cf00d4a11409989fe0fccadf842f0f721ec2031c4a107ae) (ReplayFast.packedGroup 6 0x379c4228117267206c45f9831b0706304a422c4fd25562a5c68047bf8ce61ae42a3814d147e179c95585371b2a06540da81b72ae6105a3d4c4fb09fa321c33980630d5e1ab42ca8c5518a6152c92c87a1886a0e7e1cf8e768b2b52cc2f387a086f301a427e837914c1103e42588450f3e0dea1bcc069191613ec27e8c8700c61ea45628379175603f42ca8c8d147e4aac207459589fa01a40318c8b06f22eac2ca83391689165634184fd00d2018c6458379175603f43d48ac509f6321c2ca86230bca179c3df940b0b7653ec62a8c890b1634240c68dee8b2b018c27e854b0a8e1654448cc891c3613f42c68b448f7f13e42f285e72b4a502c64d818d19410de627e87a9158a25844b184fb190e17d436381a903461b0c30b86150c1e56446468d9518261efc1bc875d17e6212c41d88450f0a1e7c17d881d04c20b8c16b8bd290971a3c26e8c5486f318d45e98c5505c61374a2e83788f7f13f4646833316891ea627e85f50d8e06a40d186c30f522eac30a8c8d18b60cf45a247a989fa03e40ac85f50d8e06a40d186c3050e04442078c8d08870cec62d440f89fa25844b184fb190e13e433995b32b622f4c16f8ce880d301a40e180b7081e110c27d89cf19221ea43df8c368f5318cc251884a8887103c27d844309362992221c4fb081e1ea461b83a908851fa61eb83d08887018c2fa86c909f6068c0d686c314ca1fa45ea82e729d24e7c5d680f91aae110c56347e9a652262c8f647e592ce25a42fa854b07a21224532883305ce0bb45ea8bad0c7e017499947a9881e1ea403447c18a8e175a3d4c4fb0f81103e03481c909f2018c20795a5016e315c6558411071e32bc23887e90f521f943f547e980d2103c62b8caf08e232ac20884b907c218ec31981c909f2018cad288910fd2152c1e84891998622444ba4ccb86fa4fdc3274975871e018c68e87ea912325d424d88909987018c73083ff1c12332c2a59258995f103c0348c57195618cc31f86d9039213e403195a5016e06f43eb84c909124e6403185f50d92068c0d686c30bae4be46618cdd08562f246578a4e99bb26d4657898e99872f5c6578a689383308c4e0842b187532ae36c84790fb1315e05b81c9038613e43758c57071a0ec420583a900c61ea42738547104a175c9a58c2298af121c2608410925f202c9f2440f8dc201a40e1840f090e111403185e70722103405f80bb016e16ec9a5892f01330264611492f8b7620946ca8971085621c204cc937230101a603185f50d92068c0d686c3013212240348cab125e128c1d48413082e0e3c1f186e1126e293c62f883305ce0bb45e48ba300ba54da497ccab1842018c27c892f0eb624dc9b08ca31c2a569438b85d718ae386a497c099095e01a436d8099195624bc23784090f4250541c68063126e56cc27b492f80c6104c20b8c2326c224ba655c0691842026465584a31a46104c6618416995732ac034809919ba12ba691c06326c201a4655809908de11d46918409100e1e843558e1a9a4719cc03184f90eb61f4c37586ab037e132266ecc2100c60ea4209884f082e3374291853512e21884215808d10e133761c7806319ba0e5c2f384b91b2a347638b854b18a533761f1838f07520efc339806309fa06ec23985ad099228fc01786ab0d5e27ec0888cdd1c3637dc6ec8d5519e60e943d68d230ea60aa45564cdda69e018a655c09900c632ac25183a9109e4ea49a792051c35336629185350c35314e6298e0e99ab0f8c1c785ad005a11141cb4caf85ce20ca655c06918420264031936119560f84657865519861f4c667c5470b551f4e27c8c5319461f4a661c3e1071e018c9b085bb081249843e38839102132be257809899571d6c40388250b7653ec70d4c5b89c24b4c91e4c5387fa386a61ec4f90fa71bac25e8e0e80d301a43ad8413075216ec27d87b38fa630da034c0990912018c2fa86c909f6068c0d686c300d2128c3d98c9114ca262c0f5883280d3026403184fb26c201a423787c7186d30e615b83829843170c1d88416925f10243e3ce15078637da034c09900d212bc03184fb14ca259c61b87c7082e0ec438b85d70fa51f1e61b8967071e10246ca93612652185c93c8bd505be2eb2034c09900c617d436484fb09f2068c0d686c30bd2179c03487b3186e12bc3078bad23da29945ea82df193e3734ad283c30812370a3d9c48909460ea45328c91109e4ca46478bd505ce4e7c32894e901f220d45d68ac70f3e558c221d587182901a604c84fb082a1d6c20985bb075230dc27d8c8f00c6179c2f4852d0bb2109c3d985cf0f8e4d3c6d0806909f613f46fe8e03197e037422191af1cb901a627d84fd196a1fdc6fe8e031afe037422191af00d11f1e9a78e1a8f6713ec27e8e431b5a395406e84430f8e1eccadf80691cba39fc6c8930719a9026603184fb09fa026461085bf0b76171c49785d90bd2179c3eb83a9081230dc6478a65084e126471d8e4d1b52037422187c70f6601a472e8d8b196a332a497c6e126ea16fc03194bb075224bc2a5839900324c92497c5bb00c613ec4978d950a8e386c5418e871871308604c806309f6105c1d49361186e2a0e6108e08925f13ec4b34717871e151c38b409980c613e404c875b082e0e3c1f083a907621f941ca8a830a6e38244978c21878e3852541d5a50bce178c0e284828fd3)) (q (ReplayFast.packedGroup 6 0x13e40f58c4118a60264292863b06f2065c8cf81b703b62724632842b245631bc25192390742507430d439f83320de635685aa83d7018c02a84ff09f631b43df814d00b613fc02a8947128a13ec63680631882314c28980990a4a46ac6fe409989ce1c5c265405b80b6018c2a5851d00aa13fc8d58cbf1882018c2a3854b06f1016e02a84ff104a310202ac05501320e7c402805b0fa6103c031805b0a8e111404c87d300aa0e7c402870317fe1bfc2a581eb0bea068c6118c530972477424b8cb0888b026402d87d300c6151c2a58055073e2014408440f904a308a02dc09900aa1b441cf9375100a07ac02d86d31002103c930853707c21d6c05b8435a6962702207c05500b60e84031439f873e13f44b0896303d6016c02a86d300c631541d08c890856109c4e68c35016e49b21d0c6ff0df6186a1cfc4fd00aa018c2a3854b18aa314c3518c8d081e386a04cc06300aa195c244805b0da217d40d184fd073e315462f80990c361bf46038d5729462f2204cc0550da613f41cf8c55074211bc20b80bf03d610441f1844500c624ec2a587c701310e8603180550da21b4c32b8068873f018c02a865703d6016c36986d1073e1bec30d854b0a8e20941d08c52881f16445a2439f80c6015432b81eb00b61b4c368839f0d46186c41283a1897201a625784a9075201a21cfc1eb00aa018c96c839f18a6151c3509382873f01540f592d900b6018c2a59259086a186c350839e83d713ec27e8c8703d6103c5ea8397a3da262c8ee41eb80aa0e5c1d081eb26a1103e27d8055072e0e84321805b00c60b9460a86fd1926186c2fb8a5483d713ec27e8c870da61b441d4806914ca262c0f543a1872e190c02d80550da6018c2fa86c909f6068c0d686c309fa321c1d08c370752201420b8489017602fc32887e5106a186c3cf837d0dfa30521d0c39700aa13ec2ca840f19261bf437d8c150742323a207c595072e165c41a879f10521dec02a86cf09f6068c0d685f7182a103caa045f780aa13ec3818c8f0b1a2d222cac3970b2e20c440d805500c617d436586c709f6068c0d686c30b2a555464745958df61c0c64985951829165e03185f50d921b0c32883c70c9d16563678829105620d43bd88230f3e1a34207d343062a0cd418e8bad158e2fd48c994f904c250f45ea43a180c617d436481a30d86173c665439780aa0e84369806309f6324432b86ff2b1a1eca02dc05b09f6015436886d300c6179c27e8c8700d20ea461b851f0a5a31642148427139e323c05b86ff0eb60fb400a8399095e2a0a02dc0630bce015436986cf0da213f42cb83970992502c0dd805b081e120c6618c75158a137c72884571a02495c707440f80b6015436786d300c6179c1cb84c9037a105c296840f18a61a842ea87a880b7015436786d300c6179c1cb84c9037606f420b86d109fa315402d8482881f0f249b0439780aa018c35186c703461b0c27e839709ee103c2ca86570951103e6468c750bea1bfc381861f1826544c6e4840e8b2f10443ec875a8b2b13f46448c8d18ea179c28f852d18aa168c2c585099c3639ac72c925708ae34221cbc05500c6179c36986d100d20ea402d806326c21a8c29a85330a5a149c1cb86ff10722a0c61d8c3f0b2a308a1cbc4971c11016e32b805a80d31eec20b405b875212ba02ac06300d2165c02a851f0bce178c02d87bd075238dc3f385f70905016e03484fb18f20f8c03180550bce14d4299859700d2312c28485bb072e31fc2d6842b084e272c02d8c308a2303dc5d345098bd213e4ad2836f020a32745e782c7193d01562cb80690fae14243f5895300aa365428883e10a6e18ec62b8c2080ab01a403189530fae165c2a3884d18fe2114625842b084e272c61880b70752105c02a805b19a921164128c4a8fd7165c03480630fd6152c3e992b518611fae2cb87d70a1201a427c89530fd514261c8838f071a14223f5cd9510021fac273853707c21d6c0e48cab0dd51f5e0348e368fa7018c2a58a828b2f01a42cb47a98a8e168a25fc3a90fad127e41694ec86f3100470d406986f2190c034806309f613f464384bf0f52127c56287bf0c36152c2a38c5318a91efe2f285e72815127e27e8c8d09f21384652849f0b7656943e0861a893f13f46468c8918aa4ea424f47a9897e0de432180630f524e642968cce8f5301a427e84bf191a018c3d4854b109a22423d4c06909fa315403184bf06f2190c30d84cf09ee0f5c27d84fd00d2321c03185e70bca50542f184bf191a328c61e85bb191216562c58e1a897f13ec27e8069190e018c27c86730f52165427686ab18aa12fc41287bf0eb610440e480b70fb25694911801727be470c89547bf89fa13ec6438c55104a13b456280630d561ea4339896112c636544fd85e71756133407f81510f7e4d9c92b912a897f13f403484fb190e018c3d4859518aa13b456286ab097e152c54d8bab01fe04443df44bf89f613f40348c8700c60de432187a90b2a12fc62a84ed158a1aac33988450f7e495c706830f17e61f4c5d583211bb11f4e27d84fd190e0f844b0896300c618444fd87d30a6d211627d84fd00d2321c03187a90b2a13b454b8ac48fa713ec27e8c870fa615642eb8417191202dc21589cc8f7f018c6848401194e2f94679459589f613f4643867312c2258c27c859507c231543df8ac509be) (ReplayFast.packedGroup 6 0xaec678412d9a4200cc1b6921f26e237ec9b98e1882031d2c8d9874f0f060bdc11e810105e2158409686f70ff5040637a93b70d9a04040ad874287434ffc1cfc287000a348408281e706da0dbc1b8836b270a4e1c700803307120e7c67882b527460ae46de8dd70bb214b470f82170a8a07cc6be87490e9e205c1d0840f27ae2b52207c31d05ca181a1d0c28706de0dac577831d0c0e4edc4f8439f86de0db49c28e011a424e1c143836b01b24ecc6de839f13de04043f8815d271e387a1cfc36f050e0be41b58aef000a1b5c372865b056e18546eb831d15f10be61b7836d270a38041c48d21020a4e1c01993bd01b2079c1b8836b03e61d2438381fd15aa36f417189ec800b00141b682b106d62bec6de82e313e50ac60828267270e4dfc6cf400586da0dbc5768267270e2a240028d9e84cf348403f822f23764dc470c4005800a0dbc1b68aed0562375c690810505f20a1c15d82671c3e1dc4995875700020e1e9f5820285f30dbc1b68d2116e609a61458dbc800b0dbc1b68aed0562375c1348d9f000a36f2134c0d506da0dbc9c2827d056a380406c8cf0800b3484002836d06de035c1458cf116e60aec70f85451c0e09a2158cd21045a087c70c93711af907ae2a193c9279d06b65798b0d05ca2cd2098c373026106a606789b0834b44ec7c984572265068e0eb81d9131d06762b7859a8287154c16385650ffe1dcc3b78203001a09aa008cd391c22399c0088cb91c8206742828407167100467088011015e3902008c0110a7e278a008ccd100ce3844019819d03ca463c3a88a671c5e0e1400481430022011c304419d9c22068c0ce89e3078e4d3c73141a3833a068c73c822d045e088c6f48cd11b1e01bc65c8e4128aa394c281850514ce4d3c9ae8e2f1cc6062420384691a06115c63341a3833a5154729838903ca4b346688033044208ac6c78de9149a15e472b8e410b96278c304800900ce14fc694856302861ffc0d18706833b06746c78223044239e466885010d12390470887f71cfa1b543718505019e0f2c1e78e2f13c6398c32c84070c8e4c7c622419d9cfa293472081a5033a33440338e11055e00d40a1854503ca35cc5268e41070e1c1c6b481a3808e399a0cece7d034a0abc0a181a3149a39041c3819d0a8a01bc0d68dab03d606a46e941eb855e00d42a28d72835b01bc1578035149a39041c3819d0a8a079417f821b0ad606a43f98d72835334a44f141a58346340c0048e2719a1068e73e85451bd208ac155822d19a239e498382391ad2278c69481a31b9619248df8d6283470efc3fb8e108287036406b8142833b17742ed81439b56364c729410381b211742ed844081330b84131862b0cd21bb42fe80990eee20a441d91eb0562522c327868f0d1a118429d819d0f124cdc17d82f90352050c11187810b9a153c01a918f0ea21d2c39491b3020612742b1419d8bfa19a4376826305c2026441d868d0d1e18ac414864f0eee47aca458461034a067440e877f296a50f40d687810b9a303412c8a68833b0b84131819c81331dec3c28a188113135490887db0969018e3ee87ce80b70dc42e286ea80ab142427e84ff00aa31ac0f584a30c66026455f80630bea1b1c0d481a30d8631a402d95810c1e31cc5d2844314ad016e27f805518d2142427e8c6b03d6128c3198445075e026455f805b128e251403185f50d8e13e40d481a30d8614dc52b80f9073e326c682808918e648243e4857318de173c68440898112316a1cfca5718d22afc2fa81110c2a31cc3308c5b0e020cd460541eb89fa13fc02a8c6b0a12026455f805b00c61b240d181ad0d8631c4634840f03d6295c27f8c6918e213f463585f50d92068c0d686c301f20e8424d839f19fa2f3470691ec881f17d42f48a57081e0e820aac1550fe9144e01b8d0c8a13015428484ff09fa31acabc8dbf14ae2f341718c0b04ae096499f450980b60e52222c05b09fe01542228c2d0fda015427f8445185a018c9a787c6888b015427f8099157e13f463580630bea1b240d181ad0d8611142f385e3265211fc6348bcd14ae128c63882e70741111602a84ff01322afc02d806303d61fa21d0c0f909364e7a1cfc2e705c631c460586330e0219820f5c4fd09fe31ac2fa86c9034606b43618489094631a430d862118e2295c07c939f05ce0bbc5e68c0b0c7e47b491383511c1a2fbc67683251671026627e84ff00aa31ac0f58445150630b404c83af0a2502661d0844503d613fc02a84fb18da026462084ed18d2016c4a3894500c6139c29b85e7282a46ac1cf85ab0a11144e27f805503d6111454183d118590e8627f805500c613ec636809909da016c296861b09fa31ac319867b03d611145418c2d188213e4651805f139210ac63785b707421baa222c1eb09fe015427d8c6d01323104276805b128e251427c8445230e31bc65185130a5a19ec392451380aa16548d588070a2516561cf85138b56386a222c48903d613fc02a84fb18da026462084ed18e6133c02d84fd18d6018c2fa86c90d8e1b0c251861b18e235c452b852d0bca179ca0a91ab073e1a2c420882d0ca2103e17391ed17990e7e2008cbe83d7016c1eb409983d6016c8c2806303d6495c27f8055188213ec636805b0f421efc0a68947128a0264292839e83d7018c02a84ff09f631b43df814d00b6251c4a284fd18d6))) (q (q (ReplayFast.packedGroup 6 0x561a5c9c38d072218a43158b92986b0d2496e495f89fa13ec4af488b814e0294445490d871a0e4408e811b121929d622b912e929b114c7c5492b8de225ea06ec5e101b9249e1e39120911b028c53a488b928e2bbc4734887910e22322a7c38f0a9d221e493892b110e122c445492b891e124c4954927891230d2446c927111924b612a8872911b253424485330a4214bc294888d093230d44964c718a661484297852911a931be19988ca924f31bc244892712ed31be449849b12a931b67fa907104423bba347c6670de21a3a633c36306d21e0c4704c6581024aca62dc1c10dd51d7e1178ff885eb18d416b426d8f06238a06ec0dd05ea09b43af921898af052c1854c53a23e0f0c89c4c458036009c04d4c3d871644f261bd137224a0fe47814c3587160e341e846c384de0b5c16a86d90d8530b60c4809698431554a1b4c1587160e44924913c92cb196c36c86b4921b2434994896497eb09644924bef871a0e3ca9d47af871e0e443d74bd58b5644aa57dc38d071e2a6a432cafb12f51e0e12788648f031e0c3c04bd387160e3c5e6d12b12751dee2d3912a89ff23f447886ef0b1a0cf43bd41a792e625ec4b486ef034d059e0e88947122e224c4aa84ff014e0d9409f8bbf24e6059a5dfc38d0722046c08e8b93920e4ca44b14b8983620e0a5bfc9770de625ca432c24d10c92dce1c7839128592ca620f894695f722b426d896895f3128c493c63326e921961288864923f03fc30294d290cb2194577891f084a249a577c5c7071a0e3c060841895db06ec0d9819495ab0e341c785bb08312b4e569911720ee088c7fd4ad395a646c48124ad3843e08b48464ad1829a4b7a4b7c4dd09a225ba54dc5bb082129d61c6838f014a029c53a4a97871a0e4408d811d15052a2631a826f05ad2a0e4819329129929d64a191c911c52996128821894ab28e442480eb022d051e0a3810903291f3631482ef266a1f343284a5183ba0d3c0ca416f82de0b0a51ec4e1157128c62a385a6944f404486c82a31f290a5614a82ab0f010a565138f3b052a3ca2513c293055a3f8a50cc6eb09821e824fdc6a70d3a1baa24ecb9b093a28524f6c6170cbd270616d85590c7e35324bac69f1bd925862ac86331a9922fe2dd956e85e356a417845738ae615d437548b987fe3c0a448c2a5053a4452425c6f90cc1211628e9396902303bc8ee48019002204417182df172520c609187ea90571b84369866087cb02ec1f24829a9d6403c29d900c904b18343098536903b407c3249022903751e48bb45cd8e021732408ca1705ba28f2403c6fd281920065bf8a2705d22efa3fdcf9508be3e3a3fbc219042a1fd62c0830e8fe7063408a47f18ab218cc1de47ed87e644a23f5c63309051f9e7c8846322891f9620f8c0a8fbb15dc1c3446b88d626923edcff10c8e3fd23ecd0231ff20aec79943e587ca1d6a3ebc84923d91f4e2ee828f02850bc617890108f9f12e44c547c78cfa0c4a3dfc553236d1eee11c943a8f6701ec2c182188f43569c22747898972113a3c1c29905560abc7a747818f020a5c15490a08f033e1c1488f608ef7136c96a47778a3a14b4311477185c64ab23b7cb89172e0c6457541b78ede332469887711cd24dc46c48221036d1dc6698876f199208bc0db476f8ede06de0e281c90dae06dc0df836f0dca0dac6e3866102611dbe9bb8d891a62001411192cd1cd11d5e13190928e87140c9524725a5420a1238cc08725651b368e6811286030c0414246cb97ba29ba364c0392b811b1e5348a4f083a295a361c1bb061d1a2e378814109b64aca0d3c58d034d19ee33c94ee8cd719d4907464f8a36149c3114099864602622fbc7011ab1179e0a694c709da06548fa81968bbf085403991d08bb3185432f45cd8c6a1982133c54304cd166ea5e8f648b2f0f3c96445958b2a5414528459585d60bbc5084561826e075c963454f871607f4895450b87fe0ff4784450987ea4012222c57707d9110e51b8bb905be2e32220d105078643ea207d4ab03990e8629885230b550e7e36c8486870f3b841b0c3f521990be6759821f1da50bde1188ea4826304c451842f1ab5242ac14b8f94856314fc86a426b88023c0a134c3f522bd099e0198265845e1c6211ecf111e360fd48ac41fd8a5e14842d141f3961a2cd417789f882b72ca42108b32825b07b41254105845e0692080c27105a9036e9578190808b3b24840900f04423c22006d40f237a1d249e740059a420dbc0028045001a036c9de803302b633c40808d9f27220abc17c8ad8820304141b78297020204b456c415b9a42036c01993bd008a0034002810506da0dbc9718d9f020204b41348ad8825b079c132826303fa22e4642410186de0dc4568826315a5036e022800d000a0db41b58cbd270e2a249bb8d9f1afa0bd49b78dd6808b00141b7837104ce32f49bb82b11afa081c5ac400d850e00146908ca3020a0d841b7837106d60e7c6cf83a115a62bbc0068cbd15124ddc0798d7d05ea0bdc11d8dd70576062470f8a750a8a17740e981f502ca1d24399876f0e1e036c135400d850e348401981f30e921dcc022800d07420e1c08240458e921dbc6908033277a0dac1b783a115de22fc1b88ad3073e367c1438005020a079c651836104d61c1c63e850b0a1e19ac2ef80ad008a387c6de8e13025a35f417a81011bae) (ReplayFast.packedGroup 6 0x4b2031c06309691c6637d884c8e1f096c2d3468f89b61a3a349c1ef0a4614c40f682bd04b23f9483086930446169486346958dde16343464693a606023a2dac1ef1e9a0a64795409f82ae027a2c5c1ef03da0d2c91f454f8d2a1afc3494533840e16cc8ef85d08a5f1b64368834317120c3a17ec1450cda0bf411a87670f1514a6187830b0b0232d2290c6550cae1baa1c8c5530a7e15921c7c6310ab50e2e22a912e84bb117c229913482cf074c0e889bc813f07bc0f6867f062500ae402884c804f009c197832d1585009e5d48335151d006e638889304ba21cc04f838f124a09741c581670056009c00d88f512aa564404b870f11590e3e290837304ba172c439825f15de153a1c6cfed21e2088c834438b87160a1c0b3802b00360e341c78391112614a449889470b16104c2088963022625540de86db01fa13344b484391ed514a614381670056006c1c6811312aa03f429484071ecd14a60b3838f1ed10e2e0b3838b071a49e2290c52102ce0e2c1c692791261148629985210a5e14a44b9805f10e61c6412885b511a91c665fa89728e1f043c07c80811d21194637f86588b6b07640b3888715f6224c44588e7128e2efc09c872b0e5e1cb43b487210f32519c063822506e9047e316811e82cf059c44945b18d5616aa27fc6ff0cb5059e0b3825d819e096c290852f0b4e2f4a0b3c167013e14cc01584ff124a0b8c48382f504ba0a0a2c5caf9013d097604f84c505ea070c04f863509e6098429985210a5e14a41c6838f0826235448b858b04a224ac0eb831906f61e543c2897b04ba533a2c5c87312e6153e212894689ff059c04f853300561c0427f8635098a0bd432d81b318720a0a27fc167005614cc14284ff11ea0b7c48344ff84b2027c380802b004e14bc1c5801b071e561c087809705820af472b8bcc89e71be4921425d840e239a0fec6db0d6d069e38086ff04bd059e0b382e3120e059c17488f51512027a0b3c92504ba027c380826d03fa059c1c8838f0cee2194454838303be14cc290852f0a5221cc12c81a711a9131631a82da82cf249404f870104da07f44548391071e19dc1c68783124a097404f870104da07f41a184c52652257c00d80270056043418a81cf09e603dc12b809709fe05040b3890d11d2237c43d8369014a0204387873302c913fe013852f0432148443788d101023a2c74682590446169474e4167839e050426d92ef0e662a5c0b3886b111a1c3a279c1cf07220e3c33b838d2652257c492834304ba1e0c47e88f111c2319c45d88ef09b6050408e84f304ae2172279c0a524e6568a262c4c51206073c16f88bb04ae096442e88f9010213fa262c89b05be227a136c3451ab107f612e8391071e19dc015838b0036043c0fe84f3115a03e47c7425d924a0d1c37e87830cea009c29783830362086418841fd915a13544b4416786c60da4136409f9276097404f84c50a66148430d816712ee0e2c1c78391122e19dc277897b0bf6450204fc09f15f6059c1c7839103fa245c33b84f125522b54013852f04aa08620fec09f15f62dcc2a781fd1505153e12e84cf09a22dcc4b443d58c560b9432841fd92d20f544a3409f92e6027c290852f07160e3c3bd409f804e006c04f816703fa31141c6838f2a76009c297854f25824aa22a7c41d122107f612e89770a6614841c5861b03fa153c2fd858b228d153e013801b071a0e3c2a7841d129654ec04d44c58b62137449988b4893f1b6435b425d898a232c4bb825d0dea127c4ae8391071e059c489867712a2009c29785b51152299495445b582821364198871884bb249412e886b15f624b224fc38f004e0e2c00d8683098a127c492825d15a2026c895449f82ce244c3fe89770dda127c2628afb128616d420f886a8b6b0d8c57d894307220e3c33b895109ae199c27d825511c616d43fc883b18de4bb2262c957071a0e3c20e87e082cf059c4aa449f8b22232a0b3c93b0f5e14cc29081670c3625dc1c585fb09ba45044bb87af127613744a0849f124a059c27784f7098a1b3cac3896e893f2e4c376888729be241c42082e5093d25be49d816709ee1ebc4bb85fb0a66148430d896e95a3148429785aa92df1484297838b071e2f541c5818f22120c8c19388ba92830e341c893290f5e25dc2fd85330a42059c30d84a9110e30f2499c4cf15a225ba3d7c16712f516c62d884e309be25722d8c94109c224ca0b3cb2902ce16c45b984cf0f5e04f429985210a5e14a412d825716fe249418d92b31276021c46a4b298b620e4451f88ac82cf16c41c88a3f115a059c49d4ad5965221ca0b3c5b116e6133c3d781bd05e630545bf8ad502cd305660a85b10f5e06c463295071249305601583910b6228fc00d810f12aa2dcc26787af037a0bcc44385330a420e341c78621182a557420c816790e6020c0b34c65863616c45b984cf0f5e04f443985330a4214bc2948c6511a92fbe0eb956295070e2c1c79126925b107c4a147fd92ee0e341c88a828fc3250ca9d842b10d516c64b485b112762fd44bb86f512aa134429985210a5e14a457d894725021ff43f085b50f3e239c46a959b1259047e21c811e950718a43158a828b6316c449d8973085621ca2d8c93b17de251c5bf85b112d21ff61b2897717261ff44aa45b18b6225ca262c38f07221334a0c84c498fb0d1462b4c738e06)) (q (ReplayFast.packedGroup 6 0x4b8431b82808f9b4ee41d1475981fa0ba4247811d29620dd22b4c04126a5159e3ac8c208a0f15a428385668873155cab942018ee6080438382392801047e24d84390f99018e031811e8037006c41246c980361b22289c01b0a25139e00d84e682ab006c0aa40db8036036a475c01b23c923a600d92ae91cf006cac748e58036565a471c01b24f9238600d95b291bf006c938413b803604ea46cc01b1451234600d92b09197006ca9b48bb8036365245ac01b25a102ce00d80b2915b006c99948ab8036436a454c01b1729229e00d92ca913f006c927489b803648e241fc01b107d226600d92089073006c41c419b8036066a050c01b0141224e00d8bc08b5b006c2d6402d803600b229bc01b0a6d223663b8bb091130d4446e4887844608bc75b487d9d3e08a47dc486fa0660884760473183ae1cc2432c1ed1679217631984a3287d208e0df8c5a86fb07641be438b88be0e2a14ac3150529207e8c495b4902b128cac64767a89a04f2180c0eb06011d5e29f8c268a2f1c0428b43e580e2549a080c12102010ca62df83e4817b006c11c812d017905a619481688d270dcc4ed469189be55a227dc46322d508ee0e99510827b04b434988d3040e04f427d81ed04b621c449b95ad010a3b1a09ec8d3025a1a4c10381ed09f607bc82d9031027a41841638904827b08ec27d853503de00a429191ed11161a443ab8451027a062c8c287670c4212a44448f7f106e427c7fc829711d91d9e0f782bc827b14c429185a7027a07bc95382d68eaf08ecabf813c8d2313ec291853103da169c58288d289f713ec349825711a60c64491468f816e1d6a27dc6930ece1d5c18c83170d2213ec0a281d9025a02941b481ef116e1a3c43f88d90dea0bbc1be879d035e046c08e88bd23da2332348c6930eae0c5c18c876703b204f434886fb047614d40f78029119e491c51f85f5116e1a3c46c922329c6355c43747578eae248a3b3c7570d26218c18c88588eaf0964348469383de07b409e923f12291a4609e823b26060c6a347c13d03de185415f41158052006408a468b921e04fc451423b8476234a0efc1df244908ee11d81ef03da04f491f812d0647081c48a423b8476234a18dc12d0472097a11dc1ef03da04f491f891503da08ec1928fc703de416c014801920c20a2c4d388f2847708ec0f781ed027a48fc18d8319103e546c451431b83da3f1c0f7905b00520064830828b134e226211dc0250032025c11d88ab03de07b4192903120b63b1c0408863110e217c16382630d26216a11dc019004a025c0f781ed027a48fc18d8ec7115602040438866827b04f448a87670d1e04b40f6820704760e8483c423b83da1a3c75395ad0d1e08ec2c8858d04b624f209ec1ef03da0c2c0a5809f047604f442e88aa827b07bc0f6830b02961d5c03f8691064608ec378813d061a199404f87672566205412d868a902b4a340eb887c8eaf2054348c68f064608ec37881ef03da0c2c18686650296027c3b380250032025c3ab8ea70f2e208c455869110bb136c4b343238646248a40ac7670d1e148c29881ed102a2c123b3c23b0d1e0c8c0f781ed06660cf43b38c57114508ee347832303de07b4494823b06320cc448e8c57116508ee347812d064624a40f781ed111a081c48e809f061621940a5896d027a242c45984fb03a6217447d82dd04761e741ba485d83de07b4096868f111a081c48e830b02962172446c323125207bc0f6903120b64184163890b1116260417788948ef723fc445891a847704b41b481ef03da0b74849903b20c20b3411d81ae8eaf1bc4393926510ad1a3e19181ef11862374378877b1126225c0e992650f2e208c3ab88b7057a0afc07985f50d1e233c04f88c10cd204fca6988c88eaf0c8c46188dd0ef6224c44b92650f2e208c0f7918d111a17d417a868f117a233c3ab809f1181224e44988c1064623743bd88c303de226c45b888d0eae0bd445e489b864623743bd88c30de207bc15e82bf01e621fc66c81d705ea0dec45e879905c6046c978475785ba1d5a449c1ef03da315a3bdc8c303de07b43bd83350616052c44b488d8a6a07bc29182872a051dee3bd88c2911707bc17a486583de07b4186830b0db252da191c2570645187645b88d901322302191c12d03de148c29881ed110e25e419182591212187463e88ff0b4a22f42c68327040e41e230ec9790646221c12c889d0a46009429881ed0032169404b88bd067a2c12191c1ef06460afc4328cd8864723cc12c853503de00a429180250a6207b400c918d0c3a1c046ac8383021a06c418585a5012e0c8c58289bf05be21fa443c1ef05ae0b54368887b83660e0a439c8a101022182437d1ed12092196ac8886490d747b4254486583de217604782bc903f207c42e88c1066e228242ec31f0642225a40fc8b711d60c9444c4323864622dc475832711f50c8e40f83230672230240fc8dd063e24723fecf39051a3f823fcc0290032044a096c8e504a225c4127812c8fc356841ab47af8de2567a3c5c915013e259a096c87111ca04b421289448f074fcc40f945e8ef70c74460468b8ef622bc4bf868b12d51dee37b877b116625b40a092b28ef7163444b868b119d0c6e3bd8897063623023bdc319066222823b3c8c312520c9c4874733929e229c464892112b6020434544b58386092a096c0c10b8e) (q (ReplayFast.packedGroup 6 0x4b40528905027a0c540128019013e0d442c58355012e05040b58233112e2284103823f0e4e1e543b4920d115e1bec452808504121d8a11fc13d06aa07bc01480190dea22c430a9558846700340ff813d013e0d442c58355004a006404b816b028204b405283150a6a148c298852b0466230409f823f0eda1e343ce872706ea1afc36086f505f6090446d82c711fd08fe09e835106aa050411f8083118d08fe391812d014a031a119c00d03fe04f404f83510b160d540128019012e05ac0a08233064608fc3ce4323827a0c5439383750dea1dec1718882847f04b405287230c4908ce040800d03fe04f404f83510b160d540128019012e05ac0a0812d014a241411c87630b0e1c6412f416b828204b4052836903de07b4119868b1146243c0408207074232cc7618eb7035e0b3408c82d5120105060ec81d11145027e0ff813d013e07640e88929069e22ca04fc1ff027a08fc48e809f06920d0c45988dd025a0294312896d1166050446e8081027a0c5438e873502d61354399423f83fe237409680a5027a081c191813f11660d3c494858f0e361c843b4879b047e1b04acd458f825a02940638085127d0c8e09680a507420154096836903de06bc08c832305aa242a1d0c12d040e04f418a876d0f1a0d7611f86c5250d0c8e08d8894846704f445b8889118507fe0ff88708413161c42641ffab5a24dc0ff8683074204f418a812d03da234c11989230b223b4c0ec928b040e1e2a0ffc2590d0610ac00688f70a4614c42d1812d047204f446b95ad04be0d0c47e400d801a14d429185310a562352006c1ff064604f41a68287001a082448285bb0bae161c4bc89130c0a254a191c12d06460c6c3db95ad03de07b47618ed505323a82104c70304110c6e438823391a6021449b42098d9e1bec3b341ff850e04f4006825906be0d5c2988025120a027c0f681ef2b4206f42dd890c822b3a9477782991dad00362c782330f6e04f40f7831b070200341368353022a426c7fa835d052e18744834115846607bc08a861d0b6a0a6c1578fd6822b148c29885a50f6e08cc3d2858f025a07bc0f186ed117a230442988dd04c608242fc86031fae3b5c81a909903fe1d1c9e7400d827a163c11987b7004a006404b800d068e0d7408a88c110e62154752435d83de07b484d8c6d117a098c460400d804a006404b87b704661e94143813d0a4614c42d2835d05e61dac7fa90f9001a3bba3b5c287027a0d7417985230a6216940128019012e08cc43a86ed90aa219208ac7a5050e04b40f78207117a098c08a909b1fae18061578f4c8b1f0b1411986010f6e04b429a81ef0a4614c429581ed1116236c3d282d705aa081c36c81bb06261dea119c6010a6a07bc29185310a5607b42c782c505ea0b5c16a897d0db206ec189877b0466236a2c7c601027a148c01285310032163c16f82e9120222f43b5877b068a0d1c04b85a50dd91dae2c782df117a2424119c7b7050e04f409681ef03da081c119862d27ba0a3c1538f408b1f1edc434812d03de07b443f888104c6081c31682a51f8508ce2c787b7027a0c5409682070dda483431685870ed60a94119486990d221d6096858f027a0c5411c825f11ae23044678345068e225c46e81d102821bbc4814869825a08e409e825f070221a4136888290d304b411c825f027a148c01285310032025c37688690b491bb60f781ed0dda0a941478ea31f8608a47f046ed8f6e18b4376822110cf08a481546ed8f6e07bc3768edc8c03163c09e812d03de07b430082eb05c20bb4442838110fe21dc2fe82a5051e0a9c7e18f29040e187443a88671d46020444e48778c020bb443f87b7025a18b4103887505c20bb4440487583de07b416b82d50db253f44414869868e220a376c7b7051a0a2c79d861d1d6918b60f781ed20be0a2c7ea461d827a009400c8c2c8c0318743008869119118763db88690b1e04b411c81ef21363fd414b8f7504be0a1c0148019021a190c09e81ef06a6187446e91ed05aa21fc466862d0dda04640ea8495273d21a63db813d03de00940f6801910d2426c7fa8c6d052e025c0c48f7490d304b43db813d0472097c3d282070702148c0128531003217f442a8867012e3a944328873068e1692433c13d04da0d4c48e48558f6e1e9409e81ef004a00641108299055e3b5c61685b48f4b07bc0f6905925fa3f122c7c7a510ee21d4096823903da2154176891510ce216447695ad0b1e55b23d2c88b10be1e9404f886104c604b40f781ed10aa0b7c82c820710b11e9648b888b10be1edc14385350052148c00c885505be1e94251845110d2044c9a6859a923309b412f49178f6e197a48ac8570f6e0a1c014801910aa043407b85b51ee9244624a94d08c3b04f41a983450c391ede3db8911050e241409e85350dfe31344264913827a0c5429a85230a6214ac43888d504b225e449187670de21ebc332928892230a1c29a85230c4124361f6875a920f07bc79d8f6105163dd2482c871126e107c4a24567823604742b349038cce247c46448cf9182027c467462d8a6a148c298852b0c5218b446d88ff911622f230ec8dd0c3a22f247ec12d03da24f448c897f0b2202141038ed291f72cfc4ff848f1689013e028804e91f3229c0c948f591d2064a3c9c6cf0f2523c6800829b1fb123be05f802c91db4c142d4482588fe) (ReplayFast.packedGroup 6 0x51846fc8609008e37044f181e707121c1c3a487571a490b660558cff0021098e409840728d21e9a0e5c0ab002214046ed41c78daa140c37184890cc22e020e0c3851bf106e607187f2835f098c37186d50cb606bc28181cb038e06e40e08b810952371a131c1af05b2366c14380ab0022071c37182db2342098c357946b0a96370216cc28705b20a4c14880ab0022164c0048d4f19590b6616c81af052e346a16cc2d90b2602ac008818d08750b661438cef015600440048d4f19750b3601c87b4835f06bc13180ab00220b3435782870b260a8c1468d170bd2188c2a58d24859b0b346a282a719bd0b3615182a51a1d06be37181c705b61b5416c865b24621b8c0e382db05b21b54166865d035d0b660558011234227946548d170512347a166ce71054a34d20cec2230339098e13182cd19d60a7467742cd85460aa46dd42639a36337c14f8d1e84ab0b7c5de423f80720432119c469074908266ff8a4d1b0106be2818b80828b1b5437186608247048c634411f98d231fc09184211396017c61840f5806a358a057c0150046044a055c0af01562e8c17e82cd046502c61718bc881571404281814523fa02ac0578c591662047c28280f523de2d040588223045a08242598de1035e3612104c5010a0647f46f18d87035f0bfc03782510429051605584cf0dba1b540a286b305f905162808503180602ac28080af18b22cc40a280f581ea06bc5268b4b1a8208a468941af968208bc0584145846602ac28080af18b22cc428291ef168202c411681450966378c6d38189052e33ea0a2cde11b4a062414b8cf881eb336c6568cc7044612cc61540ab815e047c055854701ea08cc10481af028a2f22104c6dd03824beca158312835f071c37182d8828b2cc45f5831f050e098c6ce86ad01f709641ac40f581560a1c0578b31023e1b740e085e901ea03cc683825101f608fc55c86ad066e00241889307197503ee08f8251099e06e40e082fd189a4aa4983819681eb02ac2f485010a0647f414384cf0372070407a8c4d032903d605585010a0a511c0578b31047e2ae4356833719de0bec6f040b19a5a12cc69740ab85fa02bc52786dd0daa133c35b83150d0614040578c59127224d42828c411662140c62a811f09f204741b2820915720d4c1a68c0717d60d8c0eb82e90cda05140588b6304aa03ec07a832301fa098427590410fc61e3405581ae84ab140462c814503ae0d8c2818c55023a141462084f90e7e029c12a89c486cb140c37184890ca235b2058c36501621d0494343678b2a302451b82ed17190b3626781b903820d9c166436984b6207a08fc11f05fb02bc28081a185fa316208fc233099e02bc0d0811e86cf02bc26786dd0daa140c1aa86b90d6e296430a8d6d2462382a08fc6dd0daa140c2808c551662316462e8c070dee293c1b38ba306aa1adc62585f50c2a047c62f4367949e075c2818c5506561d6462541a1815e140462c81a105fb31842698c4a8343068407984cf0dba1b541a987750d6d08fe057850118c2316426d8ab88343133c0e081b90342064c11941a1815e133c36e86d50a06140428291ef047e068467c82fd0d6631642598c0319f50bf611f81a1240a342a0d0c23f0a0201fc05784cf0dce072c0dc81c106ce364c1b48c5d240a31845988c5909b6199c55c8195062a0e845d18a51186a301c5f581a105fa2d8c102824a874336cc14b8d4086d31b7436a85030a02300c3594367847e02bc280836706d20e8472d80af099e1b7436a86b31cbe1a142328c5087431404057836917ca38121b3c5010a0a47bc0578e3908b6312a11fc5010a0a47bc05784cf0dba1b5428185a9047e1adc119835517460d9c8fe92cd19ea0e841b48e4b055e34b21d0ce5f055e34ba1b4c4b308b631221b3c3231a1e337c14c8ce6864730cc6db82971a890c6e296851f0b4d08fe2d48501099e140c0dc81c10a8e1ab42d381950a4a14b49ed952108a2481c26781b903820654280850523de02bc11f831b19ee37747148161156d0c6e20380af18f50bee057850118b22ae425981611bc508fe0e084cf037206540578cf91bc2058455c40af815e0fc411f40afa89202ba11fcdff047e0ffc9668cc4859b0d540ca42cb80264f82164c5db0bba38146c98da2847f0ff41f88e46815f140428291ef015e38742018cc0846714041048ac11572134456342098a02515c3488c4a83ff029c94f41e38dc21b4c2e185bf015a19720b5c52f136e0b64367887a82cb17541b341419e4a08848484123884a31fa056c6170c1e14da054c1d70dea475a04fc1830b390066412812309010036006813d062a04b40ff809f10f2216c1a8858b06aa218c430885710b2074c09f80190f1a1e748fb9286803304b40a080a9015a027c006885b027a07fc43c835510ae162c430813f10b2081c1a8886303a6009400c809710a20c540f781e303da1cec18d8ea11d860594079803501ae55dc3838ed30e922ab20a0c09f001a216c09e81ff10f20d5442b858b10c204fc1a88859074204b4103886303a60da40f781ed0282217c0b5902d1aee416416581ae82d704b41b481ed02d606bc16682c9205d05ae0f68d49058e35ea0a0c09f001a216c09e81ff10f20d5442b858b10c204fc1a888590742218c0e9812d06d207bc8f682d510da046427e81ae813f0034479800d03fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23dc114956a91ef3a941118ec491e3085c10a85252a31236e37d86b485cb236c5248a1f05ca28d2476c32b066e0ce455548eb8b3e1684050888291bb18cc095427984f20d6246dd3bf05c60bbc5e34659a53a1964ab08a368cb319646b548d785fe09fc2968d6091ab008c10a48d38b0a14da467ca092a9e2dba466c0f71edd2326137835a918f01c42c248c380de52649b14811902247b2459c6d911650c16182850291831ab42a385730b4922f64b08416916f024c47543078b020c1a459c5850c7122c6a5f8a68915f19fca4948aba8a240323f9c1830fe5229e38081f48f4f00743d3463788720eec31b889e860f0c1c10b48a589f2488a451c31306b522861aa809c877321444ba83b88faf1f5c8ee489d9e32192478e489980120eea44bc4eb0c42146c320489583b6064a444c593104d22162cf86fb0b421a7c441c63903990a6e7fa8fd705363caa3e6cff30f9a3dca440c63509e521fe37c844a90f73fa42038fea90f3082417e40198eaa006212acb9104aa28ea43bc9bb131a0b8c4d948758aea19e429b48738e8618ec29b48719dfa0f14783486da0060f148064869ab2612ba432c48f13991dae3b58c1e90c70ebc2ad479d977a1e7460c467d8036530a13dc27b062619f429b486184f60c4c33f844890374cc440d485f9e161924783485b81d2488a42ccee70c8e3baa32cc65905ce2ee242bd0d308ca436242ac4630c9245c2429c46308c24502428c439077118e631e86390a6d20f6670898e904b055426548238a5a0a12405c17f05b11fce9f4809b025601b22bfc57f03991f8e8d4865e8fa7205c9d547cd852e42623e4c239025a0bfc10780ad05811ede2bc85368f4f008c09547a59d5a04bc74547a1847204b41b8821b0b5a0c1239ac36502fe05cc39a4305860a072a354c69f0d5207323cec2e7147511f619e8a4080a3014423e47818f021e7488d864b22211e76324864d22291e6e88283c521f51e362d5866f0a6d1e2e472865a816704240594781a192431432390c08ef7192429e87d28eeb15cc29785aa8edb1664895452980de14a410a476ba6fa2f0a3b3c1bd032b06d40ca47478db21b3c32d4741830a05e40e5473f8e7e0ccc1988ac28e7f304419e8aa48e770a8c9af47358256072a2d8c5470b611cce86482af1ec51c9e35084ea8e4b0a9c800472380da026a38ed43f0cbe151c472471981c600b2068c0d10196072a388c1bd038603c2383c0a10d651bb6a3f8ad915ba0b945d844b38966268a375c35f293a0b0224ec49d17611b9e0aa84c88dc70a8c15390228d972f749bc86ca8967298c59144698a8a385a21ed373279d003e23484b3001d0f7601981f8801f47143e183dd001e10f236ec56d29411b561c4828088432e6c5d28421175d1b0636086d51e1e088484146d5844608bc76544c38986208a366c22d0d8b08ac78d46c19d5640541148fca8d7f3f3c757822920491a2e1118fe88d0b054c336c14f0059197632e862f0501199e8d9850688fb11f4961466380f20fb232cc2e305de2f2a05ac0b52a4119463c088f11e5905ae137834302d5153e2fd84e10a9d02f605e824a8c4b06f48f3919b0b7e105a30ec0d303951826abc844c8c07107459c45f982e2072a21dc039087517967c78f8b08b23e522efc675068e1ada2dac0770395168e0ee814b068a06422c9c3eb07d215fc264458f8a8e32dc3bb85e30bca05942d241f58c66128c330404f8a8607d2004c009009d10e600484388b17002447c416580120592290c0090a4115ce00485728a6b002450c453180121e82297c00913f5103e004840e8a0b002436645038012177a280c0090e49016e004805a89fb002498c406d801201b227cc0092b4d13ae00495a488970024ad8443b8012476205ac0090169100e004866287430024a0d438980124a821b2c00926190d8e004931c8647002445540e9801203a217ec009114d0bee00492a285b3002458342c980121f2211dc0091131082600491cc83a7002441e41cd80121baa0e5c0090399071e07c849b153107060e9832d2b3208ea0d7c4152589051601980311e5502ae2e791f2802317a4a084009802200ec928800880cb4c7c62f400980ca004436a80090dc6165c32c89e30a0a02ac2e78e890c8e559c62f40ab80ca004436a80090dc6165c32c86e70bae140ca9f40658022165c4f18d290dce1b542eb8a6700121404282844b1ce238b47278e6d070a176c2e78c431c7a293465c83e71b1a33342b58229035d00460328145001200440e08cc0802302ac008807f16be03cc52941c1815600440e580cf28f60b0a032c1c71c1651846fc82091bfe101c0e080091c460b2470e854105b21b9c36a850513c6175c1e1806485b30fcc2b684070dce1b5428283bf13c6175c69485cf12921d143e6871100160f6a104c1c71c1651840e080091c460b2452694491972360470e8cc1045215bc4f18d29035f07a440591e8828b278c0a280091c4614f469481c71c1651846fc81c10592101c6ff8a4d289232e46c08e1d198208a420085cf03d224ba0a2c1af0a0a2e92032c5cf185d002616c8009198232e46ff80ab0022140c0e38e0b1b5e48c4a3084a71c3a190c6fc89e30c120efc29d8d290aca4704409400980120b647058503028a2e02004c2d900ca002401882fa80cb019c032820885f7515416c8e0501b2) (ReplayFast.packedGroup 6 0x240417b448b8916297242cc8591ddd2f361d48b8083a7032c0e94bcb8bca20ac38084eb0c452f1e122952497833f341138ff8977f22ec3474bbd8c6650fa5dcc0eb062122464488ff90542408a399c7331fc92e663818d58972f3fb486082ab21e52e564c6828297273b7c7f2822f218d2e3621589ae8cdb22ec208433b861a0c3c106866c804f009c19d8b8e971346fc8a64a759f1a402414b90a2929b29d4230894c94eb29d47c74b7f84563c825b9cffd2231294677e822120f524961e189248ebf14b452846cda3224402362c6c50ebe1b325afd1130b9e44425a9d0211f5e0a5c85a4a19885655323f2c7e5137920f650c883c8a17142c89f84011e092d2e29f85531d012b1622a84631e611a46348916d08ae3eda348c45508c63e920aac691158101e60aa807893cf406c799845d2045123e562848f13cd2d0620e8ba48ebf08c43af45e1a03617847ee4b118a8a45fa53ec6f50ac10be675382f893c303fc07e89e08e7f1cfc62546518b9e403214ac2950ca11cfe62a848f149d03d67c6904901ea44e219ac73f16862c4419a8a7c967b1a8434b88829653508420a495b8376256a58cc4152a1d05ee0c3817b0395133620984330b7e359213dc1550999053e0a7827a82ef060c0bb81ca960f55f414248b38dc222ca582c2832a1213f2581c98d00592bee2d68483079a121a4c6c0e7131911ee23d847307a12be652685a895df47741e6932893f7218c05045e58dca1b5c33045318a62179423289fa90db21b48044aeb9ee23fc414b90968b4b151c2b986970b4929ce5398c7e8f1315ec1f344c3a88a14b43c440e9898603a256ec57b07d92abe37c865a94871b8436993589073290c5cc80f7155d15fe41c865e8af715ec2bf4ad5975e56dc4d74ad1872214fca0f4ac3a88635342e1868e956f0bbca824aab867a0cc45cb4aa5891e2eaa10ec41308224c440da81c3043929de53b87b2953346747704a978df21e2a549c6f90d6d220e1b7888295133c5c0ae8faa950b02342974a8389da06623e7c4a923da1f3c9944a77a6221662539ca69091e3222533c033006a3a52531c9c51882109462e4a5386920782528c51f0b49073e45d841682d3073c07c84e102d129362a386a10ae6169a51bcc05189e292c62389118dea24424b7d54900623ab24adc1b30321071e0e781c6815714ec055491185de2442054c2ef0151036e09e80da8643075c19048ed91da256a33cc559239506762a1819c87ab1bd41ea42778cf209da2f8c5f112dd28a6090926e8bbf1bf42ef4a25897214741f680230a3e113a447c05d00ae017c006802c891b16842cf825b001a14da190c48d111d07ae11781ea81130c840444a1f89da4c2245ac13d116922b6a7b88ac827704f409d40f58aa603d250cc41f263e295c24a8c6a941b13745664a0589c62b024f9c553207d214e15482ab1ee909ae135913a8ff727cc42987fa93e744dc89e84651f19252e4f990d291a7096c00688d287e30fc44a549fb88b644d24f9c3fd21ad0cee608833b1549279691484cc91c753dc47149e385da303a4edc2eb05d2297a4ebc2e9149126ee86983ff1dc11e765ec879c84ab09544dd8a1505ba28924ddc2e305d22df24d9cb7705ba0ba450f40b18162293a4d3c2e3179d263607581ca84ef09dc18644e389be138c6414981a6923dfc7fc8297213d22e645c913681332dc45ac8b6f16ae02645ad497f8b5a120a469c89b11a514c68a092410bc903a6074853092fb18cc425489fa99a280ca828b168e87168437d889f01421d0a4bdc4af036d25e64ff8b4f05de2c4a4bbc95d233d21ce43981cc92d72bac4b58adc859f2c24167496792ce27d24adc95b14ee2c6235cc6fb0d71258e4b18b1292e70b041a5828492e330dc59a8b0d14f62c0c3c0496f860609fa03cc07907d125760498095005922de4ae89f4897712ec2774127824e22da059c13d01660b0a4b6cb3f13fe1264591496b866a29ca46dc67511b525a636d86b892cf281418e89f292c7532c5a8495f8212042c016495d940a0cd44eb495b865e0cb454243778dea0dda3f0c7e106bd255e31c855a921723a448549558b6e16e405694c292a74ce422688ae92a305dc0684899887222624a7c4bd09dd1d660eb87589297283478240b3821602ca0cbc13d032e066401c88e8898f055426349499d5e08947e749478456087c767494591da2a2c1998a929287113441b49419b7235e410f8d18927f3b7c7f2822120c124f683b8ef504423fea30dc5470c3524ee33f94d8927354b449c8ecd043e3ab249cc22504563f3249ac3cd071d249e2a3892692670554331493180465092284c5091d5124be08d873087e30ffc1f88efe925b0824087430986120d6c0a692129257316462584d5157124a600e83bc924f13ac30d43c198a60f044934925a0fe088478349238c76156a431c63b10c5111e22381169243418c770891f84423f9a451c18911460d7a48ec6d70dd2175a48dd0611fca088c863486f90de3f0248bc6d1286924561ad835f04de0c4a489c3f31e25243e111822f1da124365c08bde91470ad445142f9960a0be4112822b1fa51b3675686cd1de5242e342835a92132d4c8454907a0de087c86349058b02085a362d1130d8a4082481c22b1dd92406116822f1dbd23fe11790d691fb3ac41148fd091f312bc5ef48f7aada)) (q (ReplayFast.packedGroup 6 0x16a415f924b07a2013441f825e8b9316a424f810b244e55e45c085c9165227222e4d1e3243e24e2095c7bd16321e9c0c085a909da05d434e86a7052a2964084810b063600349d882bf18724aa42bc942107a20134607883f038604ac33c925d0b912c663d3818b0b5213b418d82950216462c52c87bd274e47745c08ab51272097ca108b189653105412f47bd8f4e0a542d480390f7a514ca7f47bd8f4e00e42d4800d0f7a127c59493ed0952082c57d4b298b521ef424f83cd0f4e00e414a831b021212a44479579165248d4243919f28e62b8c15f4b29a98e19cc9f38c388f7b1e9c01c829529fe16a418d87a70072462c254869d079a0a5408484ed111e2ca43de89c89653511c9f3958895cf321c4e444d989b229fa572c08313412b8e9f4809d25520a1256dcb2917e92ad655a8b308f4f0b0c14a47258cc61e9c22242958e4a0a5408840eb850209fc075922095b302045704993810a264a124c24929b5214e123825e8cc7198c5c984448bdf17bc5d3429590a60a5401e93e90225018e5c38bad1756018c5be4295852a214c9f4831b0b520a0c954805d28e52ad64d1842b1699214e2d4930310a5251e4a3893c92572b6c5728ae115c62b9c4958ad890a71c9418d85a910a6467c24f82db28fa463459d48538e4a16a418d8a5909da02bc22288532af251f4505918d070e2e8a429cb810952224459d4295852a2cea399cab5174d1c9659d82a18e66323c15087251e590a86150829f1e751cce39988531fea0ab47954c538da2314a648c3ab0ab5323e151829d054a3e1a4cfc99f21c52a2e54582ef13b127eea9589fa958b2b1480e84571e7507260e486e90eb505261d585c3082101f60a4807c99174c6ca854c898eb6104c2e183ba98e331c45cd4c8791de22ec3ad4c85a3e2064a63ed15b07ea3c7263dcfab22ea11748b2479b8f36440263bc17f02e60b625f0c017291920ce5f090110a7a4032074c47308e203a2315c8ef082d046e315811b106531c65d7842d135d09f61b6827c92ff082c9f6897e8bdb15642f64c6f84ea223a531c5571a99144e4778513082527ee63084d91925065620b86250329273e3ad89c889a7272c4ea84d3139d137e4fd887282ab137c0aa49c99392298a0c8c1bd036a0642633c49b1411286603a9424939328644e4841d13a131964ea842b192d23be05d88ee98bb105c05d844483fb1b4c0fe4c59931a140224fc6d1093d3146926944692470ec449149318892488c49894b2982306040ba81ca8b931a7429784390b9116b603e85ac97e344a41fa8f0687170e2c8814be18a8a14fc8a249fb8db627ea495c4d100c50c3627c922881bb429483e912f01ba449a12ec25d06190fe61fc90fc862f2f84608831717e1097612e8c5104ba44f22f7cc59174505560aa892a8717440422f9108861751044c5830a861b44dc1c5914086170c3418585ef29492b1ea578c0689bf24ac26884df158d316e56684d3158d28165028c4a98b313445d64c57a38e308255fcac91336109455f4c538db21b8437288728cc715dc3314c5188b244b259dcb3b17452e3622284f107e12a965528a1496772e345d74b0f825218fc074932896032cec587831d1601313e0be8722989b0a2414e8d14989345148988f90988f3a547808f0a954f1bec09d85d692c72a9c4b14c1b8c9619347914aa7988e306c19e8aa6988f0ccc1988acc947b28f46304c45a70a19fc4c5460b8b22182a607c009039601cc0164beb87da02ec20b45b580e616d217dc2fb17d527ae9ef918288fb11f44f589dc88fb0cc423e4bd1896a1312494c32912512ede5e882e3181d2dde2388534946b129c42884869367007c061898c8cfb2ddc4d98a3505be2eda2dcc5b708050a4668c82911b3116de12d800d0b6e16e433e4bfb87560ec4253495592aa175a3f9c09d013600743f940b18162301a18ccb5118360c645fd49eb866627aa4ebc25b001a255428a4991932254bc4eb8bb09887215c7b24c01aa622ffa54ac0810d271a4c54a89dd05ce2aa24c8c9911801306603a83ec8ed70cf4198876a972701d40e547278e4e1a5c21c848c94d72e4c60c8a6b1475306617682e91831307e12887b29503301c5408c5e97bb55e42544b9397622e441778a1494d70bac5354a9f94820bb460f491b953e435a481c9031726246a516cbdd14820c9c516497392e60b0a61ec18d05ed30e615f93a105851f963f28c069863004c1dd4affa5fe30c255acbb10936285253dd1ff21ad270e0618208933f439432390e88113267c5968a7b165e2cac5708aff03a202224ccc9c3010e02144cc49c3956a02044e14c35a90a3baa5cbc18b013922464488b96912f225c0e64c338b76096cae192748423084412540e981d2072a617cf6508c64362616c5cf0a0d30ae0c4809c876f18e416d43b5aaf20ed41db855905b53056a1494f1049530161178f0297eb171c5fa405185ae014416a4bc197823014845822522253016118822920e92f067668f1b044e3bca484cbc1121208b4111907497832f048104bf58182092a5f5d2970a6d20f641e8d6c97bb0ccc18c8a3297b3073421c864089cb004c2724bd58c720b5a5e9d5791701219e75a88671fa92e4e113822d1f8918263049384920f539c10580e101be034493a4903920e3fca17bc2f71726240c7f949019906126c64c42f79726) (ReplayFast.packedGroup 6 0x19f636d8935243918b62a383e50a411896a3183c08b173174a2343e58aea1e32086c8a11145022e0118015041a02f2000c08b217600041e190ab215a001e01d858a80033f8c086803321563b744238fe3021a00cc76e80351ec242ac000802f0116003481c90bb0aa614fc6da85cf0ac61ffc3d18773000e08e42c590ad10260e8c857840500e20f94650862502fa21e22c5c04d07960182086c08b207242ec2a98fe30a7e043476e858b217a173c2b188090ea627ac386458b821a3b7496690aa821b3f8c85d90390aa6022c29f810d0ac61ffc40490ab0f461d4c01d870d050e426c6138f610e2615a403090b107960f3c8568233216d043685d85cb0b9e42f408690af0aee42ac1c9c5490b4d043685590bb0b9e42f484d8fe3021a463414385cb011600342a48e6f0726509c110905f0af239d45ea8a97141609344a34393a0721d243d188131a8e42b2086d09b207242ec2a98fe31ac6193485b90ab018b15249a6408ba07242ec2a98fe30a7e03141c990ad008e0f0c045810d0e1a1d243a580cf0f4646cc76e83a31026158c20290af083a1c542cc905e821b04347f1408b9fc6022c086c033019e3b72045c28721760e4c85683c32072011c0628fe30a7e36d406680cf01a63b7484d918d0546080c7b08813007210ec104810d215e063485c83ff0116417c316807b0b150e4e855803b0726332c1e5825721360b044c882f50cf9332e1e5819e93d70a1c7f1909b231a1d5c9ee8f60908f4b3485e41d383a627aa405c635155d1eb6a3d86b125711c4e84d8287003e004c6da918d1fc60a8c7b08847021a202a30ec0cd0c390e469e781eb0e9614349d742e18a76158c94291f28407154c3d687a30e261d4c3ff820303f20b841c849e3839a148495d819a872f12241cb8b8093b7297466589db13c5332e5d882ef171d33264498c38998f1bec2eb421d93920ea410e4195832a46aa662c4972a8932165c084a901911a2e832868b21bd23d60068017003e4fa447a4c31990a0662526c3950d7a146c61847078a4a147495d870688e711cc0e5437184360854292857d06e208ea374c7470d65049e09e8127233d07f637086e903fa29344b44cc38066352c7194ae595ca2caa660c22120d91f6e3ed864d0c9640a2100c939040132fe911825c997b23b43c04cbb84be4fa405e4a8983322a2453f4cb9a00e115c7974cb38eaa4ce49744cb18fd20e5246ec44b11b90ede2cf85a1076d28c62bb8a30995f08643f048ff91fe3f9a656c209021a103a47fc8ff1dc132ae0f1841699533ffc0644ca79d1a3a741118e8a96f30b8c1748b7892d31b4c4b44ca58822105c0e186629947536c3ad4ca18092030a643cc87209a453a64fc9230e85139e49184e68b03086410a858128ed323e6208b229513323c9968a88991f3dfc779815f221d31e624494e3191e23ea11ecc790479327689587b30089326e5d18427175d324e3478aac98832cc42138b4c86c7256c281895b06c52d8e620946716c5323e3198d5c88e711cc42d4c878aa215548284c798f662f7a634c6d30db61ad2627c239025a0e3c05c80ac9287250c16047f5a9b61fd42814afd8a862bf49e74b8da03e173c81046238cbe212c3114b4988720eea06ed0d32206429414480dc968313c45c6850a963711341604aa38d2e1a845ec4a7996a2138453f496ba0d63fbc11190f4928b5394a4088ba8737152c1cd4277a3aa09da476c8ed12890cae1958a79065a2c2a195c32b066e2a8a4a2c94512d52c4612787b28b4b1b6436785a490470bfc41194c4955b2e8c5a08bae89b32d2426c8b3084ef09dc29b48fd84623ac23bcd08f0ef223f2487c54928511de6487908e8c0707e45568b1083ab2cc43018b4c82b7056c58d41a38346313c0ea89bc86eb1de41ba4c5b84463b52627c1a3147531360d580c680334b8400c49578b42167c4ab8446926324c46284aaba4be48d24a2caab12891d6619587589613272c36acb09189509f613e86d489af320c26b8c78981f027401e8c4e821b05cc0864be780d6030a5e1d5331fed2ee627c8bd880b718f402d4983930627725c9c41f174927ee16f8bc2929327ec4a44b2983b2485c0634b1993962c2620f8c68958f4bac64c4a8b95162ec24f2c531174d1c4612587110179270e14887bd231a0db41c4497180ea073a475c53f2a961592087c20b1386043a26ed3a90f52195c32a857289a3134426e8c92888f0dbc47540b5816a0b2a148d30b0541053e6268290805300a40a740ed889a03b2055c40101550c861778320863f0c7c584415182a2111a491c5c312450846378959c817302e41084807868e201a124c57d04911c660f787188f6f07b43db42018cbe25c20f3c1e7040118de36886369277139c4f247a18f420862475c6fb11d52156232885482af055c49d492f85c624ba450c25b114121865638c0c81db03b4430494998b62b024a3d2910bbe39d2091c123139524f683982211de121d652d918c8f7b0a84a3e918c8ed721d498d46938ed61a4a3d3c3ad0c5516b64a389491279058e0dd81c30b590586095816302c23a4225ac4b505b51726106888e863f0cac18f833917cd0a561408bb904fd04ae7b190c302be3b7a085c5a9052a042c3d394530255042e3d38039021653fc14a412b807253fa085c7bd0f4e0a54085810914b204ac55a85c90636))) (q (q (ReplayFast.packedGroup 6 0x191c8d487b8815715441c283c70a823e142e78f2d0a863ddc3ff8803101e0e447a282230a4602ac0f483fb07fa3a4c7bd8f8117ca06e47be87b887233ddc01d8f2d072215047c293c728e63a4a291c22327c90e462a08f85072210040678e928723017c2a08f850722033c749822f1e590e467bb825b0a823e140678f831d2614ec2e78b25078e3dfc9a78f2d0f72148c1c84565807649422a0c54100ba49447bb4541a4d63dda291c6491ec50cae1958adf17160cc454645198a32148c800822f2239148e11582312055146675a8f25045a3bea144c29d05120a7c79444fb83a205b439b87390e5a1c846268132874f54cc1d38ef089eb26645728a7e89871f6c40e8fec88cb11949ec8a5c88cb2edc52f414f800a1aac26e4005800a1b5c3729359029e1192248c6490f71119624b897a829f00141e786d70dca4d640a7416782ce26544c1445b809a4b9a21fcc55139a107c63544078a8e1c7444d8520844f089c116821f1e95089e79c82271e4d0fe637f85bc878b15c490c876127990eb620384fb08ca116c8b443a787f2440a1b1c19106c50d0604981711126034219fc551078a15920f2c40100833ac404d83fd1e3e010478a81b9944a470c00a8017098501060208f23009f00ec8d4404180823a6c01a83fd1e3e150c04d8587055e176c22e84b128421de43ef87510e9e1ca440b91e109ea520a020c19f00820f3c78c404199963c34020925707fa3c7c0cf925b0136289419f8edb1e2a3c8c0dc81e508aa10fc3e58753009d0cfe291809b01c6296c15a8ef7045a0aac19f807b005a0eb453b433f8b0e026c1fe8f1f0a3a148c52d82b50556038c03a955b0a46147c6698c11067e13bc63c8c69280a13cc0348f18867f51041f18cc88557075412d883a80eb01d447783ea83cb0e142a181e50136161c2c88589045a1de477b8599243e3afc20282ff0aaa011c76d82990bba14643a288170f56181c1d18491074d06e6143829905563b6c0dc8ef6855b0adc51c409b87e6026a0f6c4ed1315026e3f681ed25061fb40f683fd22ba026c5f291610a821c4c4108f9f0c16056488682ad0d0e00fc80c8035045a07ec3a7874d0f22203c1a0833f06e60bcc44591570792228c63285cb2b7251cc2b790869147096ca9d8b01083a2d52445c1ed0136118c5a14821831613da389c1ed07fa45740c7860b83da0ff48ae809b09ed176e15785410bb6117408187cb0f861d4c410860b0fbd026e06783f30fda0ff48ae8be50b0e026ca3d8c68813700fc663809a83db100448941bb911607b2012c0250e25019e2a18066821b06f40dd4021821a303a009c02100251f8602f8ac286470434191466b868e19aa2e0c0bb2b0902e62e080b880ef096c03b45f982fa04342fc41d3821a074a3d3d413146918de3728636811f023c4bf4513806e144a393cb7711490bee09e82fa8027004c3d346258df61c9a266c10d120d0cee09e833a88fb06f426642e588fa22da129cc5719ad07b631a88ca82c30fb44b883e680ef16a42bc807703be0d1c129407783da058446c807682c315e4127821680ef01dc3f09429274e16a4067865f00be49ac12787b302c20f043128d4d0d1e55e40468a0b198905860b0899129720b920b0c387184501de12781610efa15e410c80770f664dc402f861d291e0924252416180be12bc2bc821900ee1f8401193710df2202cad795150c3904ae0b0812b1dd205747b748a183b6065a3f0c547285114ae5e195331279136e6608ff0894b017c12d841a876700ec1e78060876329e459f42018a924ff20e4ca3d140905260e481490b8610442ac868f17f650fc21a41c9882a136c2e1875b017606d420883b10ab20ecc0a481c90a56149c292851b072a47ec45085a70b56096429786a90fc2100c2528a1d032e0802450d12b008a2cc23f0cb3d15451b7697382c289b7170c29287b31945101e27d8c7a87f7173c20383f3271210bc406406787f6019c9e786dd0ada0fec1178cc309b62bf204dc09b2b8627223dcc7e11f2910be3dc842e90f314fc2e7840123a607aa3c6c53f0f191f8601d86bd077e3e541e783cb1f623e743f087ff0f461dcc7ba8f3f074a08cc6108467058e3ea23f0cfb71f2a0f2c7ce85511e760efc1e78fb10a7e15943268f748f1b011c1018812858f113416380008dbf00dc8f145e585160002273c4e710e514f612d800d193d121629e85070ac64f1432489f288471c3429f874b2366158c9e28553209d0dbe4d7842317490db60de81b503250dae09282d4838b43648698459219d06fe5168966836f1d1c254410d821a4f520a7c1c50dca06dc5c0849707961212086c07f123a04349669386821b096c1b6878d029e4ddc1b686df037e0dac08682be86db4ddc1b791a106d621e40db85e5029e0aeca71879d1281053e9bb836d06de0dac3f08a0b1b3236e46bc8941029e4fe243cd34f00091f869bb81bf06d606243f0476f975e096c4d742cf863e1dbc34182cf064e0ccc5c148479972402241dcb311346107c59c4819a3421972124c4110492104a3c6c6e509fe4d5a0ddc1bb037e0c121c9c57707251a362e78ff08c8b07bc9c5807b1605094e12982168ba300cc568453385860a845d8405580aa163437985b3064e19a42e886450a65174633486f32682206441d85d10c921a3238ad4050c711c4e29b88a90171) (ReplayFast.packedGroup 6 0x3a60a6825b001a064c0c3885d0f4e03a40c68659038a2c220c6c79d1375061e914817b836e1b9a03ac25b0206174c006825903c2015c2bb805d12660d6c1e68a7727360c04457933901de01d4239410389ee174c0bd83cd030e0c0425c818d129e096c100857705e20efc2ea8379035a312c4e5825b0dbe12c40818ee0835b096c36f9315189206b462344b184b2096c36f8103188e1cdc6064103820602140d68c49167d0de622587ce82f7253c2bb82010b5637b49cd85d309ee13bc25c818d0aee0bc441b83d10cbe096402e818d04b61b7c2bb82f1001a17540b282510f6605ec4ed80c929c61ccc44c8fe682f7061c0c6857706920b041bc82d3020201d40bd43798c821e241d48a1882a3174c0a84301903a511a0a8c5a104b600342bb86a911ca1a7c37287cb0d5a1ac418a8259060210e43f6877118a20de41f181510847223c6a643798aee43ac1f68015003a470c3fa83cd04ba0c365c088b9146d0c0635486b10aee0c042f58c51082e06f408b8c188603096c00685770b421a7c35887cb0d520c0412882590dca0bc40b089310b82105c0de81b5022e0c343b088f5058232ba180c8e50dca0e242f6844d060213240b042f18a8e0de20d6c5d70aee172c01981ad04b229dc2eb842305e22faca2342f1a31a0a1c12d800d115e0d641ab85a10d3e28fc372830d05e1108e143838928fa289c15282af1ec906b629f81f908461d2c8d984848207096c36f85cb14ee4034a288fe71f7a400c2a981ad07fe51d480585770baa174c2d888332022158c3bd87ff1fb61e8c3b987c319ae308420282c507ce0fac25884b90046401c13e84f90206510415a8f2e835b3ef42a990031f923f9c128825904b61b7c00685cb05c2403c2bb85d50ba606b4321871d071e141c274862d11ce1ffc31a86330c5e40443d1877b19ae3f6c20283e707d6008c27c894109ee254a0d6c5cb1f923ef42a982e1201e096c00685950c9240442a385ab12ae1ab45e181ac8b2b3f2459a89c718122d941038bc3010216545f683491579251e01086ff04b6003430686131136175a010c25b001a00844a3860d0b3e101e34b8406928f251ca1f882b0c6218cc96684492a1e0da24a3c0210a8e1bfc32a852f0b55008696685d30dfe096c128930700420e2404e93e91283196c3a38635160e0a02010c7470ba61bfc12d81650c5e18c424680210893570c8fd4021a7d20b2c04e86330c5e112c006939d006e23a4a6c844911ba1eaca0b8021057e46344f2493d80924b9a238c4710399141631986570a0a121a49ac6ab0a42186a2fcc6ab0b51012602580490bf106260c484cc925b1cfc42e8ffe924f16a418d861506aa30e248ec5a90e522aba489c09b2285241e75284011fe523062a385350d4220ea31cc00d198e272455a88ef0eb63a1417c431d8c72059218bc317171e2e1418e8ba8916f4c4412f46638a16198c1f848a5845a087c840451194ba144456048a39146288c16e8a1291470ba41718b7a8e6f269c52e4459839a19cc39b43ad88b20eb47d187b88e1b2a544c44229994e08a41178f268c071c3430146019f5e3a641178f328b8b2a84279429b8b8a097a14cc29b05321ee414b800085330a6430043c59e863dbc7b58e91078a3da244ccc6d055e3d0c1108e908b8b17141254897896a097a22cc3ad18f61ee422c8fa091170cdc07b80aa910b05246a68a9a90e71ab43ef4341932e2acc2128aba800b00141a04407800a101a273c00509cd216e002892c8a7b001429e4851800a31da2dac0050b6920ee00289e290430014656461d800a1872316c0050c59049e002812686c700141b1481d800a32923fac00516911fce00288968fdb00145dc47df800a249a3e5c00511091eae00287f289bb001426e410f800a043a331c0050cc51c96002872481d30014074430d800a0c323d3c005161d1e460028c108f13001462c4727800a1c9a26fc00509bd189600286248e8300143a04775800a1e9a391c0050e451dc60028bd88ec300144524751800a2e523a6c00515b91d16002898c82f700140bd45a5800a16923a1c00510b505de00281768af700142bd4739800a2a1239bc0050f111cd600288c08e53001457c4713800a1d0a354c0050d511b960028872860b001418246d7800a2262343c00512a1182e0028734877300141dc458f800a21422b9c0050ee902d600280b481a300140684535800a163a21dc0050875002600280088873001421c4165800a0592290c0050a4114be00285728a0b001429a4503800a14ba207c005081d1406002850489fb001428144f9800a1402275c00509f901b6002806c8933001427c4493800a13aa1d0c00507410e26002838886cb00141b242fd800a0bf216cc00505b10b2600282c88477001411d4209800a08220e6c0050399072e00281ca89172bfc2458499092631d2245c48b14c111ce00284728c0f00140b8895f02fa00222eeca030aba28022edc28b05463d722c8c2a50f7116260028b05004626ca2b8cb1d163e48b459040eb81d648fa2a0c1d70ee10da61b4841a89ff00140de82430fe913a6002943f0c5a13fa218ca1105ba28821fecb7908850e460ac839114962784508439181ee03e45d04249a6221ecc12440ab9f063ddc01d84311eee00ec2748f7f078e15047c285cf1eee00ec79685431ef21544055855f03d3)) (q (ReplayFast.packedGroup 6 0x37207dc2430429037603e834d06aa1abc3528353001217a413f82830242008c00b884903de188438391a90436209c1b38cc5190a23dc07d407d801217a403e851d0c320374424828304fe008c090931704364fa417c889f198a321407dc63f2aa20aaa061c5bb0185037633a92a900fa152c30c851d001217a40f7930325ea4afc06e8251041a03eca3782810eaa282c00b8be1190a2bec953874105ee2ad207dc51b145255e444792230952108c662889f1322276c3cd886d045a069206ed3030cea4aa412f8cb504321bec35c8a83004651c40f68281109a2bbc1cb84a90d8a0aaa03ec5e903de01f444d8cc680fb0374351807c81bb002406e8e0d0331037606e83d92551037695385e91a0e2bb406e9473002e0b6c14240dd92d24a9c2f49303112e2b8a03ec0af21de01f434c81cd2606097c07d812701ba0be455a40dd80124c0c12f80fb015e3a1406e85e9050a005c011801f04361494320821d00c1049e0048e0d032217a43108699039a07bc95494f9041e3a1462987710832272207dc5e90012188434c80af27d20b2c07d8037107d03ee0f7871505a602e43a0824301820fa445940dd8c7e0e5c25486c5156901f62f486d3003601f2057c6a10d2e151c00281cd02ca53c203ec12d1ab2097a002c0af0d5a1aac002807d232a1b8451889ce80fb001435686ab033201dc07d9345233e037405786e1027a151c34b80091462169c03e812702c2230445a953882c301342404127a4ae28c435686ab0952032e49c8c371661001605785e30d5a04f4355800902c205f40b8803d032a032c0688005024e4e9c320419582c200f407d8689015e178c356813d0a8e4fa45734161819e02bc2a386ad0d561d9c3508d59182a097a07dc5e30dc21ab409e86ab298e28fc38b85770ab218ec9558195033101f68ca807d033204f44af92ba81bb1aac356821f0a8e02bca1486e1001228c47ff94e3074e033c01b9303197502be2f186e10d5a04f42a3859f0c4a314c356813d0b3e096c2a386970d56002425480af027a531c2f38931036a073a057c25b02c22a6c3f4881e8013184c00486970d5a04f4057859f11ca0592057c0090d5a04f434b86ab0c1a184c30a86f9015e073441d844b260625f431887b70e2e4aa414a94c71806087c07d824501b9087e9668a590331037688180dd2016087c83e42458bde21848d190bf05ba2f3c22990fe81f744dc2f791a3220102be004861329e1006e12d800d11350026309860d00121b8407d86150c45002630a801b0d3609140bf8173272a1be4100844b069a184c00486330ff2103c47281c30b0a090c27e400980360d4c34d8201048a1be43198a1f0c2a245c2258009015e0fa2004c17302fe18cc14d840b0012182a14dc433116d091612286150036080448b834d06a60a6c02f958915a90a6e6388421016e22f2122c24501f6006c34d86f90c2a080448b834d08964db43198353053623ec5398255186a173c3e6429b869a4db41a990b316a6173c400878e848b006c3068613048a04b41008631004a47ea122c947019e4c1207dc01b0d36183430985210b6e04b498280cf01f504b611c812d115103ee00d834d0d36148407885b70c2a4c1412287f911c20aac02f80fa848b006c3578245269e142c49b424580361a6c29085b7260a1abc468889481e30914a8b401b8c1a184c30a86f9027a006c33a92a901e2195441d85b911522f1ca4f9305015e076c1b140f180364aa41ec801b25f61854954867501e246840578bc710fd06b645481759136097a078c01b0296519437c92a9027a184c425882b11ca083c2eb930480370c0437c8615003605d40d690ef12fa13149b6830d0d8a122c18086150df243bc00d8175035a066414d897d098a4db4601882b027a017402b88e901e218e2186c8fb130224aa14dc01b02ea04f414d43018df21854309860d2606006c0ba81990d3204f441d88a91136097c14dc8d128c905d60ba801b0df243bc09e86130c2a02bc1b882f9053625a48ca8615015e1be43a6875b05550a6e00d8613027a05d430a80af06e20be437c8699039a238415541759a0e006c37c90ef027a184c30a86d90dc218cc47292a70c6a05d40c09395015e103c0e184ff05f216141f48917016e2ad200dc3d90c1a184c180813d0036033c98191fb00d6251c14d4301819e149433891fb0dbe02e4469930484031a9434d81cc836f25b40fa88fa835b256c35793ca833f184430c88ba83271be4374418d93462c8c2168b4c830f19d4a6e417b879e067a025c04b25cd053608584ae825304a41aa849f09e612a2081c747152503ee088810302e203ea081c11105f205cc07dd39500724af403080df0c3903a6244865f092d01d612d82010aee01d41e8804d02060bc436f85ab1bda003412c805d01d20f9c1de80fb029a130423c8164829b4a5437340fb8cbe04a423d825d08ca063465440e9840215dc1e882f10cbe1b7c2d58ded27360c5420583a901f61114074835b03c21d0c99c40fb804632fc18640e9862a108c1b28b811172032451b894306cd01d6081825b0dbe174c00683cd0b1601d40a680e9256e0f8c20b81b503261b244af933901f503a62bb825b0ba60fac36f83cd0b1601d40818a1904b2008c00e801504024e6c178800d0baa03a40d981870e4e05ea0c3c023003a0054393839f0dcd) (q (ReplayFast.packedGroup 6 0x4c0c002835514d500160498247012a001498188432b122722002c005012a024c00682470df602d403e869d0b3e1684441407d954e0252002d303048e001404a8093001a02cc12f86fb016a0734337807d015e087c1db9579020204a465f8c0d236a0bbc52e407d800a1aec03e82d6816b174c09d40b3800a516412881fd016500169538005093d02ce16d84b50366070c8cf832315d902569818a6a81274c0c5358093015e0d541238101012a127c09240958126091c05783550e720afc16980b3232e55d2049c355027a091c13084ed072e02d48f684a901260b5c1b582d50e2a50144ad925b12be1b1412d826b0652017c0ad409382f20254049889301a109c634c86a3039902d61238355027a098413880b509da0e5c12d957909521b1402f8c8e816b05e404a809312ba224c05a426186aa076c0a392a7024b0b6c09e812512ed091e981879c827f04fc103835c848b476c3d7421d85a249dc2a98ce3008e47041d1421b91ce167c2d08527080e2a5a106c0f901fe283a100c0f901fa2a320f7c65f14bd07b63238035055e11a46b1874f0a1e205c9ad41c195be2e7c2c68b9c835b123435941a5aa8e194a0cac93d1abd05de160834909f105d6a3880371362521c1ef82d882cf0a8c2c8415f9276516a08bc36f1735041607884eb004603ec3a240dd85ee240c033c06f25e5016e07b832d0155007600e81670bd20adc082862100b6017c0338347298220440e08c8480cf0adc35685e902ce0074082805b00be030c69e80670c4255e46428b8117be227a033c01d0d5a017c06e405b856e1abc35286ad020a016c00e81670bd247c434d946f26da0d1c0bb82b70bd20a040118cb30eaa51bc310805f00ce1fcc24083a90329019e37094070906209c03341058c26007415b85e903de017c082936d068e06b42f482b70d4a059c00e805b00be041414086ad26da007c1a386af196608041e887f1109a2b6c12f41058c26059c082405b803a1ab402f805a820b0adc2f481170c41019e6b6836700cd00762f482b702ce00743098105022f18d43114105803a184c00486ad02ce17a415b91f1234251bc9b6828105fe005c1cc810517c206940688bde820b007430986af0d5a17a415b8281002e0e649b681670eaa51bc3f582ff234247c44a689fd020a03440224105856e17a45f08280803b059c15b85e9003a4db41a384972a6a188200ec1670bd20adc8f886af0d5a00740ba820105a6049c2a5844d022e187406180dd13820b3450e844d0a3a0324082815f14fe2c7456f80ff0ae1057e5ef82ff1a7a494c1bf8750820b21b478191371f1a0a8c0af8a8f020a29fa0bac6ad02ea016c06e80c3003a059c2f482b723e21abc093851d089a045c0f682830046501c413821b0112535c5ef41ed85fe28740888bdf034b02447c6417584ae05d40b382b70bd207bc25288bb0a9633141e0899082eb298c00ec63f0402059c97082b723ba212435785e901de113c92f84090d361a942c7801d2a51059e0b384af02ce05d4abd84a682cf017c0ba8167034a070635782b70d5a030c1ab805b01ba142c0e0825916764be41768a4e8383093415b86a50d3617a40f786130896096445d837f0b11069635782b70d5a030c0b385e90506008c52a8d0700b60374352869b03de069410d851d0afa20ea0d2c50b11ee29fc4fc8ae109b223320b3c167068e1ab402d86af01ba142c0ba82b70d4a1a6c2f481ef06ce184c0d6844a82cf1ab402d86af01ba030c15b85f50a160d1c17f831504c2059c47b8a7f13f22b8458680f706ea0aca0bac6ad02ea07b415b936d0bd20a040d286ad05fe070447b86a50d5e008c1a682f319661d548d081ef0e0e02441f683c483db0adc9b685e90502069435682ff038223dc011834d05e61abc659875523421a6c2908091280e0f120e0c2b726da0d1c35285e90502007c3aa946f0d3607bc50586130a4222ec02f8774834b17a415b946f23e21ab40bbc0d101b905d615b81750d4a1a6c0f78177107606563e089c882ef17a415b91f101ba1abc14080230eaa016c0ba888926da0d1c17f8cb301860654a8f8613008a05da0cac5e9056e47c406e86af0502008c3aa805b02ea22249b6834705fe32cc8d080c303de097c454861302ee0d041c88a0b04523dca0bbc6ed14fe2c345978ae103822caa0bac5e9056e0a04011936d068e1abc65986a50d3607bc0ba843504be105498895830b8e1d3429085ec82eb16ec3e0883a824f17a415b862080b70adc2f4805b024e0a0a033cfed21da43c4773806721c505864f489dd05d6276202dc05b024f005c8d4405b8bd20adc1408127056e0d1c17f854b0bd247c435786a50d3607bc0b0825f00b62fd4096853708961614a70859282c3152c15b86af0d4a1a6c2f481ef1136112c3838882824f0d1c2a586a50d3617a40f7812702c210e431e81750ab505860f785e90a9614dc34d86a5024e0adc1a386af04be226c2258706824f016c01240dd813a030e2f481ef001201f41a983550d4a1abc1a68a55050609fc011801f0242037409381770186080448b958902c1049e03e834d01ba17a41aa828300461abc52a86a5001207bc09381618e0e0fba093c07d06a60d3468385e906aa1abc61881b514aa0a0c01180dd280e487c125825f0d4a2132061c2470186214a06ec07d069a17a41aa828327d2) (ReplayFast.packedGroup 6 0x4c4448c868082e70df4017800d0226039400f86db0b7616fc2e194c311c21ea4056811102e6103413d912b0342505c59d8249156a07c435f41738db6037c07280e10046104c3c884c9280d044e1cb81128253197c030805700be00341be802f025205cc088935314b6044c00488e9106220ac90e85350a2a073c9228365099203040d386610336152c285873f034244da0e7c5f7061e56220b9c12900c2017c00689ed015a078c4728c908253018402b805f001a0df40178329111e1c6407080bf12be0aec90e830f0bb20ca444785bf0a5a1474292805700be00340b981290596562437f85d70e2e065e27b90951292440a0b9c5bf102a0ca43808383036a1d6c20b83e1079613dc5a089490e7e44da05fc11100121dda030c37d005e05cc0cb80bf272a018205fc1cf017e4b9a0e7c00d08b632aa0cbc17306fa00bc05b838d0bb2073c415865f009a1d6c15d819701a6216a0cbc13d12be076c1f184ef032d05ce1be802f073202dc0b9838d8222076c2804173873202dc1be802f039e01344b0838d094e11dc1cf80d30c3a05cc42d439fa9fe1e44450438d8cae183c30b82bb027a2efc2bd8bfb0159073e05b838d0c1e185c15d813d039d0e661be802f001a01845f0804d272a0e5e4a2862a871b530c219437d80620e342cb837c871b1224018802f0fc50df6aa4803512dd0de6476835f059500c65338ea900623cba09fc7690f0a04fa1bac34314a50dc6a6b829486df18d4471436b886a2a6c40f4363859642fa1aec4af05290d5e27994130bb10d0637a86f316290c3648b943e85a70a841618c7085970b4c52c92c900be0f5c18683cf0a96197c3c083cb027a0b2c9f4851300c90c3696483cf07ae152c32f87810796017c18682f904920192196ca7705f10c8e333880c82fb04f491b806f02e205f438c802d0a52090c10442d3a5920f3c01d91a905a50c7696483cf063300ec3f1430da5920f2c1e7803b2352197c3c082d3061a21d45d8430d8f020efc143830d0cbe538a186cc87222223ac7fc430190560e3a169c65f0f0214ca166d4ff02210ace05589bf05460a347ec422596e608945bf9026844b08b447e41df825e1cea0c2c2a50c9252b2041c083010a29fa0aec6b1027a1a740ae85a10b3e0c720aec1250d621aac0ae810b08690576355880a82a7008c0458282829b174c223412580be0894355865f024a15dc02f852d0a3a1ac409e8bbf06d1049602f806d0d62077c355870f0a36049439c8a6a824b096c3ce863f143a22440a68125057d053664d8990824b18fc169861d1a9a11f41b440e982a620e2049c497052901b604986ab00da02ce074829481271aac036865f05661ac4048c05f021501b635386ab10d2017c049809105661ac4353869d0d56042ca618aaf101602cc16593e9030a237403691fa8167042ca6182cd13862cea049c0c501223b84112805f0139024635586a7012256bc049805f10d1024e15986b10d560532048c0910d5612a440594c30566024c059815d00ee4c14092892682bb1aaca61880b01660acc9548926816713b415986b10d4e1aac4e18ba315d202144d781db0e4a324a048c6ab0952202ca6182b30d621a9c05989c301220444090807f060205745484301a17e243c49f42258d4e1aac43440b38d6255d452c90bf095255d415980b3156a089455c8085133508960408087138902ce52c80770166089483142d19572264c53f42cd8586296477042b38566167c2d086b1027a1a740b28c53043612a2159c2950b3e1684358813d0d3a0594629821b17010a4614a83c721a902ce05986ab2986140c31986f90d3a112c358869d00ee322c355829103b613b439282b28523096c18d8c39012102ce35586b104b60c6ca6186f90d3a112c03b80b309e2510461c829115d10ace34782aa812302440888120855f16a431a872910150a5615790d08193032401d8399052a27241e58249056609fc1c642b3852a2ad2157c03b0192470a14ad0d101920a1602f839483971074212956482ff05cc0bf81ca84ef1bd432988350f3e0df2094cbe3025209dc41786850fed08a61148ca71e7208847a5427f87265404208426186660c62123c687043f060c391421387924b22106c51b1a9908069e7929b10f104ae54c812a83fb0a942f241eb85420b0c65e8bb083d319dc23c875c836716a42fc86b1021505e67a48f3504463ed2091c12309364c4a01fc03f23c5056e443886e828b44ac55c4121828a3a447b292cd1eca0514748803f0d7a04847b241459e56056c7b984011ee214ec2e793cf03d61d2c286938d077e05143858e9082b715947b241459ee23dcc29d85cf08023cac0a2822f284e07ac9b9856f1ed23d0c60f8b3282433dcc1df8f7100760f2c1e7805f1ece3cac0ad8e91080208bc090415ba8e61b7c7a18f6904460fea090cf6d1ee23dcc2e78b33122e50fc0f48b3481a30bfc14c409f8baa21ca00bc2ff1ac201bc46b852d01f60a0c8f88751002e0484068809e82a7080410689de8277123403a412b82562ae2094cbe311da054c33d853704264a5a05ac2ef17f9025616e89f0800b0014004809504b60034557821b122d02560028009012a202c557862f01664c1405a83551872049695492fb04ea172205ac0052606002440582548167017c04ac0050012197c049c0092b2901f621984a4800b))))) (q (q (q (ReplayFast.packedGroup 6 0x10f615a8a5a86ef0ddc3cc882d07a910c65e08a88885f3cbc231901088530bdc326822488431274a9a441f88d2048220ec7fd1fe51066151828b1ebd069e16182c106864e120b0ca8b02c20bb40d340b5816a28ca209ca7b00e255c2207d52301f203f4548440d921232d4362422792124d8c36241fb844e02aa019c0330879039665f825d01ca1fea0fbc1f703f50ffe1a588da879328a444743c5939631fc2158c4a825b520409643c38c1214c21e0d55314fd0ede78c8ead16963af21d0c3a900c10e462d480af01390e163428310870301343fa42d387ea0ffc8428221202d0b4637c8964858f13545d642738e062132033c0cf00cd08fe2708081299108ce28e852d0aee19b20a3c3bf07820a0c0a3931117c208cc2dd841703862a6c0c6c3a1094e12bc2828746828f09cc1288273031a051c14183c1077e49e4163947126022f1c3b68515047e12b2163c3bf050622ac0a384b3124a2942119c18d0506097a0c6c259028e0a0c1df93b5031a0924022852b07020f041df94130e6a196c257414785060efc0ca82c704660efc141814704be4c4420d4147877e0f041418233032a51c401b8097001a07740c693b5049222ac1688c712b0e0d3c369844105a618ac45283b7028d08ce1df8283032a0b1c16882330dfe008442689d7022d0b4614183bf05a205d422042d1855222aa163cf8907863e42141c3bf04b6106c12d84330dc20a0c119872929850a0e0678249008a096c620423faaf21962119c3bf095e0f02101c6c51ac224220fed3c11635079e433822f18b5072e5f092e710a208fa023c5530aa2413a021d02b05060a948bf82330086451c01d8f25006607f48aa83850786154487c9057008e1e34101916319ae0b1c00692e728e21ee40b3802d078a309c06a842503961d244d490910b0605bc0f342c784b6093c3d990910442072c5a641fda28e084c0fe4283808608cc0d4404385061ee401a9057009a455402181fd046643e40b3855522fe0a941e182031ac650241d24283a28e05ec0fed17b22fe0f1c81582c71e4a00cc8a3917f046643e41f790570ba2453428c8221050e059c0fe909101c60bfc141851f07290b1e8bf8233019e415c2a9902b22f606543dc83c7006a45fc87c83ef1aa508ce815914721f2017c1df83cf000e45ec1f7915522fe0a9419f87ff0f461dcc82b83a50466308423382c722dd0a962a194f4850b152414242998946197a0ccc4bb08e104ae0cc812a851f2e0414a427f84b622c20f1c1850e6501060208f2082370d24361408785ce046a036c6b500da1ada041c2d10106021a030c0610b5106160c28298821702741f840618822042c3588413037a480c0e181b5262209fc12f930306a201820c2c3c9054a0a3a030c3bf013a198c0aa8ab900c20e4408883210f723cd47d981851f35042ea61810a8393078c0e444098aa2101e29f83c487fb149449443fb89362da21f1c3e309dd0fbe998881b05290faea2c88ac863f0c5498d831e817f02fc95d43998a86148a0f4c01503d106c61a6839881f70f2c526407380e603ea061c0af018504362a594e0803f06c40864013803e004a1f4c2df149d0f9e1e1842e821f139408743e18db218da1efc13d0ed50f6614387bc87af29743988c0c84df09bc16a40d181a20a82181c35f06b60c0c160428f851e0a9c79443c98f7200041468298878b4da43ab43b78d561d7c2d289348747137412d800d0a8e37b42d5862d16e90e7e3468ff2822b124c38b4113822a07f40898eb4810f2b644d5408385a2020c043899c86432ae4088832087334bec12d80c311b50e3e2cb838e872f0c742b2838f086a272497c83cb149e3ffc14a82ed16762a0455a824912122f7c1a7809c871f0c7412c8a81071b3ffc14a437da1ba191c870432994d60a52190c39102410c3e1e587e884ef174c0b2855b07c908765868b35165a2cac19089f883d3008c03780bc810b172c3b78ba3010a161c2e985d504b22e440ec821d17660844199879725161d945d68235040a2e4c1288b57040e0c3c5c38411115e19dc0f4844c843b09642ea85d31746161c2d0859f04a2172c3b78b9103b202144798b57014a1d8c5d38b870cea100c37288830c4e23945d5888d16fa2ec4505932704ee4fc42ff8799083e10a43e8877f04390c3e1e985cb0ede2e8c04286830b0e02940ec8763096e10a45c38bad173601d4a2042eb956e29c41758a1a82fb0a9c1528f38809300dc0338c29009205f213dc8711e0507c660e8ab7142e0bac53741e389c6283450241cf88860ff421841a793d20ba455441738f8e22bc1f64129892632da089c28f1d450386617829480c33c14019900a805f073c070806102520f3402f83cf001a05cc20b81b5262200bc10d851704bd00be0308129079a017c1e7802f06fa003408981730822038407185a90aee017c006838f015a01d415f40e180c204a41e6805f079e00bc1be800d022605cc20880e301c2008c9888111034e1d1c0e793010626078c2d4825900ea0b3c77880331fed078e006821b2609073e030812900be0f3c1e681730a2a104453b80451569069e1be8061025204441e6805f079e00bc006811302e6104401193110cae002429080bf0926193c29b8cb70f82069c33f84bd2532142c1df84051676293c55a88f70d8207c416f82531f79069e02f8111079a) (ReplayFast.packedGroup 6 0x9642d0851f0a36174c12d800d01062a6c20b824900da04ec05d9441217e0b3c5f1895f0585020e01780270a9209641e884890b4217542e9825b0fca020c14c8b0900ca551c0498a4f0ac252f40cc88568127096c2a48b0904b21f9415585a1013e02841c380b3217e09841859441012502cea3d8c2b1885028612d802f004e152412c87e50556168428f851b0ba6162c09d944104c242fa04fc251260e1ecc1c340838a92094412d85a10a3e14740418a650f664a44011815708a22c24049c4ef0389020e01780270a92096c1e88083289e0192041c54905560084490402f805e096c00680830e3a009c24b809324d6051a049c02f052a096c00680830e3a09646004083804e096c006823306d101b601385bb0b162a6a017c02704b60da41b585bb082e070c5f0818c804f009c1e6802e804f009ca31806d1bd9009e01780c5004e00bc1e684a6804f024c01789232af216ec2ea80830aea1b6412c825b009a4d94036800d004e027c25088ef006e0fc41b685ab09d2196409585470605027e01785d5124611bc2dd80830db2096c00681150e8e01a2013c02f0b76020c2ba83cd04b6009c2509471097a0fb2013c4cf005e11bc2dd808304b2096c0269365079a01b400681b511de00dc2ba86d9001a009c32d80ad0251009e33285870fbe027c13e8a0b030a166c0138b8f135a2ea40ec928c813f1b740bb8302812700bc12d83cd17c1020e1e681cd08ea0e02036c06d0b7600bc12d800d079a086c29e84aa80db00bc10986fb04b6003402683cd27c6086c9b283b907c2163c9c983b52886096434e869708b211bc095853108c900be12d800d016601b4017821b000a0a3a017c06d005e096c2e9808301f637b45cc80b3001a17540498191094215dc08a871d05860a844468328812701b4017809304b6174c04180fb256e4e6c6f680b3001a028428e85470e3a027a07dd5c328d9027e01c80fb1732038408580e51702027a085c40b030208241f1842281c312840b981c301761c6416a40a180da024c04192b704b6003401c88e9273637b4059802f0b560f942bb83fd0942057c8fd94172329020e6f680b325ed01b6059806d1bda4bdc036939b1bda096c04e80b3005e003407d8083243a0f942a3810b0141020e05980fb00da4e6c017825b001a020c28e85470e3a0384085c4f701ca096419a40e184b60274050c781158e13dc0a64083812602cc07d85d500da37b42e9802f285616ac2bb83fd094206f40da82fb07062f8c0cb888e80db024c12d809d0ba602cc017800d0b421bec10d862501c20eac24680a1071201b407d82bf231a2ec4041885e81c3174c31286fb0166096c02680fb077a149c2ac850308b2039407040b38126096c00683af0166174c38940b381260ea45de802f04b64e6c30d80b3013a13dc0e4810b04b207aa085d39b04b6296412c814d066a2f8c085825d0b320c2a0a6c38b09ea3bd2085c33517c62aac12e40e18216312a059c093177a00bc12d8b99075201949cd8bbd0c36096c3c082ab16121f94abc83330f3a29b424d8294812749ac049820d288617542e98d4d110a0e0429385591bda1f1490e85730c4a039450e809f9172312a049c02f04b2096c5de9579009a024c28f854707b21b742104093805e0134abc8bbd04a2096412d8395013e26c4049852b0261027e2e9825b001a15e48e788f12856314c201402f84b6003404f83cb00ba00bc37d821b0d5a1a7c3588151087206b42e98259029a1c4c24c87ab04ba1194070402f813e01741e5825b001a01d49cd802f177a0ea4abc80b30cf211ec10f816304a20c1c0b2421fa736096c3d6861b04ba2c22059c09f00ba096c059821f013902ce12c802f2af22ef43ce802f177a027c03a83cb070e0e32017c09f1bda01d402e83cb077e013412d800d0b960ef42508259036a070c4778723016605cc0178279070e24b414a42798c8602c42848bf10a7e141c404875303f20a1c12a41738f3a03861c38d6d052902ce080827925c9027e12d804d136205ccabc8bbd0baa22fc12c8873013e282c059409f82e603845de88bf009a096c973809e82e7175402687f512ea3532070c47902e637b40704173917e1aa2070d57908f250fc12d800d009a22fca3185d504a209640b291cf093214bc29b926b05e20c245f0947113624b9c181817706b2282c2f8836702e60e1a04fd1dd24d6096c5f0809f0baa21cc0bb883709e9027e12c80e123ba0a4c04f883681c3096423c86a92af20a4c9cd861b0f3a0382149c4651dc102ce25780b2810b021415540b5834601943f282ab08d6551c1bd82ef05a61e5c3b28235040e02d49458a2e85130acc144812105520a4c7eb42a58a8a0a92219c4331486051a22bc46908aa3e5c231914a88ab115c22a87b888d33e648a8845d2291118656289e688bf0bd4435442f8fce44e21b1c42f20110c5eabc844d25ca488a0bfd12b184644ac0a38a4f04b6442c5f48369016e1d6c2df8557062e530c41580ad291e312c64d80fd05d204840bf8362862f293ca6b8c5f05de111c49795791791009e18a831724aa009a22dc1110242113e2078510888f28742568294888b2ba417489fe88870b040b788d510450d06230845f0f710c8637b8341162d056e437815b10f905fe0bf832086e3030c15c861e86cf0d9c1b8444184ae0f12024c0cf0091)) (q (ReplayFast.packedGroup 6 0x1bc43cc87950e5a1da404f811b02560ba44c78a090252295a095c5cb16ae2e943b78129814e07fc934807f840a01fc058411b80221bfc0fa83cf091203ec527813701fa499c5d5409f974e297463a82e924cd021e0088489005e008404386ff03ea14542db8b5104b22c4c04f832f15d1027e3788445168a53444ff40878022008448b8793079a0f3c244802f055616ec13984170492331c44f81c301f60b6c5708b0d166a2cdc579831f0bfa0dda041c021005500be041812718e600bc042d4e3012d00be244802f18e6096c0d18083024e12a4abc813116262d3c59f8b5127e21e644168084805f008401740858bf60f5457a408398e6020c093811b2af21e72041c08300220a541e780fb0022020c14a8021122e0f340938c7304b60214079804b00ca1f9453e8a4e810b31cc12d80110236020c14a81a30042245c1e683cf2af2049c04285f5009601943f28a4f0dea021c5e4408598e60b0c160831506924e14243859b02320f5a041c11b2af2049c639879d18e60944008805d0912046c010802b024e096c04294730dbe240c1aa818f12d601fc010825b0f2611ac03287e501061bd426980a5165102161288127004223dc17b87b30692085c28e809f04a2008447b82f70692085c1aa811b2af2049c5ba8084813f027c92d8a991ffd03ee010825b082651b4ab8404b84b616ec20b824901f6070c02582db0f39046e008812718e6008412d84a917020a5448b812b0f3a046c08082db05ae182409482ad03860ad409d8b19075a09440c7823c8277008412d85bb01f6213c1e5826a82530084094412b824e12a45c0829518e62a02094c251044d049e37f825b001a00844aa4115852a23dca4440a18142085a06ec01d0c3d0286164835a8097008447b40118142125c05082590022012c04bc9790529012e05084ae8023096c00881950142008447c825b0022065402580a104a20964a388021042a12bc14a86c5039609bc3ce40118142096c12c94710042025c0ba801118021e74abc80dd095a28744bc8bdf14ca14946a6886d04f608bc89d40dd84b6096405080110f3a51c4010803b122e238a008c0a106ba004412d809702ea028412894710042127499788f7042a1ecc00f837505b2525c8cc94d68023096c04b81750142094412c8be128e20084143801101ba4cbc47b8bc714ca08540688cc71089037612d80a100422f8412c809702ea0d74008c2871416227cabc84ad143a2f7c30086e305460a340088fdc812f028412d825104b22f84a38802101ba045414382a12a7a55e42568a1d088e227c362840d006e025c0028844822b028424b825b04b202840938c0128e22f8406e8115058609440068021122e1e7446595790d860b6c01b803b095a08544ad81470d9a10c445f827117c5049e06e825b28e22f8405081150586049c997835c824f028412d94710042240c5e38a65198e2dd208ac259004229ac2238ae92af2240c140852d14c903760508259057a0a24535825b04a251c40108ae901ba1604481410b80420c3205ac0210f2502ce18a8be311da0b944db869313dd028637f80a08163008402240a1804221341b4409f8042096c5cb8c3c81270084426408588860b0a041c00d104a498c6ad40758a96049a036c0210b5100be1aa8aa6804f15940a38c23004253c4518841100be2724010c5650ba60084017802707a20e8c017802707a2008412d800d0a8e09dc32a8082804301d40138021018a32c2010c021010a01b403a802f077e009c12d800d0b960f44419809f091209640d182770106189c6f685ab0aee08cc1c382ab0fca019404e86f527e24fd43cc882d034a0284404875301260c541ef826081270d841c3825b0b0e42fc11b8c2b083d0086042806d00ea175412d800d0042197c3c580c50fb9021603680750baa009c12d800d0aca0214010821b0f1650ac11989210555021612d8027005e159412c81a3001a01d41e88489149e01b41df80830b5608cc3f2806527e21e6439681392196159c81e40838baa174c017825b001a167c26f84a880db009c01780830aca09641e880750baa174c12d800d010a08cc03684e70f1612a2041c25904b6020c3ce80750ba6009c00689572af216ac2bb823300ca20f404980c5259a31f4324915707ea3c62049c02f0106009c05a408380ea175401783bf004e096c00685cb0042086c32f885d0f164e6c6f680c50aee0fc4a0c84ef10661424049893b02cd01d62ea85d3005e0efc013825b001a172c29c851d0a3e152402e825900ae020c05980750162042c01087470896024c53b8933062230e412a410b810600bc013854904b202d61e88bdd0f3902c603a8083005e009c12c805d0a3e17542e9825b001a021420b824900da18ac0e19441016213140808a6a816330e40e74085949e02c43f24075810600bc01382590b4217542e9825b00ea2a6c3f28085149e02c617780650e8e112c058408584b600bc013854904b2168403a8a9b0fca0c5405981a30106015c128805d07a2122429c85d50ba60efc00685cb0b0e021404988c3004202745f3947b048e1e740328183069204643d39547016a0dec21f84c70f3218a421b40b3810609642ea85d3050e29ac3a3844b04a9024e2848bf101422024049875307b902862b18485008d024e3ff87a31dfa3bfc4098eba810700bc013854900ae) (ReplayFast.packedGroup 6 0x842a685bb005a005401180bb034a12841d4807b00422e042548bc1012d00b60498703004215342dd801303ae29ac01c85bb0026075c04986d100421534016935301be5544034828e807b16ecae1803d23f1038604987030df61b3c010854d0b76004c01c8195005e09441af835b18660ad418987b304920f341d483cb01c103462a5813d26b1013e027824d06a6161c1a28777042e0112041c03501a1007e00f808280ff007c03f41eb803e0dc2006c00d0afd079e00f83c483c7007c1d041e1803e0e42030c01f00c1076e00f8396807f007c01f4123803e048a0d9c01f036505d600f81748187007c0614117803e045a0ecc01f0e19067e006819e83af00344af41cf801a181a0e5c00d0d09071600f83b28383007c9734007803e001a0dec01f0f5506d600f8ab48363007c63841ad803e21920d5c01f08690696006862a83470034289419d803e2cea044c01f0111019600f806480f3003403c419b803e27220ccc01f157d065e00f87e4832b00344854191803e21da056c00d0159063e00f9472831b00343644183803e4fa20c0c00d11c905fe00f958882ef003446f4173803e33820b2c01f130d058e00688ba82bf007ca43415b803e51c20abc01f263d054600f92f8829f007c989414d801a0bf20a0c00d047504f6006819a8277007c2ce4139801a224a09bc01f04bd04d600f81e08267007c4d7402d801a00b2095c01f134104a600f8984824b007c4dc411d803e269208dc01f13a5046600f89d0821f007c4e2410b803e271a083c01f136903f600f89ca81f7007c4c740e9803e266a06dc01f1379034e00f89d4801b007c00640d1844607dc0ce40cf8b9e0792066c345232609b2064d0e50b9e439a05bc7cd08321072054c4d109ad029e00f8039021d027e1659106813b0b2c7fb408785963fdc0558087059614fc85f87570e9646cc82383c70f7d0236010814e80fb219c0f3814080ef096c017809c80bf008448b4059802230ea029d0050f663f22028c8a314ba2eec16f8b8e803f033c028801f04ae017c12d84a500fa323c5f49261080a10cc124953b1056530c4a288e1148a28c42448787125e056c12986c080a3093c06980cd019e014412d801f00be258448e84a5191e0be43d992c50fc21a3c2da84771055014612d801f00be258448e80cf062a007c02f8257063a05fc588801f063a017c12d8045191d007e02c801f00a2014c067807713760494ab8407780be308a02cc053003e017c257829080a7095c12780cf003e017c600828300a6096c3ce89792af2287425687e107761ecc9d38bde80a3129400f805f04b601440a38249019e095c6008b230b5223da028c05f019e095c02880591646095c02f8a4517fe30fc5e28333092e24ba02cc79d003e096c03b8059169901de47f8077124101663ce801f0522122406880a880a3095c06780d300a6016425280b700be096cabc8051088e28742568c8907761914600877d17be310200fc01f04ae029c5358acf04ae033c053805f04b6093c04684a512f21a3c1c987b3013e09fc5ef401f80be12bc12780c904ae096c38280cf014e017c14284a512f2007c04f827e803f017c3628bdf01a60c1c00f82492af21b5a04fc0a7013e095c2138a808193095c3ce80a6813f029c02f809e814f033c12b80c9014d03462ae8b1704b617745f787990e5a075c2ae83c70a82499c57b9579168d032602f84470192095cabc80d1265e02a657a8b1313fe02a45a740d19dd6136c03b8c348193017c1e3835c814f032406780a68193017c600825b019e03440bd955701910346068817b0529034602f825b049e0e6c24480d1148e27dc5248a070fb621642d9822f044208ac3c183ef0c8e01dc83840d180be5472053c05f1802029c090825b01b605640688b25118a2c2c593832111a20e5429c854b00be27dc0eb837b0f321dfc4888b1f0c3a55e408c8af124fe50f424d87db052e041a068c56503b6093c165805f1802096c06688f7060a04641ca851d0a96085c0b7834d01a207045cf8b9d141e2e2c5d886ef266249fa06dc05f1802029c16580db049e048401d93fb26c20e5407488f705821474a6240db80be30041e08120814f014c0698315027a00ec02f80db156204d419588d90cea0c449b0816e813f095c600408785964412041c1e5007e026a03fc00d006e16741c2404b8042331a017c25900fe042c017807f010e096c0d182950022008448b804b01061f9403293f10f2a1da404f800708fe00642b4810d03c5027e12d80650dea094415580fb138a2d9c5b1891f1651012e12d883d1ada522407d80070095021e03f802f02160964535407f84b2021c0088021122e0f3403f854d009501fe12d81a3010e027c05382110f321cb403f8011005e008448b83cf091229ac07d8a4f0a8204e408c82db1791029e04f807f04b6068c0438011005e0f341e78489077e00840328a6b27e203ec3cc8795149e1cb43b481390356318437d8cc7036216f42d7951708d609042b3868a813f096c3f2407f84b6068c0438011005e0f3c24480210dfe07d41fc809f1476304c606811d00fe04cc07e8b9080ff096c395872f0ed21c8460589bd16ba029ca33807f018d027e00880210a2a16dc37f81f5010e00bc04f8bb314da32343ac8c82813f004401083f90dfe07d404383cf091200bc12d83330422))) (q (q (ReplayFast.packedGroup 6 0x4402080130b3200843bc82aa8083244c04d8269008101360178011149e0e3c01092cf00a2094402f825921aa08943bc8c0715020b8c050943f17920bfc22f4033921207ec0978902802f01bc63793628007002c0018017006601340d4800d11fd00ce00b90d5028e00ca001c00b002e004400580171fce0ac402c8147009a07040d481211dc22d34213842d0252000c07c812a80b3002c86a8017006701642e7800d21ad005e86a800d21ae173c1df8fe7056240f467182011012200c7708753101e00dc0c7906312360e64a018a7b12963444090400b80c6165c0058017007e4b241e583bf052a00ec8d487db01120df420093cf0402293c3a484950f460e9482140178076005c8d482950fb602244cf822f0065005e0ed83f317ca267a005c06300160a5401d800d002e01b406490e5078e30b4100805910063b941e5880f00f6017c0178a9b287e04ec0ab839920cd01ee00680c9052a52545f2865e80db018c14a803b007e02bc03683bf078e4a3c0f2865f00f501b602c806d06320542036c05f287e01b2057c0170b9e033c77593cf20861d243d1831d021610942168cd7184a0f2c86e401780160a540068feb002e1f1448340179fe20f1c61687ff0ee6005a03dc38f18c5005e006839f1fe20f1c02c83cb1fd2005c2b78fc50ad601ec10c823928763eea00bcff1001a4f0c01f88f71f761eec3d9400b852a00342b683f3002e0e7c7f8853b078e03141e383d310f63fa42a883e70abe1ec43ff83db0f46002c3f74017852a0034057822f002e30d42e783c7185a1ffc75c87a310263b8c062c3cb00b1005e0578be5045a0b2c11182950a8600ec06285cf078e141c40487530312048401a81ed03f241c41438017030903160c7906c815f0fcc057865f071e0542057c295015e00cc5f28eea8067150c01940af8b9e0f1c191938880c7165c031406d80260192031c00d1fe601b4003800d208a437c01d928f00c501b600683cb21be3fcc01d90452352018e00690f7052a0f1c29f865f07de0cfc3ff87a3074a119c5c0405b8b8e0304125841502fe01ec1e4405180260aaa016c0090cbd009e37c8027005a06c40498116805b0d5c013c027024e00b409381b4805b006c013834b06aa0d44006802d03ce0144267811900360c5406d80e901f6049491780f929e500b60f3801b004e0d540168ac908562ae2016c081001a009c02884cf00360d442448315026e016c079802d09f61b1a02dc01b0df2002432d862f11020d541a5897305824f6c9c283cf188d014600485c4804f122400d802706a609642208ae90266014454883150102113c27d8a1480a3003400486f9099e1acc33982c71521009e004880b004e095422d40278946122400486f900da00344058193099e13b40318ba68037002400682d08013006c02586130012195400d81410a4219f420d80090036148433986130caa050437c814902b61d3200dc6130c1a058c00d819a801320ac30a800d0c1a184c3118181243a0024013803726ba04ec46340278c26009c1878394804f185430686130c46012c028800d254e00744be8009035600342858643077e044439f802680a3016c35780510c2a0024088840f0155016e057860d0c26016c00d816300120662057c0af0c1a184c02d801b02c60cdc0ea40af8c1a184c02d801b02c61854556405b8d32014430a80090df2073429086330222016c14a8121154a03fc247405b8d321be40e6863300a21854004805b154a123c19b88fa80b71854004805b02221a6412c8521033a0a7c14e8f3280b7002430a86990df2112c22d861504a9014602d86f9015e1854054844b0012014422d40af8c2618340b1801b023d016e30a8ba70d3602a430a800900b502a612c844080b73034560811100b62972048c0a90341023601083fe80db00340c3406181c6206201ec325027d009e8048a7501e9003601081ab001a031401083cd007a151c04680af14620fc4013403d801a0314010806d00c202440cd803d005a04dc98185df06a204440ce83c30309018600683cd00c229dc010831b00da1ac434e815d19160f6461c819c80c300341e6802100c2066a048c02102060242044c85918362272006c021274e037c28e800d0636159404481ab033606cc1e883a90195037e010831b0aca02242d385770356066c32f81b303c6032e072803c815f00840f040898042151ca1485a9146217e418d85a503c202bc35680cb055e25f42ec856501d652cc0aa85ad011223ec61b40cb804216a435681e10bf228c42a394290aca032ca7183a71ffd02ee0a782ef0d8d00f601081e6805b0f34988402b8922048200ad17108c645f2009c013004209cc48b85bb198e00542a683bf005a00bc0158295007a01a401881f301630a5401780210b962f7c36286eb06be0adc14382d703b20eda034d5c326b900f6224826a805700842a6801300562e02016c013004200ac13989170b76331c2a6803b005e0f2c1bc81a527b60924011811507d624340984013805e004c01085bb198e13da009c02104e6245c2dd8cc70a9a004c02e83cd038a00bc0d2824900464f6c471850b0cb202c41d890d2802b024c36880210a9a16ec009802d002a06340344015802a024c37d84f7039200f40708703004215344028b81221e3c5c8b9823108020872016c20b002b00f407080930e06) (ReplayFast.packedGroup 6 0x3d604c80f116de03d41a880b302330bb400140f596b64c0c543832501d602640788b6f009a0fec0068b5e81e32dc400480b501d6197a04ccb5b15ae0c9c0268669013202d445380eb0cbe17345b585f516b21a54420877f01e22a1cac880b301ea4b6a078c58d0dde05a45b44099823a2b5c026858d16de026454380f116d102663418b6f16b62b5c193804d0b1a00340708099069e444c86388cf05ce55e45ac409996de02cc04c82ed2a9e0a5204cc7d70131045608a80b2822f0d3c059411585da038414a410fab2202ca085cac109362b2a084d50d13e9006e08d801b01a503c619e854f0e7a08fa071d4e50259038607580b4802301dc05a801100b61e7203ec07d11ee192c5ef40d9801a10a436240d7801a3d7c794822f1d1d03561a880b28187003489d8c05201102ae0068e951f2608bc79740a1801a42a476c822f1fb50166069858d00b1020e1a180b280e30b2c006809d1de208bc883406b806e168a033c2a30155012615e8289016500be0178a4e8087010c14682a31fbd010e7ad828b1e69004e00980b31b8a074c2fb93030086038c30f918c80873394009c4cd006e07741a78d5902e2042491286cf0da60934009806b0299004e9b18013039e105c0574013801a062c038801315a6031201bc043068a0d0c9ed952100921c04041921d006e019c18985cd2a7a197201bc0370395020e02180eb02e90126021834300920d149ed870880930124021801702e901260218343068e187a021d2cf029609b4367831100924b3c126814b04da1b3c1888cb50bee010c5ba807f85420b0c05940438dfa0d1c33a800d0d6a010c023c0c325f5010e33a83472a4201fa017c02f00bd00d6a2980b2805f10ac07d4027804e00b2015c37300ed006600180b300320b7c2158106803f000c16f805f01f610ac00cc0b307d22f2200bc01501d600041b1800d01e2038200ac3cb01d60004001800d002a0a1c0c2802f0032005c2e780e1089a118200bcf37054e40a200ac01501d60004261865f002e3cdc00f9028802f2ec400680171e72010c00fc4631901005e16083cb000603ac2e780e108c2113497081a70141005607580010986003432f800320423ccc371901f1762173c00b80e08003000c0b380eb001a00541f7802b077e011c00083cb01060a9401d8035003e312a041c6490b9e10248a84035821e45e413383f30bf63c64041818f2111000600180eb002a00341f78047005604bc000810b07e6293a000c003002a1934075800d008e0f2c3259153005600d4152816703be180c06a80d901ae1d248b680010ee617cc82a943b184208e41628281034e01da023c0470c9619348a24047a272192489e4015800603ac00683bf002a011c89c954302ce358c8a686030a1e1d3c82587d320a5011e075865f19020054001816701d6197c5d88017879600ec075800d002e0194018c24917be2d3a00bc2c1058600fc6b3815f075a03bc0fe898b25c2311426540158006059c075865f17620b04161800d002a005c1e580310682011c2f98609062e0d0c0b781310452359c0bc404788aa115c1d686911f4e4f1c6b38e96806303ac32f8c80802f0054001816701d6197c5d882c1001a0a947c88bb1001a0efc7c98f3d0aa645344758a67237e088c11c80171e8d0056001816701d6197c5d882c3077e00d40238015085e4534825401581d600342318043068200d41528167077e0f2c0188691002a359c0dc8f2304ca4582023c003025e03ac0f74031806207b4023410fa2f2455c42a845d0372459a085c64b0c9a1a441a09161037245f2081c097015d029e05380b105d2065a07acb5714120b7c5ac402b82421ee4015864b1f5903ce47b82a3045103c6328900e81d703ac1e683cf015e00340628249008903ae05783cd00ae060c0d140e595d22bd416f89fe801f0cfc3ff83f7001d00460088196817708e403b4011802202ea02dc01100b503860088c7e81bf00445a640db802207c2067c0110245032e008829a8193004464740c5802206d205ac011035502ce008819c8163004436340af8022066a053c0111559028600886ca813700444004097802205fa049c0112abd0246008953e811b0044a4d40898022524203dc011240901e6008815080ef004409b406d80222b22031c01117ad017e0088a6880b3004408c40538022305a028c01117ed01360088b6c8097004464a40418022325a018c0350c9a354a017c16702fa40aa010c2432895004e0e492630121004612c8041009602d402f802f287e004400583790f3a02cc16b88c905950046128804b002201040178077026a017ca1f8013077e0084053803100a252a4a718045040a1db40264051a87e02c404b404180ee004400983bf0042094402085cb005e0f3c1e6813500a201642a8800300c6403ca3a8fbd05c2098c02940638b9601042a88021080e08040538f9280b3010401090030402448a028c011079a0f3c77e802100220f3c414802f0912004c1df80410b964f143ff877300a244ac0a28a4f0556065c198892f18423aea028c011005e0f3402b805d0026012c05a802104a21ecc155832d00f223dc1af8915024e1e72026cc61021e09145b1404b809616dc0268a6b0005013637d80930556012c0bb808d01e2017c27986fb012601dc020802111ee01f4324806480830134010802f259e)) (q (ReplayFast.packedGroup 6 0xce404f401581760bd426285e900e6017409c40118212014404a400f801e000c3ce80b501d60034005800f017655e402d8061111e01a40088b810405004600680eb01be5224003400f817602d402e80eb00060034005865f0056012c04080870c86015c1df8011001e20a400a80010046005c01283ab015d008e05d807126ba04d417c804310b50056319808f10c600940384001802a4aac47d8001008201140a180388023012c016921d001a002c05d80490022013c01180ef009a039c3f581bf00d600cc021921f035e02ba035c00d01be23ec003402b805a021c03582f5098a00ac030806f002a256c5f180108117022c17489fa8117290416e8a2a805304bc326802880572f4401540878056038c059401f803e02ca00bc0b3002e00aa00cc287003102064f680b280ff0a1c22d407d8472089a03dc28705d501de14380da80eb0a1c0b04073850e054c015407183ae02ca035c1bb01650096012802a80d302e4015400180021782033c0b300021f62032c2870135018636180b280b704040594053850e0592028c287294d013e41f802a809b09d4059404b8c1e02ca022c0011f7d010e121802a8083000480f403f80023cca01ec001201100ee0008ff2807300047ee40318002404a014c0011e6d00860009020802b0ae4059401180020272005c00301d601dc02e800b007a00b441583590116012a005c03d00ba003c00583490205002e00080eb0cbe0adc17a82bb0c1e27b4415802d00ba01dc001835b026a002c04587c90486083c3d0830107561d0c42386d50321003e07587e2801702f4388802910c603b2003cb8d0003000c00080b3000e002c14e82cb257e0042003c0b5000603ac0068001016600e41e580071b8a15a4007802f05da019425f8b810061003e075921d005a20ac32f8021017e1c040684007807202d401d801507960004059800305460a2c075800d008a043490a8075007e010c05b80071eb23d4c7ab8f550a861934229800e807700e405a80150a9603ac000802d179602d4075803910560f2c00080030196029a01cc0010076371405980b500060a2c01782ed0072028400080b300060a2c1df8040807300e421e403b80060004059816700760a8c14580dd1ea100ee00080b501d6197c01d8dc5007220ac016921d0166000c145800d00ae008438088a706fe17341268061104200ac01781c305be01340888345009e13f45da820720b9013600080e48043015c01c807706be0d64045888f0e3200841b2403b816a03ac41580010006017401d804d114e17340de404d80ee07a4025c36f04a900ee05a80eb005a190c00080b300060a8c145800d077e00ec07980d71b9e0bfc380837f0209011600080b300060a8c145800d077e005403a80b7000e08047474041a14e3b642e8903680773a547c885d11e79004600080b300060a74145909c80170a7403340078bb62baa000c001001a00ec92b800702f6002c32f80c5002202bc03c8013049201f201dc001016a03ac01d824d0026010400683d1018a02bc03c8c9d01860ea49494041805e1764ac8801f09ee072489b403b807600f60088002807701dc05a805701d6000401c865f243a0aec15c833b0205005e32f882b189d000605a8017007646a4000401f8e02007a00bc0b5005e03ac0068003077e0a1c0208287002e00f4062864d025e01e40559591259d010601780eb001a000c1df8077047220a400b803d0c9a04bc5c48f3c807b550c89d90490b9e2d2a00fd5910152229c0d681b70012123a00bd139025e3e42004c0af0102074400482f3261e00ac052803d018d002605a8159002e0204004801f085601041d483cb073a03ac00681d1049a00bc01580a5018e1c7c38d87d10ed248341028045006e01a45f9882b08da2fe2020c0eb03b60f4200fc04100a20cf401b801f068601c200fc0eb0166007c0258119005d007e2e6801f00c5005e03b80b502b203ac00180110cbe002404081d112c6005c0cb8a3b00a603045fa809700b61f5400c820f0159005e075882b000601dc00b921b0dee1e5c93487650146092c102807b0469005e049805b015d002605a80eb0012005c001865f0021007600480b502b20174166807e802f002405a8081001a056437e8807002e1ad403f801305f209344824017802e0d44059801300721ed408940098012000c00880b501d6000c040806b001a013400e86af0cd60d441bf808700e602cc0ac843b005e03dc3d2828b1d1d021e0598159005e03dc088822880d70564967404d809a02d4075800d02b20264058805f00d602cc0e98337010e2d7a04cc159015e01ac05981d3111501ae0cf8068809b002405a80eb001a0be4362804d00d60924067406b8012003417c80eb0d8a01345c083a9019d01360588bcd0491011e126802a807b00f438d401f803e02ca015c00d005601345ae809916d201ac0788b7116de201c3798a090bea011c24d8a87038e2d640b5811480d703d45b4802b16ba0264026800d15ae163407f833d06722a1c05985f700d605ac5b780cd16b217ec50481eb05ce43e207fc0f516d200ac5ae8099023a0134006858d006e3be40408a8701c217dc8898c6716dd03d65b4802b16ba026408e804d062a0d141a38343150e2dc40598ad70102138407f860502da1cf491d4099941202645b88ad7009a047407a842d16c1) (q (ReplayFast.packedGroup 4 0x4c0c565400d800a02d400580eb0b9a00b45ed400b816a002c00680eb0002017c17680890529003600580b500be03ac000800305be003400780912af20232007c0050b9a018a006c3bf008a010428387ff0ee6308401883cb0079002e00280c5016a03ac2c6802f0016000400c85cd17a5002e0068020800f24045364001800a011c0708001000e0014005868301aa006c07d800f093603f2007c00501aa0034007400b801a034c02c800b023600bc01081732af2041c173803a8017001432f810f016a03ec054801f0bea03a407c833d00cd001e002800101c2011c0038005002200bc004800b006a042a005c005002200bc0048003002a01e4005801301b100560028117010601b45668acb00aa2a72008c009000a003400880d5001d0046002800d0042003c08b8acd0b1a01b2007c005001e01f2003c0050002002407080270e02043c05a81f5000e2b32007c0370d89001e00280090152123c006806d0b1a0082000c00129c6001a005c0290005001e07080df001a001a000c005019200bc1df80e1001a190c32f810f114e02a400f8a7f01f20a5401f802112b20002002c00f01c2003400880b500160214001805300ee005c00a8005003a01d200ac07b153d004600780e1001a197c016882b016a002c00a800300ca004404580178b1a) (ReplayFast.packedGroup 2 0x10012000a000c003000e000407d82df000a02d40758007023617340834009800e000417680fa800f0014004800b016a000401782ed000e4c0c03f400781d60a54321800680130004017800905be000a004c005018a0024005800d1932)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31922 : (runProg 6 (evenMask 217) (s31922,get4 s31922 0) p31922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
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
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h40 h48 h68 h76 h84 h86 h88 h102 h104 h106 h112 h116
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u82 := (R u88 (R u84 (R u68 Z1008 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31922 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,(R Z7247 u82 82),(R u1 Z3 1)⟩,⟨(R Z940 u20 20),(R (R Z4949 u76 76) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z1940 40),Z5715,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2981,(R Z6546 u34 34),Z2981,Z2981⟩⟩,⟨⟨Z261,(R Z4070 u76 76),(R Z7451 u34 34),Z261⟩,⟨Z1285,(R Z5085 u86 86),Z1285,Z1285⟩,⟨Z2237,(R (R (R Z5848 u48 48) u106 106) u112 112),Z2237,Z2237⟩,⟨Z3175,(R Z6704 u116 116),Z3175,Z3175⟩⟩,⟨⟨Z480,Z4426,(R Z7692 u34 34),Z480⟩,⟨Z1479,(R Z5355 u86 86),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6155,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3297 127),(R Z6995 u34 34),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z710,Z4730,Z710,Z710⟩,⟨(R u88 Z1647 88),Z5519,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2744 113),(R Z6312 u34 34),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3579,Z7124,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3842,(R Z7285 u82 82),(R u65 Z26 65)⟩,⟨Z1082,(R (R Z4982 u76 76) u102 102),Z1082,Z1082⟩,⟨(R u40 Z2036 40),(R (R Z5754 u102 102) u106 106),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R Z3015 u106 106),(R Z6567 u34 34),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4142,Z7587,(R (R Z299 u86 86) u102 102)⟩,⟨Z1301,Z5136,Z1301,Z1301⟩,⟨(R Z2267 u48 48),Z5911,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3214,(R Z6902 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z550 79),(R Z4526 u106 106),(R (R Z7738 u34 34) u116 116),(R u79 Z550 79)⟩,⟨Z1506,(R Z5377 u86 86),Z1506,Z1506⟩,⟨(R u113 Z2528 113),(R (R Z6194 u34 34) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3395,(R Z7034 u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4792 u86 86) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1787,(R (R Z5552 u102 102) u106 106),Z1787,Z1787⟩,⟨Z2790,(R Z6411 u34 34),Z2790,Z2790⟩,⟨Z3620,Z7158,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R (R Z7338 u83 83) u92 92),(R u65 Z70 65)⟩,⟨(R Z1154 u24 24),(R Z5011 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2108,(R (R (R Z5792 u48 48) u102 102) u112 112),Z2108,Z2108⟩,⟨Z3068,Z6616,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z346 79),(R Z4266 u86 86),(R Z7638 u92 92),(R u79 Z346 79)⟩,⟨(R (R Z1338 u82 82) u92 92),(R (R (R Z5174 u48 48) u106 106) u112 112),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2338,(R Z6064 u34 34),Z2338,Z2338⟩,⟨(R u63 Z3234 63),(R Z6930 u83 83),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4620 u102 102),(R Z7765 u34 34),(R u15 Z622 15)⟩,⟨Z1526,(R (R Z5401 u86 86) u106 106),Z1526,Z1526⟩,⟨(R u49 Z2546 49),(R Z6228 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3462,Z7069,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4864 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1823 40),Z5606,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u127 Z2847 127),(R (R Z6456 u34 34) u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3696,(R (R Z7186 u82 82) u83 83),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u76 76),Z4002,(R Z7423 u92 92),(R (R u68 Z189 68) u76 76)⟩,⟨Z1235,(R (R (R Z5043 u48 48) u76 76) u112 112),Z1235,Z1235⟩,⟨Z2149,(R (R (R Z5813 u48 48) u102 102) u112 112),Z2149,Z2149⟩,⟨(R (R Z3122 u92 92) u116 116),Z6675,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z437 65),Z4316,(R Z7659 u92 92),(R u65 Z437 65)⟩,⟨Z1398,(R (R Z5331 u86 86) u102 102),Z1398,Z1398⟩,⟨Z2367,(R Z6106 u83 83),Z2367,Z2367⟩,⟨(R u127 Z3257 127),(R (R Z6972 u34 34) u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z690,(R (R Z4678 u48 48) u112 112),(R Z7816 u116 116),Z690⟩,⟨Z1553,(R (R Z5469 u48 48) u112 112),Z1553,Z1553⟩,⟨(R Z2669 u20 20),(R Z6272 u83 83),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3524,Z7106,Z3524,Z3524⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z4912 u76 76) u102 102),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1911,(R Z5656 u106 106),Z1911,Z1911⟩,⟨(R u49 Z2932 49),Z6504,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3741,(R Z7225 u82 82),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3800,(R (R Z7252 u34 34) u82 82),(R u1 Z7 1)⟩,⟨Z1038,(R (R (R Z4962 u48 48) u76 76) u112 112),Z1038,Z1038⟩,⟨Z2015,(R Z5723 u102 102),Z2015,Z2015⟩,⟨Z2989,(R Z6551 u34 34),Z2989,Z2989⟩⟩,⟨⟨Z268,(R (R Z4094 u76 76) u106 106),(R Z7480 u116 116),Z268⟩,⟨Z1289,Z5102,Z1289,Z1289⟩,⟨Z2242,(R (R Z5857 u48 48) u112 112),Z2242,Z2242⟩,⟨Z3197,Z6712,Z3197,Z3197⟩⟩,⟨⟨Z491,Z4458,(R Z7696 u34 34),Z491⟩,⟨Z1483,(R Z5362 u86 86),Z1483,Z1483⟩,⟨(R u49 Z2510 49),Z6163,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3318,(R Z6999 u34 34),Z3318,Z3318⟩⟩,⟨⟨Z714,(R Z4738 u76 76),Z714,Z714⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5531,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2763,Z6330,Z2763,Z2763⟩,⟨Z3593,(R Z7128 u34 34),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,(R (R Z7291 u82 82) u116 116),(R u65 Z31 65)⟩,⟨Z1086,(R Z4989 u76 76),Z1086,Z1086⟩,⟨(R u40 Z2043 40),Z5762,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u63 Z3024 63),Z6580,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4164 u106 106),(R Z7595 u34 34),(R u15 Z314 15)⟩,⟨Z1305,Z5146,Z1305,Z1305⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6032,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3218,(R (R Z6907 u34 34) u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z557 79),Z4550,(R (R Z7745 u34 34) u116 116),(R u79 Z557 79)⟩,⟨Z1510,(R (R Z5382 u86 86) u102 102),Z1510,Z1510⟩,⟨(R u113 Z2532 113),(R Z6200 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3418,(R Z7040 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z734 15),Z4816,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1796,(R Z5571 u106 106),Z1796,Z1796⟩,⟨(R (R Z2803 u86 86) u102 102),Z6431,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3647,Z7162,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3881,(R (R Z7357 u34 34) u83 83),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1171,(R Z5019 u76 76),Z1171,Z1171⟩,⟨(R Z2130 u106 106),(R (R Z5797 u102 102) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3086,Z6627,Z3086,Z3086⟩⟩,⟨⟨(R u68 Z380 68),(R (R Z4286 u86 86) u106 106),(R Z7642 u92 92),(R u68 Z380 68)⟩,⟨Z1344,(R (R Z5187 u48 48) u112 112),Z1344,Z1344⟩,⟨Z2344,Z6082,Z2344,Z2344⟩,⟨(R u63 Z3242 63),(R Z6936 u34 34),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4637,Z7782,(R u79 Z646 79)⟩,⟨Z1532,(R (R (R Z5408 u48 48) u86 86) u112 112),Z1532,Z1532⟩,⟨(R u113 Z2573 113),(R Z6235 u83 83),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3488,Z7078,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4879 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1846,(R (R (R Z5621 u48 48) u102 102) u112 112),Z1846,Z1846⟩,⟨Z2855,(R Z6476 u92 92),Z2855,Z2855⟩,⟨Z3703,(R (R Z7192 u34 34) u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4022 u106 106),(R Z7429 u92 92),(R u1 Z213 1)⟩,⟨Z1257,(R (R (R Z5051 u48 48) u76 76) u112 112),Z1257,Z1257⟩,⟨Z2191,(R (R (R Z5819 u48 48) u106 106) u112 112),Z2191,Z2191⟩,⟨(R u63 Z3128 63),Z6682,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4368,(R Z7666 u92 92),(R u65 Z447 65)⟩,⟨Z1406,(R (R (R Z5336 u48 48) u86 86) u112 112),Z1406,Z1406⟩,⟨(R Z2372 u48 48),(R Z6123 u92 92),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u127 Z3261 127),(R Z6978 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z694,(R (R Z4696 u48 48) u112 112),Z7836,Z694⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2673 u20 20),(R Z6280 u83 83),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3536,(R Z7110 u92 92),Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4919 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1919 u102 102),(R (R Z5668 u48 48) u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2947 113),Z6520,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3746,(R (R Z7229 u82 82) u92 92),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3814,(R (R Z7256 u34 34) u82 82),(R u1 Z18 1)⟩,⟨Z1065,(R (R Z4970 u76 76) u102 102),Z1065,Z1065⟩,⟨(R Z2024 u104 104),(R Z5737 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2998,(R Z6556 u34 34),Z2998,Z2998⟩⟩,⟨⟨Z273,(R (R (R Z4106 u48 48) u76 76) u112 112),Z7488,Z273⟩,⟨Z1293,(R (R Z5111 u48 48) u112 112),Z1293,Z1293⟩,⟨Z2250,(R (R Z5864 u48 48) u112 112),Z2250,Z2250⟩,⟨Z3201,(R Z6889 u92 92),Z3201,Z3201⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4484,(R Z7724 u116 116),(R (R Z508 u76 76) u106 106)⟩,⟨Z1497,(R (R Z5366 u86 86) u106 106),Z1497,Z1497⟩,⟨(R u49 Z2518 49),(R (R Z6170 u82 82) u83 83),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,Z7011,Z3326,Z3326⟩⟩,⟨⟨Z718,(R Z4749 u76 76),Z718,Z718⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5538 u48 48) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2773,(R Z6339 u116 116),Z2773,Z2773⟩,⟨Z3602,(R (R Z7134 u34 34) u116 116),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R Z7296 u83 83),(R u1 Z40 1)⟩,⟨Z1096,(R (R (R Z4998 u48 48) u76 76) u112 112),Z1096,Z1096⟩,⟨(R (R u40 Z2052 40) u48 48),(R (R (R Z5770 u48 48) u106 106) u112 112),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨(R u127 Z3049 127),(R Z6591 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4182,Z7622,(R u15 Z320 15)⟩,⟨Z1310,(R (R Z5153 u48 48) u112 112),Z1310,Z1310⟩,⟨Z2295,(R Z6040 u83 83),Z2295,Z2295⟩,⟨Z3223,(R (R Z6914 u82 82) u116 116),Z3223,Z3223⟩⟩,⟨⟨(R Z586 u4 4),(R (R Z4576 u48 48) u112 112),(R (R Z7756 u34 34) u116 116),(R Z586 u4 4)⟩,⟨Z1514,(R (R (R (R Z5386 u48 48) u86 86) u102 102) u112 112),Z1514,Z1514⟩,⟨(R u113 Z2536 113),(R Z6214 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3437,(R Z7047 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z742 79),Z4827,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1808,(R (R Z5582 u48 48) u112 112),Z1808,Z1808⟩,⟨(R u63 Z2814 63),Z6443,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3663,Z7166,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3895,(R (R Z7389 u83 83) u116 116),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5027 u76 76) u102 102),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2135,(R (R Z5801 u102 102) u106 106),Z2135,Z2135⟩,⟨Z3094,Z6659,Z3094,Z3094⟩⟩,⟨⟨(R u88 Z393 88),(R Z4296 u86 86),(R (R Z7647 u34 34) u92 92),(R u88 Z393 88)⟩,⟨Z1366,(R Z5313 u86 86),Z1366,Z1366⟩,⟨Z2353,Z6088,Z2353,Z2353⟩,⟨(R u127 Z3249 127),(R Z6943 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4656 u106 106),Z7790,(R u79 Z657 79)⟩,⟨Z1539,(R (R (R Z5414 u48 48) u86 86) u112 112),Z1539,Z1539⟩,⟨(R u49 Z2597 49),(R Z6250 u83 83),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3495,(R Z7097 u34 34),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4898 u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5636 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2881 u24 24),(R Z6487 u92 92),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3719,(R (R Z7199 u82 82) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4034 u48 48) u112 112),(R Z7433 u92 92),(R u65 Z227 65)⟩,⟨Z1264,(R Z5056 u76 76),Z1264,Z1264⟩,⟨Z2218,(R (R Z5833 u48 48) u112 112),Z2218,Z2218⟩,⟨(R u127 Z3152 127),Z6688,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z455,Z4404,(R Z7680 u92 92),Z455⟩,⟨(R Z1418 u20 20),(R Z5342 u86 86),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z6130 u34 34),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3268 63),(R Z6982 u34 34),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z702,(R (R Z4710 u48 48) u112 112),(R Z7843 u116 116),Z702⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5505 u48 48) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2719 49),(R Z6288 u83 83),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3555,(R (R Z7115 u92 92) u116 116),Z3555,Z3555⟩⟩,⟨⟨Z881,(R (R Z4939 u76 76) u86 86),Z881,Z881⟩,⟨(R u40 Z1926 40),(R Z5692 u106 106),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2956 113),Z6528,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3763,(R (R (R Z7235 u82 82) u92 92) u116 116),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R (R Z7269 u82 82) u116 116),(R u65 Z22 65)⟩,⟨(R Z1072 u86 86),(R Z4977 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2029,(R (R Z5748 u48 48) u112 112),Z2029,Z2029⟩,⟨Z3009,(R Z6562 u34 34),Z3009,Z3009⟩⟩,⟨⟨(R Z295 u102 102),Z4134,(R Z7576 u92 92),(R Z295 u102 102)⟩,⟨Z1297,Z5125,Z1297,Z1297⟩,⟨Z2257,(R (R Z5871 u48 48) u112 112),Z2257,Z2257⟩,⟨Z3209,Z6896,Z3209,Z3209⟩⟩,⟨⟨Z512,Z4502,(R Z7730 u116 116),Z512⟩,⟨Z1502,(R Z5372 u86 86),Z1502,Z1502⟩,⟨(R u49 Z2524 49),(R (R Z6186 u82 82) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3380,(R Z7028 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z722,(R Z4761 u106 106),Z722,Z722⟩,⟨(R Z1762 u106 106),(R Z5544 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2777,(R Z6402 u92 92),Z2777,Z2777⟩,⟨Z3616,Z7140,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3868,(R Z7331 u83 83),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1129,(R Z5007 u76 76),Z1129,Z1129⟩,⟨Z2084,Z5780,Z2084,Z2084⟩,⟨(R u127 Z3057 127),Z6608,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4259 u86 86),Z7629,(R u79 Z340 79)⟩,⟨Z1324,(R (R (R Z5161 u48 48) u102 102) u112 112),Z1324,Z1324⟩,⟨Z2326,(R Z6054 u92 92),Z2326,Z2326⟩,⟨Z3227,(R (R Z6920 u83 83) u92 92),Z3227,Z3227⟩⟩,⟨⟨(R Z590 u4 4),(R (R (R Z4607 u48 48) u102 102) u112 112),(R (R Z7760 u34 34) u116 116),(R Z590 u4 4)⟩,⟨Z1518,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1518,Z1518⟩,⟨Z2541,(R Z6220 u82 82),Z2541,Z2541⟩,⟨Z3455,(R Z7051 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4845 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1814,(R Z5599 u102 102),Z1814,Z1814⟩,⟨(R u127 Z2837 127),(R Z6450 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3690,(R (R Z7173 u82 82) u83 83),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),(R Z3986 u86 86),(R Z7411 u92 92),(R u84 (R u68 Z179 68) 84)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5035 u76 76),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2142,(R (R (R Z5807 u48 48) u102 102) u112 112),Z2142,Z2142⟩,⟨(R Z3118 u116 116),Z6667,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4306 u86 86),(R (R Z7651 u34 34) u92 92),(R u1 Z415 1)⟩,⟨(R Z1390 u92 92),(R Z5327 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2357,Z6095,Z2357,Z2357⟩,⟨(R u127 Z3253 127),(R Z6961 u34 34),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z671,(R Z4666 u106 106),Z7810,Z671⟩,⟨(R Z1548 u86 86),(R (R Z5439 u48 48) u112 112),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2634 113),(R Z6260 u83 83),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3505,Z7102,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z766 15),(R Z4907 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1893,(R (R Z5648 u48 48) u112 112),Z1893,Z1893⟩,⟨Z2912,(R Z6495 u34 34),Z2912,Z2912⟩,⟨Z3730,(R Z7216 u82 82),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4046,Z7442,(R u65 Z238 65)⟩,⟨Z1273,(R Z5078 u86 86),Z1273,Z1273⟩,⟨Z2229,(R (R (R Z5843 u48 48) u106 106) u112 112),Z2229,Z2229⟩,⟨(R u127 Z3163 127),Z6696,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z472,Z4412,(R Z7687 u92 92),Z472⟩,⟨Z1469,(R Z5351 u86 86),Z1469,Z1469⟩,⟨Z2401,Z6140,Z2401,Z2401⟩,⟨(R u127 Z3291 127),Z6990,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z706,(R (R Z4718 u48 48) u112 112),(R Z7847 u116 116),Z706⟩,⟨Z1629,(R Z5512 u102 102),Z1629,Z1629⟩,⟨(R u113 Z2733 113),(R Z6302 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3564,Z7119,Z3564,Z3564⟩⟩,⟨⟨(R Z888 u20 20),(R (R (R Z4943 u76 76) u86 86) u102 102),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1933,(R (R Z5703 u48 48) u112 112),Z1933,Z1933⟩,⟨Z2972,(R Z6536 u34 34),Z2972,Z2972⟩,⟨Z3771,(R Z7243 u82 82),Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3795,(R (R Z7248 u34 34) u82 82),(R u1 Z4 1)⟩,⟨(R Z941 u20 20),(R (R Z4950 u76 76) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1944,Z5716,Z1944,Z1944⟩,⟨Z2983,(R Z6547 u34 34),Z2983,Z2983⟩⟩,⟨⟨Z262,(R Z4074 u76 76),Z7459,Z262⟩,⟨Z1286,(R Z5086 u86 86),Z1286,Z1286⟩,⟨Z2238,(R (R (R Z5849 u48 48) u106 106) u112 112),Z2238,Z2238⟩,⟨Z3177,(R Z6707 u116 116),Z3177,Z3177⟩⟩,⟨⟨Z481,(R Z4444 u106 106),(R Z7693 u34 34),Z481⟩,⟨Z1480,(R (R (R Z5359 u48 48) u86 86) u112 112),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6156,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3299 127),(R Z6996 u34 34),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z711,(R Z4733 u76 76),Z711,Z711⟩,⟨(R Z1655 u92 92),Z5521,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2745 113),Z6319,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3585,(R Z7125 u116 116),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3847,(R Z7286 u82 82),(R u65 Z28 65)⟩,⟨Z1083,(R (R Z4984 u76 76) u106 106),Z1083,Z1083⟩,⟨(R u40 Z2037 40),(R (R (R Z5757 u48 48) u102 102) u112 112),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R Z3016 u106 106),(R Z6568 u34 34),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z300,Z4146,(R Z7592 u34 34),Z300⟩,⟨Z1302,Z5138,Z1302,Z1302⟩,⟨Z2276,(R Z5915 u34 34),Z2276,Z2276⟩,⟨Z3215,(R Z6904 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4538 u48 48) u112 112),(R Z7739 u34 34),(R u79 Z551 79)⟩,⟨Z1507,(R (R (R Z5378 u48 48) u86 86) u112 112),Z1507,Z1507⟩,⟨(R u113 Z2529 113),(R (R Z6195 u34 34) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3397,(R Z7035 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4795 u48 48) u86 86) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1788,(R (R (R Z5555 u48 48) u102 102) u112 112),Z1788,Z1788⟩,⟨(R Z2800 u102 102),(R Z6412 u34 34),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3642,Z7159,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,Z3878,(R (R (R Z7340 u83 83) u92 92) u116 116),Z88⟩,⟨(R u88 Z1158 88),(R (R Z5014 u76 76) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2109,(R Z5793 u102 102),Z2109,Z2109⟩,⟨Z3071,(R Z6619 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z349,(R Z4270 u86 86),(R Z7639 u92 92),Z349⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z5177 u106 106),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2340,Z6067,Z2340,Z2340⟩,⟨(R u63 Z3235 63),Z6933,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4624 u106 106),(R (R Z7766 u34 34) u116 116),(R u15 Z630 15)⟩,⟨Z1527,(R (R Z5402 u86 86) u106 106),Z1527,Z1527⟩,⟨(R u49 Z2548 49),(R Z6231 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3463,(R Z7070 u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4869 u102 102) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1824 40),Z5607,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u127 Z2849 127),(R Z6459 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3697,(R Z7189 u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z194,Z4006,(R (R Z7424 u34 34) u92 92),Z194⟩,⟨Z1236,(R Z5044 u76 76),Z1236,Z1236⟩,⟨Z2152,(R Z5814 u102 102),Z2152,Z2152⟩,⟨(R (R Z3123 u92 92) u116 116),Z6676,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4344 u106 106),(R Z7662 u92 92),(R u65 Z440 65)⟩,⟨Z1400,(R (R Z5333 u86 86) u106 106),Z1400,Z1400⟩,⟨Z2368,(R Z6108 u83 83),Z2368,Z2368⟩,⟨(R u127 Z3258 127),(R Z6973 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z691,(R (R Z4680 u48 48) u112 112),Z7817,Z691⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5477 u48 48) u102 102) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2670 u20 20),(R Z6274 u83 83),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3527,(R Z7107 u92 92),Z3527,Z3527⟩⟩,⟨⟨Z811,(R Z4913 u76 76),Z811,Z811⟩,⟨Z1912,(R (R Z5659 u48 48) u112 112),Z1912,Z1912⟩,⟨(R u113 Z2940 113),Z6512,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3742,(R Z7226 u82 82),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3810,(R (R Z7253 u34 34) u82 82),(R u1 Z8 1)⟩,⟨Z1048,(R Z4966 u76 76),Z1048,Z1048⟩,⟨Z2016,(R (R Z5728 u48 48) u112 112),Z2016,Z2016⟩,⟨Z2990,(R Z6552 u34 34),Z2990,Z2990⟩⟩,⟨⟨Z270,(R (R Z4096 u76 76) u106 106),Z7481,Z270⟩,⟨Z1290,Z5104,Z1290,Z1290⟩,⟨Z2244,(R (R Z5858 u48 48) u112 112),Z2244,Z2244⟩,⟨Z3198,(R Z6884 u82 82),Z3198,Z3198⟩⟩,⟨⟨Z502,Z4466,Z7700,Z502⟩,⟨Z1494,(R Z5363 u86 86),Z1494,Z1494⟩,⟨(R u49 Z2511 49),Z6164,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,(R Z7000 u34 34),Z3320,Z3320⟩⟩,⟨⟨Z715,(R Z4740 u76 76),Z715,Z715⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5532,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2767,Z6331,Z2767,Z2767⟩,⟨Z3594,(R Z7131 u34 34),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R Z7292 u82 82),(R u65 Z32 65)⟩,⟨Z1093,(R Z4990 u76 76),Z1093,Z1093⟩,⟨(R u40 Z2046 40),Z5763,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u63 Z3025 63),Z6583,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4174 u48 48) u112 112),(R Z7596 u34 34),(R u15 Z315 15)⟩,⟨Z1306,Z5147,Z1306,Z1306⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6035 u82 82),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3220,(R Z6908 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R Z562 u76 76),(R Z4564 u106 106),(R Z7746 u34 34),(R Z562 u76 76)⟩,⟨Z1511,(R (R (R Z5383 u86 86) u102 102) u106 106),Z1511,Z1511⟩,⟨(R u113 Z2533 113),(R Z6203 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3432,(R (R Z7041 u82 82) u92 92),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z735 15),(R Z4817 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1797,(R (R Z5573 u48 48) u112 112),Z1797,Z1797⟩,⟨(R (R Z2804 u86 86) u102 102),Z6436,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3649,Z7163,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3882,(R (R Z7361 u34 34) u83 83),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1181 u83 83),(R (R (R Z5022 u76 76) u102 102) u106 106),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R Z2131 u106 106),(R (R (R (R Z5798 u48 48) u102 102) u106 106) u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3087,Z6628,Z3087,Z3087⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4288 u86 86) u106 106),(R (R Z7643 u34 34) u92 92),(R u88 Z382 88)⟩,⟨Z1349,(R (R Z5188 u48 48) u112 112),Z1349,Z1349⟩,⟨Z2345,Z6083,Z2345,Z2345⟩,⟨(R u63 Z3244 63),Z6937,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4648,Z7786,(R u79 Z647 79)⟩,⟨Z1533,(R Z5410 u86 86),Z1533,Z1533⟩,⟨(R u113 Z2575 113),(R Z6242 u83 83),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3489,Z7080,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u68 Z1848 68),(R Z5623 u102 102),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2859,(R Z6480 u92 92),Z2859,Z2859⟩,⟨Z3706,(R Z7193 u82 82),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4024 u106 106),(R Z7430 u92 92),(R u65 Z221 65)⟩,⟨Z1259,(R (R (R Z5052 u48 48) u76 76) u112 112),Z1259,Z1259⟩,⟨Z2212,(R (R Z5824 u48 48) u112 112),Z2212,Z2212⟩,⟨(R u63 Z3137 63),Z6683,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4374,(R Z7673 u92 92),(R u65 Z449 65)⟩,⟨Z1407,(R Z5339 u86 86),Z1407,Z1407⟩,⟨(R Z2374 u48 48),(R Z6124 u92 92),(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨(R u127 Z3263 127),(R (R Z6979 u92 92) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z695,Z4698,Z7839,Z695⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5495 u48 48) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2700,(R (R Z6282 u83 83) u116 116),Z2700,Z2700⟩,⟨Z3538,(R Z7112 u92 92),Z3538,Z3538⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4920 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1920 u102 102),(R (R (R Z5676 u48 48) u102 102) u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2952 113),(R Z6523 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3747,(R (R Z7230 u82 82) u92 92),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R Z7260 u82 82),(R u65 Z19 65)⟩,⟨Z1069,(R (R Z4972 u76 76) u106 106),Z1069,Z1069⟩,⟨(R Z2025 u104 104),(R (R Z5739 u48 48) u112 112),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3002,(R (R Z6558 u34 34) u116 116),Z3002,Z3002⟩⟩,⟨⟨Z275,(R (R (R Z4108 u48 48) u76 76) u112 112),(R Z7567 u92 92),Z275⟩,⟨Z1294,Z5114,Z1294,Z1294⟩,⟨Z2251,(R (R Z5865 u48 48) u112 112),Z2251,Z2251⟩,⟨Z3202,Z6890,Z3202,Z3202⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4488 u106 106),Z7725,(R (R Z509 u76 76) u106 106)⟩,⟨Z1499,(R (R (R Z5369 u48 48) u86 86) u112 112),Z1499,Z1499⟩,⟨(R u49 Z2519 49),(R Z6176 u82 82),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3328,(R Z7013 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z719,Z4754,Z719,Z719⟩,⟨Z1754,Z5539,Z1754,Z1754⟩,⟨Z2774,(R Z6340 u116 116),Z2774,Z2774⟩,⟨Z3613,(R Z7135 u34 34),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R Z7305 u83 83),(R u1 Z41 1)⟩,⟨(R Z1098 u24 24),(R Z5001 u76 76),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R (R u40 Z2054 40) u48 48),(R Z5772 u106 106),(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,⟨(R u127 Z3050 127),(R Z6592 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4186,(R Z7624 u116 116),(R u79 Z328 79)⟩,⟨Z1311,(R Z5157 u102 102),Z1311,Z1311⟩,⟨Z2300,Z6043,Z2300,Z2300⟩,⟨Z3224,(R Z6915 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R Z587 u4 4),(R (R Z4596 u102 102) u106 106),(R Z7757 u34 34),(R Z587 u4 4)⟩,⟨Z1515,(R (R Z5387 u86 86) u102 102),Z1515,Z1515⟩,⟨(R u113 Z2537 113),(R Z6215 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3451,(R Z7048 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z743 79),(R Z4831 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1810,(R (R Z5583 u48 48) u112 112),Z1810,Z1810⟩,⟨(R u63 Z2815 63),Z6444,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3665,(R Z7167 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),(R Z3911 u86 86),(R Z7391 u83 83),(R u84 (R u68 Z173 68) 84)⟩,⟨(R u88 Z1216 88),(R (R Z5028 u76 76) u102 102),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2137,(R Z5802 u102 102),Z2137,Z2137⟩,⟨Z3096,Z6660,Z3096,Z3096⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),(R (R (R Z4298 u48 48) u86 86) u112 112),(R (R Z7648 u34 34) u92 92),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1383,(R Z5314 u86 86),Z1383,Z1383⟩,⟨Z2354,(R Z6090 u116 116),Z2354,Z2354⟩,⟨(R u127 Z3250 127),Z6944,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4658 u48 48) u106 106) u112 112),(R Z7795 u116 116),(R u79 Z658 79)⟩,⟨Z1542,(R Z5415 u86 86),Z1542,Z1542⟩,⟨(R u49 Z2598 49),(R (R Z6254 u34 34) u83 83),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3496,Z7098,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4899 u48 48) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1871,(R (R Z5639 u48 48) u112 112),Z1871,Z1871⟩,⟨(R u88 Z2889 88),(R Z6488 u92 92),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3725,(R Z7200 u82 82),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4036 u48 48) u112 112),(R Z7434 u34 34),(R u65 Z232 65)⟩,⟨Z1265,(R Z5074 u86 86),Z1265,Z1265⟩,⟨Z2219,(R (R Z5834 u48 48) u112 112),Z2219,Z2219⟩,⟨(R u127 Z3153 127),(R Z6691 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z459,(R (R Z4406 u48 48) u112 112),(R Z7681 u92 92),Z459⟩,⟨Z1447,(R (R Z5343 u86 86) u102 102),Z1447,Z1447⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6131 u34 34),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3269 63),Z6987,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z703,(R (R Z4712 u48 48) u112 112),Z7844,Z703⟩,⟨Z1606,Z5509,Z1606,Z1606⟩,⟨(R u113 Z2727 113),(R Z6290 u83 83),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3557,(R Z7116 u92 92),Z3557,Z3557⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4940 u76 76) u86 86),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u40 Z1927 40),(R (R Z5694 u48 48) u112 112),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2958 113),Z6531,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3765,(R (R Z7236 u82 82) u92 92),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R Z7278 u82 82),(R u65 Z23 65)⟩,⟨(R Z1074 u86 86),(R Z4978 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z2031 40),(R (R Z5749 u48 48) u112 112),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R Z3012 u106 106),(R Z6563 u34 34),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4136,(R Z7577 u92 92),(R (R Z296 u86 86) u102 102)⟩,⟨Z1298,Z5128,Z1298,Z1298⟩,⟨Z2258,Z5883,Z2258,Z2258⟩,⟨Z3210,(R Z6898 u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z518 15),Z4506,(R Z7731 u116 116),(R u15 Z518 15)⟩,⟨Z1503,(R (R Z5373 u86 86) u102 102),Z1503,Z1503⟩,⟨(R u113 Z2525 113),(R (R Z6188 u82 82) u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3392,Z7029,Z3392,Z3392⟩⟩,⟨⟨Z723,(R (R Z4764 u48 48) u112 112),Z723,Z723⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5547 u48 48) u112 112),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2778,(R Z6404 u92 92),Z2778,Z2778⟩,⟨Z3617,Z7141,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3873,(R (R Z7332 u83 83) u92 92),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1141,(R (R (R Z5008 u48 48) u76 76) u112 112),Z1141,Z1141⟩,⟨Z2104,(R (R Z5783 u48 48) u112 112),Z2104,Z2104⟩,⟨(R u127 Z3061 127),Z6611,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4260 u86 86),(R Z7631 u116 116),(R u79 Z341 79)⟩,⟨Z1333,(R Z5162 u102 102),Z1333,Z1333⟩,⟨Z2327,Z6060,Z2327,Z2327⟩,⟨Z3228,(R (R Z6922 u34 34) u83 83),Z3228,Z3228⟩⟩,⟨⟨(R Z591 u4 4),(R (R (R Z4608 u48 48) u102 102) u112 112),(R Z7761 u34 34),(R Z591 u4 4)⟩,⟨Z1519,(R Z5396 u86 86),Z1519,Z1519⟩,⟨(R u49 Z2542 49),(R (R Z6223 u82 82) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3456,(R Z7052 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z747 79),(R Z4852 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1815,(R Z5601 u106 106),Z1815,Z1815⟩,⟨(R u127 Z2840 127),(R Z6452 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3691,(R (R (R Z7176 u82 82) u83 83) u92 92),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3994,Z7412,(R u68 Z180 68)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5037 u76 76) u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2143,(R Z5808 u102 102),Z2143,Z2143⟩,⟨(R (R Z3119 u92 92) u116 116),Z6668,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4308 u86 86),(R Z7655 u92 92),(R u1 Z420 1)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5328 u86 86),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2358,Z6096,Z2358,Z2358⟩,⟨(R u127 Z3254 127),(R Z6968 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z682,(R Z4670 u106 106),Z7811,Z682⟩,⟨(R Z1550 u86 86),(R (R Z5450 u48 48) u112 112),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6262 u83 83),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3506,Z7103,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z786 79),(R Z4908 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1894,(R (R Z5649 u48 48) u112 112),Z1894,Z1894⟩,⟨(R u49 Z2920 49),(R Z6496 u34 34),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3733,(R (R Z7217 u34 34) u82 82),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4048,(R Z7444 u34 34),(R u65 Z239 65)⟩,⟨Z1280,(R (R Z5079 u86 86) u102 102),Z1280,Z1280⟩,⟨Z2230,(R Z5845 u106 106),Z2230,Z2230⟩,⟨(R u127 Z3164 127),Z6699,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z473,Z4418,(R Z7688 u34 34),Z473⟩,⟨Z1470,(R Z5352 u86 86),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6148,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3292 127),Z6991,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z707,(R (R Z4720 u48 48) u112 112),Z7848,Z707⟩,⟨(R Z1630 u24 24),(R Z5514 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2738 113),(R Z6303 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3572,Z7120,Z3572,Z3572⟩⟩,⟨⟨Z889,(R (R Z4944 u76 76) u86 86),Z889,Z889⟩,⟨Z1934,(R (R Z5704 u48 48) u112 112),Z1934,Z1934⟩,⟨Z2977,(R Z6538 u34 34),Z2977,Z2977⟩,⟨Z3773,(R Z7244 u82 82),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3797,(R (R Z7249 u34 34) u82 82),(R u1 Z5 1)⟩,⟨Z1023,(R (R Z4951 u76 76) u86 86),Z1023,Z1023⟩,⟨Z1977,(R (R Z5718 u102 102) u106 106),Z1977,Z1977⟩,⟨Z2984,(R Z6548 u34 34),Z2984,Z2984⟩⟩,⟨⟨Z263,(R Z4078 u76 76),Z7464,Z263⟩,⟨Z1287,(R Z5087 u86 86),Z1287,Z1287⟩,⟨Z2240,(R Z5850 u106 106),Z2240,Z2240⟩,⟨Z3194,(R Z6708 u116 116),Z3194,Z3194⟩⟩,⟨⟨Z483,(R (R Z4454 u48 48) u112 112),(R (R Z7694 u34 34) u116 116),Z483⟩,⟨Z1481,(R Z5360 u86 86),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6159 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3316 u112 112),(R Z6997 u34 34),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z712,(R (R Z4735 u76 76) u86 86),Z712,Z712⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5525 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2750,Z6320,Z2750,Z2750⟩,⟨Z3589,Z7126,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3848,(R Z7288 u82 82),(R u65 Z29 65)⟩,⟨Z1084,(R (R (R Z4987 u48 48) u76 76) u112 112),Z1084,Z1084⟩,⟨(R u40 Z2040 40),(R Z5759 u102 102),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z3017 u106 106),Z6571,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4154 u102 102),(R Z7593 u34 34),(R u15 Z308 15)⟩,⟨Z1303,(R Z5141 u106 106),Z1303,Z1303⟩,⟨(R (R Z2289 u106 106) u112 112),Z5939,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3216,(R (R Z6905 u82 82) u92 92),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4540 u48 48) u112 112),(R Z7743 u34 34),(R u79 Z555 79)⟩,⟨Z1508,(R Z5379 u86 86),Z1508,Z1508⟩,⟨(R u113 Z2530 113),(R (R Z6196 u34 34) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3412,Z7036,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4809 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1789,(R (R Z5562 u48 48) u112 112),Z1789,Z1789⟩,⟨(R Z2801 u86 86),Z6420,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3644,(R Z7160 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3879,(R (R Z7341 u83 83) u92 92),(R u1 Z102 1)⟩,⟨(R u88 Z1159 88),(R (R (R Z5017 u48 48) u76 76) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2122,(R Z5794 u102 102),Z2122,Z2122⟩,⟨Z3080,(R Z6620 u116 116),Z3080,Z3080⟩⟩,⟨⟨Z353,(R Z4274 u86 86),(R (R Z7640 u92 92) u116 116),Z353⟩,⟨Z1341,(R (R Z5179 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2342,Z6072,Z2342,Z2342⟩,⟨(R u63 Z3238 63),(R Z6934 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4634 u48 48) u112 112),(R (R Z7767 u34 34) u116 116),(R u15 Z634 15)⟩,⟨Z1529,(R (R (R Z5404 u48 48) u86 86) u112 112),Z1529,Z1529⟩,⟨(R u49 Z2550 49),(R Z6232 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3465,Z7071,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4872 u48 48) u102 102) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1826,(R (R Z5613 u48 48) u112 112),Z1826,Z1826⟩,⟨(R u127 Z2850 127),(R Z6464 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3699,(R (R Z7190 u82 82) u92 92),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4008,(R Z7425 u92 92),(R u1 Z200 1)⟩,⟨Z1247,(R (R (R Z5047 u48 48) u76 76) u112 112),Z1247,Z1247⟩,⟨Z2155,(R Z5815 u102 102),Z2155,Z2155⟩,⟨Z3124,(R Z6679 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4354 u48 48) u112 112),(R (R Z7664 u92 92) u116 116),(R u65 Z441 65)⟩,⟨Z1401,(R Z5334 u86 86),Z1401,Z1401⟩,⟨(R Z2369 u48 48),Z6112,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3259 127),(R Z6974 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z692,Z4692,Z7833,Z692⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5479 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2671 u20 20),(R Z6276 u83 83),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3528,(R (R Z7108 u34 34) u92 92),Z3528,Z3528⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4916 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1913,Z5661,Z1913,Z1913⟩,⟨(R u113 Z2943 113),Z6515,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3743,(R (R Z7227 u82 82) u92 92),Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3811,(R (R (R Z7254 u34 34) u82 82) u116 116),(R u1 Z9 1)⟩,⟨Z1063,(R Z4968 u76 76),Z1063,Z1063⟩,⟨Z2019,(R (R (R Z5734 u48 48) u106 106) u112 112),Z2019,Z2019⟩,⟨Z2992,(R Z6554 u34 34),Z2992,Z2992⟩⟩,⟨⟨Z271,(R Z4098 u76 76),Z7484,Z271⟩,⟨Z1291,Z5105,Z1291,Z1291⟩,⟨Z2245,(R (R Z5859 u48 48) u112 112),Z2245,Z2245⟩,⟨Z3199,Z6886,Z3199,Z3199⟩⟩,⟨⟨(R Z506 u76 76),Z4468,(R Z7709 u116 116),(R Z506 u76 76)⟩,⟨Z1495,(R (R Z5364 u86 86) u102 102),Z1495,Z1495⟩,⟨(R u49 Z2514 49),Z6167,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3324,(R Z7006 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z716,(R (R Z4744 u76 76) u106 106),Z716,Z716⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5533 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2768,Z6332,Z2768,Z2768⟩,⟨Z3595,(R Z7132 u34 34),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R Z7294 u83 83),(R u65 Z34 65)⟩,⟨Z1094,(R Z4991 u76 76),Z1094,Z1094⟩,⟨(R u40 Z2049 40),(R (R Z5764 u48 48) u112 112),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u63 Z3037 63),Z6584,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4176 u48 48) u112 112),Z7604,(R u15 Z317 15)⟩,⟨Z1307,(R Z5148 u102 102),Z1307,Z1307⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6036 u82 82),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3221,(R Z6912 u82 82),Z3221,Z3221⟩⟩,⟨⟨Z577,Z4568,(R Z7754 u34 34),Z577⟩,⟨Z1512,(R (R Z5384 u86 86) u102 102),Z1512,Z1512⟩,⟨(R u113 Z2534 113),(R Z6204 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3434,(R Z7042 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z737 15),(R Z4819 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1798,(R (R Z5577 u48 48) u112 112),Z1798,Z1798⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6439 u116 116),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3651,(R Z7164 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3885,(R Z7365 u83 83),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5024 u76 76) u102 102),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2133 u106 106),(R (R Z5799 u102 102) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3091,Z6655,Z3091,Z3091⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),(R Z4290 u86 86),(R (R Z7644 u34 34) u92 92),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1355,(R (R Z5189 u48 48) u112 112),Z1355,Z1355⟩,⟨Z2347,Z6084,Z2347,Z2347⟩,⟨(R u63 Z3247 63),Z6941,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4652 u106 106),Z7787,(R u79 Z648 79)⟩,⟨Z1536,(R (R (R Z5412 u48 48) u86 86) u112 112),Z1536,Z1536⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z6246 u83 83) u92 92),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3491,(R Z7095 u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4890 u48 48) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u68 Z1853 68),(R (R Z5628 u48 48) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2860,(R (R Z6483 u92 92) u116 116),Z2860,Z2860⟩,⟨Z3716,(R Z7197 u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4026,(R (R Z7431 u92 92) u116 116),(R u65 Z225 65)⟩,⟨Z1260,(R (R (R Z5053 u48 48) u76 76) u112 112),Z1260,Z1260⟩,⟨Z2214,(R (R Z5828 u48 48) u112 112),Z2214,Z2214⟩,⟨(R u63 Z3140 63),Z6684,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4394 u106 106),(R Z7678 u92 92),(R u65 Z450 65)⟩,⟨Z1410,(R Z5340 u86 86),Z1410,Z1410⟩,⟨Z2384,Z6127,Z2384,Z2384⟩,⟨(R u63 Z3265 63),(R Z6980 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z696,Z4706,(R Z7841 u116 116),Z696⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5503 u48 48) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2706 49),(R Z6286 u83 83),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3542,(R Z7113 u92 92),Z3542,Z3542⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4937 u76 76) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1922 u102 102),(R Z5678 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2953 113),(R Z6524 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3749,(R (R Z7233 u82 82) u92 92),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3817,(R Z7263 u82 82),(R u65 Z20 65)⟩,⟨(R Z1070 u86 86),(R (R (R Z4975 u48 48) u76 76) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2027 u104 104),(R (R Z5743 u48 48) u112 112),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3004,(R (R Z6559 u34 34) u116 116),Z3004,Z3004⟩⟩,⟨⟨Z284,(R Z4118 u76 76),(R Z7573 u92 92),Z284⟩,⟨Z1295,Z5116,Z1295,Z1295⟩,⟨Z2252,(R (R Z5869 u48 48) u112 112),Z2252,Z2252⟩,⟨Z3203,(R Z6891 u34 34),Z3203,Z3203⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4498 u48 48) u112 112),Z7726,(R Z510 u106 106)⟩,⟨Z1500,(R Z5370 u86 86),Z1500,Z1500⟩,⟨(R u49 Z2521 49),(R Z6182 u82 82),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3375,(R Z7024 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z720,Z4757,Z720,Z720⟩,⟨(R (R Z1759 u102 102) u106 106),Z5540,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2775,Z6344,Z2775,Z2775⟩,⟨Z3614,(R Z7136 u34 34),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3864,(R (R Z7320 u83 83) u92 92),(R u1 Z43 1)⟩,⟨(R Z1100 u24 24),(R Z5002 u76 76),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R (R u40 Z2055 40) u48 48),(R (R Z5775 u48 48) u112 112),(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨(R u127 Z3051 127),Z6595,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4188,Z7625,(R u79 Z331 79)⟩,⟨Z1320,(R (R Z5158 u102 102) u106 106),Z1320,Z1320⟩,⟨Z2318,Z6044,Z2318,Z2318⟩,⟨Z3225,(R Z6916 u82 82),Z3225,Z3225⟩⟩,⟨⟨Z588,(R (R (R Z4605 u48 48) u102 102) u112 112),(R Z7758 u34 34),Z588⟩,⟨Z1516,(R (R Z5388 u86 86) u102 102),Z1516,Z1516⟩,⟨(R u113 Z2538 113),(R Z6216 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,(R Z7049 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4834 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1812,(R (R Z5594 u48 48) u112 112),Z1812,Z1812⟩,⟨(R u63 Z2826 63),Z6446,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3668,Z7168,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z3974 u76 76),(R (R Z7396 u83 83) u116 116),(R u68 Z174 68)⟩,⟨(R u88 Z1218 88),(R (R Z5029 u76 76) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2139,(R (R (R Z5803 u48 48) u102 102) u112 112),Z2139,Z2139⟩,⟨Z3100,(R Z6663 u116 116),Z3100,Z3100⟩⟩,⟨⟨Z406,(R (R (R Z4300 u48 48) u86 86) u112 112),(R (R (R Z7649 u34 34) u92 92) u116 116),Z406⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5316 u86 86),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2355,(R Z6091 u116 116),Z2355,Z2355⟩,⟨(R u127 Z3251 127),Z6945,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4660 u48 48) u106 106) u112 112),Z7796,(R u79 Z659 79)⟩,⟨Z1545,(R Z5416 u86 86),Z1545,Z1545⟩,⟨(R u49 Z2610 49),(R (R Z6255 u34 34) u83 83),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,Z7099,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4900 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1873,(R (R Z5643 u48 48) u112 112),Z1873,Z1873⟩,⟨(R u88 Z2900 88),(R Z6491 u92 92),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3727,(R Z7201 u82 82),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4038,Z7439,(R u65 Z233 65)⟩,⟨Z1267,(R Z5075 u86 86),Z1267,Z1267⟩,⟨Z2223,(R (R (R Z5839 u48 48) u106 106) u112 112),Z2223,Z2223⟩,⟨(R u127 Z3154 127),(R Z6692 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z462,(R (R Z4408 u48 48) u112 112),(R Z7683 u92 92),Z462⟩,⟨Z1452,(R (R (R Z5348 u48 48) u86 86) u112 112),Z1452,Z1452⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6132 u34 34),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3271 63),Z6988,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z704,(R (R Z4714 u48 48) u112 112),Z7845,Z704⟩,⟨(R Z1627 u24 24),Z5510,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2731 113),(R Z6292 u83 83),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3559,(R Z7117 u92 92),Z3559,Z3559⟩⟩,⟨⟨(R Z886 u20 20),(R (R Z4941 u76 76) u86 86),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u40 Z1928 40),(R (R Z5698 u48 48) u112 112),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2965,(R Z6534 u34 34),Z2965,Z2965⟩,⟨Z3767,(R (R Z7237 u82 82) u92 92),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R Z7282 u82 82),(R u65 Z24 65)⟩,⟨Z1075,(R Z4980 u76 76),Z1075,Z1075⟩,⟨(R u40 Z2033 40),Z5750,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z3013,(R Z6564 u34 34),Z3013,Z3013⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4138,(R Z7578 u34 34),(R (R Z297 u86 86) u102 102)⟩,⟨Z1299,(R (R Z5134 u48 48) u112 112),Z1299,Z1299⟩,⟨Z2262,Z5903,Z2262,Z2262⟩,⟨Z3211,Z6899,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z519 15),Z4510,Z7732,(R u15 Z519 15)⟩,⟨Z1504,(R (R Z5375 u86 86) u106 106),Z1504,Z1504⟩,⟨(R u113 Z2526 113),(R Z6191 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3393,Z7030,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z726 15),(R Z4785 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,Z5548,Z1765,Z1765⟩,⟨Z2779,Z6408,Z2779,Z2779⟩,⟨Z3618,Z7144,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R (R (R Z7333 u34 34) u83 83) u92 92),(R u65 Z66 65)⟩,⟨Z1142,(R Z5009 u76 76),Z1142,Z1142⟩,⟨Z2105,(R (R Z5784 u48 48) u112 112),Z2105,Z2105⟩,⟨(R u127 Z3062 127),Z6612,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4262 u86 86),Z7632,(R u79 Z343 79)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z5163 u102 102),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2329,(R Z6062 u34 34),Z2329,Z2329⟩,⟨Z3229,(R Z6927 u83 83),Z3229,Z3229⟩⟩,⟨⟨Z618,(R Z4610 u102 102),(R Z7762 u34 34),Z618⟩,⟨Z1520,(R (R Z5397 u86 86) u106 106),Z1520,Z1520⟩,⟨(R u49 Z2543 49),(R (R Z6224 u82 82) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3458,(R (R Z7058 u34 34) u83 83),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4855 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,(R (R Z5604 u48 48) u112 112),Z1817,Z1817⟩,⟨(R u127 Z2841 127),(R (R Z6454 u34 34) u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3692,(R (R (R Z7178 u34 34) u82 82) u83 83),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z3996,Z7421,(R u84 (R u68 Z183 68) 84)⟩,⟨(R u88 Z1228 88),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2146,(R (R (R Z5811 u48 48) u102 102) u112 112),Z2146,Z2146⟩,⟨(R Z3120 u92 92),Z6671,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4310 u86 86),(R (R Z7657 u92 92) u116 116),(R u1 Z426 1)⟩,⟨Z1395,(R Z5329 u86 86),Z1395,Z1395⟩,⟨Z2365,Z6099,Z2365,Z2365⟩,⟨(R u127 Z3255 127),Z6970,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z688,(R Z4672 u106 106),(R Z7812 u116 116),Z688⟩,⟨(R Z1551 u86 86),(R (R Z5460 u48 48) u112 112),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2664,(R Z6264 u83 83),Z2664,Z2664⟩,⟨Z3517,(R Z7104 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z787 79),(R Z4910 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1896,Z5650,Z1896,Z1896⟩,⟨(R u49 Z2921 49),Z6500,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3735,(R Z7222 u82 82),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z244,(R Z4050 u76 76),(R Z7449 u34 34),Z244⟩,⟨Z1282,(R (R Z5081 u86 86) u106 106),Z1282,Z1282⟩,⟨Z2235,(R Z5846 u106 106),Z2235,Z2235⟩,⟨(R u127 Z3165 127),Z6700,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z475,Z4420,(R Z7689 u34 34),Z475⟩,⟨Z1471,(R Z5353 u86 86),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6151,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3294 127),(R Z6992 u34 34),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z708,Z4722,(R Z7850 u116 116),Z708⟩,⟨(R Z1631 u24 24),(R (R Z5517 u48 48) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2739 113),(R Z6310 u34 34),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3574,Z7122,Z3574,Z3574⟩⟩,⟨⟨Z934,(R (R (R Z4945 u76 76) u86 86) u106 106),Z934,Z934⟩,⟨(R u40 Z1938 40),Z5707,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2978,(R Z6539 u34 34),Z2978,Z2978⟩,⟨Z3774,(R (R Z7245 u82 82) u116 116),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3799,(R (R Z7251 u34 34) u82 82),(R u1 Z6 1)⟩,⟨Z1025,(R Z4956 u76 76),Z1025,Z1025⟩,⟨(R u40 Z1978 40),(R (R (R Z5721 u48 48) u102 102) u112 112),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2987,(R Z6550 u34 34),Z2987,Z2987⟩⟩,⟨⟨Z267,(R Z4084 u76 76),(R Z7465 u116 116),Z267⟩,⟨Z1288,(R (R Z5098 u48 48) u112 112),Z1288,Z1288⟩,⟨Z2241,(R (R Z5853 u48 48) u112 112),Z2241,Z2241⟩,⟨Z3195,Z6711,Z3195,Z3195⟩⟩,⟨⟨Z484,(R (R Z4456 u48 48) u112 112),(R Z7695 u34 34),Z484⟩,⟨Z1482,(R Z5361 u86 86),Z1482,Z1482⟩,⟨(R u49 Z2509 49),(R Z6160 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3317,(R (R Z6998 u34 34) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z713,(R Z4737 u76 76),Z713,Z713⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5528 u48 48) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2753,Z6328,Z2753,Z2753⟩,⟨Z3591,Z7127,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R (R Z7290 u82 82) u116 116),(R u65 Z30 65)⟩,⟨Z1085,(R Z4988 u76 76),Z1085,Z1085⟩,⟨(R u40 Z2042 40),(R Z5761 u106 106),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z3018,Z6572,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z309 15),(R Z4162 u106 106),(R (R Z7594 u34 34) u116 116),(R u15 Z309 15)⟩,⟨Z1304,(R (R Z5144 u48 48) u112 112),Z1304,Z1304⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6031,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3217,(R Z6906 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z556 79),Z4544,(R Z7744 u34 34),(R u79 Z556 79)⟩,⟨Z1509,(R Z5380 u86 86),Z1509,Z1509⟩,⟨(R u113 Z2531 113),(R Z6199 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,(R Z7038 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z732 15),Z4815,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1791,(R (R (R Z5568 u48 48) u106 106) u112 112),Z1791,Z1791⟩,⟨(R (R Z2802 u86 86) u102 102),Z6428,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3645,Z7161,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R (R Z7343 u34 34) u83 83),(R u1 Z104 1)⟩,⟨(R u88 Z1165 88),(R Z5018 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2128,(R (R Z5796 u102 102) u106 106),Z2128,Z2128⟩,⟨Z3085,Z6624,Z3085,Z3085⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R (R Z4278 u86 86) u102 102),(R Z7641 u92 92),(R (R Z374 u4 4) u24 24)⟩,⟨Z1343,(R (R Z5183 u48 48) u112 112),Z1343,Z1343⟩,⟨Z2343,Z6080,Z2343,Z2343⟩,⟨(R u63 Z3239 63),Z6935,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4636 u48 48) u112 112),(R Z7768 u34 34),(R u79 Z645 79)⟩,⟨Z1530,(R Z5406 u86 86),Z1530,Z1530⟩,⟨(R u113 Z2572 113),(R Z6234 u83 83),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3467,(R Z7072 u34 34),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z753 79),(R Z4874 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1835 40),Z5615,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u127 Z2852 127),(R Z6474 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3701,(R Z7191 u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4014 u102 102),(R Z7426 u92 92),(R u1 Z201 1)⟩,⟨Z1256,(R Z5050 u76 76),Z1256,Z1256⟩,⟨Z2189,(R Z5817 u106 106),Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R Z6680 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4356 u48 48) u112 112),(R Z7665 u92 92),(R u65 Z446 65)⟩,⟨Z1404,(R Z5335 u86 86),Z1404,Z1404⟩,⟨(R Z2370 u48 48),Z6120,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3260 127),(R Z6977 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z693,(R (R Z4694 u48 48) u112 112),(R Z7834 u116 116),Z693⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5484 u48 48) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2672 u20 20),(R Z6278 u83 83),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3531,(R Z7109 u92 92),Z3531,Z3531⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1918 u102 102),Z5662,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2946 113),Z6519,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3745,(R (R (R Z7228 u34 34) u82 82) u92 92),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3813,(R (R Z7255 u34 34) u82 82),(R u1 Z12 1)⟩,⟨Z1064,(R Z4969 u76 76),Z1064,Z1064⟩,⟨Z2022,(R Z5736 u106 106),Z2022,Z2022⟩,⟨Z2995,(R Z6555 u34 34),Z2995,Z2995⟩⟩,⟨⟨Z272,(R Z4100 u76 76),(R Z7486 u116 116),Z272⟩,⟨Z1292,(R Z5108 u106 106),Z1292,Z1292⟩,⟨Z2246,(R (R Z5863 u48 48) u112 112),Z2246,Z2246⟩,⟨Z3200,Z6888,Z3200,Z3200⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4470,Z7723,(R (R Z507 u76 76) u106 106)⟩,⟨Z1496,(R Z5365 u86 86),Z1496,Z1496⟩,⟨(R u49 Z2515 49),Z6168,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3325,Z7007,Z3325,Z3325⟩⟩,⟨⟨Z717,(R (R (R Z4747 u48 48) u76 76) u112 112),Z717,Z717⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5535 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2769,Z6336,Z2769,Z2769⟩,⟨Z3596,(R Z7133 u34 34),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3861,(R (R Z7295 u83 83) u92 92),Z35⟩,⟨Z1095,(R Z4997 u76 76),Z1095,Z1095⟩,⟨(R (R u40 Z2051 40) u48 48),Z5765,(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨(R u127 Z3045 127),Z6588,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4178,Z7611,(R u15 Z318 15)⟩,⟨Z1308,(R Z5150 u106 106),Z1308,Z1308⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z6038 u83 83),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3222,(R Z6913 u82 82),Z3222,Z3222⟩⟩,⟨⟨Z581,(R (R Z4574 u48 48) u112 112),(R Z7755 u34 34),Z581⟩,⟨Z1513,(R (R Z5385 u86 86) u102 102),Z1513,Z1513⟩,⟨(R u113 Z2535 113),(R Z6212 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3436,(R (R Z7043 u34 34) u82 82),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4822 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1799,(R (R Z5581 u48 48) u112 112),Z1799,Z1799⟩,⟨Z2806,(R Z6440 u116 116),Z2806,Z2806⟩,⟨Z3661,Z7165,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R Z7369 u83 83),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R (R (R Z5025 u48 48) u76 76) u102 102) u112 112),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2134 u106 106),(R (R Z5800 u102 102) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3093,Z6656,Z3093,Z3093⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),(R Z4294 u86 86),(R (R Z7646 u34 34) u92 92),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1364,Z5190,Z1364,Z1364⟩,⟨Z2348,Z6087,Z2348,Z2348⟩,⟨(R u127 Z3248 127),Z6942,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4654 u106 106),(R Z7788 u116 116),(R u79 Z656 79)⟩,⟨Z1538,(R (R (R Z5413 u48 48) u86 86) u112 112),Z1538,Z1538⟩,⟨(R u49 Z2595 49),(R (R Z6248 u83 83) u92 92),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3493,Z7096,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4894 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u68 Z1859 68),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u40 Z2871 40),(R (R Z6484 u92 92) u116 116),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3718,(R Z7198 u82 82),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4032,(R Z7432 u92 92),(R u65 Z226 65)⟩,⟨Z1262,(R Z5054 u76 76),Z1262,Z1262⟩,⟨Z2217,(R (R Z5832 u48 48) u112 112),Z2217,Z2217⟩,⟨(R u127 Z3151 127),Z6687,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4400,(R (R Z7679 u92 92) u116 116),(R u65 Z452 65)⟩,⟨Z1413,(R Z5341 u86 86),Z1413,Z1413⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6128,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3266 63),(R Z6981 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z697,Z4708,Z7842,Z697⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5504 u48 48) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2707 49),(R Z6287 u83 83),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3553,(R Z7114 u92 92),Z3553,Z3553⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4938 u76 76) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,(R (R Z5683 u48 48) u112 112),Z1923,Z1923⟩,⟨(R u113 Z2955 113),Z6527,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3756,(R (R Z7234 u82 82) u92 92),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R Z7268 u82 82),(R u65 Z21 65)⟩,⟨(R Z1071 u86 86),(R Z4976 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2028 u104 104),(R (R Z5747 u48 48) u112 112),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3006,(R (R Z6560 u34 34) u116 116),Z3006,Z3006⟩⟩,⟨⟨(R Z294 u86 86),(R Z4126 u86 86),(R (R Z7575 u92 92) u116 116),(R Z294 u86 86)⟩,⟨Z1296,(R (R Z5123 u48 48) u112 112),Z1296,Z1296⟩,⟨Z2256,(R (R Z5870 u48 48) u112 112),Z2256,Z2256⟩,⟨Z3208,Z6895,Z3208,Z3208⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4500 u48 48) u112 112),Z7728,(R (R Z511 u76 76) u106 106)⟩,⟨Z1501,(R Z5371 u86 86),Z1501,Z1501⟩,⟨(R u49 Z2522 49),(R Z6184 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3378,Z7027,Z3378,Z3378⟩⟩,⟨⟨Z721,(R Z4759 u102 102),Z721,Z721⟩,⟨(R (R Z1760 u102 102) u106 106),Z5541,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2776,Z6347,Z2776,Z2776⟩,⟨Z3615,Z7139,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3866,(R (R Z7322 u34 34) u83 83),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1102 u24 24),(R (R Z5003 u76 76) u102 102),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2083,(R (R Z5779 u48 48) u112 112),Z2083,Z2083⟩,⟨(R u127 Z3056 127),Z6599,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4258 u86 86),Z7626,(R u79 Z335 79)⟩,⟨Z1321,(R Z5160 u102 102),Z1321,Z1321⟩,⟨Z2319,Z6050,Z2319,Z2319⟩,⟨Z3226,(R Z6917 u83 83),Z3226,Z3226⟩⟩,⟨⟨(R Z589 u4 4),(R (R (R Z4606 u48 48) u102 102) u112 112),(R Z7759 u34 34),(R Z589 u4 4)⟩,⟨Z1517,(R (R Z5389 u86 86) u102 102),Z1517,Z1517⟩,⟨(R u113 Z2540 113),(R Z6219 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3454,(R (R Z7050 u82 82) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z745 79),Z4836,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1813,Z5598,Z1813,Z1813⟩,⟨(R u127 Z2834 127),Z6448,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3689,(R Z7171 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3978,(R Z7397 u83 83),(R u84 (R u68 Z177 68) 84)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2140,(R Z5804 u102 102),Z2140,Z2140⟩,⟨Z3109,(R Z6664 u116 116),Z3109,Z3109⟩⟩,⟨⟨(R u1 Z414 1),(R Z4302 u86 86),(R (R Z7650 u34 34) u92 92),(R u1 Z414 1)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R (R Z5323 u48 48) u86 86) u112 112),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2356,(R Z6092 u116 116),Z2356,Z2356⟩,⟨(R u127 Z3252 127),(R Z6959 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4664 u106 106),(R Z7809 u116 116),(R u79 Z660 79)⟩,⟨(R Z1547 u86 86),(R (R Z5427 u48 48) u112 112),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2632 113),(R (R Z6256 u34 34) u83 83),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3500,Z7101,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4905 u76 76) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1892,(R (R Z5647 u48 48) u112 112),Z1892,Z1892⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6494 u34 34),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3729,(R (R Z7215 u82 82) u92 92),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4042,Z7440,(R u65 Z237 65)⟩,⟨Z1268,(R Z5077 u86 86),Z1268,Z1268⟩,⟨Z2224,(R Z5840 u106 106),Z2224,Z2224⟩,⟨(R u127 Z3162 127),Z6695,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z471,Z4410,(R (R Z7685 u92 92) u116 116),Z471⟩,⟨Z1464,(R Z5350 u86 86),Z1464,Z1464⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6136,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3273 63),(R Z6989 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z705,(R (R Z4716 u48 48) u112 112),(R Z7846 u116 116),Z705⟩,⟨(R Z1628 u24 24),Z5511,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2732 113),Z6299,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3563,(R Z7118 u34 34),Z3563,Z3563⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4942 u76 76) u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1932,(R (R Z5702 u48 48) u112 112),Z1932,Z1932⟩,⟨Z2968,(R Z6535 u34 34),Z2968,Z2968⟩,⟨Z3769,(R (R Z7238 u34 34) u82 82),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3832,(R (R Z7284 u82 82) u116 116),(R u65 Z25 65)⟩,⟨Z1081,(R Z4981 u76 76),Z1081,Z1081⟩,⟨(R u40 Z2034 40),Z5752,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R Z3014 u106 106),(R Z6566 u34 34),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4140,Z7583,(R (R Z298 u86 86) u102 102)⟩,⟨Z1300,Z5135,Z1300,Z1300⟩,⟨(R Z2263 u48 48),(R Z5907 u92 92),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3212,(R (R Z6901 u82 82) u83 83),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z531 15),Z4524,(R Z7736 u34 34),(R u15 Z531 15)⟩,⟨Z1505,(R Z5376 u86 86),Z1505,Z1505⟩,⟨(R u113 Z2527 113),(R Z6192 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3394,(R Z7031 u116 116),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4790 u86 86) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1786,Z5550,Z1786,Z1786⟩,⟨Z2781,(R Z6410 u34 34),Z2781,Z2781⟩,⟨Z3619,(R Z7149 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R (R Z7334 u83 83) u92 92),(R u65 Z68 65)⟩,⟨(R Z1153 u24 24),(R Z5010 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2107,(R (R Z5785 u48 48) u112 112),Z2107,Z2107⟩,⟨(R u127 Z3063 127),Z6615,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4263 u86 86),(R (R Z7633 u34 34) u92 92),(R u79 Z344 79)⟩,⟨(R (R Z1336 u82 82) u92 92),(R (R Z5168 u48 48) u112 112),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2330,(R Z6063 u34 34),Z2330,Z2330⟩,⟨(R u63 Z3232 63),(R (R Z6929 u83 83) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4618 u102 102),(R Z7764 u34 34),(R u15 Z621 15)⟩,⟨Z1525,(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),Z1525,Z1525⟩,⟨(R u49 Z2545 49),(R Z6227 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3460,(R Z7067 u83 83),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z749 79),Z4857,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1818,Z5605,Z1818,Z1818⟩,⟨(R u127 Z2846 127),(R (R Z6455 u34 34) u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3694,(R (R Z7183 u82 82) u83 83),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z3998,Z7422,(R u84 (R u68 Z186 68) 84)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5040 u76 76) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2148,(R (R (R Z5812 u48 48) u102 102) u112 112),Z2148,Z2148⟩,⟨(R (R Z3121 u92 92) u116 116),Z6672,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4312 u86 86),(R Z7658 u92 92),(R u65 Z434 65)⟩,⟨Z1397,(R Z5330 u86 86),Z1397,Z1397⟩,⟨Z2366,(R Z6104 u82 82),Z2366,Z2366⟩,⟨(R u127 Z3256 127),(R Z6971 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z689,Z4676,(R Z7815 u116 116),Z689⟩,⟨(R Z1552 u86 86),Z5462,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2668,(R Z6270 u83 83),Z2668,Z2668⟩,⟨Z3521,Z7105,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z792 79),(R Z4911 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1897,Z5653,Z1897,Z1897⟩,⟨(R u49 Z2927 49),Z6503,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3739,(R Z7223 u82 82),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4058 u76 76) u86 86),(R (R Z7450 u34 34) u116 116),Z247⟩,⟨Z1283,(R (R (R Z5084 u48 48) u86 86) u112 112),Z1283,Z1283⟩,⟨Z2236,(R (R (R Z5847 u48 48) u106 106) u112 112),Z2236,Z2236⟩,⟨(R u127 Z3166 127),(R Z6703 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z478,Z4422,(R Z7691 u34 34),Z478⟩,⟨Z1478,(R (R Z5354 u86 86) u102 102),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6152,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3295 127),(R Z6993 u34 34),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z709,Z4726,(R Z7852 u116 116),Z709⟩,⟨(R u88 Z1646 88),Z5518,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2743 113),(R Z6311 u34 34),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3575,Z7123,Z3575,Z3575⟩⟩,⟨⟨Z935,(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),Z935,Z935⟩,⟨(R u40 Z1939 40),(R (R Z5713 u48 48) u112 112),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2979,(R Z6540 u34 34),Z2979,Z2979⟩,⟨Z3793,(R Z7246 u82 82),Z3793,Z3793⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31922 ok31922)
