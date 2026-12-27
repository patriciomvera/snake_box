import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s31832 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457353) (lf 1062926485121794060) (lf 90117)) (node (lf 1319057) (lf 109964249628744) (lf 1062957271447371844) (lf 1319057)) (node (lf 128106595147913) (lf 8264925057125391384604) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257865) (lf 9298276022413756923988) (lf 15638257865) (lf 15638257865))) (node (node (lf 92918464454789) (lf 3219847) (lf 1098959680724140052) (lf 92918464454789)) (node (lf 101716168319113) (lf 6715317483540607893520) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535523123217) (lf 7379535391378320605224) (lf 44535523123217) (lf 44535523123217)) (node (lf 16309182643) (lf 882796792805621798) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907429028706310520840) (lf 119859854393368) (lf 9003001990056021557284) (lf 82209907429028706310520840)) (node (lf 1089973376418857106) (lf 1134986279256686608) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135804116066455) (lf 113254932774956) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250171) (lf 16375513183) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107389979) (lf 10939367468) (lf 909834881834975280) (lf 6107389979)) (node (lf 2072763) (lf 900822184887795736) (lf 2072763) (lf 2072763)) (node (lf 794719) (lf 8265069186607118663734) (lf 794719) (lf 794719)) (node (lf 3326235) (lf 108860778528776) (lf 3326235) (lf 3326235)))) (node (node (node (lf 7158066364012550996100) (lf 3260753) (lf 6789140490831622602772) (lf 7158066364012550996100)) (node (lf 92370051022980) (lf 123156241842252) (lf 120959835799626) (lf 92370051022980)) (node (lf 129207314800843) (lf 7822320292945868685340) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726059) (lf 1098953083654234120) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722763) (lf 123156241842243) (lf 8560036937906308562980) (lf 9597722763)) (node (lf 1053937981793255562) (lf 7822176171160722800656) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 120410953392339) (lf 1116985074618302504) (lf 120410953392339) (lf 120410953392339)) (node (lf 138555110105330) (lf 120952655151152) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 10403094675) (lf 837759151358033948) (lf 101166210285606) (lf 10403094675)) (node (lf 1499191) (lf 900805692213133336) (lf 1499191) (lf 1499191)) (node (lf 138003542139083) (lf 1135024762163740716) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599005) (lf 6051198663690790535176) (lf 16980599005) (lf 16980599005))) (node (node (lf 10478164982626875817996) (lf 138549404860460) (lf 1044946171204288560) (lf 10478164982626875817996)) (node (lf 1663171) (lf 136347495530520) (lf 1663171) (lf 1663171)) (node (lf 123709958095008) (lf 963880277192048712) (lf 123709958095008) (lf 123709958095008)) (node (lf 3162407) (lf 6272631652368769122316) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3195229) (lf 93468420816916) (lf 10000375941)) (node (lf 8486322024707362447522) (lf 1135023667417153620) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 51132458688525) (lf 8043744272225569259548) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980484331) (lf 1044912086343999500) (lf 16980484331) (lf 16980484331))) (node (node (lf 81000834017453136196747268) (lf 900827137522073616) (lf 1044925280483147812) (lf 81000834017453136196747268)) (node (lf 1433647) (lf 1134986279256424464) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 819750793317302316) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781975) (lf 990899676537126980) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946329093) (lf 1134996726765027356) (lf 990885382684278826) (lf 1946329093)) (node (lf 1107986675685179542) (lf 981877083783626776) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 51133398294557) (lf 900815588086579246) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056439) (lf 747672308155727880) (lf 2056439) (lf 2056439))) (node (node (lf 8117288054694580748428) (lf 1116988376039227438) (lf 1098999263142838320) (lf 8117288054694580748428)) (node (lf 56630687948871) (lf 1135030259721961496) (lf 56630687948871) (lf 56630687948871)) (node (lf 1089999768120737954) (lf 981897974504865868) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3522863) (lf 8707628891700623392780) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13355835527) (lf 3309929) (lf 7305712375291212873748) (lf 13355835527)) (node (lf 26940786647049) (lf 756683904919994384) (lf 26940786647049) (lf 26940786647049)) (node (lf 61028197556295) (lf 1116985074618040360) (lf 61028197556295) (lf 61028197556295)) (node (lf 15973843176) (lf 1062930883168428052) (lf 15973843176) (lf 15973843176))) (node (node (lf 13892722831) (lf 1135014318145765392) (lf 891802891542118436) (lf 13892722831)) (node (lf 1071952929991475342) (lf 9297978747454954586128) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134705007206597) (lf 981884780365135916) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905708437736) (lf 1044946171204460618) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12282159239) (lf 963877533915988008) (lf 1062942977796210730) (lf 12282159239)) (node (lf 136351858475176) (lf 819750793317302296) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103322218715) (lf 9298113871936450363438) (lf 139103322218715) (lf 139103322218715)) (node (lf 3293443) (lf 990866690986606600) (lf 3293443) (lf 3293443))) (node (node (lf 1269903) (lf 900822190994817082) (lf 108863999754296) (lf 1269903)) (node (lf 8486466157489704943750) (lf 900805692213264412) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257863) (lf 1135030259721961548) (lf 15638257863) (lf 15638257863)) (node (lf 3506491) (lf 101164465455116) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3260747) (lf 120955675049996) (lf 1204357)) (node (lf 303139) (lf 981894683016511560) (lf 127556503011396) (lf 303139)) (node (lf 1044945627757707400) (lf 7379517370382741323804) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16712016073) (lf 9150593986731289870426) (lf 16712016073) (lf 16712016073))) (node (node (lf 756683911430455428) (lf 3441021) (lf 127553281785876) (lf 756683911430455428)) (node (lf 828755251310133384) (lf 7600761199080276983824) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 53331750395921) (lf 9297996775047603634216) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727597867093) (lf 882798991828877354) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 79724190736521) (lf 136352529055768) (lf 93469628776486) (lf 79724190736521)) (node (lf 7852204083) (lf 8265096187314162008080) (lf 7852204083) (lf 7852204083)) (node (lf 1108007568553853078) (lf 123151745384492) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727732019293) (lf 5460866824533992112136) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14698127515) (lf 116559171977260) (lf 990899676335603760) (lf 14698127515)) (node (lf 516155) (lf 1116994970222805016) (lf 516155) (lf 516155)) (node (lf 1843423) (lf 8265123229802647207990) (lf 1843423) (lf 1843423)) (node (lf 3473693) (lf 9002920909869565952008) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3227987) (lf 90169885884436) (lf 2483101701)) (node (lf 1368103) (lf 138551552344140) (lf 9003074068540780544074) (lf 1368103)) (node (lf 981897982089117834) (lf 963856087936237596) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846250155) (lf 738667311078342668) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 878287698908119056) (lf 765702101975515172) (lf 11476787339)) (node (lf 26941055131661) (lf 9297915697060171284496) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410819158163) (lf 9298086847040151207976) (lf 120410819158163) (lf 120410819158163)) (node (lf 2023543) (lf 1004418177570586674) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 89620667269148) (lf 11140726822) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 1008892084880637976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 1117015860944044076) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980484317) (lf 81372987424776) (lf 16980484317) (lf 16980484317))) (node (node (lf 121506572230805) (lf 837765199141748782) (lf 120952453726256) (lf 121506572230805)) (node (lf 97926681115943860034904130) (lf 1117005965339246616) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 942187) (lf 8265069196502723313736) (lf 942187) (lf 942187)) (node (lf 3506473) (lf 7453223273088327909388) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13221666949) (lf 3375457) (lf 801722100888240148) (lf 13221666949)) (node (lf 1384489) (lf 1135024766928781398) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 9298167905236374257692) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449731119) (lf 1004392886789505044) (lf 7449731119) (lf 7449731119))) (node (node (lf 702640716170477700) (lf 927848735286345744) (lf 7231925407792333471780) (lf 702640716170477700)) (node (lf 91277957943850287122169894) (lf 783705505100316688) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 64327672045637) (lf 927837185984806956) (lf 64327672045637) (lf 64327672045637)) (node (lf 2039929) (lf 1099000917779185732) (lf 2039929) (lf 2039929))) (node (node (lf 85771907383428) (lf 783718705078321192) (lf 8117369126630537445418) (lf 85771907383428)) (node (lf 3825655833) (lf 95660598984728) (lf 3825655833) (lf 3825655833)) (node (lf 53332555767885) (lf 954858784151928878) (lf 53332555767885) (lf 53332555767885)) (node (lf 2023647) (lf 91268592222216) (lf 2023647) (lf 2023647))) (node (node (lf 778273) (lf 837769597188259894) (lf 9002893911361545863218) (lf 778273)) (node (lf 98531217785703672605851654) (lf 6862945485923151052828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 963886874261880908) (lf 7047258149) (lf 7047258149)) (node (lf 3391797) (lf 882782497342357516) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122313) (lf 3309933) (lf 101165002326036) (lf 1122313)) (node (lf 57727112224777) (lf 837748699420622864) (lf 57727112224777) (lf 57727112224777)) (node (lf 113813078204559) (lf 7600842277067709333544) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 1004403882979688484) (lf 1990771) (lf 1990771))) (node (node (lf 13892706439) (lf 13086588952) (lf 111061680865316) (lf 13892706439)) (node (lf 26941055115281) (lf 9150422809263519252496) (lf 26941055115281) (lf 26941055115281)) (node (lf 1098999269653364932) (lf 102259682132012) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905574121656) (lf 1826896) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 31337759285257) (lf 1116985077504344104) (lf 9003074050948594499626) (lf 31337759285257)) (node (lf 11585104751532957909018) (lf 927837185984806936) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103053766813) (lf 8265123225404600696878) (lf 139103053766813) (lf 139103053766813)) (node (lf 3178765) (lf 6789203534629336137736) (lf 3178765) (lf 3178765))) (node (node (lf 1826959) (lf 927848738104918074) (lf 129754720993336) (lf 1826959)) (node (lf 40136939708425) (lf 963856087935975452) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 9298113889528636407886) (lf 16577781959) (lf 16577781959)) (node (lf 3195205) (lf 8117450174931155845132) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 8560280119092047478796) (lf 1204359)) (node (lf 1368227) (lf 1135017068199903304) (lf 9003074065242245660740) (lf 1368227)) (node (lf 1663051) (lf 7896026204447548293148) (lf 1663051) (lf 1663051)) (node (lf 1117020816129196200) (lf 1004384089891045384) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 900812294115631238) (lf 3359103) (lf 9003074038853966594068) (lf 900812294115631238)) (node (lf 1044936279962452104) (lf 9150287701274697891856) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12396576851988690042896) (lf 8265042157312772997160) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389566565) (lf 1062972119015325738) (lf 8389566565) (lf 8389566565))) (node (node (lf 87970662170764) (lf 878294296783290396) (lf 891803990382477350) (lf 87970662170764)) (node (lf 3825508373) (lf 8265123208911926280208) (lf 3825508373) (lf 3825508373)) (node (lf 51133398278171) (lf 1008919572671741996) (lf 51133398278171) (lf 51133398278171)) (node (lf 14020102025499227619420) (lf 6789032397843495747592) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14698373275) (lf 119857706909740) (lf 108857020432432) (lf 14698373275)) (node (lf 1507488) (lf 981894675969933336) (lf 1507488) (lf 1507488)) (node (lf 1843297) (lf 981886979388571706) (lf 1843297) (lf 1843297)) (node (lf 3440927) (lf 120955406614536) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 747678905225494548) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 1008919579315667022) (lf 15570108496) (lf 88859811084653856798556166)) (node (lf 44535388921925) (lf 1134992876326453276) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792478765) (lf 882782499154460684) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7453250302387237781643) (lf 107212047745040) (lf 801730896981262372) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 900799095143497744) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929206034056162730178) (lf 9298113868637915480104) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147447) (lf 14966784056) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 927848736091652124) (lf 134151559610406) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 783718697226534936) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 7822239238048180518958) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 6567779555349635563528) (lf 1056879) (lf 1056879))) (node (node (lf 10805813397) (lf 107214061273134) (lf 14093533232) (lf 10805813397)) (node (lf 97926681115943859833552900) (lf 1008922871206674456) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 9150539933640156676168) (lf 1892547) (lf 1892547)) (node (lf 3391789) (lf 9002749775282748817420) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 81369229557780) (lf 2617319431)) (node (lf 57727112241189) (lf 1135026963804553306) (lf 57727112241189) (lf 57727112241189)) (node (lf 59929625468997) (lf 837761893560320040) (lf 59929625468997) (lf 59929625468997)) (node (lf 1958063) (lf 1004410478975811604) (lf 1958063) (lf 1958063))) (node (node (lf 85771571798148) (lf 963877532305375248) (lf 8560090981101837107236) (lf 85771571798148)) (node (lf 96218744414351) (lf 9150368766067990708240) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308438262509879316) (lf 1116988373152940076) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13872528070710259515448) (lf 990900776048754758) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 954848892909928580) (lf 837761900606865448) (lf 882798990822244394) (lf 954848892909928580)) (node (lf 3825541145) (lf 5100634136) (lf 3825541145) (lf 3825541145)) (node (lf 53332555702301) (lf 1135002771931103278) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658067553) (lf 93467615510536) (lf 8658067553) (lf 8658067553))) (node (node (lf 188431) (lf 927841589735833654) (lf 11946033202) (lf 188431)) (node (lf 113812943986823) (lf 7895963154052764991516) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852564517) (lf 1135023662652096588) (lf 7852564517) (lf 7852564517)) (node (lf 3408183) (lf 990868890009862156) (lf 3408183) (lf 3408183)))) (node (node (node (lf 40133852274697) (lf 3277173) (lf 9002893894868871446548) (lf 40133852274697)) (node (lf 57728185999369) (lf 954842291477086224) (lf 57728185999369) (lf 57728185999369)) (node (lf 999912930287337614) (lf 9150368779262130241576) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577896691) (lf 122606553006116) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854093) (lf 102265520603160) (lf 1044925280483409956) (lf 26939175854093)) (node (lf 1466419) (lf 7822320286348798918672) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 109956263641132) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8255135803) (lf 990907373118521426) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330428896601853558792) (lf 95668450738220) (lf 1062947375842476080) (lf 10330428896601853558792)) (node (lf 12550824091) (lf 1116988373152940056) (lf 12550824091) (lf 12550824091)) (node (lf 139103053717661) (lf 9298167915131978907694) (lf 139103053717661) (lf 139103053717661)) (node (lf 3440913) (lf 101164197019656) (lf 3440913) (lf 3440913))) (node (node (lf 2214830097) (lf 981886984287633466) (lf 9002902928456405270596) (lf 2214830097)) (node (lf 57729796874309) (lf 1134992876326191132) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500754985) (lf 9298167932724164952142) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342661) (lf 8117459182130410602508) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335435) (lf 3490127) (lf 6125057704176870785044) (lf 1335435)) (node (lf 3020234789) (lf 116561319460940) (lf 990902974870585418) (lf 3020234789)) (node (lf 99739700883462732043010058) (lf 7379535384781250838556) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7181262891) (lf 909801897895477256) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033271307) (lf 3506559) (lf 7231871364596804927524) (lf 5033271307)) (node (lf 90068884532266470469812234) (lf 6862945479326081286160) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033618231379) (lf 954855485617045544) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641320661) (lf 14965932080) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5570207763) (lf 783715955829489692) (lf 990883183661023270) (lf 5570207763)) (node (lf 1387139474911428628) (lf 9298275985030361579536) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 104576584825608357357895706) (lf 1117009263874179116) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245789) (lf 76974940848136) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51129237020685) (lf 136347495268387) (lf 1098987168514752560) (lf 51129237020685)) (node (lf 614467) (lf 113254932774936) (lf 614467) (lf 614467)) (node (lf 106390194929471084095471648) (lf 8265123232001670463546) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3178789) (lf 6272559594774731063308) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 765693303735009300) (lf 9463472261)) (node (lf 127005338443943) (lf 981901280086278228) (lf 9003002015344788996178) (lf 127005338443943)) (node (lf 51132458688581) (lf 8043735265026314502172) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429720636300764741676) (lf 1004418175020449804) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 42333143965709) (lf 878301992559493136) (lf 909817289648767012) (lf 42333143965709)) (node (lf 59926403915789) (lf 963849490866208784) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929206034056095482002) (lf 9298140890235679752232) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 945863680263340100) (lf 16712130775) (lf 16712130775))) (node (node (lf 1946361877) (lf 981891931620196380) (lf 891806189405732906) (lf 1946361877)) (node (lf 135801968418983) (lf 92364077334552) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 9297978763947629002798) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007711) (lf 90169080578056) (lf 1007711) (lf 1007711))) (node (node (lf 10537312397) (lf 963865988708352046) (lf 15838576688) (lf 10537312397)) (node (lf 954873085387358340) (lf 1135024762163740696) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1925283) (lf 9298167929425630068808) (lf 1925283) (lf 1925283)) (node (lf 3408175) (lf 765688905688498188) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10134560903) (lf 3309923) (lf 1062930883168043028) (lf 10134560903)) (node (lf 31338833174537) (lf 1135030262339436640) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344237589254090412032012) (lf 954855485616783400) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911023) (lf 945837291984273428) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301985295) (lf 1008913528579162128) (lf 7453367401470543560740) (lf 5301985295)) (node (lf 96218677297294) (lf 7822239221555506102288) (lf 96218677297294) (lf 96218677297294)) (node (lf 121510330785941) (lf 100060658843692) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905775554793) (lf 13556768842) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5838675991) (lf 92369916100648) (lf 8707773023381373927466) (lf 5838675991)) (node (lf 12416639145) (lf 119852807585816) (lf 12416639145) (lf 12416639145)) (node (lf 68725718556701) (lf 9150512897748741242926) (lf 68725718556701) (lf 68725718556701)) (node (lf 3219847) (lf 909801896485978120) (lf 3219847) (lf 3219847))) (node (node (lf 1319063) (lf 1008913531129298998) (lf 9003056040948131495986) (lf 1319063)) (node (lf 8486466157489772093634) (lf 9297915703657241051164) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7986798663) (lf 1008926169741606988) (lf 7986798663) (lf 7986798663)) (node (lf 3359035) (lf 97865930522636) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760605869319544422404) (lf 3424633) (lf 111060607123476) (lf 79791760605869319544422404)) (node (lf 128104447402149) (lf 1134986279256260624) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535523156041) (lf 7822239234749645635624) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880275) (lf 14966620196) (lf 16577880275) (lf 16577880275))) (node (node (lf 44533509398541) (lf 13086851096) (lf 120957285662756) (lf 44533509398541)) (node (lf 133602945163411) (lf 954842291477512208) (lf 133602945163411) (lf 133602945163411)) (node (lf 12618104422856248573974) (lf 981894675969933356) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980598971) (lf 15570108511) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959660571) (lf 102265520603180) (lf 12348489776) (lf 3959660571)) (node (lf 16845856923) (lf 954863182198259736) (lf 16845856923) (lf 16845856923)) (node (lf 1135030266232520860) (lf 8265042165009354391606) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3424537) (lf 882780299124572168) (lf 3424537) (lf 3424537))) (node (node (lf 6509830161) (lf 1116994973108994106) (lf 8707773037675025088580) (lf 6509830161)) (node (lf 12101532530700077023240) (lf 7600842270470639566876) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 13282128667113555558440) (lf 9150566961834990714964) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3260743) (lf 8117477196528920117260) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 1098955282677628940) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 927851487487967304) (lf 1098986069003206724) (lf 15100813457)) (node (lf 128106595131529) (lf 9150368772665060474908) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257833) (lf 8265123247394833252438) (lf 15638257833) (lf 15638257833))) (node (node (lf 110510650499205) (lf 3375485) (lf 115458653700116) (lf 110510650499205)) (node (lf 128105521160357) (lf 6862891436130552741904) (lf 128105521160357) (lf 128105521160357)) (node (lf 53331750412305) (lf 7822257249148155150376) (lf 53331750412305) (lf 53331750412305)) (node (lf 9224480056519836713138) (lf 14966636582) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 82209907429036952849072140) (lf 123156241842200) (lf 9003056033251550101540) (lf 82209907429036952849072140)) (node (lf 8929061901273685835922) (lf 7822347307946563190800) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553951430) (lf 116553870311468) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846119099) (lf 16376389748) (lf 16846119099) (lf 16846119099))) (node (node (lf 85232590957988797898440714) (lf 13086851116) (lf 107757508788272) (lf 85232590957988797898440714)) (node (lf 16980074653) (lf 102259682131992) (lf 16980074653) (lf 16980074653)) (node (lf 778331) (lf 9298086854736732602422) (lf 778331) (lf 778331)) (node (lf 3375389) (lf 8560181037701221892104) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3293521) (lf 7231862348601457147924) (lf 1089541)) (node (lf 11275640994) (lf 123158389325900) (lf 134153975529546) (lf 11275640994)) (node (lf 120410416439435) (lf 8265042150715703230492) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943819) (lf 1099000913752653832) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403029131) (lf 89619861536784) (lf 765702099828031524) (lf 10403029131)) (node (lf 1053944578863022218) (lf 8043537100045640073232) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133605092925651) (lf 1134999473396219944) (lf 133605092925651) (lf 133605092925651)) (node (lf 136355885498580) (lf 134155384815664) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 12013707411) (lf 878304192388087836) (lf 8560118003799113007142) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 85767007469592) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733373595) (lf 1008926169741606956) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664527069) (lf 666607514862911496) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10478164980977407000588) (lf 138551552344108) (lf 1062960569982206000) (lf 10478164980977407000588)) (node (lf 1728707) (lf 138546787221528) (lf 1728707) (lf 1728707)) (node (lf 15101313184) (lf 981894675969966152) (lf 15101313184) (lf 15101313184)) (node (lf 3211559) (lf 738667307924226060) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 3244381) (lf 8117333085738890510356) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 981902379597906006) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928551710733) (lf 8265105201110486532124) (lf 59928551710733) (lf 59928551710733)) (node (lf 16913375466) (lf 1062926485121916940) (lf 16913375466) (lf 16913375466))) (node (node (lf 86321394720907) (lf 89619861962768) (lf 1062939679261065252) (lf 86321394720907)) (node (lf 26941189349415) (lf 6715398548333900709904) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158341) (lf 837765192095219756) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781943) (lf 1044942872669577284) (lf 16577781943) (lf 16577781943))) (node (node (lf 5704491029) (lf 1135014318951071772) (lf 1044928579018031146) (lf 5704491029)) (node (lf 1107986125593821334) (lf 1008898681950502936) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725718605901) (lf 7822320302841473335342) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056431) (lf 6567788562548890320904) (lf 2056431) (lf 2056431))) (node (node (lf 270363) (lf 1116999921649516590) (lf 1099005860212703280) (lf 270363)) (node (lf 47834057990151) (lf 756690502258327580) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315726437) (lf 1008919572671742028) (lf 7315726437) (lf 7315726437)) (node (lf 3244337) (lf 9002776796880513089548) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208417415) (lf 3178861) (lf 801722102901522452) (lf 11208417415)) (node (lf 57727649128485) (lf 79167790186512) (lf 57727649128485) (lf 57727649128485)) (node (lf 100949364644900102929465358) (lf 1134999473395957800) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1949932) (lf 1062972117538930708) (lf 1949932) (lf 1949932))) (node (node (lf 11745222795) (lf 107212852920344) (lf 108862657576996) (lf 11745222795)) (node (lf 26941189365801) (lf 7822257235954015617040) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510330671253) (lf 1008906378532012076) (lf 121510330671253) (lf 121510330671253)) (node (lf 1121531563521933496) (lf 1062972121162809418) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14429642887) (lf 981891932425502760) (lf 127554758180906) (lf 14429642887)) (node (lf 1531963) (lf 837765192095219736) (lf 1531963) (lf 1531963)) (node (lf 123709890977949) (lf 8265105211006091182126) (lf 123709890977949) (lf 123709890977949)) (node (lf 3178761) (lf 1044909887320358920) (lf 3178761) (lf 3178761))) (node (node (lf 1826971) (lf 900827140340645946) (lf 111063023042616) (lf 1826971)) (node (lf 1646665) (lf 85767007600668) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 1135043453861691468) (lf 15638257831) (lf 15638257831)) (node (lf 3350935) (lf 7453367388276404027404) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3342667) (lf 127552744914956) (lf 1335429)) (node (lf 319523) (lf 1008916278633300040) (lf 134153572876356) (lf 319523)) (node (lf 1044945627757707400) (lf 819740899189112860) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16712016041) (lf 9298167939321234718810) (lf 16712016041) (lf 16712016041))) (node (node (lf 900799099506311300) (lf 3473789) (lf 134150351650836) (lf 900799099506311300)) (node (lf 1044936279962468516) (lf 7822122127965194256400) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 53331750363153) (lf 900812289551695912) (lf 53331750363153) (lf 53331750363153)) (node (lf 8389599349) (lf 11409285162) (lf 8389599349) (lf 8389599349))) (node (node (lf 88520417976457) (lf 138549404860440) (lf 801731996492890150) (lf 88520417976457)) (node (lf 3422855189) (lf 9150539902853831098384) (lf 3422855189) (lf 3422855189)) (node (lf 9076798001593970114710) (lf 136347495530540) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 6051162634893771505672) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627475) (lf 116561319460908) (lf 1044942872669356080) (lf 12550627475)) (node (lf 516151) (lf 1135009369000722456) (lf 516151) (lf 516151)) (node (lf 1827035) (lf 9298140897932261146678) (lf 1827035) (lf 1827035)) (node (lf 3490077) (lf 9127460872) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3277139) (lf 8560027921910960783380) (lf 4630585349)) (node (lf 30239724216359) (lf 963883583041880142) (lf 14093533264) (lf 30239724216359)) (node (lf 1053955576127045770) (lf 981870486714155036) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15772246187) (lf 1004392886252634124) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624270987) (lf 756694357259911184) (lf 93469494558756) (lf 13624270987)) (node (lf 59926672416811) (lf 783705503087034384) (lf 59926672416811) (lf 59926672416811)) (node (lf 133605361377491) (lf 8043735271623384268840) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147507) (lf 11946156082) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013756563) (lf 85767007789084) (lf 1044926379995037734) (lf 12013756563)) (node (lf 93696104730988573316399126) (lf 1116978477548142616) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8191345281055680184474) (lf 1135030259721961516) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1139548161054703836) (lf 9002677715489687502856) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10537361549) (lf 900815593925050414) (lf 127550328799280) (lf 10537361549)) (node (lf 97926090784102505085681668) (lf 1135020364117164056) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106994141370981130044981282) (lf 9298086864632337252424) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162411) (lf 738667310071709708) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221798021) (lf 3408225) (lf 882786895388868628) (lf 13221798021)) (node (lf 26940786663461) (lf 1008926174237950042) (lf 26940786663461) (lf 26940786663461)) (node (lf 59929625501773) (lf 9298275991627431346204) (lf 59929625501773) (lf 59929625501773)) (node (lf 1958123) (lf 122605479002132) (lf 1958123) (lf 1958123))) (node (node (lf 79174300680324) (lf 954852740864573456) (lf 7305712384087305895972) (lf 79174300680324)) (node (lf 91277957943850287122169870) (lf 7822203192758487072784) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132995510293) (lf 954858784151683116) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926621122665) (lf 909835982755938374) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 954848892909928580) (lf 878297596123529256) (lf 8707664936990316838954) (lf 954848892909928580)) (node (lf 8120639543) (lf 100059182366744) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057749) (lf 981880382318805038) (lf 68725987057749) (lf 68725987057749)) (node (lf 1958111) (lf 8117315064743311228936) (lf 1958111) (lf 1958111))) (node (node (lf 221207) (lf 900819991971561526) (lf 8117459203021131530290) (lf 221207)) (node (lf 98531217821732469624815622) (lf 756690504405811228) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693637) (lf 981901273039798348) (lf 7315693637) (lf 7315693637)) (node (lf 3424565) (lf 909804095509233676) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13745036271623) (lf 3342701) (lf 9002839851673342902292) (lf 13745036271623)) (node (lf 31339370061833) (lf 900799095143333904) (lf 31339370061833) (lf 31339370061833)) (node (lf 131405532717199) (lf 7822203205952626606120) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679251) (lf 1004410480049553444) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892968591) (lf 95668450738200) (lf 8117477209723059650596) (lf 13892968591)) (node (lf 11215841098488869093392) (lf 9297996761853464100880) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 990909030104334484) (lf 954865381221548076) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056315) (lf 129757338239056) (lf 2056315) (lf 2056315))) (node (node (lf 84626873552489231146975240) (lf 1116999921246863400) (lf 882803388063301680) (lf 84626873552489231146975240)) (node (lf 11585104751532957843482) (lf 954858784151683096) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 139103322218709) (lf 9150566940944269787182) (lf 139103322218709) (lf 139103322218709)) (node (lf 3326221) (lf 97865662087176) (lf 3326221) (lf 3326221))) (node (node (lf 999887088542466190) (lf 954865386523361338) (lf 891820483728162884) (lf 999887088542466190)) (node (lf 57729796874311) (lf 981870486713892892) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 8265105228598277226574) (lf 16577781927) (lf 16577781927)) (node (lf 3227973) (lf 8707745985290935238668) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335431) (lf 3408207) (lf 8707854071681992327180) (lf 1335431)) (node (lf 1400995) (lf 1135017070347386952) (lf 13288210502) (lf 1400995)) (node (lf 50033081294923) (lf 8043600157037493141532) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925227) (lf 122604673695752) (lf 1925227) (lf 1925227))) (node (node (lf 900812294115631236) (lf 3383707) (lf 747687701318516772) (lf 900812294115631236)) (node (lf 1400875) (lf 9297861653864642740240) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502292496) (lf 9150485872852442087464) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8389566549) (lf 1099000916034355242) (lf 8389566549) (lf 8389566549))) (node (node (lf 87970662170760) (lf 89620667007004) (lf 909818389160394790) (lf 87970662170760)) (node (lf 7852204069) (lf 9298140877041540218896) (lf 7852204069) (lf 7852204069)) (node (lf 51133398212635) (lf 1117005965339246636) (lf 51133398212635) (lf 51133398212635)) (node (lf 14020102025499227553884) (lf 7231754255613330292744) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 8043618171440365453450) (lf 119859854393388) (lf 13288128560) (lf 8043618171440365453450)) (node (lf 1597507) (lf 1008916274136809496) (lf 1597507) (lf 1597507)) (node (lf 12987084341976450695248) (lf 1008908577555447866) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3473695) (lf 127552476479496) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 6567788569145960087572) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 1117005970372755534) (lf 16375513168) (lf 88859811120682653817520134)) (node (lf 51132727140427) (lf 7822347314543632957468) (lf 51132727140427) (lf 51132727140427)) (node (lf 68726792429613) (lf 909804096918732812) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1155085) (lf 783715955024183312) (lf 828752495148138532) (lf 1155085)) (node (lf 26941055082509) (lf 79169937834000) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043744303020015894674) (lf 8265105207707556298792) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986667575) (lf 891820484734795844) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 954870333855924252) (lf 801734195516145706) (lf 1220629)) (node (lf 101717107859607) (lf 819747494782369816) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 8043600166933097791534) (lf 1810525) (lf 1810525)) (node (lf 1056863) (lf 6789140484234552836104) (lf 1056863) (lf 1056863))) (node (node (lf 121506840682645) (lf 927837191689322542) (lf 990907372917112880) (lf 121506840682645)) (node (lf 117111478853765) (lf 1117009263874179096) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892515) (lf 9298113886230101524552) (lf 1892515) (lf 1892515)) (node (lf 3440941) (lf 747674507178983436) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 9932505108) (lf 4764803079)) (node (lf 31339370061863) (lf 1135026965952036954) (lf 31339370061863) (lf 31339370061863)) (node (lf 51132458639373) (lf 900812289283031080) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943823) (lf 891794096455729172) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171471) (lf 981874338628845584) (lf 101166076067876) (lf 1171471)) (node (lf 131403384971431) (lf 9297942718657935556624) (lf 131403384971431) (lf 131403384971431)) (node (lf 12544308438262509764628) (lf 1135002771930857516) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13872496543863466164280) (lf 122609103142986) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 116558702747780) (lf 878304193193394216) (lf 107763548586026) (lf 116558702747780)) (node (lf 8120639529) (lf 113254932512792) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057693) (lf 7822347324439237607470) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034785) (lf 801715503818473480) (lf 8658034785) (lf 8658034785))) (node (node (lf 778263) (lf 927848737836482614) (lf 1098976173398556722) (lf 778263)) (node (lf 127008023060679) (lf 8043537106642709839900) (lf 127008023060679) (lf 127008023060679)) (node (lf 6778560549) (lf 981902372551442508) (lf 6778560549) (lf 6778560549)) (node (lf 3424567) (lf 1044912086343614476) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 108861583835156) (lf 40134926016521)) (node (lf 89464347826477860678582280) (lf 981863889643962384) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1071978770998050958) (lf 9297942731852075089960) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846332147) (lf 945846088077295652) (lf 16846332147) (lf 16846332147))) (node (node (lf 26939175854089) (lf 107214866432024) (lf 1062939679261327396) (lf 26939175854089)) (node (lf 3959873587) (lf 8265042144118633463824) (lf 3959873587) (lf 3959873587)) (node (lf 1098999269653250196) (lf 927851479636181036) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980599027) (lf 1062972121699680338) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428900450345598984) (lf 107214061027372) (lf 1098976173398310960) (lf 10330428900450345598984)) (node (lf 16845856947) (lf 1135002771930857496) (lf 16845856947) (lf 16845856947)) (node (lf 1135030266232520916) (lf 9298276001523035996206) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3457297) (lf 8560117987306438590472) (lf 3457297) (lf 3457297))) (node (node (lf 6509830173) (lf 981891933633462330) (lf 909834882237677636) (lf 6509830173)) (node (lf 44535120437257) (lf 6715398554930970476572) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738601) (lf 9298276019115222040654) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162439) (lf 9002902897670079692812) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597579) (lf 3178833) (lf 6272631656766815633428) (lf 1597579)) (node (lf 3020201989) (lf 117658683621452) (lf 1062960569982255178) (lf 3020201989)) (node (lf 99740291179273090748661770) (lf 7600896313666168111132) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040960235) (lf 1004418174752014344) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885902347) (lf 3539327) (lf 747687703466000420) (lf 2885902347)) (node (lf 129205167055019) (lf 7379454313390888255504) (lf 129205167055019) (lf 129205167055019)) (node (lf 50033618214931) (lf 963862685006004264) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104664576213) (lf 122609640030256) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5570256915) (lf 878297595318222876) (lf 1044926379994775590) (lf 5570256915)) (node (lf 1387172460663029796) (lf 756690501989793816) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 104576584825607806998102042) (lf 1135023662652096556) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980599029) (lf 8117197971152999383048) (lf 16980599029) (lf 16980599029))) (node (node (lf 10477894764999764770828) (lf 136350381572140) (lf 111056043720752) (lf 10477894764999764770828)) (node (lf 680003) (lf 116553870311448) (lf 680003) (lf 680003)) (node (lf 12987084341976450596896) (lf 9298167921729048674362) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3195173) (lf 666609713886167052) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 6567806583544469602324) (lf 10000343173)) (node (lf 100617059360903) (lf 1008922875703066708) (lf 134155183489116) (lf 100617059360903)) (node (lf 59928551710789) (lf 8265096193911231774748) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788191944845393964) (lf 9396019212) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 42334217707533) (lf 837759150552727568) (lf 90165322580004) (lf 42334217707533)) (node (lf 11068532859376786292772) (lf 981863889644126224) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1744981) (lf 9150593959243499175976) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 1004418178778546244) (lf 16712130743) (lf 16712130743))) (node (node (lf 46731190542357) (lf 1008895937198424092) (lf 909820588183650346) (lf 46731190542357)) (node (lf 828762948696850582) (lf 927833887449874456) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332555816989) (lf 837765193303277614) (lf 53332555816989) (lf 53332555816989)) (node (lf 974959) (lf 8117306057544056471560) (lf 974959) (lf 974959))) (node (node (lf 121506572181645) (lf 981891932828155950) (lf 16375513136) (lf 121506572181645)) (node (lf 116561454579844) (lf 1008926169741606936) (lf 116561454579844) (lf 116561454579844)) (node (lf 1990851) (lf 9298276015816687157320) (lf 1990851) (lf 1990851)) (node (lf 3440943) (lf 6789167508031340363788) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11208302727) (lf 3342691) (lf 1098959680723877908) (lf 11208302727)) (node (lf 57728185999399) (lf 1135030264486920288) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344827939109294114897932) (lf 963862685005742120) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040714415) (lf 1004418175557320724) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956875) (lf 1116982327450206224) (lf 882795692287361060) (lf 9731956875)) (node (lf 130853629149350) (lf 8043600150440423374864) (lf 130853629149350) (lf 130853629149350)) (node (lf 134704470319301) (lf 927841584031383596) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775554745) (lf 14966931530) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838921751) (lf 107213658619944) (lf 11409162282) (lf 5838921751)) (node (lf 16711622839) (lf 123151745122328) (lf 16711622839) (lf 16711622839)) (node (lf 68725718491165) (lf 9298086850338686091310) (lf 68725718491165) (lf 68725718491165)) (node (lf 3227907) (lf 74772159791112) (lf 3227907) (lf 3227907))) (node (node (lf 1319055) (lf 1116999922186387510) (lf 7453367412465659838520) (lf 1319055)) (node (lf 7896134315035445444742) (lf 783712100156801052) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6912794663) (lf 1117012562409111628) (lf 6912794663) (lf 6912794663)) (node (lf 3391803) (lf 7231952416195958210572) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92918464454791) (lf 3449251) (lf 8117477200926966628372) (lf 92918464454791)) (node (lf 101716168335497) (lf 6198808649475800924176) (lf 101716168335497) (lf 101716168335497)) (node (lf 53331750412365) (lf 7896026211044618059816) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577880243) (lf 990882084351082532) (lf 16577880243) (lf 16577880243))) (node (node (lf 44533509398537) (lf 113262784528408) (lf 127554355527716) (lf 44533509398537)) (node (lf 837769598262853778) (lf 981863889644388368) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135804116164807) (lf 1008916274136809516) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315739) (lf 15571083368) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107144219) (lf 107214866432044) (lf 1044936275599491120) (lf 6107144219)) (node (lf 138001260109995) (lf 1008906378532012056) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135028616763703452) (lf 981884780365316150) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3473689) (lf 107761266884616) (lf 3473689) (lf 3473689))) (node (node (lf 10805813393) (lf 1116999922454822970) (lf 9002920942854914785348) (lf 10805813393)) (node (lf 12101532530700077006856) (lf 7822203199355556839452) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 108807751456828358694338600) (lf 9298140914424935563348) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293511) (lf 8707773006888699510796) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 1106053) (lf 3195211) (lf 115458116829196) (lf 1106053)) (node (lf 1843361) (lf 954873085252239432) (lf 115461874925636) (lf 1843361)) (node (lf 127556839325892) (lf 9297942725255005323292) (lf 127556839325892) (lf 127556839325892)) (node (lf 136904835915977) (lf 9150593984532266614870) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 110512261111941) (lf 3391869) (lf 8117513229723985657876) (lf 110512261111941)) (node (lf 128104447385737) (lf 7379400270195359711248) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750395977) (lf 8264979106917989695528) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 1062940778773078054) (lf 2007157) (lf 2007157))) (node (node (lf 82209907429036952849072136) (lf 123158389325848) (lf 9003074047650059616292) (lf 82209907429036952849072136)) (node (lf 3825623077) (lf 8265069165716397735952) (lf 3825623077) (lf 3825623077)) (node (lf 999917328870719638) (lf 117653516156972) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298289549712696230074) (lf 1062970465587028060) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361555) (lf 113260637044780) (lf 945863679390810160) (lf 10537361555)) (node (lf 2072733) (lf 954865381221548056) (lf 2072733) (lf 2072733)) (node (lf 778327) (lf 9298113876334496874550) (lf 778327) (lf 778327)) (node (lf 3391773) (lf 9002902895471056437256) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3162451) (lf 7305649324896429572116) (lf 872488965)) (node (lf 92370051022980) (lf 136352529055820) (lf 8707854105766852788298) (lf 92370051022980)) (node (lf 129207314768011) (lf 927827290380402716) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943787) (lf 666609717040283660) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 107212047581200) (lf 6567806592340562624548) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 8264898028930557345808) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 118211795902611) (lf 8265069178910537269288) (lf 118211795902611) (lf 118211795902611)) (node (lf 138554908754132) (lf 1004410480989077554) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 14161191059) (lf 900809546141335580) (lf 107763280150566) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 954848888546885656) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003407855819) (lf 1117012562409111596) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980549869) (lf 6567707497755597504520) (lf 16980549869) (lf 16980549869))) (node (node (lf 10478164982626875768844) (lf 819750800632234030) (lf 1098989367538040880) (lf 10478164982626875768844)) (node (lf 1613893) (lf 954876376337989656) (lf 1613893) (lf 1613893)) (node (lf 876645) (lf 1008916274136842312) (lf 876645) (lf 876645)) (node (lf 3309863) (lf 6789140486433576091660) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3277149) (lf 8707628896098669903892) (lf 13221601413)) (node (lf 8486322021408760414342) (lf 1008923975214694486) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132727140421) (lf 8265123215508996046876) (lf 51132727140421) (lf 51132727140421)) (node (lf 1957999) (lf 1062972117002059788) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720901) (lf 107212048007184) (lf 1098968476816900132) (lf 86321394720901)) (node (lf 26941189316623) (lf 6862972500923845558288) (lf 26941189316623) (lf 26941189316623)) (node (lf 46734814781461) (lf 900815587817930796) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 1062957271447494724) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525670547) (lf 92369915838504) (lf 1062942977795948586) (lf 117108525670547)) (node (lf 1515577) (lf 1116985074618007576) (lf 1515577) (lf 1515577)) (node (lf 51133398229021) (lf 9150485876150976970798) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056415) (lf 6789149491433807593480) (lf 2056415) (lf 2056415))) (node (node (lf 270359) (lf 1135002774548742190) (lf 101167015591986) (lf 270359)) (node (lf 98531217821735768226848834) (lf 6420223628153316507676) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852597349) (lf 1117005965339246668) (lf 7852597349) (lf 7852597349)) (node (lf 3309873) (lf 801717702841729036) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13355901063) (lf 3195245) (lf 97866467393556) (lf 13355901063)) (node (lf 31338833158153) (lf 783705503086870544) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929432590) (lf 7379481348182792060968) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1949928) (lf 1004396186398179364) (lf 1949928) (lf 1949928))) (node (node (lf 13892706443) (lf 92369915805720) (lf 9002902910864219226148) (lf 13892706443)) (node (lf 26941189365777) (lf 8043618164838932889616) (lf 26941189365777) (lf 26941189365777)) (node (lf 134705007206549) (lf 1116992771199516716) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905708437688) (lf 1099000918181838922) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14429905047) (lf 1008898686447255592) (lf 129753781469226) (lf 14429905047)) (node (lf 11584834533905444192282) (lf 900815587817930776) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 139103053766869) (lf 9150548926545760272430) (lf 139103053766869) (lf 139103053766869)) (node (lf 3211529) (lf 1062924286098276360) (lf 3211529) (lf 3211529))) (node (node (lf 1237135) (lf 102265520750650) (lf 12348686392) (lf 1237135)) (node (lf 44535120453701) (lf 927827290380140572) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 8265096221399022469198) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 882782498147827724) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 129751768203276) (lf 1597573)) (node (lf 352291) (lf 1008916280780783688) (lf 8707854102468317904964) (lf 352291)) (node (lf 127556839325832) (lf 7600878299267658596380) (lf 127556839325832) (lf 127556839325832)) (node (lf 15638012073) (lf 9298276025712291807322) (lf 15638012073) (lf 15638012073))) (node (node (lf 7379454313395251101828) (lf 3506557) (lf 9003001981259928535060) (lf 7379454313395251101828)) (node (lf 1044928033423917192) (lf 8043483056850111528976) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12396644407632502292552) (lf 7600959370658021179432) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8121131093) (lf 14966669354) (lf 8121131093) (lf 8121131093))) (node (node (lf 720655664502898824) (lf 138551552344088) (lf 828753594659766310) (lf 720655664502898824)) (node (lf 7852154917) (lf 9298113855443775946768) (lf 7852154917) (lf 7852154917)) (node (lf 1794139) (lf 138546787221548) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419804) (lf 630578717843881992) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698111123) (lf 117658683621420) (lf 1062957271447273520) (lf 14698111123)) (node (lf 516143) (lf 109956263641112) (lf 516143) (lf 516143)) (node (lf 1827031) (lf 9298167919530025418806) (lf 1827031) (lf 1827031)) (node (lf 3522845) (lf 1044909887320621064) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3342675) (lf 8707601874500905631764) (lf 1409392645)) (node (lf 25841275035655) (lf 981897981551394894) (lf 1098993765584617552) (lf 25841275035655)) (node (lf 1053962173196812426) (lf 1008892084881031196) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1941613) (lf 1004396184787566604) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 878294295977984016) (lf 8707628904894762926116) (lf 11476885643)) (node (lf 24741897609229) (lf 819734300642869264) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410953375891) (lf 8265096200508301541416) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147495) (lf 14966734898) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 107212853313564) (lf 120957419880486) (lf 14161240211)) (node (lf 101717107957927) (lf 1134992876326060056) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 1135043453861691436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 6125057697579801018376) (lf 1056891) (lf 1056891))) (node (node (lf 121506572230797) (lf 900827139535339566) (lf 129749620490288) (lf 121506572230797)) (node (lf 97926681079912863791333380) (lf 963886874261880856) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 8043735289215570313288) (lf 1925351) (lf 1925351)) (node (lf 3195179) (lf 90169349013516) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7231862348606289805445) (lf 3440993) (lf 891794094777827348) (lf 7231862348606289805445)) (node (lf 31338833174565) (lf 1008926176385433690) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132727140365) (lf 783718697226567720) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958119) (lf 828743701672427540) (lf 1958119) (lf 1958119))) (node (node (lf 85771571798154) (lf 954870333050617872) (lf 801730898994544676) (lf 85771571798154)) (node (lf 91277957943850287122137102) (lf 8043564121643404345360) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327672045589) (lf 963865983540641836) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077753) (lf 13288333382) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 116558702747794) (lf 819747502097350696) (lf 9002812842170206535722) (lf 116558702747794)) (node (lf 31339772715033) (lf 102258474057752) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332555767837) (lf 1008901980485681198) (lf 53332555767837) (lf 53332555767837)) (node (lf 137455464202462) (lf 8560036922513145774088) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 221199) (lf 900827140072210486) (lf 9002902918560800620594) (lf 221199)) (node (lf 118211393167559) (lf 7600815248872875294748) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315693605) (lf 1008922871206674508) (lf 7315693605) (lf 7315693605)) (node (lf 3506485) (lf 76971183046668) (lf 3506485) (lf 3506485)))) (node (node (node (lf 22541129293831) (lf 3285391) (lf 107762072190996) (lf 22541129293831)) (node (lf 57728186064937) (lf 79169937670160) (lf 57728186064937) (lf 57728186064937)) (node (lf 131405532684431) (lf 8043564134837543878696) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679219) (lf 909817291058266148) (lf 7852679219) (lf 7852679219))) (node (node (lf 7600842263877932630150) (lf 107214061027352) (lf 8707773020082839044132) (lf 7600842263877932630150)) (node (lf 1369121227842846736) (lf 900799095412162576) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1098999269653364884) (lf 1008908577555300396) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389615707) (lf 14093639762) (lf 8389615707) (lf 8389615707))) (node (node (lf 10330320810210796666888) (lf 1134999476013858856) (lf 97861903990832) (lf 10330320810210796666888)) (node (lf 94905178124557991190806554) (lf 981880382318559256) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709890928797) (lf 9298140893534214635566) (lf 123709890928797) (lf 123709890928797)) (node (lf 3375377) (lf 9002812823478508863496) (lf 3375377) (lf 3375377))) (node (node (lf 1318945) (lf 954870335869190202) (lf 108864805060676) (lf 1318945)) (node (lf 44535120453641) (lf 1008892084880769052) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 8265123242996786741326) (lf 15503777959) (lf 15503777959)) (node (lf 3260741) (lf 9002893890470824935436) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597575) (lf 3440975) (lf 9003001976861882023948) (lf 1597575)) (node (lf 1466531) (lf 113260637044812) (lf 127556637229126) (lf 1466531)) (node (lf 50033081278475) (lf 8264961085922410414108) (lf 50033081278475) (lf 50033081278475)) (node (lf 7315742795) (lf 882780300131205128) (lf 7315742795) (lf 7315742795))) (node (node (lf 1138699) (lf 3408255) (lf 6567788577942053109796) (lf 1138699)) (node (lf 32438747504683) (lf 756683905188560912) (lf 32438747504683) (lf 32438747504683)) (node (lf 12396644407632502259728) (lf 9298059825442386935848) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 112434676557187077582389332) (lf 107758515421232) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 87970662154376) (lf 85766403620892) (lf 91264834207782) (lf 87970662154376)) (node (lf 7852204053) (lf 9150593946049359642640) (lf 7852204053) (lf 7852204053)) (node (lf 67626072629275) (lf 1135020364117164076) (lf 67626072629275) (lf 67626072629275)) (node (lf 14020102025498824900700) (lf 7305541231908302716936) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1286173) (lf 123156241842220) (lf 1044943972181000240) (lf 1286173)) (node (lf 565315) (lf 1117002666804314136) (lf 565315) (lf 565315)) (node (lf 12986944728738600452128) (lf 8265069188806141919290) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3490079) (lf 134149546344456) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 91269397528596) (lf 4630683653)) (node (lf 100617059377319) (lf 1135020366734786638) (lf 120960372670546) (lf 100617059377319)) (node (lf 59928820162635) (lf 8265069172313467502620) (lf 59928820162635) (lf 59928820162635)) (node (lf 68726792233005) (lf 1004413776973873164) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 24740152582155) (lf 878297594512916496) (lf 882795691481890852) (lf 24740152582155)) (node (lf 59926672416805) (lf 927820693310373904) (lf 59926672416805) (lf 59926672416805)) (node (lf 8929188018558074372242) (lf 9150548923247225389096) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130803) (lf 909834883244310596) (lf 16712130803) (lf 16712130803))) (node (node (lf 1677893651) (lf 963877533110681628) (lf 828755793683021866) (lf 1677893651)) (node (lf 135802102669479) (lf 837761893560287256) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555817045) (lf 8264961095818015064110) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056831) (lf 7231862342004387381256) (lf 1056831) (lf 1056831))) (node (node (lf 10805813389) (lf 954858784151683107) (lf 14764703792) (lf 10805813389)) (node (lf 116561655931074) (lf 1135023662652096536) (lf 116561655931074) (lf 116561655931074)) (node (lf 1990891) (lf 8265105225299742343240) (lf 1990891) (lf 1990891)) (node (lf 3457325) (lf 747674509326467084) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4765048839) (lf 3539297) (lf 990873288056373268) (lf 4765048839)) (node (lf 26940786663433) (lf 1117015863829921888) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551661581) (lf 92364077367336) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943791) (lf 909808494965243924) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154255887) (lf 981891930814890000) (lf 8560118002699601379364) (lf 3154255887)) (node (lf 131403384971407) (lf 7379517363785671557136) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510330785989) (lf 837769590141796396) (lf 121510330785989) (lf 121510330785989)) (node (lf 13872528070710259417144) (lf 945866978798223434) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1237015) (lf 900812295390167080) (lf 891806190077001770) (lf 1237015)) (node (lf 8120639513) (lf 116553870049304) (lf 8120639513) (lf 8120639513)) (node (lf 68725718556749) (lf 8043708253324154880046) (lf 68725718556749) (lf 68725718556749)) (node (lf 3162371) (lf 828737101985349640) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572614215221262) (lf 981891933365026870) (lf 134152364916786) (lf 86441664369572614215221262)) (node (lf 118210990497927) (lf 8264898035527627112476) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 1008923970718318668) (lf 7047274567) (lf 7047274567)) (node (lf 3506487) (lf 1062926485121531916) (lf 3506487) (lf 3506487)))) (node (node (node (lf 40134926082057) (lf 3375481) (lf 9002902902068126203924) (lf 40134926082057)) (node (lf 101716168335525) (lf 1008885487810838544) (lf 101716168335525) (lf 101716168335525)) (node (lf 1071978770998018190) (lf 7379517376979811090472) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662547) (lf 1004418176631062564) (lf 16443662547) (lf 16443662547))) (node (node (lf 26939175837705) (lf 109962102112280) (lf 1098968476817162276) (lf 26939175837705)) (node (lf 102816619585683) (lf 9150485859658302554128) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761367) (lf 954873077803057196) (lf 1761367) (lf 1761367)) (node (lf 16980599019) (lf 14764728412) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330428900450345582600) (lf 100066497314860) (lf 882806686598234160) (lf 10330428900450345582600)) (node (lf 12550758555) (lf 900819985864507416) (lf 12550758555) (lf 12550758555)) (node (lf 1008927827197329564) (lf 837769591349788726) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3375385) (lf 9002839845076273135624) (lf 3375385) (lf 3375385))) (node (node (lf 2214797329) (lf 1008908582051905594) (lf 111063828348996) (lf 2214797329)) (node (lf 57729259970569) (lf 6862972507520915324956) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 8265105231896812109908) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211591) (lf 909804095912099852) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335443) (lf 3211601) (lf 738671705970737172) (lf 1335443)) (node (lf 6778363941) (lf 119857706909772) (lf 8117513259410799607882) (lf 6778363941)) (node (lf 99740291233316286277107722) (lf 8264979100320919928860) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846266603) (lf 9127583752) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033385995) (lf 89619861889040) (lf 91270471270436) (lf 5033385995)) (node (lf 837765199679471754) (lf 756683907336044560) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102158438020456222141603906) (lf 981877083783921704) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028053) (lf 778288) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5570453523) (lf 819744752848519196) (lf 1062940778772693030) (lf 5570453523)) (node (lf 1387172460663029780) (lf 85764859985944) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 121510733439179) (lf 1008923970718318636) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180253) (lf 8559919828922833928200) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85837127537679366701088780) (lf 136347495456812) (lf 13556596784) (lf 85837127537679366701088780)) (node (lf 1614019) (lf 119852807847960) (lf 1614019) (lf 1614019)) (node (lf 15101313244) (lf 927851479636213832) (lf 15101313244) (lf 15101313244)) (node (lf 3227941) (lf 81373255860236) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074084997) (lf 3391835) (lf 6789167512429386874900) (lf 11074084997)) (node (lf 127005875364007) (lf 1008922877850550356) (lf 134155988795496) (lf 127005875364007)) (node (lf 42336231399437) (lf 9150539909450900865052) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016824868412175078228012) (lf 14966423564) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 42334217805837) (lf 878304191582781456) (lf 11006246948) (lf 42334217805837)) (node (lf 11068532857727317475340) (lf 1008885487811002384) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 51132995625029) (lf 9298167911833444024360) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880279) (lf 13154115652) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677893637) (lf 1008913529384468508) (lf 93463857463338) (lf 1677893637)) (node (lf 1107986675685277862) (lf 954855485616750616) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 51133398294605) (lf 8264979110216524578862) (lf 51133398294605) (lf 51133398294605)) (node (lf 974943) (lf 8560027915313891016712) (lf 974943) (lf 974943))) (node (node (lf 14832345237) (lf 1008901984982138926) (lf 1044956066809086000) (lf 14832345237)) (node (lf 1630279) (lf 1135026961187029016) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 954876376337989708) (lf 1990819) (lf 1990819)) (node (lf 3457327) (lf 765688907835981836) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355786375) (lf 3178857) (lf 6789203541226405904404) (lf 13355786375)) (node (lf 57727112241161) (lf 1135043458626453624) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 981877083783659560) (lf 1695823) (lf 1695823)) (node (lf 16040960233) (lf 9932890132) (lf 16040960233) (lf 16040960233))) (node (node (lf 9731956871) (lf 1116999919636250640) (lf 107763145932836) (lf 9731956871)) (node (lf 130853629149326) (lf 8264961079325340647440) (lf 130853629149326) (lf 130853629149326)) (node (lf 117112149942421) (lf 954863182198259756) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775456441) (lf 990902975072010314) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12282159251) (lf 927848736896958504) (lf 990885382684540970) (lf 12282159251)) (node (lf 136901614297257) (lf 136347495268376) (lf 136901614297257) (lf 136901614297257)) (node (lf 105181121531399715726983244) (lf 8265096203806836424750) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3252619) (lf 945830694041813000) (lf 3252619) (lf 3252619))) (node (node (lf 1826977) (lf 1135007172595253302) (lf 882806687403638840) (lf 1826977)) (node (lf 8486430125394151096454) (lf 819740897712635932) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 1135026961187029068) (lf 16040927463) (lf 16040927463)) (node (lf 3440955) (lf 7453313345080875483148) (lf 3440955) (lf 3440955)))) (node (node (node (lf 110510650499207) (lf 3506553) (lf 9002920916466635718676) (lf 110510650499207)) (node (lf 128105521160359) (lf 702640709660016656) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535523155985) (lf 8264961092519480180776) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846315731) (lf 1062972118612672548) (lf 16846315731) (lf 16846315731))) (node (node (lf 82208726765350394861289480) (lf 116559171977240) (lf 129753378816036) (lf 82208726765350394861289480)) (node (lf 1089973376620322978) (lf 1008885487811264528) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 118211661586583) (lf 1117002666804314156) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315707) (lf 15838576735) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959644179) (lf 109962102112300) (lf 1062950674377408560) (lf 3959644179)) (node (lf 1126002723126591642) (lf 1116992771199516696) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1135030266232471708) (lf 1008906378532192310) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3490073) (lf 8560172030501967134728) (lf 3490073) (lf 3490073))) (node (node (lf 1319069) (lf 1135009371618508858) (lf 13153992772) (lf 1319069)) (node (lf 128106595147973) (lf 7895990175650529263644) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196222757233557544) (lf 9150593983432754987092) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3342663) (lf 9002920912068589207564) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 1138821) (lf 3244363) (lf 9002956940865608237068) (lf 1138821)) (node (lf 1335331) (lf 963880284506996808) (lf 120959433146436) (lf 1335331)) (node (lf 110514207752328) (lf 6863008536317934354460) (lf 110514207752328) (lf 110514207752328)) (node (lf 128108608430249) (lf 9298167937122211463254) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 110512261177481) (lf 3416479) (lf 120956211920916) (lf 110512261177481)) (node (lf 128105521160329) (lf 702640711807500304) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535388905489) (lf 9150422822457658785832) (lf 44535388905489) (lf 44535388905489)) (node (lf 8389566579) (lf 1099000915765919782) (lf 8389566579) (lf 8389566579))) (node (node (lf 82209907429036952849055752) (lf 136350381572120) (lf 765703199339659302) (lf 82209907429036952849055752)) (node (lf 3825623061) (lf 9150512881256066826256) (lf 3825623061) (lf 3825623061)) (node (lf 1108007568553951382) (lf 119852807847980) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2072701) (lf 1062977062656868447) (lf 2072701) (lf 2072701))) (node (node (lf 10537361547) (lf 113262784528428) (lf 13153894448) (lf 10537361547)) (node (lf 16912957596) (lf 1008908577555300376) (lf 16912957596) (lf 16912957596)) (node (lf 778319) (lf 8265105215404137693238) (lf 778319) (lf 778319)) (node (lf 3440925) (lf 111059801817096) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3195219) (lf 738671708118220820) (lf 1409359877)) (node (lf 11074289796) (lf 138549404860492) (lf 9003002010946742485066) (lf 11074289796)) (node (lf 1053962173398212802) (lf 954848888547278876) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250187) (lf 1004384090159480844) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624254603) (lf 734172510832263184) (lf 6789167521225479897124) (lf 13624254603)) (node (lf 26941055131685) (lf 9150341744470226436112) (lf 26941055131685) (lf 26941055131685)) (node (lf 133605361361107) (lf 9150512894450206359592) (lf 133605361361107) (lf 133605361361107)) (node (lf 138555110105300) (lf 1004413779524010034) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 12013723795) (lf 85767007526940) (lf 891803991053746214) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 981870486713761816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410684874907) (lf 1135026961187029036) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980549853) (lf 6789068426640514777096) (lf 16980549853) (lf 16980549853))) (node (node (lf 10537361557) (lf 878301994572759086) (lf 655408) (lf 10537361557)) (node (lf 46734412161093) (lf 1008919572671741976) (lf 46734412161093) (lf 46734412161093)) (node (lf 876647) (lf 1135017065582264392) (lf 876647) (lf 876647)) (node (lf 3375401) (lf 7231862344203410636812) (lf 3375401) (lf 3375401)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 9002776801278559600660) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 1008923977362178134) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162629) (lf 9298140883638609985564) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960495) (lf 1099000914021089292) (lf 7449960495) (lf 7449960495))) (node (node (lf 702640716170477700) (lf 927831143100301328) (lf 6789203550022498926628) (lf 702640716170477700)) (node (lf 91276186993368266130636814) (lf 7379481334988652527632) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327135158293) (lf 95662612267052) (lf 64327135158293) (lf 64327135158293)) (node (lf 9150697582724241866934) (lf 1062972120760156228) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 117108525670533) (lf 107213658357800) (lf 1098971775351783466) (lf 117108525670533)) (node (lf 3825655849) (lf 1134999473395925016) (lf 3825655849) (lf 3825655849)) (node (lf 68725718605853) (lf 9298059828740921819182) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 7231871349203642138632) (lf 2023663) (lf 2023663))) (node (node (lf 270351) (lf 1135014320159031342) (lf 107764085456946) (lf 270351)) (node (lf 98530627489893313900199942) (lf 6715371533333206204444) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047258181) (lf 1135020364117164108) (lf 7047258181) (lf 7047258181)) (node (lf 3375413) (lf 828739301008605196) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13356032135) (lf 3244397) (lf 8560090972305744085012) (lf 13356032135)) (node (lf 57728185999397) (lf 819734300642705424) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405532717255) (lf 783718699239850024) (lf 131405532717255) (lf 131405532717255)) (node (lf 1933544) (lf 1004400584444756004) (lf 1933544) (lf 1933544))) (node (node (lf 11745222791) (lf 10939105304) (lf 909817290051633188) (lf 11745222791)) (node (lf 26941189333009) (lf 8264979093723850162192) (lf 26941189333009) (lf 26941189333009)) (node (lf 134704470204565) (lf 1135007169977434156) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905708339384) (lf 778320) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 963870385950048390) (lf 1008913530189774888) (lf 134151828045866) (lf 963870385950048390)) (node (lf 11585104751532957909034) (lf 95662612267032) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 121510733455517) (lf 9298122879135705120814) (lf 121510733455517) (lf 121510733455517)) (node (lf 3293449) (lf 1098953083654111240) (lf 3293449) (lf 3293449))) (node (node (lf 1826967) (lf 927843788759089210) (lf 127555697705016) (lf 1826967)) (node (lf 57729259987013) (lf 954848888547016732) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 9150539936938691559502) (lf 16040911015) (lf 16040911015)) (node (lf 3178821) (lf 107761535320076) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 134149814779916) (lf 1138823)) (node (lf 1351843) (lf 1117002669690388552) (lf 9003002007648207601732) (lf 1351843)) (node (lf 127556839309448) (lf 7822239228152575868956) (lf 127556839309448) (lf 127556839309448)) (node (lf 136904835670185) (lf 9298276029010826690656) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 900812293645844612) (lf 3539325) (lf 9003056024455457079316) (lf 900812293645844612)) (node (lf 1044936279962468488) (lf 8264843985735028801552) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 101553310987325458780586000) (lf 8043681228427855724584) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 68727329300565) (lf 990885382885965866) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 720655664502898824) (lf 756694358065217564) (lf 882796790993518630) (lf 720655664502898824)) (node (lf 7852154901) (lf 8265105194513416765456) (lf 7852154901) (lf 7852154901)) (node (lf 51133398278219) (lf 954876376337989676) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025499227619436) (lf 6567671468958578475016) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14698111115) (lf 117660831105068) (lf 1098986069003108400) (lf 14698111115)) (node (lf 1515681) (lf 927851479636181016) (lf 1515681) (lf 1515681)) (node (lf 1827023) (lf 8265042167208377647162) (lf 1827023) (lf 1827023)) (node (lf 3359007) (lf 115457848393736) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 9002749779680795328532) (lf 2483134469)) (node (lf 56628540153895) (lf 1008919577168183374) (lf 14764703824) (lf 56628540153895)) (node (lf 8634058124478159274122) (lf 1116978477548535836) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68726792478797) (lf 1004400582834143244) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13624500363) (lf 89619861700624) (lf 9002776810074652622884) (lf 13624500363)) (node (lf 59926403964965) (lf 837748699420786704) (lf 59926403964965) (lf 59926403964965)) (node (lf 133605092909203) (lf 9150539916047970631720) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147479) (lf 12348809272) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161436819) (lf 927831143905607708) (lf 127554489745446) (lf 14161436819)) (node (lf 101717107957911) (lf 92361929850904) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029609626) (lf 7600878309163263246382) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056887) (lf 738665108900970504) (lf 1056887) (lf 1056887))) (node (node (lf 88521223348365) (lf 95668450983982) (lf 134148203872304) (lf 88521223348365)) (node (lf 97926681115941660810297348) (lf 981901273039798296) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 8265096218100487585864) (lf 1990887) (lf 1990887)) (node (lf 3326251) (lf 8707601870102859120652) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1105927) (lf 3473761) (lf 909808493555744788) (lf 1105927)) (node (lf 22542605918217) (lf 1117012567442522202) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162573) (lf 819747494782402600) (lf 59928820162573) (lf 59928820162573)) (node (lf 1958095) (lf 882786897200971796) (lf 1958095) (lf 1958095))) (node (node (lf 85771370446980) (lf 963859940119330832) (lf 97867541135396) (lf 85771370446980)) (node (lf 91277957943849737030778894) (lf 8264925050528321617936) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327135043605) (lf 1008901980485435436) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445950943288) (lf 14966898758) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 116558232961156) (lf 878301994170105896) (lf 101166478721066) (lf 116558232961156)) (node (lf 66524279136281) (lf 109955994976280) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057741) (lf 1116988373153185838) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658067577) (lf 765686706665242632) (lf 8658067577) (lf 8658067577))) (node (node (lf 778267) (lf 100066497495094) (lf 8117477217419641045042) (lf 778267)) (node (lf 127007486189767) (lf 7822176177757792567324) (lf 127007486189767) (lf 127007486189767)) (node (lf 7852564549) (lf 1117009263874179148) (lf 7852564549) (lf 7852564549)) (node (lf 3359031) (lf 9395634188) (lf 3359031) (lf 3359031)))) (node (node (node (lf 22541666230281) (lf 3482023) (lf 8117450179329202356244) (lf 22541666230281)) (node (lf 57727649128457) (lf 927820693310210064) (lf 57727649128457) (lf 57727649128457)) (node (lf 1071978770998051014) (lf 8264925063722461151272) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7718199347) (lf 1004413778584485924) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187857) (lf 100066497314840) (lf 11006509092) (lf 1187857)) (node (lf 1369121227708629008) (lf 7600959357463881646096) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1098995421161226388) (lf 1116994970222805036) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389615675) (lf 14966997074) (lf 8389615675) (lf 8389615675))) (node (node (lf 10330428900450345598996) (lf 1135014319756378152) (lf 11945787440) (lf 10330428900450345598996)) (node (lf 12550824107) (lf 1008901980485435416) (lf 12550824107) (lf 12550824107)) (node (lf 139103322218653) (lf 9150593962542034059310) (lf 139103322218653) (lf 139103322218653)) (node (lf 3408145) (lf 828737103596027912) (lf 3408145) (lf 3408145))) (node (node (lf 2214830105) (lf 963872585778118714) (lf 8560181070686570725444) (lf 2214830105)) (node (lf 57729259986953) (lf 1116978477548273692) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 9150593980134220103758) (lf 1908841) (lf 1908841)) (node (lf 3293509) (lf 108861046964236) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204363) (lf 3457359) (lf 9003074034455920082956) (lf 1204363)) (node (lf 1351717) (lf 113262784528460) (lf 13556645962) (lf 1351717)) (node (lf 99740291233317385855918146) (lf 9297978754052024352796) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7315742763) (lf 1004410478170505224) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885787659) (lf 3441023) (lf 6789149506826970382372) (lf 2885787659)) (node (lf 90068884478223274941366282) (lf 6715371526736136437776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 927833887450169384) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 122609103093808) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1812111379) (lf 107212853051420) (lf 11140464678) (lf 1812111379)) (node (lf 7852040213) (lf 9298167898639304491024) (lf 7852040213) (lf 7852040213)) (node (lf 104576584825608357357961242) (lf 1008922871206674476) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245805) (lf 630578719991365640) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129237069837) (lf 123158389325868) (lf 1062958370958917680) (lf 51129237069837)) (node (lf 581699) (lf 1135017065582231576) (lf 581699) (lf 581699)) (node (lf 12987084341976450695200) (lf 8265105217603160948794) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3522847) (lf 6051198665889813790732) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630814725) (lf 3473751) (lf 9002758786880050085908) (lf 4630814725)) (node (lf 96218610196615) (lf 1135020368882270286) (lf 134154512400466) (lf 96218610196615)) (node (lf 44535388921869) (lf 9298086840443081441308) (lf 44535388921869) (lf 44535388921869)) (node (lf 13429788191944845590604) (lf 122604942393356) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 24740957921293) (lf 819744752043212816) (lf 891802890870849572) (lf 24740957921293)) (node (lf 59926672416781) (lf 954842291477250064) (lf 59926672416781) (lf 59926672416781)) (node (lf 8929206032956583854226) (lf 8265123222106065813544) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130791) (lf 1004413780731969604) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946329107) (lf 981874339434151964) (lf 882798990016774186) (lf 1946329107)) (node (lf 135802102669463) (lf 900812289282998296) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332555817037) (lf 9150404811357684154414) (lf 53332555817037) (lf 53332555817037)) (node (lf 1007735) (lf 7453223270889304653832) (lf 1007735) (lf 1007735))) (node (node (lf 121506840682637) (lf 954858784151855150) (lf 15570108464) (lf 121506840682637)) (node (lf 109964384813188) (lf 1008923970718318616) (lf 109964384813188) (lf 109964384813188)) (node (lf 1925315) (lf 8265123239698251857992) (lf 1925315) (lf 1925315)) (node (lf 3359023) (lf 91268860657676) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9597689991) (lf 3260771) (lf 1044916484390125588) (lf 9597689991)) (node (lf 57727649128487) (lf 1117015865977405536) (lf 57727649128487) (lf 57727649128487)) (node (lf 59929625468941) (lf 927833887449907240) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040911055) (lf 1004413777510744084) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301739535) (lf 1008895936393117712) (lf 9002839860469435924516) (lf 5301739535)) (node (lf 131403384938639) (lf 819734302119346192) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007206611) (lf 900819985864507436) (lf 134705007206611) (lf 134705007206611)) (node (lf 13872528070710125199416) (lf 1004418179181199434) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3691192343) (lf 900827139132686376) (lf 8117477213021594533930) (lf 3691192343)) (node (lf 66524279021593) (lf 117653515894808) (lf 66524279021593) (lf 66524279021593)) (node (lf 51132995575837) (lf 8265069182209072152622) (lf 51132995575837) (lf 51132995575837)) (node (lf 3187075) (lf 882780298319101960) (lf 3187075) (lf 3187075))) (node (node (lf 1319067) (lf 1008906383028650038) (lf 9003001997752602951730) (lf 1319067)) (node (lf 127008023109831) (lf 9150341751067296202780) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274535) (lf 1135024762163740748) (lf 7047274535) (lf 7047274535)) (node (lf 3522871) (lf 1098955282677366796) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79791760605864921497911300) (lf 3408249) (lf 909808493958610964) (lf 79791760605864921497911300)) (node (lf 92919941079177) (lf 1116971880478343184) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092016033906830) (lf 819747496258879528) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 11006631972) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361882121) (lf 10939367448) (lf 115459727441956) (lf 44531361882121)) (node (lf 133603213631667) (lf 927820693310636048) (lf 133603213631667) (lf 133603213631667)) (node (lf 12618104422856248672278) (lf 963880277192015916) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599003) (lf 14967079004) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269787) (lf 107214597963820) (lf 101160438923312) (lf 1269787)) (node (lf 16845856939) (lf 100060658843672) (lf 16845856939) (lf 16845856939)) (node (lf 9298167940976811344028) (lf 8264979114614571089974) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3408153) (lf 7305793433487435923464) (lf 3408153) (lf 3408153))) (node (node (lf 6509830169) (lf 1008913531397734458) (lf 8117477227315245695044) (lf 6509830169)) (node (lf 57729796874249) (lf 783712102170083356) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196222757368004680) (lf 8265123246295321624660) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3227975) (lf 111060070252556) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597587) (lf 3244369) (lf 6567779561946705330196) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 119859854393420) (lf 9002956974950468698186) (lf 88255274378863047984037892)) (node (lf 99740291233317385788735498) (lf 900805692481929244) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726091) (lf 14966390792) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033517067) (lf 10939293740) (lf 8117315080136474017828) (lf 5033517067)) (node (lf 1053944579064422562) (lf 7600815242275805528080) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102158438020455122562727954) (lf 1008898681950797864) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982863572) (lf 1826864) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10134659219) (lf 878301993364799516) (lf 1098969576328527910) (lf 10134659219)) (node (lf 1387172460662915092) (lf 783712100156669976) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 121510733439131) (lf 1117010363385823276) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599021) (lf 9002641686692668473352) (lf 16980599021) (lf 16980599021))) (node (node (lf 10478164982626875818004) (lf 136352529055788) (lf 990902974870536240) (lf 10478164982626875818004)) (node (lf 1630403) (lf 123151745384472) (lf 1630403) (lf 1630403)) (node (lf 123709958095008) (lf 954873077803089992) (lf 123709958095008) (lf 123709958095008)) (node (lf 3326245) (lf 9002677717688710758412) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 7231889370199221420052) (lf 13221568645)) (node (lf 6715398561535624495238) (lf 1117009268907638868) (lf 9003074078436385194076) (lf 6715398561535624495238)) (node (lf 59929625469003) (lf 9298113862040845713436) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429788191944442740780) (lf 990868890211549196) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 81000834017446539126980612) (lf 900809545336029200) (lf 990882084149395492) (lf 81000834017446539126980612)) (node (lf 11068532859376786243596) (lf 1116971880478507024) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 64327672045651) (lf 9298275998224501112872) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880247) (lf 14966882372) (lf 16577880247) (lf 16577880247))) (node (node (lf 5704458261) (lf 1116999920441557020) (lf 11408900138) (lf 5704458261)) (node (lf 1107986675685277846) (lf 963862685005709336) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 68725718605909) (lf 9150422825756193669166) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138689183988937637950) (lf 9002749773083725561864) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14832345229) (lf 1008913530592428078) (lf 1062970465587003440) (lf 14832345229)) (node (lf 47834058006599) (lf 1117015860944044056) (lf 47834058006599) (lf 47834058006599)) (node (lf 1597603) (lf 963883575726948428) (lf 1597603) (lf 1597603)) (node (lf 3506479) (lf 93467883945996) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208351879) (lf 3211625) (lf 7231925398996240449556) (lf 11208351879)) (node (lf 31339370061861) (lf 702640708586242064) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535523139655) (lf 1008898681950535720) (lf 44535523139655) (lf 44535523139655)) (node (lf 15973843176) (lf 14966489108) (lf 15973843176) (lf 15973843176))) (node (node (lf 11745239183) (lf 1134996725959720976) (lf 9002893903664964468772) (lf 11745239183)) (node (lf 130853629116558) (lf 9150404794865009737744) (lf 130853629116558) (lf 130853629116558)) (node (lf 134704470319253) (lf 963870381587218476) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641238713) (lf 1004423676739420234) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429642899) (lf 954870334661230632) (lf 1044928579018293290) (lf 14429642899)) (node (lf 16711622825) (lf 138546786959384) (lf 16711622825) (lf 16711622825)) (node (lf 123709890978005) (lf 9150539919346505515054) (lf 123709890978005) (lf 123709890978005)) (node (lf 3285391) (lf 9127198728) (lf 3285391) (lf 3285391))) (node (node (lf 1269911) (lf 1135014320695902262) (lf 107764488110136) (lf 1269911)) (node (lf 8486466154191170060422) (lf 837755296490553372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 1117015860944044108) (lf 16577798375) (lf 16577798375)) (node (lf 3473723) (lf 828739302619283468) (lf 3473723) (lf 3473723)))) (node (node (node (lf 110512261111943) (lf 3187075) (lf 9932767252) (lf 110512261111943)) (node (lf 128104447402121) (lf 6420169578360718196752) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412361) (lf 9297978760649094119464) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846315699) (lf 1099000915631702052) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907356971112272592904) (lf 116561319460888) (lf 134151425392676) (lf 82209907356971112272592904)) (node (lf 1089971177395601554) (lf 1116971880478769168) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 135804116164759) (lf 1135017065582231596) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846250203) (lf 15839518828) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959644171) (lf 109964249595948) (lf 891820483057057840) (lf 3959644171)) (node (lf 1532061) (lf 1135007169977434136) (lf 1532061) (lf 1532061)) (node (lf 1826911) (lf 1135007169977614390) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 891787498379329544) (lf 3244315) (lf 3244315))) (node (node (lf 15100813469) (lf 1135014320964337722) (lf 1044942872669454404) (lf 15100813469)) (node (lf 110514274869385) (lf 8043564128240474112028) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016103) (lf 9298167936022699835476) (lf 16712016103) (lf 16712016103)) (node (lf 3424585) (lf 9395896332) (lf 3424585) (lf 3424585)))))))
set_option maxRecDepth 524288 in
private def p31832 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa7e109829ea6ab0e8492043b9873a0ee21dbc39d076d14a62c58528a6670e741dd43b5873a0ed2217c3a1085d10a61d08428884f0e8421344718b1e11c2237c58f08dd11d62c78474848b0844122424184220902123c211048d0a8e10982a285f7085417d42ff842a0bfa25cc3a3097112ce1d184b2847f084411f43df873e0f7a285c58d0a1514262c685088a0f16342834303842a0c0a17ec21505f90c0610a8300854b084c15243e1873e0f821eec39f07b90f661cf83d887b70e7c1ed442b874210aa216c3a1085912de1d184b68a07163428145058b1a1412298c58b0a6114b62c5852c8a57162c295452f8b1614ba2cec5890b3916862c485a0a6170e7c99944b1874612c297cc21325f116fe2df930aa4ef163493b52a7842a4a9a31dc2110c751eb602487aca6a7194433253518226017c121534f84020e429a6c16f269721343bcc87b0ef14d2611f82450bce0b729a3c12502a14d1632882dca68707a43a65341806a0eba99fc5af0d4120e642988388fa721ec3e9533d80be07aa99dc6510cc14ce632085c0a66f063c0a953358e9a0b5c0f5533380ce17b41f0533181ce038c01043af872a0eba997c00d10b94cb699684c7098641b2996d083099e481281ad125099e40d2995c0df24c94ca63a9854d26364c9e0f9932590aa067c3c6c7e50f19166e2c0859aa64700fc1dc53218bc6184298fc64d0c96170298ec84d10f321ec43c531b8b0207cc2a68596a633016c01d8088a62f10ec22a8ffca473423490784c524714c561d1839d09dd4c4e2c686c107a61422988c96b121201bc46e530fa55e4bfc2e0530d874218ac2e0530b8b62005412247af8fc61eba984c04b07754c1e006801501114c1697f9300a60743dc25e90dca603016c12244b18b16163425852ff8bd6179c3a644b58746049425a5203874612d28d2c8610ecf211c3b351998ca24b3a801d199234a117c8d74ff39fe63ff422f9002a3e347c48fd845f24054bf610885e304814bee06a82cca5f318ac05782a2a5ef1d3c3458710a5eb171c2fd52f385b64bc632c86550b810eae1ca83aaa5db083404b8298a5d72bb460f80b719e148561fa83e92429404e97592ed1fd210ec80952eda5d64bb421c8feaa5df0fd42e383aea5db10fc975cffb1ff211447f152e9889a112421b91f69e233c447aa80f71f8d3c4607c80fb1e214b9e0238148a5cb1d0437352e38ce619dc1be520d888210f490652e180624b7a113c20f044d4b7e2e583b08fdf211c3f742278086089a96ec7250d414b6e025885ca5b316b42d78704a3e717b48f952d78e861d141e6846ea5ab178c92952d381be0442968c395088e172c1d652cfa4a61d32966c6dd0e994b2e04f8296844b083c02382248b47162410285a2a133098412a9098a21f42d4127910ea59304bc25c432787160c9a3b2c7650fd14b1e01583aca58b0e7c03080eb07c14b0e021885ca583029c21452bf8b1a495c010818503d51ede44987b6a57b40741279030833b16042cc819d2577212c3c2c8870f09494e37a86f30b81486e10080df0225034685d9115049e3d6a066c0cd000e0342121c21104854806053842aa3e708449295001a35a10ec8cd4ff586b60e427f2cff524023f948f94ff59fea10f421d90009feb486c22a8ff4822b080408a52b982f614627f2c44308763f92239c58f01d611ca95bc0a708594ad637d84a70a5921464298850a5671bc40c08368a5631c04957c64b0e99167e2c4856d0b3d4ab62c587030e994aae02483b6a55308141c852a78d0204bc17f52a581be080408643cb8bb601541e5476591021d92951c6510cc54a860208148a53b048c94e529f840618fa94ec0410372052294dc6f90e994a660df80cea52f4a1c3ce52959066224c3ba486784d2087a3aec75d10ce18e2949c263054e087a948c43d23c54a3e30b82b10c714a361ba81eaa5170eb431e92898fd64a1e4398866a50b06d408580c6a507453c1539178a5031b140b2833ea4ff185431c527d801e001c045527b8b9e00d426783b0a4f319743a652778d8a05942835275873619ac08c849ea4e71b643a65271808a0eda937c1590d5e49b60b986d524d71df4429887ca4d3193c331526783b6076416f87470681499632882dea4c70e2c0ab86b106521b543e7889310e9054e37b852c829b054c004814c81270294063409181260014048463f8b12168a090c3a1024118ee2f1827d0666018c12245a58c7e169431d5261823e0522415c615087e18f2090c62b015e10aa08fc121023e07aa110c20f04ea08823d0c82b0f4111ce32d8472a4bf163c32d8476a48f0854923485f8b1e11ca3fdc8470ff5200e0dc80d08fe721fc40147578eae1fca42ec20f044920ae43f885c901f21bc40747ad873a1eb23d5c87f0f551fd63fa88048ebf1d7c41547598eb2217a3fac7590fe91eb627383ba8f471e8c44087aca4bb21fc3d0525b841e089a92cc84f0ee721bc3b9525782be058c010415d82c2057401052558dee0624296525380ce0912928c7d91126220a927c07b01020082926cfc11f720ae48a24fc1856a0acc1538fc0a4973e8c86182b12145492687e90bd056e3eb2923c1230cee0bfa10fc209043d4916242848708f22c12921c05f00c607aa920c04507753c269208f09004a00a47cb4f09a4823c840178f08a483009c01680331e15) (ReplayFast.packedGroup 6 0x511417e54538c520a8aa28c1cb06d5513e0cf81cb02d551363be87d4a8970bcca24c6ef02f20da4a0b819ea88f0c347b3488f8172223aa22c67f0a59510e2319441902e213aa1fc2f3256550f62a581f7286950ce0ad9432a8770c743e48776a873048c17d543782ca1422a1ad357260b4c1438854338b0a0e2435982f328630c9c3eb873ea85f035c06a8d58a61f1d44987423785be08dc11d8360a85b4cc416f542b8e8214b2a14c3a3074214aaa13c0eb05bd50963598326a84711cc97c9366a84300440a4508d8d26050c846536fa6de066a9e2d3c51029507e3c5819ea83b14bca0dc1e110bd50661ac8390a82f1e2c3f054158fb61ee2447c1790dde223c0d0541382d64dbc0d254118ef21e02a07c78d0e2150361c487d90efe0da40aa82f1067d1f8e3f187e0a81707842975409894249da9b3c0eb26cd501e2fd94058eb21fa2a01c069045217bc1475401815e0a829ffc03b0f2600829fec79301114fee9829356a7f3078408953e783e604ec9f3931aa00340048c153f78b6a1a8a9fac03d24b54fce1e88474907b20f442553f181ae040a9f7c8331092166a95fc0c5257d061e0c2818700414fb6114828ea7d7055c0b947918ee61e42409c83d10254fa62cd93e7a69605d29f2c63d10d71dac43553e3887a46329f0c6bd0e994f7e20993dd8c92118a33dc67b0e994f6e32482caa7b3011c92d53d78eb21e6a9eac6710d454f4e3b9884f0b294f462a987510b314f3e0bc86ef06d54f36310829ea793194406f86652792044a9e5c2b31f792006400884ea79309fc93253c7852a0daa9e2c83509f14f0e0388104a78307e403893bf8b364d2c0b953bd85b20b7c32a82a2a7771ca42ce53b982f24ede0d08785109616529dac79f0fe14ece92c859aa7631edc3b653af8de2104c28c53ad81b211929d5c7030a614ea63068664a74f14c429784a10af94e961df93a38d66056c27c53a19f563ef41538fcca73f0104064539d81ba044a447c7130f1b1e34447539b850e044a9ccc1810a314e5e02d8242a72b1d442a78635261f4c3c2cc539383860daa9c8c5e304854e3e0ac817283ff07fc31f538d8c9e0384332936108e94e2e0c4852ea71317b41ef538783c2043a9c2d2970c794e0e0c887030a5d4e0609d819ea6ff037c16e456f8ade4daa9bed2bb03414dee06f9344a6f31dcc082537782f206829bac0a7019d4dce2238fc8a6e3068495d8598a6df1e143bb536d868a0e429b5c1ff0b414da6321933aa6cf196c16e53658c920b329b1c5e326014d862f08610a6bf1dcc3c4535d8ebe1fb228bc6ed0a2d4d6e21e90daa6934d5c987c713260b21c442552fb816e03347d152ef84ba43023cac7af0f294b860ac816ea5bf1dfc42452d583fa0e423c9c05700b207aa001c0030f254b2e3278474a58f003c04452b98d8a4abe1e68508a527035c082528b8c9e1992942c03d10b9498e85a85cf2189483632882daa21f04bc3408300a1330844987489b872a4a2a44cc2112691225e1089304833b07cc0ce4895a132443a2cbc7530b2d224e1a792629123110c906488788aa4b82442c02b25dd220637a92ae87770e841dd487f871a4bea43dc21125a921ce1ca92de90df0e5496348538c324b2a423c583257120fe01c92848fcb172494942cb871a0b2a14cc20d05310a5e1068296883f0e6420f45998b0216621e2c39707890ca61c583288467082c1194231841608c2166c38d05990b1e1c682c688370e6420d432b87160caa192c38b06490c8e1c5832286cf0e241b342cf871a0b3a164c38d05910eb61ca83ac87530e541d443b1872a0ec21e3c397078d0f261cb83c8893b0e6c24e45198b061462231c58708c51e3e3f2878e8faf1f943eb47c18fca1f020eac85303a91e2e429878a9033214c40c47e390a620fa3bec8530ef9060e3f181828f3f1f8c3cf476b8fc61daa001c8470005208e4238822902f21bc40b480190de20023dec86f0f791ed643787b4906321ec41847cb90f61f2a41ac87b10691ffe43d87fe90e3221c442483d910e20f2417c887105d2036443880c8fb7221c3ed47c9910e1f223d8c8870f611e5e44987968eff224c3bf483b912620ea419c8931065204644988108fb3224c3ec47cf91261f3a436c86d10e1211643688448ec321cc3b0484390e6210a40fc873103d201e43988068f8721cc3e1481d910220723aac87f0ea9209643f88248e7f226c39f485b912a1cfa42cc8990e7d215e44b873e8f2f224439f45ab90ae16aa3cac85b0b551e4e42c85aa83ab1e540ea47918f2607523c7c79703a91e063c881d48eff1e3c0ea41838f02060a3b0c77f0305000e3b080028eb71d6c00147558eaa000a9acc04909c64cca1b6c38906d90d961c4836486d30e241b4436b87120daa28dc5830a35145e2c1851689ef161427b44f98b0a13e2232c58708c910661cc8418883b0e6420e44178732105a24fc39b093d4d5e2c085968b2716042c945958b02165299bc58b266d4c8e1ce932282a7162c0a9530184224c02920c39d24814c261ce9308a61b084c98652d384024b4a960c3a125814b2634092c8a56f0e8495b527b872a49ea2cfc1ff0b3d4ace1c492b2a4030e8490043cb872e0f2a955c39d255549c61ce9270a56b162c95a52558ad24952110c0470441088e107822288ef163c23b429d84260a72150c2130541)) (q (ReplayFast.packedGroup 6 0x162c2a088089d3312c47774e71897a54d2735c44109621d142c4858b1d76143ca9a8dd90a9637743928ec71a0e4f6415c8e6a905712c476b8edf1d6e114c25e882b1dc616242c58dcb1b9a14e43928dd0905712c476b8edf1d6e12f4229882b1a05202e73882b31d3120262a68dd8883b107472f47af8a1e544a2fbc7590bed107677b8efb0976139c26f841d1d1a3b6c30c957b1d76143c792880b10121ebc3af95131d4a221c1b192ed27b20ab4735557b8c3211042e3803107621f9c3f887f30f3e3c949ec8e750fca3a6a443c6770b87048c180441d89be139c25d957b1dfe3afc77b8395110e1fac94387f10ed61f9c3f9845500623bec2e1841d1db520ae15c93d91cdd107604c86151e4a107441582b927b239d2415c099105555f61969246aaf71c94a9855798b16163c960557790f2215aabac7270ae50f2602a85db079155ce0fb875326ae55c698e86d4aadf05640fb87512adb4d349ab556b86ae49baab4c43b0c2a20a43af88070fda10740008872aacf136c25855658b1a163c02e83ff07b5553626e954caac7162c2c780af0c5610baab0c7270aed557e43c86d4aabb4f6411381c0aab716342c5954aaab314ec5ce5557806e4ed41d8555588a60ec2aa9cbc10d162efa593cb272aa62eec2a98bbcaaa714ec2a38bc0a7b703649ed4dd78b1a162c6e985391bad5546378885b287d553e1f1858d0b1e3bec70f83f507de3afc76783db000a0eda717c30b1c5d55362c6858b2a9912c633a84b0aa9b0494259554b87464b22aa4c58b0b1e551e30f8426aa8b01741ed55439a1a342429c8d06987f1d4438a4c39987e14e461c55418a9e1b4498e9356aa7f0844107828aa713019c9c454818b02152c3448597263a1b42593cb2729022ca2a9ed4050bf14e1e0eb9386aa0f178ca8f54318d6250c2792c0990882541a790cf25061a0c3c7904f259e4a0c5c798553b8b52127aa9cc5e107b954d624b85332a6954de37b8528aa6b14a428784411b9554ce2878dcaaa631884321552f8d821702a96c61f085554ae315842caa531c1c2d255278132110c05f55258ae615f4a91c1890a6154862ea83ef00a60f22a8fc32d048954762ea83ef0bf5546e19682fea9071b14a415519805e00a47895517802e033aa8ac0170195544e08e866f093d544630f8642aa1f185c31c550d801e032aa85c7290c85542615c821eaa0f143c20e47f587ee1fd2415c0c10a8e20aaa82d1a50bf11fd62ea85f888371fd420d55038372033aa80c02b075e1d9403b54ff848e001492d54fd8b5a190aa7dc1bd029553e60ac947b29ef49ac0b754f58c3e4802a79c7230d3d01e60298078a9e316d435054ef85fa0bec2d78011048d53b630c841aa9d7001499954e980124ccaa73c83909f153963af87f8a9c7161c06c81d495df2bbc9228da908fa2bcaa70c5ed00ce091aa6fc6090dc1537630f92b6a6470ffc99154db801e03223aec75d0f390f162ea83c4a9b3147495b54d780ba0f7aa6ac09f0c321072a69c77d02dd534627092408f8300fc1db473f8f821cfaa67c67705f9533604b80c0a997005c0a754c98cea1a8aa63c675298b1c8c35254c3814a0a7297ac3e70baa4bd2a60c125029d52fe01f8403076d52f601f9332a9770e243778796a76b4ed410f44af8b5e0f7425754b98426084416d44af895e142aa5bc60b0cc119ee33f867aa96b1ac4179834b064952ce3778712a96302e40f881a0a95f080c2d054ad83be14c29eec0d927b9510e3a38660a60b1abc0ac84f8906f14e4376875103e64c149e8481783f2035ca21859a8e63035c41b8833102e212423287312949102635781590ea607dc0b787750efa20cc43e84f90daa0ef42f78408a9570644381852ca86b1d44a1a54a981b6037401054a78ea214e42cc52198a6e104c23d9218a7e307e424193f0a94b07e4245859aa9471acc0ad8328a9430804a4fc35f072152761bf93bca79f0a549e7549b8aa60682a4cc1590d5e13daa4bc7d30fb9216e3ed885aa92b099486054938ba60ebaa48c5391bb53dce7b9949121aa09848bd549184de09a48594f739eaa3dcc1318f328faf166ca4487d710a9523e358834f0d9d52362a385411bfd522e0f9817b0a764df69be9356a8b307cca2c5225869e4892a44c34f02ae1ac41945487a90a349c29d8bf0a90b14e42a98beaa4934924a4282b9056a3f3aa42d1b905664032a41c1650a15520629c8b2ca8ff1bb4987547d83ee05caa3dc6af0da151c60ab815919bd48960ab9470825b404c44891f708aa4892094c12d025207aaa3cc6ef272951de2a785510a6e311aa3ac4a10a0551cea39854f0aa62c8aa39cba30aa22cb2a38c753277f07dc9df546f800a003c067546d86b24aa2a35d46b162a11ec583546b891211f46f753f381d2193c9f954698dfa1c042e053eb80e24faaa33cde709062c2aa32c65b01d611d2a12c15b2849518e05294618c420a82a2fc2a1015202940884aef88f612242428aeea8bb19dc351545b85d202dc7d1545982f21bc429d836b282e0682a2ac0b903e21224a2a545781ae07c42419455a7a24964081423b81ce08ec16f47918f22040a9d9c1f92766041296fc4a10a0d03ce2c0815925be166a078c179071207c4079819b01e203d43c0877902d503ce3c387830ef21dfc079816aa88b51140c682faa84f196ca135445a54e) (ReplayFast.packedGroup 6 0xb62ac5c0df03f6044a914c0a5019548469089229087a405aac4c12705fd1d8e01583f500a21f343b18076ab0f00e4065558582b24efaac1c05d07b95606a9e83acaaff21d436853e983ee4fa2079c1f701e508de07382369137172c44d54818e9e5202a3fc53928fd1cc62408730902f120c40b549b83e6526aa1ec75128794fae0fa93eaa11b156484653c189164f02ab2d5672ac94ece29d93b2aa1300bca8440798b8e01e2aaac0312aa9538e1c694e2a91b14eca4653df81b24f7a9d7c181275d165e2c0859691271d4c44955798ba655e2a63c4d7298d1dae014876a9013155c4045519806e54629e8c1f327a122161ca888490a708344294e9182663a42abdc0e1259549562c59254aaf300dc1d65577930a260423d8994a2bf457c161912aaaeb075c0f08110a24f17542eb9126aacf0b9c1728944aacb22ac17188aeaac3002c006931eaab73dcc12f826d1e79325e64b8483193d525628e842ca48b047c0a852158d8a50da2eec5dd0bbe1d328ecc56723b147fe3588326a3df158c9b551ed814a028416e51eb8b32510423251d98942474e0c4852ca39b01d41a6947ca1c31d1c3a18683263d3e067c083f307da47b27c0cf8107ca3dea257c01102be12ba840c5e507b941d603081ea95ef491457b8afd0902370a57bc48b08fe2bda138c26b04e252527bfcf7f1f073e0c07b80fb1f9d3e0e78c80f91ebd3dfe8d38f7d9f1603d47ff4f7983f603740f54f779eee3de490a83ef1f053de67bb8f7f1ef20fac7be4f779eee485483a8f829eef3dfc7bb5075a42a0fdc8f54f839f0647fa833c3e707e24382831d06306160c5c8e95063a1020c348315061a0c20c341859074a0c3418418b91cc9f1b3e348ec831720cd3e36186830b211d3e0e1fb83ed23dd3dfe7c18f8d07ce3dfa7c1c3f107ca3e0aaa7c2852509553633d8300aa93163c07081ea9087210c41455458b0216147024c3d965604fc61e553b8a9a421aa9ac1f503ee2c52842c4990a82421218ec2f3063954ce332828d2a43193412355058ca61702a74c74310bd534e05282a2a94f1d0c395540582f21d4c0f9853b26ae2134424884b10f21f643c286d725660c3c0cf53ef98b201bc55b53b382f621b29a0c83d0b293b960f9819e9d2707e424194a690db07cc0d044b38ea651ea1e1cee52ac63a4a1cbc275044503063a981f727de526204ac317061e399a03cc3e7268100b6436839703ba078c2c5858f0bde01e4ab384b31c7a3bbc04c802d026610740e08ef7033237e49d98edb2ac610a4aa48e8d012a3bfc10682b108ae03046158c2507861da29d9c50f088230aa970c58d0b16154429d8dd29bf316242c6858b1852310429b8c42896701e4a688ef72af23b6cab38eef0a1e21b4774858b0b1e117c25940798bde01e497047f58b1a162c33a84b880f31fd475f807910da3b1c2e38035075e1fa43ac8df91d05497643c86d09bf3392c2fc925d1cf2098c74f47f590da3afc03c8ec70b8e00d41d787e90eb2171c4368e1f1bf21fd47744f258cee1a82784c5c90bf130e661c8c3a9d3355dca3d4e1b8ea6522a260c50f2a763c92259c4331b8112c62628eee80f301e42588ebf099e3c0a258c4b109763a62258c079098a3afa03cc079097652f203cc4bb10da16342c593b30962490403c94e9096501e603c8e1b098e1074711407982663c2473c83ef1c961724134813f2a0a01e2258c4bb098212c477b84cd1e05130677b84c11ddd4ece25d9308a4bb09dc9424763a4ba1d8a98cc5b50c854bb605282a0a5c3397c04c8e3d1daf01040dc8ed6a59316342c795449de712f421c95329dbf0cb417e4ed79c02033a763c3e71d7d38b671695631c693aee17f837c9d37556c74d4eb783ba0e42752cee30a1e3bca748c099044e38f2738c4d70961392e2eb85d510d9380600b81488fdb0ae41568e9081330264aa487ec9bb706f4433c12302911fb63a5866081331fb477f80991cbe16242c581bd0e5215e21e4c45f07911fc6a0283ae8bef17dc3f447ed8e9618b433047cd8bae014412e82308ed7172443346cb837a16242c584e52ac11a5631082a289370adc725441d8b12162c2709574821f1c9c35240999cbe107477b80991db6043caa687490dc211042c58eef0a1e376a087cef7083a026476d84412a9a3bec2c6858b09363c0c3658eef0a1e1a543b5810f1ba61f342cd410f8b16163c6e0845f021e3b3a3e6c58b0ed60d14426877925c22e723b5c1f71739043e05981e903ba162cab28e1f1dd2043c07b8afa8d2b16242c58dd889373c0c3668eb08787126c1e187548cdb120c06b93b28443534c3e640999d7e1d2420e86e11dee3bec2e3803108a61a54aaa87e70fe21d5c3b58f030cda1b3475880990442387c12e80512a9e540407b8ee8844300ec1108e79061a3ab4aad812309d2053a110c03b0502217204ccedb013200c477d858d0b1e3a0c98587ed081609ec98c80ef017e3a7c15982211cf11fb64368e831db61fb470f952108be3ba26fcc26f1d3d21b62c6858f1d064c2c76747ed807609ec02d808e8d2b1324781466d9e0600c42e385890b161324aaa87ed10da39c42748df91bfa14e429d86951c0230f4334866d0cd60e0c2e18ea89ce316342c583a325924f6473c8e6b861a3ab2415c0492665107620e8e5f0f5a3bdc41587451cd639c474c48098b12))) (q (q (ReplayFast.packedGroup 6 0x2d42878d0f12d42344423c8d08ad431214b5050f199f633cc23d8cf0a137426c87856a188fe3402b4fcc5708fe314a1fdc5f507f5550613090faa2571d3c2a781f7286a1cdcaa050f1a1e2092c895569d8e9e5a6a9cbd39726a15a6e2a781f727f55a6613190fea137098c12b909aa14309bc12a826121415a5e7e08fa0a90307dca4086890e6e50f2b4ac56927155a4ea358afea29b0a54179914cad232a3c23d8a88a8272ad4559847b1579069605e81ef0ab60694a09568f8e5a0daab46c1ef02725a2ea7b86d0acef02f409c967694e71d4c0f980bd0aa21664424884b10221e1443893dd27be068c4369675082229cc0a1817714f214bc2b28a70ad130dbc14f56879a9e11f46ac56858d624c9ab41c74f0d165a062ad86350e2a59fe92e8888a8f30dfc1c28b6328f22dcab3ec0bb016e2fdab3dcd3505e634f2b3cc74f0d1659de31a855b03461e3438a56758ea618d4345854f0e2959ce3a9859aace302e45f0566f89061224680557fa97655fab36c74f2975596e3e7965aacc70d54b31566b9a3233bc2a6966982f2599e9928594accb168c5ad56639a5659863a78d1119da338cb2fc5872cbb1bbc179943182ae50c2b2dc7d906460b0c1b356558e8e5952b2cc35f2551595e9a68594acab0d7c373563f86aa1d4caa853e78a9a07d41aa87532c7e03d49f3563f82720d543a9963f2b51203e56382e315351e260b28342834b02f423c855b0c6a06943c187891022203c23283e908b5594e09c93d10aa6213442587790f0a05b40e58ee4aca304e405e95f8955331cc1728aa8992f16442448c96ac9f0b9c2418cc8a11f423c131902eac9b2af41738ccea7f74fec61f564b94c60b9c5a4564998c22afc1738cd0ac8f29f41738bdaa77b2b041738cd28f9b1f349de4f9fa05e0acc7cf55978272565ab22c06f24495906322837f070a2b9c58b86ef29761a2cafe555183ee166c4258785027256a49f481cb01ea066a993c38b2aa14aee9938598a2070d6c3714fb1a15e0aa47d850f583ee07d455250cda5764d5a853c17926dd418e81482a7208140ae61d95dd181d409e66e95dd1a2d3e367c6902b2c82440a795d06321ea409c18790cc8ec33cac3b04fbb82b258ca7d2d0a71f4a0a9c7dd50a785660aa48535643817a05e4b185641861e0c5c86853c58d1634aa94ac74706be1b8a91cc68d247130f609c8c3c813b51f49df87750e5e02728aad3c508c9216e42d8366a2a34a540b950db85663ffa833d067054e45541f39150a0cf419c86d506182b24182b1fc1cb033958f60ab91feac7707cc9bb56398a5e14a40c69202ac6f1d4c3eb563582ae58ce09c936ea0c30efc35784f88faf07dc3eb502b9f1a40aa812d06120494dbe0f7936f02dd58c60f993718aa24dc2b17d047054e40ba837c3a70aae04ec837560dac1a1dd2affc1552bfd58b62b0852eac5704e40d14117822e07aab14c11f02cd589e358834f0da9589668d854f1a05588e09c8179282350440b75621825607aab0fd21307d247f2b0ec7532c3705cc93586d0ac3305941a05617827257e2b0ac01101153db601b8f6ca4b3496407f561383b218fab08d1cd277e583e3ba872f2c1b1f3c1945033a0660c3481b560b825657827b6d3b52af105ae09c816a9e57085c7908f2b06163db2b04d5e30a5d068e0d181c303490716019821e82eb05d40e28170ac0f050c994544f83e2154c9e895f9109a212c07a87790f0a513ab02c1cb033d580e2a78c54ac0302e462a55ff877a1422afec8830e1d57ee3e991feabf3154c9e892bb034909b613682532141439687283550696299a872cadf069229da7d7c06304893e867d08faea1970c3c80d5025a1ca409418790ca8abf157c2ce55c38146570aafbc0a7019557d68878342abe700fc04555f1abda4922af7c0392b7157b61409284abd7126406055e99e7243bc1f990dcabcf4bb492455e583220df279ec06704853cb679682571e7956f603195bcab8f011406755b1ab8e3ce2ad5d0fd055642aa856c0510ec93ebe85682a91f5d1f3607195aa8f43175c3e687a10bf13e8615b82ab1f411d867908f3e8eb743cc15590a88443576409f8220822f0784ad882d8813b20ccad3406b8d161d3c06b858703ea1b4443e88750efa20640ea94bb0f2e05bc0b98463022e02743768139027a01ac3b0875aabc706440c48386abc30dc418055df8f961e1aaeec1f70d62055c3a9859b109a576e3bc87d310f247fc0b7830f0da1576609f868d063d575e3a386e6abab1d3c34586d0aba7001c007808eaba343ec12b909cab9f18ec0f5405980b601641a155cd8ea6572e0fb859aab9306aca6dc00529b5571e12a909cab8b0c3c84a55c38356031a401c041100557060ab93be8ff752ec43a47a3800a56e2118c7a304611e963d287fb079556fe1618c4cab7b0ccc12255bb80e201d454a55b9814606ac06755b781ea2acaadacf3921ba0fa487155b380a65402400c8010b3556c61ba80ad277956be3a99598ab5b06f40a655ab814a0b62ad4d34d0b35569e1df84f8ab4b0e0418055a3870a0332086c1e5021946968d28076ab4306d4066559f9a361a2c68c559d837e0332acdc7470dc15666ab8859aab2f04fc5f35593ab26166aacac6b10da9564e42686b12abd1d960158764ab23100402e95388ecb01dc3b2886eab1f4c742cd558d81be) (ReplayFast.packedGroup 6 0x212c1c087851a5a068c07a965289a3409c2688b5b1a2e2fb409d8355029a41a2268d0270722075c3a987430c8a49745318b55163a193c0a1854d0d1a4c6c9948b53109a05ec40b883116b21044b6884d0a4bb0534acb835520d1409e9f78359068a409c55f8b5d1a3234a45f78ce50c9e07e409c854d02ae344c2419656a04f4fbc1ac83450ca2409c55e8ccf16b62fb467181f501aa0e3409c971b02ae1ccc3a7816f1a561dd43bf8179070233b2813c3450ea6409c58e8be717ba07dcb9250278ea60d148138b551696497498d5027868a193ca09902727ce5bf2b37d66f19954fbe328964b2c9259343279647068a504c9f7564bac962cba9f7c13903e61d4cb3993e9109a4fbc43c93e70d1a1b4c1378a94ae871d3cba154b585e6213442487d30fb252d41618364ae8707ccb99574182760e9c836556d83ee04fc2a5956cae7f077c1be573d85e605bca2691feae77154466c4ce182765a2a66ac1f70b3657744268ce719aa21e434591d90966337a66acce719aa3384345957f8dde14e4a1a543d8aa6581268dcd291a3234b467786930dde50f2675c1f719d6346cb928ce699d71604345948119ba55fc675571b9a2e2fb4b8d8ce2ae4b055cb9257398422085419e57378c4a4bb2b9ad31d0da558160f79357109a212c3bc87852c0a05bab99c5530d165a16b429356ae630d649a7572f98c60e145e1532583ee04e49a6854d2636072c9924abba56a2aeab96c3cd2dc95cae1a795dcaa0b195ca82572985ee0cfa835c68d20d55c9e33b86e4ae4b1ac4b8a572389565c229a5c54d027616540b6d34b02d95c86006801b019d5c7e836907307d23ca2922c74b24895c7625391d2ae37055c35881ef2e29569e0ad95a6ae3347a4b8bd1df08aa3f82b8ac13f0d1a5a2a937c06924dd5c4e3a18645039a05dc0bd846316b210442558530ae23129c341570f894e14a2b86d30b08195c2e25197098a0e140c0b183dcae0f1d1cb82c16506865c0493b5703844e0452b80c21507461a042e056ff85f61a0ab7ecabf2bba2ab228ac5810e8619145a98b4b14c62d5c1c5815b0d6207e406b859b102e21344248411106a1e5c3bf84f70a2a05dc24b94038a622d62933c359283208d493347d78fae4894a019594adf7239c47485c0adf3266c4cf85c0adef26544cb85c0adeb00e404756998d66056c3a18747106a1f4cb4c555f8d5e05640fb859b277e2134137955ea19f0c3c867534d83ee04ec9a6931aade70f84032834281830564060947b098e56a2b78d5412ba15bbe2519482ad4b084c108958caba31d0c3a596a5112e44be89795d0addb565c5aa8143163944be131912ead3313dca128497247b0bc4341512f849644ba36bd69924791b4e36b872f0da55bae294818f08555ba639386a6adcf22c445785c0adcb128c281555b8b8243ce251927684d7556c1358f728eb743cc3ad56df8ea25b7ab71c54f2da95b8607681eaadab1a2c3a996d4a8271644a09525d909a1a3492e46cf85e61ac418d86cf0f8e072cb7046cf86361f1c3e487d910ee0da439686ceacff1bbcb3f870e90b70bcc42d54e7877e056ca7355fd8dde52ec31a95fcadc31f3c8ff557f8d6255fab6fc54f0b2531c663882e905c62b42638cc7105ca2a9ab6ec68d0d1632c2b26d64d18bd567e346959eadb7335c23f8cdaac0716442a796032db30b9c55956d78a92152c68656d5ad0a164ab23d64717855b4eaf1837cad432ad423f8ab0ad0b2134425887910e21b4439b92f6acdf2adc1738c58a77b4ef46315413acde504ab33c58117422ddc5c18b9d0ea65a12a2ccb8d16422e04a2c8b90a0ef2d545a9838507022c740a68b4d028605e4b338b5b295e1584b508b51084e2d642099076accf11fc0f9854d2ccd522e05e948aada3125c29856cf81520a826e3d44127bd36ce6dd868d1b6536ae3468de29b4f369c242847f1b8d369e6d3847b1b55579eaf395aaad9b34ac23d8d14ad4f4d3c1ac80872a65516614a80bd28b1204e9d7881327bd3836b538d8b82722fbcaee8bdc98973834aee8d8a982f312caee8c16ad97378caee8d7ead8714c40ef850aad4f07dcb2b85950396055c42596c317b943ce15a90f2ab575a9cad556c9999211fc6674d479ab6351c23f8d70ad8f055c8e656699ae235ccaee8d389987333c6638cd303ee0e141c08bdb1986154409c9668ad8b07dc0ab9656ad871e1477256c181b245560ad9154a4bb1ac492e56bf8f1a067a8b0c68b0d26357a879d161054e43ca9b7cd4f1a6e357c601936f1a7d423ead6908f05c632bc34996bea11f31c48478d5ead7f04fcb1792ed1f3d4dbe0ab8179017a04ec9b756bd96d211ec5b356bbad7611ec2428b8ead772e3423f8b98ad732d0c1718b6eaa670454a9996b12d6f001400781fb019d5ad615390eea2bf1bbc1b35067a0ce457ab59c6352d3a07dc653847b272a1bbc643837f2ca22f5ab58c11301ba54cab57c63503ee5a746ac847b272a1bbc69f837f2ca2300ab4ec68b2d395ab610c90fead571d442c0864516ee2e84358868b0da221f443a885129764f445c1837f164558ae05e962aa2b3104c8ac56a9882214c28aac3bf0d664552b53c2a7056a4592847d5ad027e1a4c84756a59e72098c7c956a382ae550a7a6c26304963d32aa1c751277d348e38395430a86153c6915603ac06317ab50cb5308f2)) (q (ReplayFast.packedGroup 6 0x4d3c1a287472e6205fc1c2838117de33bc09c8179272e5c146758d1e82ff14540f6934f2e621944668864f1a2603644cf899b263e19a469481f70c9a192c1c68999133a08041a286450e8e34b43a8899717de0dfc67786ef272e5c146858d1f0a9e11ec0ac80f32ade50d498791eb277e05f40bf813d0d2218bc02983c10005265e3a88139287914560f6934f068a194428a8ccf0c9e0e34688858701b2265c67181571a420e141c08bed19da07bc0bc82f32bf61e02690cccf071a4d3c1a2864f1a561d3c67186b102ae19149e2966106fe5a345f64cd583ca044a4cbc6510a2a333c3278d1101b2161c4cb8995263e0e34326864b03da4d3c1a282010e8e5cc4a2f93971a3633b466a838517da07bc09c81792e0a3474675c1592821335628a8997132a4c7c0f682010ca2192ca2f864d2e624e5c68d8ced269e193c6888587199e0e341a286450e8e34ac9e2874f0dde5c146908d1c8daf059425183431e7a520a28ac1ed0ca2145436b864f269e0d8487880870c1a045411396a68ff7183433346d783da145436b47d792ee25d498f46d7a69e1d4c1a287430dae1f5c1c2837f19a91f5eaee8e0d2e762f7236bc7530c8a1b5c1c2837f19d51b5e0fb95972b52055c66e932517b914560f68201269e0d1432887472e621454325864d272e1b5cb8287d706fe0e14327934f068a19143fd96cd1a191fee3a985810d1644ac6828ce90d5e1feca3d4d218d5e3a6255dc1e502211f5e55d87d69a371d0c3a382f72e7e0d0a55dc64d0c9e192c3a981f70e865ccc09c96050a66154429d8abb1a36348498f869b0e56341c25393372a5a14a2690c3a3074214a44c94d1b8c9e55da55dcabb1a4e3456af192b48daf07b410086510a2a5cc432693970c96517c9a782230dae0e14353959f19a7459c87f9131049656fa557c64d0c965c1a36bc6d70faf193c5f2847b17c51b5e3a9834502724c94b0285511a0514560f6934f068a5cc4326864f0c9607dcb39884b0f0a2124408884d0ef2088c3a986510e86191428a87d7070a1b5c5578cd31a2a318c55d93ad2abe0ef4b778d20955f07dcb39884d10f21a2c8958aaf096647646824abb9342268c2e04aaf9a465b5236bc1f72ce6213443c87cb0d4e567c36985ef155e1b5c62c4aafabb252041318c628faf07b49a783452e62193c0fb9673109220443a986510c8a1d1c5e18bdb17ca557c06c846517d20ef4a1b4515a69e07dc1a2813902de05d40e58069033602cc08a44d183ee59cc98e87d683db19443a384d103da5924668899b133e2afc5ae8d2901aa193c98f81f91a26120c557839103b207f45f78abb19ca2d741a485149577344c1c6833f05e20bdc677817921e6347c0ac80f329c61cb43f08368955f193c6898d2916ba194466887430c8a0d141ac8ce502ae14541c2837f1a5a33bc3a886ef05e650ccb2d8d1f109247647498d248a2b2d7467281571a52193c68984830b02362c5f780f119de0e04a278d2c83db134432881ed157a2d6cb268515072207f45f681d90c9e34442c38995132e4c7c0fa874706aa04e45578ce302ae03c467683811a564f143a794f919ce3472557c64f1a22161c4ca8997263e1d1c19f82f719da03c40ac90f31a3914563288ccf071a193c5ad864506b214541c2837f2cc514561ac8ce30d622d6c0ab83450c9e34442c381f517da04e40788ced070234ac9e2874f2d1507b6268851503d91f5e3a987d683db0e440ec81d703da1d4c3a186450e8e2abc53188e711d2192c327864d263e2d4c24188170b362aec208884906961f645a5833f05e25c0417b8531169a4acc5ac4ce78946141a55dc64f16a6120c3288b4901aa1934325839103fa2c740ec81d703da1d4c2c087430c8a1d1c40b859b157610444248b5f07022d340bc94b516960cfca0697010de2500a557c39103fa075c3a983550c9619346738a7d2dce04e4557960499cf0e440f681d703fa1934327864b06aa07643a987430c8a1d1c55d8ce724ba0e045f28bdf0906205cb3995dd082221245ee87d9067e0bc4b8092b30a622faa673cbf11a2a120caa84abb8ea61d0c32287072e862f9424188172daa1044299960929092abe299853b15751456268851506fe0e141a287530b0219443a18645155e592c5af8b4d06b21bbc5a594330d622d5c99391d916b12abe1bf8385068a1d4c2c086510e861914673868b1a360d6466a864f204e2aac5568aaf071a5972813c1f701f6120c66d81570d62587268dc68b22562acc328864f1a361a2c89596d52c06331a28ac4d1204e14524b9c97305ce251a98dd56712e114563a985810ca2298c5a488e711d22c74b25864f03f2035498f835916a6120c28a84a3263621242cc855116a14c6e1c686450e8e20449d69713077a1dfc0aa850aa04f0d1432890272c8e29f4327835917ca20c45ee5027868a1d4c81383590c9e4974a0996fca4bb504caa8502782720d14328864f2c0a154455995511a37120cb278c5699cf0d1432893bd15820d643278ce71a2a20c624195dc89a313441c2837f1062346c5ae483189a207f41c8834506fe0e1432886451062333c5ad964d1a56193c1c683592cc120c64188a6316aa2d7c5a681f90a961bbc346943490631d4c1a28ceb06b259bca4093bc89a3409c1c881ed09a22afc5ae8d191a522fbc327854d0276344c24185952cd6) (q (ReplayFast.packedGroup 6 0x35c469a81f50e9e1a2468c49b78ea634e24dacacb1aba26d44db8d611a62354c1c586b102ae120c0354c6b8ca202746698c6b205e0d641c881fd180a5204600502f9a5a0ba4567817f15a534b66968c6e9f3f29fc1748bc498d72b2c5fd82e903fa50646354cd38ca20654817813b029a1a9c669835920d5334e353814d0ca20274111868d19a658bca318f9ea05f07bc6ae90179ac21d4cb9949978ea6265a6c7c6511ae602746af91610d4e363c1bf8e9922d20a9c1549105044e405a74cc625053d363e0a6813f212134e60fb94812e4a34e2696cc6b290231ca68ec0cd2019344e0ac86af06aa5c52676d4f70da9338e0bc868d02860c74aef819a99bf05e43bbc2f30272055c0f7816f2c6a1ddc15987c90631336ead594d32491334e0a686a7205e0ad48484ccf9b1e36e46bc8da90712597a666c4af09465bfa665c4a7295533262b5859c998759dc64f4cc1894e51143414c3f870a238a5afc6752e112d66900853096af15440ce4b53ad6632825a6c5ef0da9265e9a681cb132d2d262b3971c932f04ec99444d1869e13424b9c1570d62576a289d6730d5e55c20cfc361072105fe0fb87510a964d5c4258871109a1f2c09f8693187e0ad418f409d82fe0274305965482e319dc35285c1003e569204ec64d0c9e192c0bf86510e8e25cc04e851302e2168c9a7835b068a344466796f718be33ec671970b04563474a5186b329ce1f520b8c09d2cca25cc9a78513013a05fc328899716922d3403a835b068a193c2d187430c8a34446678ce301b204fc0ab822b02e21dd43bb87b70f9e1e14167832305260bc41798ced06fe0df41c08bed02ee34ac0f78559033d2d362d18d169693168c67d4997813a1f5e2d18c5e8a2719344b9809d02fe4a7c30486670c965bdc3a38d2d0dc102764b9864d0c9e192c0bf86510c8a1d1c6648997013a2d24b7d8b53169e5c2c9a7835b16ae49745a5409da69e0d140bf835b0b22193c0bf865121e216445a6809d02ae0e2c0fb85810c9a193c32586450e8e1f5c1158b5f19e62d6406c86992e1633dcb4c8815109a1e04231859502ee14cc28992b519f12d7e0ab80752c212d664bf897d0b811f5e2c88b4d198a01d4660409d8c9a193c3a396db19ae336c3eb80752e1651c404e8cde969b193432786450e8e25144a38c53189e40dc6898c5a932f33244b9864f0c9605fc32887430c8a265c5a48b2f16a62d545a780d920ee11fc9a7835b16be0d145a587510a961a4c1158593109a212442587d30f6e21c4167871105261cdc37786ed064a2d345ac82f12da5265e4b9934f199225cc0bf822304021944326899704820d140fb85910c9e192c6658ccd19861b7ca2f8cd319ba5b6c0ab813f02de1dd43e78e990456427418683229d335b246624cdda1de092c8944cc3999633342c890f1213533062c88cc12d46330a666c1f72d3e313c09f81572cae0f042a6972e999731646658d0f19ea3374115807508fe055c9df960f28f93326325817f0c12199c66490270d3a190a664c17f0c1225cc326864f0ca233245978b530402088c9cb909b08f62d42664c17f0c121d1c3738973068a33241118ccc9a5b1a5c3214ccd82fe18243338747199a34b43708e990d2e31641e08c629a5b05fc30481571d32313a666c6090e8e1b8439286a499934d3c4cbc35b02fd25ce32889730b4659324b9c9730ca2592c326864f02fe19143a38591278a34b40ab89972cde1a6481391312e16333481b86b3239a0d343ba87cf10660ca49d2822b1991409e3a394de932f1944696815703ee193c4cb91312b764c74813934b068a4b54b235131a2623312813c1f72b764c74aa1934b277a0e14b2349978ca234b44b9817f0e8e182481383910dc607f434b9647277a0d244cb502782fe18243288d2d02ae07dc4b9864f0e8e0d14111813f02de1de44268e990dc2409c34b875118c54f1632889730c9a05fc3a3835b2e4e18ba992c47f077e166ca2093aca63b122cb50531b80260f7297bc2272d61497606c847f22a944c655882e718a540de62f8c4d18ae5a7cb60502798ae349454a4e99ade209bcae84e0d87da40926c5c7230c8534b66608c4f05ce2ab2694c211041e0a22693c4ab0d0534960fc84830b35348e1308f489a4305ec3bf4d1f88f24f7a68cc13f19d53396b6c8cc692e7192c32696e70ca225cc6724d13ae164c7a666cab918b60b9c666478d833e1e3497b417f8b4605fa677c2c3206d33ae0ab86b12d153396326864b0ca25b9c98d931e99a307642834b5b8826060437892b30a36125c17890e0933b159495a4999822a263e920840e8cd30e8c1cf9483131d00f6961885d007a0452317c33f067a058412141ed8c1a190c333417f8ca21d0c0bf8b4911ce23a45ae8b5b0c9e4c7c3a98b5303da0e141c08b1d169a07cc0bc960716aa2d442a8847b0b32212440893df27ba2d6428ac4110aca5c3a0f6c17f16be193c5a98b5b16ba07b49a7834516a2153c23d96d482ff07b49a783450ca214546688d29071a193c2c081f71a2603640bf8ce502ae18bc696838507022fbcb118cee8c5f14540f6934f068a34a40bf8ce502ae0f0468c875103ee194466887430c8a265c5f7837f19de0bcc37794332cb6347c42491d926ae14e469243c18ea255b20bfc6510a2a33443278d1301b234a40fb85810c9a192c1c681ed0402) (ReplayFast.packedGroup 6 0xe1c74c809d05c65cc4111870919120a543b386a719625b7442bd0af027e0accb1781b91f851d9e326864b12da25bc2e0864f195202743a18b490c86328c2138cb92d2e104c29b81bf22ad1c269a7834529025cc4326864f0c9607dc3a187cb2d6614cc29c8c9912b21c241d191d312c51c262e0971d19390bb6328864b0c9e19340bf934f068a027417187430c8a0dfc38482ed186e305c23d8c3085db52043a981f70b020e3434587cb0ece1ac40ab897319d61b44b0e87b310ae21d403482ec8ecf247448f8c0f0ece17023e5c68b0ea65a123b3c5330a72304c0c884a70a591c261bf864f2e622f64b598bca82ff1d4c0fb8581013a0b943a186450e121e1c1a2876706b205fc54988df11c22bac57085c10d62055c993971516262d24586417f8ea607dc2c082e5071a05fc34587cb2d0a1d4c0fb85810a6614e445a86b112e6215c3778ae3117622f44598ae4916b22dc45c8ad915b622ceb8e85c08f972a0c54086ef0d6231aa3b3c1f705ca0b8c554817f0d161d9a3c3c39103fa0e1a3b3ca7b11562a844568a990b821bbc5a494350a722a8a384c75303ee160417282e3071a19141bf88a7152629ec4548a890b820d540bf80d904422a2c54086b102ae25cc42688570f024d5c37681770a664ad454642ed8e121f3c08a94892c7a02cc161830b057905c603b8171269e0d144cb8195070e4d3c1a2875303ee1d0c09c97332c0a14cc2a8853b05da1d9c98f8dd1199637723b3c213042a579452842ed874652ac529417186aa0274172899702e108863a3835905ee0e440ec833e82e31d4c0fb81392e66581458688df11c214cc29d931f1a2a2c4a03bc077070a194404e8171180207bc1aa8139044234d40ab83811a7a59ec0bc91ff0faa1f443c587c903360acc18c42218ca205c43278d5700ee0e146008139013a0d540f789bf0c9a192c4de85c10e861d1c1108acf2e620e041118c6f1d3234f410c817905da1a6c6a680bd03361e1c3c187cb0fb220ec18c8b5b05e25c446b442ed9aba0534346901b2c5e0aac392902c8443355c2c38385180204e41aa82e918de0d641c881d907020cfc69e970101e2056493b8d6282e301dc1c2865105da193c1aa8bf902e22fccaee847b17ed05c603b83850ca20bb43278bf906aa246c326864b123217043a9809d0e8619143a387672e620e041118bc51d3205c45fb847b2abe43cc5fe4171978a08641008355123207dc5fd814d0d1a04fc110962f02aa05c445a4767870a29fc7cf8d25102e0d64424841107221f640eb81d907020cfc5fa82f12e024acc2988bfe85db0d54328807705da02741c089970ea61d0c09c96050a66154429d894b1a9222cc98f89a919be2692176c767269e0d144cb87530e8604e4b0285330aa214ec6a488b305da252e1d183a10a5226ea459c64f0c961d0c6a58831a56a129cb7547c5885614a23b3c3550c9a193c32587470ece0d641c881d703b20cfcb80875302725814299853b02a62b346aa84832c7d1d9e04e8753027258142a88ac905d2319a176c9af263d01de32888311166193c9a783450c8a01dc6b88c011aae1d3c1bf85871a7a0e2437782ed1a6a59eca1842ed8ca220c4459864b00ee26fc32689bd0b82193c6ab8c011ae202743a19731044631bc10c82ed1692190c6a684271ad218d420990ec85db35c434586a721fd01de328883111661934327864b269e0d14077809d0e861d4c4a583611a72092417687c50ece26d403b966903da351a03bc24903ee4d3c1a280ef0d165abc03b837f03da26c44d389ab1366269409ec47f2bb901de3a981f717e62fe435881572bba33ac368961d08fe04f443a80770f9e0144a4449b59a62354caee81ed08fe350a4a5c651106222cc326864f0c9608049a78345013a1d0cb988223129626d44e389c51ab6301463985c106fe08645a486431aa2109c74c8d6d2d2e14dc20981bf21d526d60fb864d0c9e192c3a1868b2d5e2fdc1bf89b1135e269e2e08b491a7655fc6a5494b8ea607dc3268d2d0d4e252c6b08d131ace4e5c557494b8d165ab2459c831269e06541a28651013a0e1c4a581ef1165252e6b8874f0d1659dc6a648b5a72e0d0a459c753132e405cba189c7138a4c7c09c96050a6614ec6658d6c90630d5432887430c8a26d44a58acb0c9e20c44de89bf1ae230046ab8d35263e1d3c1bf85870d622d2469e93271ad120c63278831136e2b4a418c75303ee1d0c41888b5116629fc561931f12e60dfc5a487dd158a50fc56648318c9e20c44d381570d6207dc34595dd01f658724d3c64f0e8626944d38d2f263e120c5a496d50a7234ca418cbf310622fe2635c97310ad2b2e4a58acb013931a62a990cd29352b2e5658acf1ae202dc09c96791a992b2e565974315a52b2e3279743136f356c2419668929702745658c6b03fa0e441ac894b159e0ba4637494b83ee027463581fd06fe0e441ac89b70e861a2c4a588b511662b1498f86ef169250d429c8acc9297193c3a182e912962524634931f09062d24b6a853918d931ae04e8747123624647cf931f06b20e440ec9729070d2b2e0f78acb137a26fc6b8931f0e9e1a2c09c94f921e6358a565c1ef032a02743a38acb06b20e44b9c81d9070e0cfc1b782f72ac24c7c92d801b018e3e92565c7532e6626de63982e915a526d6328864518d6193c4da89b7159e))))) (q (q (q (ReplayFast.packedGroup 6 0x65405e8d1c832f18342054171801e0f72078c651013a19143a3838500ee193c0b89535032e300c5688d591ade02dc09c942f0b0e120c078839103b20e0469f838902f2066c3c188110efe11940ac8157077a359469b9281221e142a078cad10c9e35642c3809d18e20e146018139068a0d6469b815701e20e0469f419780ee027417286510c9e2c1c06c8385152205c463886450e8e04e40cb839103b20e0474c8ae902f20a5416290e506820cfc11482f10579065e1c28a910272193c58a9535068a0d6456f81572d262bfc2a8965682e3194403b809d18e20e14954946d02e20e041a28cc9029a0ed40cb82e526dd065e5488b0b15fe5d0457a4171a7761fea09ecac705d2319203bc5a3027a19440b881d507023a649a7834504021934327838500ee02743a18747032e0d843e38221182a24ec49e8c351846307435882f3263e58f43ea87d110721f6cad3943f188631142578b5f09565bfa110c139044205e414a813905da1ddc09c81ef0c9e19143a389d713b236046bc931f1afa02f423c819b2c661e0c0aa81591022361c9d684a3077a142a110c1ef0c9e0e346bb89f513ee36540ab931f0b0e03640b787750f9e1dfca44817702f60b0c6cc899d05d9065e1c0864f070a0274171838d0c8a1d1cb988ca517aa32142c380d903de04e414a8179193e02f40cd87830f6e1f64167836505e21dfc1148155068504f63a981f70ca205c40ea83811d324d3c1a282010c9e0e1403b809d04420d843e38197027a0a5418d813f0a2a0c0c0ab82f32c7a1f543e7877d10ea51f4aca80690bde1e3228ad02b184211fc619431b8c9e04f43a981f705da0c0c0ab973c8607193c3a186450e8e247448f8c0d18124c7c992869b199a304209ecc07183604f460c41978ea61d0c0cb81392c0a14cc2a8853b1aea0a54176831b06060e8c1d0852913a90c6e3a187470d3633046bd4303939e4c7a176c14d208108863a981f707023a649a783450c9e0e1404e82e30e865cc41118221179a2f244878911052a4c7c176813f179e1a6c5e5847b0b3621243ec881110762d6c9ee851517a50bb63a982ed179e0534346901b2c5e0ad4392904485db193c5e681f70c9a1d1c5e5847b0b3656a442481cb02b21f645e8836505e21b5a110c75305c61d0c4cb81392c0a14cc2a8853b19320bb411083a3074214a44b142ed8c9e192c3a18831193908864ac931e83ab193c0b8809d00ee0b943288221160a161c06c8385013a0b9454781ef05c62a941c6835502720e0474c8ae7052a05e4162835915ba055c17981d50fc20d92162c09d207a200c9ec8fa4857b0b3ca0a83648443193c0b88385013a01dc172835504420af41aa875305ca04e40cb96050aa22b5a15eca811512577423d8a86844307dc326864f0c960e1404e82e505c619143a3838104420d641c881d703b20cfc1a0970104520af45448a8301b20a5416787bf10a259ccb488a86857b0d543a987430272581429985510a7614b457d422186aa1d4c53d81392c0a154454e419783ee1d4c4b9884d26ae14cc3d981570d6216041c68139063605bc3428775294e1f3c31694892c7a0b0c162830d0f02065c15e41718ca201dc0b88221269e0d14100809d05da0d843e3878706fe193c04e8743060637c46c68db91b361ac40ab829505e658f43ea87d110721f6c8308367287e0d94703872d1c16070c8ec97151bfd0c0e3288e990c9e192c1c6809d0e8619143a7868b199e1d9c4598303102a4c7c0e486431692109c38486b10da221d4a5d87970dda3662181c01f0b7627644fb830310ad22ce10a85bd13ae27d442bc6a122992056345874f0c9e192c3a1931f0c862d2421387090d6225cc368881510ea1f3cb1e82f31b26365468f8d988e1335dc6c08d7d1b120a54384478786c21f1c1a2864f0c960e343a183870f0e36e46248a5914b637c46c681ef02724c7c2c380d902ae05bc3ba87cf10661dfcb1e906102ee05ec1788e071c160df425594010a611e1e1c6874f068a193432786450e8e1a2c3c38c15127624f461a86b1263e161c61186d110fa21d441c879720c21bb4621972318891f1e043860d0f1b4bdc08a47878d161d3cb3b874f02721a2c0f78ceb1af90c7e376854702f61e3218dc13903de1b44b45887d10ee072c3c587c903360acc18f42ed8c9e192c04e82e30e865cc41118cbd194a25944b3868b263e0bb41bf8e99190a0a5418d8b490c86327c2138cb70e1318d48ac431b995a1a9c42b42ed997a1d3c3458cc317a9088604e82e505c62a943278b050b0e236446b931f162e1d3c04e864506aa1a2c0bf8add0d620884b20837f056a2b9c17994bb0f8e0c6a110c68b0e9e2a3cb3b8afc82ff0d64110878682e305c403b86510c96193c326817f269e0d141768e99070e1c241b081ed11661934327864b0e8622d44a5891b13ba28d409e8a109297277c509813d146d246e3a981f70b822d246d395dd2d96166c6258dc71b0522d63b3868d1b66361409e8de89167194474c864d0c9e192c3a981f7013a1d0c34587cb225614cc29c8767116a22cc1078013042a16f484086a1139e1ac40ab95dd19d64534b0e81331c1a278245ac3a3003e16ec8e983030d4227548a689f2916717045a48dc11af604f46d14767813a1a9c8b382a7055243fc113900e8e13194403b81710c96193c326817f05da) (ReplayFast.packedGroup 6 0x1594253869b288a4382162c64f0c8a1d1c5d38b6f16f62e4c5cf8b29170e11e414a817905e60d943ee87e10fa62064a1291ff275a57fc5db42218b461944078820507023a641c282012e621f1c325864f00ee02741da82212d761c22110c14d16de2ec45c98b9f16522e1c1d38143052a40fa102c0770ca203c410097310f8e08145ca864f1752192c04e84af28be2e8432182c4840b194407882012e621f1c3278077013a1d0c32282050b4608841bf84591756242c4868bc116fe2e2c2c3931f0ea61ac45a49327177911669a783450c9e1164b5d96e32d5511663a7955316f62e7c5c386b10c6a59fa110c5a3040a194407882012e621f1c9a783450c9e01dc04e87430c8a08845d5890b121a2dcc5e08b2d16fe2e5c5d180d908f64c7c3a9947303e602f435893252b32166c8f58e1b2c622ee442583e7177a05dc251880d2d521162110d34f068a193c11096bb28e65b52110c74f2aa62ca45bd8b9f0d625a02102c65101e20804b9887c70b46192c3278077013a517c3b395530d1636cc5d5847f0e1107b60eb93f8833b188c9004185895e1d6a03bc09d030a0b8c07886510c9e192c03b819d03da4d3c1c2837f197e3a641028b53197507b60ce8385033a0dfc110864b0c86194474c80f103da027425786672d2e116c0dc927109d613cc33a86a084430274078864b269e0674328837f1d3208140f680770c9e1d9c110870908ca1a4c6f9847f1b7511966f3847f1b61088670786931bf9067603b864f013a061417180f10ca214541108bd7194e4d3c1a28361027211940ea83811976328464380bd0aa258ac23d829502f21e0c0ce87d92d1d11965eb813912d225ac98f864d0e8e32fc94f838719760bdc2a9956f0dae32d2110c51501e219443d980f1095e1454110864b0ca20274b98838119b612bc3a1874b0e8e49e439287292a661f0404084f309d204940a4422181e20e1c9a782010a2a192c326864f0ca202743a184af28be168c32182210cce5a5c2bc828724e2044c0f0846506fa5c0427447778c96190a28ac0770c9602740c282e301e219440a68c3d0f8a14543bb8bd7195e088c100945f0702321c14a901b056a41143948ca10aae410a28ac7c5029a01dc326809d030a0b8c28a8bd7195e184464986670e520ed48378ca08f8b01dc61e814d0c9602740c282e301e2194435387c5102a32fc657822304021a4ca2f962e902b192c0f647c58d4e053403b864b0c9a02740c282e30ca214545eb8cbf195e1844111908f2119145603b8c3d029a192c04e80f10ca21452384c4af0e111ece32780870c1a12bc08a828d2a665c84108931f21e65c323c6c24705151e1e1fa8f188eef021c30689988e1343bc15982a71ffe4bb48ad46d18e521d6a28ac4af20c640a497682b31f3912be92d822701020452232d2e30d410816a5781bf040a190cb4b445b837e3f0408a954f1f410e260fb83550f950c6e09c831e832f1d3c2a79356830b03c4328809d0e86193c3258077138627046ac931f030a0e141c08c031a7e07bc09c81791a9e02f40cd87830f0a1f6441d884b0636357c34d8b5b1ad615940cb431b83de155c9d78d6b060635bc2b094ae860711ec2ca418580ee03c4325864f0ca202746b986431a9e18d40c28c031b1e5abc6b7856d295d061603b86511ae602740788d4f017a061494f8d6e830b07bc0c242c588f21d6a110c643070e578c102837d2d2e5c045ac4205abda5c0a0eac56b295d065e25393370f8906163278d5908f6585a0bfc1d9157503c6328809d01e206141728a7702fe0e1452f819714ea0e040668a6d14d23a6466480bd052a29c40a681431f31065e1c2819714bd05fe0c280f1013a0b9445188a5263e0b8c5308a7702fe297c0ea8a75255251b41a28a670d6229e4b418a6c82ff29e43a7864f14de161c1c6864506fe29a40bf86ef052a299c358885a83ab03c404e818505ca29dc0cbc19714d906962a993cf058a1f8415b878b2c75065e3278a6f0e8611ec53941858ca203c404e8b7114ca0ba4598818516de4aa4a36834516c2065c1c28381163e59f45b181f11992338c5b54197a8da2d84358864f16d2161c325864516e61d3c3458197163e0dfc5b195fd16cd065e5b98b670c8607520c2ca65013a06141c28b1f016e193c5b484830ea62d9c1c0963102f22d8a0c2c1f90c9e2da42418b73030a2c7ca3c8b66830b07e43278b690906035c47588ed263e1d0c32280b727a257e4424884b10221e1423193b3293610445b681770a62129c0a18b6a81e3194404e874b0c8a03c403b8c710c9e192c0cb82e5160e2c6406c8221040a51b456f81a515220dfc74c8ae90c862bfc14a82f30c6a452c17d80170022061409396e0834b51b456f815725520d1409c81a485db34843ba41a59632190c57f87fb034a2bd2110c0f100ee02740cb82e504422c62162d3cf057b4944a594221962a1d44a9a864f15fe5a4c2a786350b32212c438822115220dfca598ae884432bfc58a864f2d2654d4b2841978ca203c403b809d18e22b44328819728da34dc327942f1382270c98f8d731ab2192c326809d0c8a1d1c3218d4f2d0e1fec31a8d451b1e5c2c8aa8d64832f19446b786511ae61d443278d59090607d4a17809d0c8a353c2a78635017616648f5884b109e0ef4406877308b603fc1d2806900e2065c6a241d58c6a)) (q (ReplayFast.packedGroup 6 0x31ce35c86e098e31ae41e692af18df079423a4c6d8c121b9a635c3cd0819319e302925298971a743704c3d879a519261bd0cb214930ce00c842c984722043a686f7256d2f1634b86e089fb13f403283de97831ae428442678c9e0384331951110bd096e5e08bc504ce096c8494c1d8bd21d323e3d38905be196c3e34c1ba9720084998805b05bd3066125825f22451cfe005801301190b362c3838d0c921cfc1664ae795ce461a60bc5b3263525fe4be897f004130562d782c4965b2cb48c491c1099e41525e0d17b178242ca030c3df00c2217a609d1892366131482a4c118c4e109a607c7430cc1303610c90a298131d0c5ff8660980f059490a9277179a57d2602c7410dc1300e3a18662980317fc9294bff8c06494a016c02d1df52ff6305866497f70e440ed9264977f0e7c5df4bf9a3163f4c21e91a095cb06ec5724bf58d7a339a5f9c6f72c592f661a7963c97ab1af4b724bd38b9a54225a4c6fb16912f4637b9694979f1b14b0c4bcd8bda3cf25e4c5ff23312f1688d824d21812f06128910c977f17942e04bb99fca2e1e5c38447089e10d47f14baba40e402421e922082db07dc0b64ba9801200440474b8b888a10cc8c04b898c46109a5c3cb87086e11248fc4b879fd610c47fd4b29a1362ca25bfd1fd16fb114c7ff4b7b8016004c0474b7380ba42025b7cfff242e10f48fe4b6da17a46dc128911696d342f48dd831720a52d9601d924496c7016c5834b5f8e861d1c28581df0a592d6e2a285511bed2d667d584311f512d4e7e982511f652cb6596905b0992412a596c4cd0996463a594d0bb2356094488a4b2196522c8258ac5e704811e5630c879510a52b7e58a8ade958f2b1c9254b2b989e317c597922518c12ca656390ab05623eb2590d165201a0ab487e4b1f80ea05ca58cc09f29d9000e02a80028ec70b0c3b14b15a1423d347964b0d84ca3d02585c65d081d2c1e2f3824295d7498c2e885d3231d1d8e12e8762913700dc44d4ae9a27e0abc8dc4ae7a376133c8294ae5808213649a34adf95ca3d8c56f8f2e95cb2b94977909295cb09a4127911a95c73d8c1338f2e95c30024a8b4adf84d209447a04add9ebe445c56dc24f21792b668c9918707d23d7a561cac3234d2b5e8d682af22792b4e0f993b68147028c0674ad195a23d6c8d583f523052b4656883f107ee3d5a568cf6307e6462a567c7c503da044caa482c4959b3d7c85e8269236d2b2e7b890d3049e4482564cf8b21de093c8944ac7855e4932562c2d304412b0e7af83f3230d2aee15c9384817f185c158809727ca02fa557c435088e4602554d137055e42d2551d0b7055e44e2550c62528bd2a265508a8923160f948ca4aa1a30646441f391aa953f14ec6e54a99801600640674a938e8e1794b8487c6952305ec29d8ee4951f174c7b64a8d9fa61b347eb4a8ba36a461c8ce8ef323612a261f583f122fd2a0e8bc91b70d9a46ea540c13b2a7529fe1cf839d080d29e609784ee8e275afc3894a75874600341ce801f14e7052427544b38d161d4cac784b286d347fc0e5836894d31594395489183f229a2096d013025a224422b845323f129be9ef9441060529a605c937094cf3f7c07a8f6e80d70d54357815900d508ce02a823294cb15649c04a5f8d4e422a509c1f92ce522ce3a588b3267a091a4eed2590b31144e3a98512939f2bbc57b8aec938f00e404549b78ea247aa4d9c1f9136526d64288d2493671d4c2459598935f075c2d049ab8e8e5cb4a8249a79e720fb4871499d824a13a2443d10f110e13aa4ccc32f06f9265e0058019019125961c881d906811f867c587e123c91ece7c18f7c890b14a40c9447988f21ecc5018485142d25663a187472d85252e3a58747068607acaf0891d8e96049cb10491b83de0c6a400c33f04f60d0a1fcc80107f1243e0fb961c921700dc019906c91db17941f048b581c211c2459c0632a41216e1aa974290af56d4812876107d220c6905830d238d206619f9520902b1d2c930480f9f02587c7c5480d9f1647f41fa92308fc305a483f47c78bca0f62086c1d902191f160ec8cd48f6711fc23d8a0088f3288c518847914191e0e2ad85471bb11d9e2e587648e13188c21546d7814602840f54465992e119454f46d1a93a033208bc74b05a60b5408b45158e963a64b67928c895f012426e933288cb11ec54e445b800a001c076445982560dc417d42c580c20f7209ec13d05ca203a110c625054108161799424830b0e1432140f1815a07aa03bc5a3013a194403b818501e25ae4111822107023a641c083850c9e0814100864d0e861d2c3a393970eb61b4493c909b16622c6c59c8b350aa20a548ae4221813a19440c282230c96190caf34205ad7a0b8c59c847b1675061603b80f10ca20274b988205070a0e042d1818516fa2dc45958b8917422efc05e8551052a05e4179963b282e0d920c2c2210b461944078820507023a641c282012e621f1c9a7834500ee02741628459030a2e045b28b2128b22dd414a82f30aa21594a229148830b01dc0789731040a0e04110809d0ca24d3c1a282010f8e0e142d182c508b2193cb5d87531d32061422d8b1f2c862d8a0c2c07701e25cc410283810ca208043e3864f2d763a640c2809c88b71f1c326864f013a1d0c3a5874724f212bcb5887c12b0609ec83344598c8a23dc47c9667263e) (ReplayFast.packedGroup 6 0x1bfc2e0455d8c9e217a266cd3d0cc9127626784cd1d81125639e81c903a61ccc676449380920ee21f5c053093a53941e343c58b0e16142c08dd51bd636d4243957b161d0eee2bf8c1c87531cf40e481d30e6649b214cc74708ce142a101c20302fa495c0a5850b0246178434185c08407002c00e814a82fb177c35e85c0824b112c2279333008a38fa000cf01000204942f785870b0205f41f58d4f07520a6477a83bb078a1fdc40f848d089e080c75e43bb9d663b2c26a83bb076a00fc206429987d6161c2c0844b091a206c3ab82991d990ea60be83eb1e0200040928ebd092a0ea477a43eb87d63b320becf01000204940be8ebd09263bd424ac44b0aba3bb2249c17d07520f8c1fb88228753000478085870b02353c7768ed926b23974263849d104e20742468495089e03bc71d81bf008a029c064417d9e0200040928ebd02fa112c2278ef50407124c71d417d82fa3c0400081251d7a080c71d83a91dea124e26a924087533c0400081251d7a01142c385810752210440e848d07c60eda101c17d1e0200040928ebd0b0e16041018e1d264612ec26a8ef51aae210440e8d610925080e7808001024a3af42e283f70b4e080c6a78e7710423b64025884507523bd426a83ba875335b46ab417d9e02000409284af1d7904962e283f1088e1f940be8d4f103620743ab87e9053249ec1d492d110de130c01180311c763b641d080a71cee3b3472e8e1d1dda083c092805d0041123e2c385831abd0a661f583c48407161c2c083f71845000643280011dfa123c10192411c75080e780820326b238ec72e8317044e39da101c4bb073a3c04101803f0f820ffc77a8e3b1d9a0f143fc87f70ebe207c403849d1dda17f4a3294631d16107c76c94dd014e12a425082988bfb17f421994f51db117f62c385831436370226ec0e90041080e1ce85ef1e0216142c08ef51c760114938840d0bfa13746ae84331db25374053952d095212841e88021148a167c2d08203019117f627682271cee0c3494e8eaa891f219400085ef1e02161c2c0882b0bfa012c98483b70976103450e8ef51c3a113463580f709ba123c77687fd1035287698484bb1e021354776849d104e20746b58e9c90570e74780803f0f824ccc1ff84bb1056287477a84d51d9a356c7764a1d8b0e160c2c285810a6611342768a1b143a37046e98dd9135634ea50dc5870b0a160425384a1143637546df85a12a0a34e2415c03f266612ec7809359198117f643280011e0217f49ac882b0976330626e8ef5089a330424e8eec9ae3187430f85288bfb3c042fe8e7698d73c042c385850a6611346ae83b51ada37246358dbc9adb133472e4d5d8b0a16042768d5d1ada16746ea4d6f8c3e17026b6c5870b060f342508dc09abb160c2c28d5c9acb207c3fb4d539c5239cc73d84371aa639b26adc3c529ca1272611c0f7091d1e7e2268e428003219475e8efd1e0200042248445086235b476c85c50afe0e8430f94dd2402190c3278d6f0016008c02180411ab6308c6b28d7129b2336c73d85c10bd21e7a6b8c5850b023bc472c85610aca133c6fa4d6d9c6638fc20cc61f2a15000678085870b0235b424685c50b0e160c40d881d0fe61fa41d68023000200c420c8ed91c7635be1c293749adb161c2c185810c86184c30f848d10361fcc20b8ed89ad7161c2c080f90929107e2c38583013e186420f4d678b0e160c2c285811c060f346f64d658c86193c37b874d0d7a54ba432c3e307e20fdc75e88238f8238722fec3171cb9169e13485870b02123440e882310ca21842fe85f90d16169c31b4d4f8b0e160421a8d4f091a201640e88049ac7113c71d4d5d9b4212846d147fd904a12723f2c5870b0235723cfc0371da251941e294630ffa3a3c3cf87e51d41358607c8e9c9abf1fdc3ab88070fce106400083ac9abb111c2464d578b0616046ab4d5b89860ebc9ae849d8b061614335849c90873af41f88ef88abb160c2c2866b097e1574421849c8abb160c2c0870b097e15726acc0a70041355e385855c9aab111c77e4d538c3e525214cc5870b0a160424a80ef01924dac52282989aa30284053885e9a9f161c2c18615082d0f162c385850789353602e808e9983161c2c08827103a123214cd3f3004105f62c385811981026e3d5809b053205f43aa4d4b8096496a3cac20d0f292bbe4e78aef1b4a120c6ce4d498ac216726a3c6bb0e9935163548747065208a416f4d3f83ea01bcab545ed815e54aa033c0670bd934f62ff85c09a77168469cc1db08e934d67d882b3054e3f0a699c0092a2934c60058019019534be92182469a5b16dc3214d159a2a0c5c186905e87df40447f883ef07ce3c6caf98fe89a4302ecb384d1f8cf63b7a2f6c5ed07b92db68978b6c9a3b1b042844d1986ee514a68ad023061e4322666c65124ca333416d4ceb8b5a1842673c67b05f9338eae7926499bf003c071824524c9336e33e86790e9933566e8868b1b9d334e30e8642999f3ff480a8fed1de6401a666c0e305453306abc8cc109190b16a9c85e1058a019c9324ccb8506088a661c5e304892bb65768c8b00de2e32660c81f0fd532f633986710e9932e613e9320996b07c405b81a0995f05140a39330995301bc5db4ca781b24d9264cceb103d5325e324822b10fd322635b86b50b81321699c86b50d2e1b8a603c6c5180d))) (q (q (ReplayFast.packedGroup 6 0x17842478de5008e127675e84c309923bb428e8ef4808f161c2c08f01094a02c4101840f080e17842478de50bfa3c0402385870b0212940588203081e101c2f085851bd6123c6f28d6d1dea12742568cd0808f161c2c082030162101c20785e10b0a37ac252849d095a3c042478047000e1a3c6f88bd102a11a3e2c385810d263792023c5870b02080c0588407081e17842528f01091e379402385fd8d2637c2023c5850b02161c6f584a5093a12b45178a31040602c420383d50042011c020840f0bc2125c780848f1bca2f4461a8dc30aae2ee46a98d1104321a34291cca50c1e37ba24ec5870b023c0425280b10406103c20385e10b0a37ac2478de5145e28c42d3853103be141c35c8c6a891f16042c38a2f1462169c2c28deb0392502425084e909de47646c085330aca04cc61a8df1091e1fe42fe448f8b0e16042b28df1145e28c42d385851bd6476461a81330a6650246c084a103920484291848f085616d424e800905fe0df42fed44b1b2912762c38581146228bc2c28deb24ae141c35c868b1bdd123e2c08587145e28c42d385851bd647640b1c0071c0102c62c38581146228bc2c28deb040612940008c3301621284277803b1b862eec2008ec30eae111c2248f0729ea3902058cf01000212941018c330b0e16045188a2f0b0a37ac2bf8de51df256440b180b10a0a140c40d81df03b2057c0be8531084a4ffa058c5850b02161c6f584a5095a3794780820318661014058803b1ada3bd428e8cd11be21a243048dee81633c0425282030b0e16046f28001186610140b185851bd648546c084ab146228bc66081df24ae2e9c058849d0a5e10942e086051bde0f2e1a7849482c7161c2c08a31145e1bdc2d38df10c0a2f52058c5850b02161c6f58a31145e3794660925702c607940ef8f01094a080c6198405242a12ac256851d19a237c4344868f1bde181430785c11f5e02241e580c31b862ee431080b08797161c2c08ba71bca080c1f18f010b0a30d40a585fd027640d47278e551ca6123c1e54cd1894a3c042c385810ad217f46e14cc19e0216142c085871bd62f04635c68d1bdd30ce2c38581146228bc2c28deb07fe00fc5dd933297ab1a246f74bbb89422f54a3a85050e821b040ef92570b82109429842038b0e16041018da91776308e63787c11d9a0fb470e4bbb977600046354bbb8b02161c1018da907ba560c6114203894a15fc2c08203074630cc2558bbb1416541465b84fb07ae169c3a64cb7aa0a11bc23a842103ca34742e04bbb8406129461984a117760ed4637cebd07ca3b325ddc203094a30cc25584a1074616041eb8c6f08420ed42e08bbb144131be6198203094a12841da867d18660f5c10184fb094a0e8c2bf8ebd07e63874327885f03b603846378c718c220a1c1c84c6f8c161d3439f85a6986716142c08db5000230ca101c0010b0a16041018db518670f146198c6b8bc23be2619c3df29ae308e00283b717e73af41f98e1c9357077c0f294e90a61080e2528ae504061d1c3a18467295a141a101cae507ae0e7c25285810406079442f89ab0a42169c0058a0b14420edc2748bbb94760e9c75e49ab95ca2eec101cae507ae0e7c25285810a0e1d0435e886510be10842e08a0b0cfa2b9428384a5084610843a08865073e3c042c0817d001628841db848711ae26ac0c4852309d228ec101881a935715fc10081ea90cb07842348530894b161c2c185850b0212942d18e031bda2b946b38db710ca20ac4d548658b02168c2c18864935716042d18583094a161470185871bda2b941eb89ab1496293442f8bf30a0e1af42e0861f0cc52fce2c18581149a292c2c28e030b0e37b41eb9253177715fc280874c95cb141428181e50e8e11d24d5c5810b06168c52585871bda16147018a4d094a3c047058ae51776359c4d58c6f0a092eee78084a50b46160c2c08e0b15ca2eec3458e08977716042d185830b0a380c25286b90a0e2eec09984ef0b02160c6db8dd924e21f04243810d16212eee2d185830b0212942c28e030d722eec28381631b6e49dc6c480011df239749558ebd07e638741a4803b011e0a1c7574ae58b0616042c28e031bee1a2470486b90a06359c77684c3098e3af42498e5c943b18fc35c8cd0908b30cc2e0467d80023be2252c5a30b0e160c2c08ded094a36dc41589590b0616042c28e03108a13ec2c38ded07ae12946db8a4b0746217c6ec8487162219f42e0861f1aaa3af450dd2710f8204524d7c3b51d7919f62bf867d0e9925662c1858110cb161c3278dec908b16042c184a51b6e161c6f692cb0b02160c2c3882b1bd912962c085831496161c6f685851c060e8c6b3921528ca36246b488451bee12944d5846f08ea079405580e91a3a10b401082471bb2187c1d9865f0c1a32dc1158e81088e3a12422cf010b0e160c2c08ded0b0a380c3278c710d1a3822420c85f105703845888827890e376240dc81b1d72133c72c481b8986206a238c46f08e21d1c0f2850a904711bc238874310430784298481f8dee14c240dc4c71c9d1ff623784710e86502a295c5290a561d0ca0d47f983224eaa2fec5810b0e30d425d8ba70bfa04ec75a8e4f086e052c0208e308fcb282c46b848714411d5e77084311d851bee2b089af17e517f622284c3089210c42678edd1c6639545728ed48b8b256423745a78df6) (ReplayFast.packedGroup 6 0x42c082030a561ff433a84a109f628ec14c842310bd0a663298bbe840706842d18125000215fc2c0820303c211ac2348cbd08461d0429684a11476123a101c4210342168c000858105ee080c3a087430ce61bdc23a83cd0532002c51083b70c860faa14cc3a10b81080e0d082f70742168c09280010afe160414c8203079a11d45af84a10a4e28ec25242038afe00040d0829905ee10841d085c10b4604942c0800b14760edc10142998cea14b40ef82991979080e0d080010afe128429681d703be0a6465e874d0d72068423a83cd05ee10841d085a30b021704505884318e22fca0d0c5a3024a00042c185850b02380c5238a451bea06841018e070d361bdca82941d084217041e283bb08e90f162c085850b46291c52281251bea00041018e070d36160c70181a10dee5414a0e84210b8215fc0f084690a5a17741e284db0809080e0d081250b4616042c28df50b06380c00082031886291c522864f1692062425287070d4217fc33244a58b4e1704210852e84071c1c0ca8203070d0f3e0ed8390840716042c280010b46160c70187070c9e0f3c0d08a45148e4e0c956842119121a820d0c0010b4604942c085851bea160c70185650ace193c1e78c431baa381c2708533148a1a1439c81cf03921ccc388888d0f1652c40d08b0f0892113c21b957b25163b1475a85e105c104962c1858504060494252856f096a352462044b5824a167409284a50ade080c25d80010b0616142b08723096a374a26ec13b0951131e339867523a5049625282030976049225ac143029a12a60008e61089e111c71294d11c9d04962c185810b0a380c37b80010e4e1c942548dd5074e4d54092879f1e0912a6b1c86750a55129600084bb0d4a193c1e7c57f1979080e10181db03ca03841e784a50c7e160c2c08b111c1212a44138db689531ae495744a5879e080c0f284bb0002160c2c086c9094a12a46db93d5255d12ae20294bd081912a61e78203094a160c2c0882a894b080c0ed863e879f080c0ed863f079d12762248e42879f080c1e784230d7215fc0008cbd09761a8c000448f874232da236c74109f62192211c0e103ca15fc3a68423073e0f5c1e685810fca169a211c50b0a4a11ba20fc8632a1d0f3e10181e50e8e11b428443a7874e0f3a1f5c57f074e1d3429083cf9d82111c78243c78ab2503c53243a7888a112c76242f78cae0f5c23a42038c9e080c000857f10be11d465e83d705ee18b493442f787423bf430f884485c30e846b74203897600042bf85810c9e217c23a83a108420f341eb83b504060bdc77e8cbd0b824c3410882e1074e3a2474083c7137a0b0c74a43c78b3a147450e94f2874f16041d385a314150bde3278203088e0bda101c47507ae217c1d0857f040616042d18a2085ef11d41e684bb135d080e2d3874d10be1af421085c0816316bc2d983d7196d011e30486648003168c2528f01008e02c417b849d0aba16142c080470406107c1e68a45079e0fac1d182f709763c042bf846d000212d433c8693259e381a000c4a50406011c1f583a301c20f1c17b841f000202c477c84011c3a03ec573441f808e3c0425280b105ee127420bc64f08dd0fae78084a501620bdc24e804710463c0425280b105ee127402382030b0a16041cf83cd079e29142d388650ab90bde05880470406129478085850b020fac20b839f079a0f441e78a451bea169c27484ef10ca14cc2b285670266381c6ea8c43083e108421184670b820bdc3418c890d16381217bc5810b0a29145db81330e7215fc0e781c90e660bc409194490042365c01d804105ee103c6c3868b0692551438992cd2e2d107e2c28581148a07243fc885f1b2e1d1ca82923d2891105e1f580470b0a16045728df50406011c0588405080e13bc965803b01c203a4306808887d702c40238203094a15fc2c2858107460fac2038417148a37d425484a72a0a11bc23a84230a4e14740ed93ff09e50fae1d180b1008e080c25280010b0a16041e683cf148a37d425395050b82108442f80e1078e37543ab84010c1a32cc6548e1908623852058c047040612942c28581073a02c41f5841f079a0f445228df50952129c1d980212a0a108c072885e883f0e742c28581082e29146fa84a9094e0ecc26a95050ffa11d421184dc882f12ac2508a3b196d0fae058820307c6000478085870b0a105c77c83fd1c3a3bb41f58ecc882f100c77c40b19e02129402380b10406000477c83fd08de193c02343c78b0a160446b8b0f079a12ac65b40b189764ccc0248d6d1dea147472e84c71dd9011e10184a50002161c2c285811bd628bc51880b1008e206c33e83c72482181a1e3c047040619f41fe85870b02000425285851bd628bc51880b1091e0f8c2c185a70d1e12ac2e086131d9a387476c8053078e1fdc4038417083e10d474586211df91a3e29881df0d1e1412247c0470b0e16045188a2f0b0a37ac10184a50002123c6f2881b87662eec347c3fd1df117f60c68020891f000477c804709764d5405885870b0228c451785851bd6080c2528f010bfa181ca75848e8c0f16142c085871bd64c4c303810d174e3294582806f1c3917f6101804707fa12ec9aa80b10b0e16042c28deb0a0a04345828e1d01ee38ea247c4ad095614742e08425004201246b68ef4808f02c42c0858704061294780840f080e)) (q (ReplayFast.packedGroup 6 0x198217bc5cd0eba2f4a176c20127364d3a105c04b076d025e10680970ea9000e105800285c30104a8142998ea24fea14bc66b093d08c612a8ada840708c414b41d38b9209a43b593d72a39073e1a582f30d621bbc0e788752ba9073e3e787d906d107260ec839082df0bb40b741a18d3217020c7c6590e9906367878f1f061a3c2a0b5d31f0cc9057e0f9937c816317841ec40018b4602c400085870b0a16046f581a1186a080c17b83d302be05ac5d385870b02379461a813b031e1b7c3078ca5029a0d44726416b8bde161c2c185811bda16146f58685039e072439984a124ee36045d3816b0d322fd46f781df0272523c95a887d0a66507a0b5c5810b0e28bc51885c10b0a37ac2c18ded094249dc6c085ef0b4e1a1439c873302d637bca47887510ee1f3c4388bd9031a06441798d94831b28c451785a70a5a14cc2b287111be105ae250857f0d724b7c0ef92730c4614c20afc0b10b0e160c2c08ded146228bc2c28deb04060bdc1e985a7034230d4000815f0d720634250869925be077c5d381390a6214b417084e502d506362c285810b0e02c46f5815f0d72068461a80010d0a1ce40e781c90e6637940c68bc51be20f1c5d3418d8b0e16040588de505ee16146f5815f0d72080c1e981a1186a28c451780010d0a1ce42bf81cf03921ccc2e08ba7078e22046f8416b8952370a0afc5850b02161c0588deb0002057c0b581df031a1a8a0c7c5870b0237946f785851bd61a1439e81c903a61ccc6708345074e3604a2e9280831b19d4338850682d702c42c385830b0237b45188a2f0b0a37ac10182f707a6169c0c6853102d6001c0af800127ee10aa0c6c00102be53220b5c5870b0202c40af8de50b0637b45188a2f0b0a37ac10182f707a6169c1ea81a1186a00040b58675095a17040108dc3084a14bc5d3814b29e613720b5c0010162161c2c185811bda16146f58a2f1462080c17b83d30b4e057c99981a10a5a14c46e1857d0e4605ac0538299093a3b120b5c0b10e12197a0afc0b10b0e160c2c08ded146228bc2c28deb04060bdc1e985a707aa0004250816b02be2e9a0b5c4e1076614b40c785fc82bf16142c08587016237ac17b85831bda128410183d5034230d45188a2f03921ccc207815f031e06440c68d95004200ec041803909d62c1429985651b8637c414c888e82bf16142c08587016237ac17b85831bda057c5fa84a1146228bc10183d30b4e000429685650d41057e2c08587016216146f582f70b0637b425092771b020e9c5188a2f04060f4c2d383d5034230d400086850e7207240e9873303be057c29685310a6613842b2840f1b8637c403483cb05321c34444877902d50f2e01c8d5885ef16042c380b11b520bdc1da85810162161c6d485851bd6160c6f680010942138457b87c124e204349c3942b25bd080e2c385810162080c6118da8840702c40d080010406161c2c085831bda16146f58a2f14620f5c6f292151b0230d4342873d0392074c3998ba707960e9c6708dee87af0ecc5dd43cb8b02161c2c28deb242a36045d383a7186a160c6f686b9178251d40af8de502760f2c72686df09550f2e024814a874f0d141a783a71bde0ea635c86e6840702c42c385830b0237b45188a2f034230d420282030b4e101c03485851bd648546c085ef00022e9c1d383cb0d720ea46f743cb8b0e16045d385ef186a16146f585831bda15fc284947503b207946f2813b092a37bc36f927316ca39321d3c34f069a148a101c5870b0216146f592151b0217bc2c18ded0d821814a3a8ba71bde379409d83ca834306842d783a683430f5c10185870b0202c42c18ded0342370c2b48a31145e00042d385c10cea548c90082990c863bf21ebc5810162161c2c18ded034215a42b38001078b16d435243a78b0e160405880010b0637b40d085690ace1a9217bc0b117e6210cac88c6e8533113c2238e30840702c42c385830b0237b40d08567266600fc0038001076a53446e18a31145e080c2d382992a5a531ca9142999ac63bf2101c5870b0216146f583d30c0e12aa0d0c1a10b0e16040588a31145e16146f585831bda080c9388045266647645dd83d30b4d080e00081a10f5a161c2c080b10b0637b40c482028343000405885870b0616046f684c7031228c45178dc3074e06842d687250d424c7c266420383fa07020d0c5a705c214ba092c46f10ca217a058c0010b46068405886750ce2049410189ab0a0d080e000857f12b232f2092c001016219d40d0857f197a119c57240b183420a6417b82030b460494000857f0b0202c40058a3b0942138457283cd0fca282c9458bf31a9a0eee143934e85ef0e8c1d0839f0b8902c6a8280b1196e169c2e0842110be11b43a64299840606842d181250002160c2c08a4d1bee292c26b8ae5079a0f5c6db950524d20b8442042038342168c00085830afe16041018a4b05320bdc1eb8467197a0b8493442f78342000417b867515c90bde2c185a30b02080c5268a4b034204946fb950508ea079414c800115ca347426d82e1074e376214cc5a30b02160c1018a4b149a0684000829908e211bc33a95048533168c10182f7000215fc14c867112b21d3214cc5a3040616042c18a4b149a54142c082030b46160c0d083cd05310bde2d185810b06080c0d0874325ae0a6642f882b1b6d080e0d085a3024a) (q (ReplayFast.packedGroup 6 0x61c0fd81eb0222030c0ae478f8c3618849bf475da84e1c243ae47899a321d323aec12105b51d5e86e90f7098a40a23aac6970b811cf601b93b5075d1cee1a48d368e73509c09047338d721b141b0471585863ef2386c20102211b3e81386648d1f1394ad645698c4215a21e9c39f07a6556a33ec47d1949197e07080db0855195e89082c3229d181e2fe909704ae4352302c0770cc917f61318c188b3347b406745858b3216122e2c44516f91666218843d1ffd161690b84491fed09de13b92c28aff1d1c33245698d2a0a7c05482de8ac3168c55e452d89062ca2295c15922a24c12293c64f11d9149606f82de8a4703842ae45218d72141a28ec62129a5146631f81db10be187c934450b813a1982284c5090a162a5403a8a628a1701cc0388b2e8a13314c558806f169d1376362878889b745cc185905a87ab0f5486f44d38e020df21e5c3cb261513366908ab0898f17b49b38428896b091497e805f05b912b628e84b6895708d416f449d8b5e18421c5c58d27c10c9625d814d16590bb628083e0820f12f408341c784fe197416f41078ba65552080c101038e041a167c38b02ae1e3a15dd35709a620bc42542938b3220f428c40958526088c04a8a7105262cf45aa821905d20aec97d8b2485930864797429396aa0a4c5d9835f293e076c30582bb012a23f447f80cd17360b245b5933b17f64d1411c8c852a610b262d18bb105762c942a8809514e202dc1498bb30c16035417294551fa22ed43938729252a52da149c5a3012a0aec066829314e22c945aa80b705920ba47e642c997620aec592809514e207c41499673167a2d5405b884f0ee60b1c5b5926716f20d2c3588651109a21e43a986d50bde1992163c2e501aa040a149c09514e2168c1498bb0857b1224448429389122e6a04acb55012a0a4c9bd82bc857f0c3c86242bd812a2dac14a8b8507022ed415e82c907022ed417682c70d4e2ecc345934f2382099c3a7809505762c9438a888b0f6a0afc15d814d20b60ab410c830b1fae2cf48b98ae106b24a9c2bd82ff0ff216d490042c7858e2ed45aa809505264dec1c08b6b052a2e12163cb5505762c9438394a1167a0254149820104324dec15e8ff516d62de41158267174a329c3dc87b1057f2e6c05e8635057d025610082c71fea02545d986a7012a2ed4345820107222d541678b6b058e0d6459e82e304324314af692c302290b3e04a8bb5058e08049338ff517661a9c3458391167a2d5410c8bb505da0aec19291010b4615f204ac2c704025cc45aa8b3d059e3fd41c8821907020c9404a80770caa428ca6992d2812b5cc41008391064a2cf45aa82191fea0aec0a680df05be0b7419a832d25a647b4a698d190b6a1d343518e49012a39fa192d5ed25864a92167c2c72e622cf45aa8b6b05c6080416782191542088c85142cf858e5cc459e8b5516d60b8c1c082190cc6088c320829f21450b1e10082bb164a23f447f8b79058e2ed45aa934f029a0e041a28b8502f20bcc1b287dd0fbe1f4c3de9425175a16341678327064a07440aa822926562dac078822b167a52845d9836705961d3436086bd267219842f78ccb05fa0bcc899914b056a30dc36742cb8c8a01dc16543678e3e3022167c2c7176a4d3c1a28b7907022e1417982bb164a05e41b287dd0fa650945d6858d0fbe1ef447e88ff0d521ac45d994a1167a0b3c5b58bc90ca24cec38f874c85db0aec59285330aa616745d842c78e0e03bc15d934f16aa0b1c176824929420e1c0a68bb30d4e1a2c82d914706de45cc18590c52bda09d46658d4b1ece447c8e1918f00a2171c1fa950085db2d5459e8219167a2d541638b7905da2dac11583230446424a191cb1525fa1992167c22b06460c940e8873b059d0b1e15e80df0ca20b1c176c65101be0b7c332936324350af69a7834505762c945b582e3167a52842d182bc858f0bb433242bd97665d0c5d842bb83fa0e145da849d1766527c1c88ff506fe2cf45aa834516f22e1417986ef058e2dac15d82e914e2168c9bd8b9b17620a4c31a854f0ea20af215dc385176a12745d981fd293e2cf45aa8391068a3fd45bc837f170a0bcc1638b6b04320aec1498367287e2ebc2c5865105b6347c11190b08953037cac682dd03d619647d7436785760a4c24e8bb306fe2e140fe8ff516f20bcc1c883450fba1f4ca128bad070a2ed4a4f8b3d16aa0b1c5b5865105ba0b6c0f291f317810aee1c28bb5093a2ecc0fe949f167a2d547fa8b7906fe2e1417986ef04320d9c3ef87b505760b2631a8b9a858f1bbc171822b052a0b1c1b3873b0fbe1ef416444a58b5e1a9224ec385176a12745bc81cf06fe2e1224ed2d516aa0e145da868b0d921a9c1ac8b3d04320dfc5c286ef093a0ba41718a7116d6168c9bd8bb105262e6c133854f2cea18d45d2888308f61f649c9930e893b088c86242c78dde0a5416381cd03a20daca4b832881e30a7405480f0858f0a5437782c70f761ee43e987db28a20ca224ac24d049e3d52247cb0d221911c61ad86bb0dcd11b61a88355194111ae66a86931b5511a647c88f70041119e233935b21cd119e21b844921b1109630f842c884758a40f543eb8b72190a1ebc3d71fb63f7c2188fdc87af4a448ee843723b50f5610b8d1523920c2c83842bd857a0d9a1e5d27723e50f1e328874c874f1aec19f4369a63e) (ReplayFast.packedGroup 6 0xe8c15b948324ce0e1449a891106aa056403781730ef221342cb85a312790ade1c2891e84130c7c47c85bb001a496c15b86c90d420ba41049267123e25dc00d85b7037e0dfc151831b8c862c82104c3550d92003492d9307041225dc4a7836100de086479942098e9e0d540fa8533073e0e8ca41820900de24444b08d130f96257c2b6896684131a2c006925b0b76007c1cf83a11c423e247c28f3f04120e4c10c8911037a0dfc18d43938726261c334846108be01aa174c35503ea23e41cf83a1074628dc4d189df01ae520c9338a49260e25bc0ac806f04320ba40b9852b1e6e1dec22f9378856f0adc164d267123e276c0fe949e856f0c7c98382b700de4c441648910856f0adc488896b0593253c0fe8ff4856f003492d8351056e0ba416442b7801a496c2dd801f122e25dc4cf835b1e6606f41bf8f2706020c2c7b440ff825a0adc07f431b86021d8207fc31f03e223e42dd85b70b6203fc4c389a30b0e035c2bb926712ee0c6cb7b848327a221543b882cf11d11dc61d083a302f605e44c987f912f50c6e4d181950b7616dc2d883a1074659641c396fb2df21fe418d89928aef0c7c07f85330aee02e44c14577928e23e44c380d7134607c42dd85b70b62168cb7b84830ea2277403788e881ff065400d800d018e0c7c47c85a301fe4cbc2bb89af12cd15de99781950036003406385330aee26bc4ae4577816e07c42db839d0742120c2bb82e91f963f24a2b8a290c8610ec7ea457787420e8c4b793d110961e149bb93b312a61fe44b140ff8b460c7c05b81950036003406381f10a6623e4933857701fe222c51b88fb14061d44245807118d207344ee40ff946203fc4ec45778b6e18349b440ff920a15dc06b8015073a00341cf808b141a12040388f1301fe3c541f387711e3a1de43058173069e295a445c1f11116035c05b853307420e8c241875127a22774425878526ee4ecc696933b0c1a229403888a992021fe447948a587420e8c4f187f91411222e93385a30b6e277c52d890d0906190c328933b296e17bc52e8753069e564a389c7f9070d0ade0968195056d1c169af93b2856f006c2db82b70722076c1c082a326890ade2db870507021ca415b4705803616dc1d083a307021c841518a0b10424d122bbc39f0746055c0ac89d92906291a18fc31f0b46236218fc31f003616dc00688b1018e15dc151934503b60e443828729070d1c1699d8ccb164115de382884b063e22a41d183a10ff223540bd865103e6164447c88c90a6616ec1ce838111c215dc3a886ed27a211fc9518665118218b430487130d4204cc2774705863e22a445883a307421fe446a817b0f0a14cc43680bd11890c7e299831f111623741c2837f0e0a2382445c533063e07f42db949f0b7e0e9e1bf8ccc863f07f418f8ff511b90c7e93388ad06a60e1447088a503ee1f2a096c5bb001a04b42d188d9074e237418f9267115a222c448838511aa2384350885d116214e434582192201222e1d388dd063e229493388ad06ae0e7c1d1948311a205642d188d90ea6007c1ce800d11524d3453988cc863f22e418f83a711ba1ac42d188d90ea623e446485870b76007c1cf83a1070a256c45488d50a7656941c088bd05e64c9c8e58461239d0c7e47083a711ba168c46c85bb003e00341d083a30e0a1fe41bf88d511fe22a417f86a124b607cc345831f22020c2c8eb47059172073c45e43a78ca2006c00683a70e0a0d7c45693070b7e2174932920d15be07a436e87888e0b0e9c32880150b620e440ed926517fa09121d3c6510b76007c2db835b0d763fd40eb81d903b60774a1483a7268a1d34ad2836f0e0904b64968385137a07f4a4f888b0259287632182b6937b4b5444885bb002a006c2db85b10ca20dfc1518705199a0b741228335268526ae1d08a3714a6296c90c8a28911716ec1ce83a30d4213a2096c12d112207f42dd8015003616dc2d883850ca20dfc1c882a30e0a3334ade82dd048a07840f489bc825b22440fe8385293e04b215bd33b04fa3332096c5bb0d3e006c2db839d001a0e841d180cb0c86222c0968a1f145228944c1853f0d1248fc66782b7238124b600d800d019224b44d58d2d12b61c7c1c08a0b803e005400d85b70b6233341518193048a4d140ed81e903ca0e444dec3352669256e1d083a32a6d24b61ce83a1025a26ac496895b265e260c4d7c21928b526ae951801b0b6e190c1c082a3199a4d140ed839104fa4d4a4acc1db268923fe47f85470aa6293247fc93d0a7224e247ec8fd0ab2154c51e48fd9266152c49e45638ac6224247cc65b11f11cc61df8731274923e61cf83a101d611da47bc39d074623b691a9207098648ea448c1892851223e2aa853d14a5222e1ce83a1025a2862444d3f127624f6a432c53714312116075925e90870d6c35d833f03b23fd2420c60918e51c7638e874c907b08047fa44b799b612da417d5e306f24b62415d3610cc9209e1b0934e82bf05e42a880bd02bd133e8fe9233099e41fa303c1f30a764aea1fcc5f507f117f6070811084db17f413686069047193c5b943d59a2a0f5202ec05d2de9206e33287470dc2186c3fec7250c85171630d861d0e9911362e28b7f089a3f9a3fbc157069e51f23f2c5270cc91f0636b96e08f770e042b4473d8ba61cf23dad08b20520c3483247b1a5e2170431082dc8f3f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14342bb839f02de55ec5198a250b46295c1d0921885c705bc51285a314ae053c1cf83a105c615d4527957b243228ca171c3a107461fe44fd82e30b46295c49f81f302de053c51f8a250a920e7cabd8a3308f64ee2171c93f144a02f4445416f91ba222c2d18a57144a12240a78a3f0a9207e42ca884f0ee602ec163831e829f204c0a782e3029e28940a7816f11ba04b4519848301fe270c48481f5102613ac52785bf14dd0b8e2b58a5682df053c1718a5702de0c7e07f89c285c70754409416f829e16ec2db85b12df2053c48481f7071a0c7c51980d902de25ac171814f121207dc0b7932f12d6204c10c8385029e242400f800d127e052409c901c82df204c0a7890909d6293c2c1973113b60e142348157127e04e40b7456b8ad6007c1ce800d074615bc53944eb8aca256a234c345269d053e409838514ea053c409801f002a006c00685710ad61594471890508d224043a9948b1115053e409801f001a053c2b881490e4e4c520a7c10f00d20d541ce83a309d213ac342814f026650ec0ba4813911600344094829a03640ec18690469027204c92d801b0b6e03fc150800d0c86033c590419783ee065a409c5bb0d420e741d184ef037a13a2403c229194d1fc61d083a311511ebe1cf83a313a6520c515475780d2043a2fbc01b0b6e03fc1508643111608c41d843e784c2092c7a143c7843a42f21d8d5ab15d242f210ec21d1f7e0acc89f421d854e0ab47e7414f829e01e436485bb04371c9c350414f80f21b24118888b0b76007c00d85b7073a00341d186a10d4613ac0a4838305464b740dc8b2080f3238444585bb073a0e7c03c821b04320874185830d029e0ec4409872720da41a483988c10d421b7c84483e70fe24bd21d8c01f001a17dc845414f80f20c2c0a7839d07420e8c83684eb20f2420c843850f097a23120a7c88b00f2007c00683a3029206e41d8814f200a0acc8d843b1801a007c0a481b911160e847fb82b32339053e006801f0292222c03c81b9073a053c7f382b3230d053e1ce83a1111601e410d821d001a007c0a481b9114a053c25d83b10fce20943d79009056646d203cc23111c2434c00f800d078e01e487f830f205217de0de814880f308c43ab839f21c60e7486e85bb10261c9c81486a10dbe43ec46685c70baa17dc03c43c784621d5c1d190f7074243a473c839d21ba16ec00d90f9115a10e43d788c5105255a4274880721fa535496e90ab0db6518468c83c691c308c400d839d07420e8c1848307060a40a486e90e921ee43fc3ab881321f222b421c87af105255a440390fd29aa42ac07f946090271394409425391c2097c129909c91c342f4126911691b3182404748d18d760cf220fc85308761eac20f48cda1c60f9c87d48c98ba6555a462ca3912b650a44488a4103ae168447e48bd821e0054006808a91170e741d08983111622f44629207244210c491748c5912216ec2db85b11326168c29b96f6917b22f40df888a918316ec25d86a5074d22f64c185b7073a0e84452950b177119a61ce83a10cd2482a445c01f073a00341d188c1117a222c460c9830b760e741d088c12e422294a628bb891830e8c1ce88c109d6168c39383a107461c4e3898578914b2eac45291f508823f9a460c01f001a052245ec14909dd22e60a783a6916b167c352488b801a007c0a883a713151d5e00f839d001a0e8c25d93030eae05440de90f89027007c00694fa88f3528403b410f911629fc40980ff135a08c4087801f002a006c2db800d074225fc15082e52b56230432185a30a461ca41c0895b141a11e450189e306422822458c5b72a164922456c3a1074643a428790f6914b10e42298ff6911729fc5008813873e0e74407449987060542087c10f217a08c6006925a821f29fc7af839d073e2b6411883a3042e043c8bc82890622414c4099483140e126440fc313237512661d0919d074646c42dd801f060a45bc1808363114a143c24c91b509ca2812409c0150b6203fc123410f94fe3d7c1ce839f15b208c41d0919d074646c42dd8813103e45bc185905306b2273417988a50a1e46d4272810e903f16ec00f835905fd204e1d191b1073a461c00691bb09860c3418b8a0522de414c6ed84e8846300542d88957265e42f4118826904ca445c8db91792642547c36f916f061a46ea3e5d5b10496348a3b8c5d3043d19a6807843d244516fe299854f0a6e29744ad8a4e8aef0e142b9456d8d1646ea230c7410dc908ce2ed8232874f0e741d18393a65a482c84584c5246d09b63168ac684b709b412d43218a6e204a18fc39f074222d215bc3a10746207a104c1bd09dd04b61cf83a1082d03fe07f812d2e424b4a096c0ff003616dc1bf82a326f503fe09680ff056e0822174c0c716410ade190831f11f219442d182b705d224c449e89110906238cb95893f293e52dc0ed8729063754c49a242e98b6e07f41c2837f0722333450e85be856f00542db85b1049209141d380150b620924122926503b60e44006885d0b76007c17f831f11c64c1c1b0814900de2b7c36f8760841303fc096801b0b6e003410482b711c606fc1bf82a324b60c6c47442c9866a091215bcc3f04130c7c10482e905924c1c1c9846106b60ada230c00d10ba007c1c28149122201bc1a88f271e660c5c3938f7487270e1449f42e984120c7c0fa8533073e) (ReplayFast.packedGroup 6 0x5a6a28ac6250a2916c61f1931c8607152418141a58ea206922c1c5af2e1515f62ab8b5a8aef179c4594571869e4faa166c2cd070a0fac1078213076115ae36f86a08ac72b5c85d42cd859a168c4ca42cd8392085410882cd09ba25d4115856b0ac50b361668563039208541088975045615ae179910a859b0b342b1c37f12f10b361c281c90b7a083c4d0898d0ea21bbc9a783a304ce0d14473899b0d4226140fb81590d5e1a2c06c961b059a093c862455b8b9618da167c98d10aa1374167897481c3038442f4555817624a22a0c5550aa615022aac9370a7224ea2a0c547149513ae37586ed0dde47644f844998c1a022a247c63f0af110e621e803129990e8e10a821107450e9e4cd81cf12f10e8e1ad88d0874322fc03788f4873f096484e42e9841e0064109800b05d10e76039807511450cee2de88b486431bbc2a18413273107260e4831f8422084c906431d841e084c59042ab80de05d20e4c9710392269447582ab13820d3c190831f13520bcc0e78bd9138a1f441c287c9123204e418e42ab85562524107821100290aae0e489a5063e26a41ce82ab04920e7a155c2490392269418f89a906c20e720e4c321063e26a42de8215041e084410984dd137207241a2835b06b227044a486af0676271435086ef0e9e575443b88710e1e25c410c90af0556431219dc97111d6085410884dd137207241ac8949068a056418f89a9003a083c109800b04320e1448c81490272406c80e82a9214d072610a821103920cea1cec2f307410c861ce89c50d162704190835f073e25c2190c32125aa24621d0c215041e0d1c10c90c6873f252410c831f13520854009820f0422002c1ad89a505e64254858825504ae3cc446c90d0873b0c841c28918864323ac0ca8685042a00741078213001604e40a48829064225c480e82a915323e5a190c213042a1a141078829061a25c41539048863f0dfc1c08971041e084c54c83eb164103060c880c085eb0bd41be42cb8bc609fc98042b7801a1a743a08c670dc10a9607081128463175c2e482510bf507fe2e985c7218105be0b78b8b233e10c48c4416fa33646a421c918282d3003437e87011a79043e2a085590a9a382a060c21504261c0c1be407983e6154424480b913b9007e7e5918108aa468a00dc1691ebd00561af860b05150036006801b02de030436485bb003e01e417f835f23890036060839d073e00343048404801b0054006810e81ff192492e401b81820d6c0b7801b0b6e222c11890d301fe0a84941410f811e043a0b7c46901fe030445e810f260e183c1a280c1002a16c411884710f19057e05b82951f71053e24a848e825b1aec1a040c98ea24d5a060c0c1029e28640a785bb003e003435188b88183057c0b7814f0b76007c1ce800d073e0e841d183a7018204b4152869f056e03243fc856313fe27a434491f108620c7c262814b20f903261d380c10b76053c152869f05960adc06481ff0af5032600d839d001a0e849748321295e4dac21880c91fd10ade0a783a7054a0b2c2dd869f018204b40af816f073a0e841d182b70ff215cc4d583210d1210c490742a5818204b40af814f07420e8c15285a3056e1fe41c18574856f27dc23d89e8854b0adc060801b073a00341d092e9054a15bca5780c91ff210c47f442a581820e741d092e9056e04b40af849908f627a415284311fd20e0cb9042a5818204b424c847b02be27a415b83a7029e007c00682a4893304b44ad82b7074e057c0a7801f001a27dc2b582a589320a92190c39d07420e8c8fb921d0986489a060c0c10742485a060c5a301810ade1d3815f029e14cc29e85570596256c4f98383127103061d3814f018214cc275895b059503060af83a1074603043fc89f706420e8c1d087f924aa0adc1d3817702be156c491432182de057c1d183a101821fe41d3814f0b761a7c4ff8689064103060af812d018223ec20987f0818305bc096856b0ea6164c4268879074e155406084132bd61eba060c1f702de1d4c1d3839f07462754a418a430182222c07f834513764d3c1b188d48ad729342098a308aab05bc3ab9224863f0e841d1921f086248b2165c2cb0aaa0c7c4a1455bac0e05ba275c5490a7a29321d3c14f074e29040af838113d90e9e38385f686d7484498b91fb08863fb2190c8f70afa19a40dd83a6863f14cc448888e85970b2c2ad855714810b2e51485591431057e2fb815f07464954b90815f12b6222c11888b0854b0e741d083a323ee4874262907a82bf057c2ce82a503021bc418f812d142e03fc4d880d90e52260c14a836b0fbe1ef41658662863f057c2b7839d07425c843948bb8854b053c51c815f02de264c0968a2d073a0e7c1d0856f1272287cb9080bd17721c943468ff282bf05bc1528a4d1116287c3a9815f070a24e2152c2a502de053c3a9831f064205bc0a785bb003e0e7400683a3070a15d4351815124710d8e24481f9142602ec4278773058d0c8650c898b02be0e14499431f8a6a2192152c14f144628f429e83630b76006c2db85b1074203fc15289bf025a28c420983852dee15d414a915685c711ec190416f85c605bc2d18a57029e28fc5128549073e0e841d1957b146611ec18f8a4f0ff249544fd8a5d0ea25b7c425887129660b8c1d1831f149e495452e8a250b7616dc2d886352df10c7e2d182e3029e)) (q (ReplayFast.packedGroup 6 0x1bc485941898c9e18240014177811634a2060c1f90205000e2de92dd0cc5000600180010b4603020afcf2f288e3d4a0a5d10b21260c3488f413b82723e6a060c0c1142a120c51040c188fa122451740018296229c09d88df039216f410a801d041e0844109800b0002005446d86a1114605243458139028233bc41440018276237c0e488c70c92000c00082150026083c00c85b9042216cc455815f1176030421788af0bf6086485c909308be08ac85b88b709ba0f820afc215042205dc45b84dd0746057c46788db10ea1abcb3641779156072410a8013041e0844005822b05e6442c84a808907cd052e0e4820f04260dfc45788bb052a052c2fd8c0d1155052e18e837f117607f409d88df0006083c10880150722236c1ac81cf0e0104ee46380030276232c66488d708f6230a09dc8c70006007400c85b9001612ec21588c3266611ec46b856f0df6229c4cb814b11a6228c09d8557170e104c394907a82bf085410884dd0746233c45188db0d5e0d54aea4141842a083c09c8137a0b64124186901c81e7052426d406b82ae05641194003826e03cc03585a30392000c4ca89f5127602dc060838103e20b1c5258a590ede05ec2a087851969000e00c806b0016031c0e4813701e6083c10981f90006244c49082e501820e0449b894104da51fa001c1f90392000c0a080b7058e1db43b7877310221e1442793d102be279c4fe89f127ba10440bb855113c905de37b886d034605dc0a1852f0aca27aa0afc0c1070229420a0c97901822642001c1f90b02072406a838d02f614ec0a08979130a227c1c0864913424f443a8947f0dda26dc41b88490526181c30a87970d22000a0a0c1f9039202dc38282c6826f03cc03585a303920e3445388c7113a235c45d81f30b0e036432480c111a605ec29d88af0702237c9e8875128fe1bb44db883710920a4c30386330c621e5c001c6870eae10540a081370bb2000a079c06b0b46072410a801d041e0064109800b018e057c2fd80f3114e235c45781a52d2e0a5446f87251a6a052461b8317208103ce0e4838d042a083c10880d505ca244c4c2899503e205e42c380151336239c3a995cd01e60b3a0afc15f00d6168c0e488a7118e235c45781f302f20a549ed87bf0f7221443ed93c70e5a166a0afc06b0b4607240af8a2f132a24ec14a81f1016e4f6c9d882c682bf0064035800b018e06240e48213125e057c4c241898312070e489801d00160524473813920a506260e48295111202dc2aa406b8b4607241d3837f070a01ac46f89a113fa28d452c8295111202ec513406b86fe0e9c2d1801903920b0400980ed071a085410382110386062451788a1132a27d4324829527b61ee43ed915f05e6275c26e83a3148a240c0358a5483130e141bf81fd0392085410782110c56279c4bc84f513de13744e481890d261ac44fc801512a208ac10c90928313084410a84dd1392163437684eb13e227ac0c481eb11e205541a483c089eb0dfc1c2862b13ce16f400e80190b7213d442c86930dd61bb44f8842b2716548c2b3920290b31abc35989f907462722349c1c90c921d442c0838d0f2e2124692462b83f21bbc3158985272a2852315c6ef0ea216040e4838d042a083c10886490c561efc42c93db052a1a4c4c684dd12ea0dac28a801512891a4e2de85b90b661abc35996f9074625d2315c7511369070e0e488c711ae22bc45d87510dde0a549ed87bf0f7221443ed93c70386166a1d3c5a30392083c10881fd06fe0e142fd8391002a0d141ac836b05ca235c45188db2bba22da1b5c9a1074e25d219dc28d0026002c045431d8b7200642158d3100160e141f5833b063a26044d0836b0b3f167c999436b86d6167c349898880cb019483a44a78d36129c27442a1815e18ac15048dd84524bfc2f1802c91b303a401048d58a72323a149c17b03e60a4a468c61f0bc20ff41db8005000e0f7c216817d0b4e49e2466c2830449231626f86750dbe1a8a460c4df2991046608c849e917f16cc30848bda2523d241f991248f4b1d1c37142338f4a08ca3d8c629063117962f28c1c801b00343d8479f801a1e7a3aac00d0ea922e6006942c86cf00341b341a1801a06822d3c00d0b4d05f6006817c86d300341b4416b801a05aa45ac00d183522ce0068cae9163003495f4187801a061a456c00d17fd22a60068c0091230034644488f801a34f2445c00d2a0921ee00690e090ef0034a544871801a4bc2432c00d28d1215600693fe9027003499c47f1801a4c7a3efc00d21311f4600692f28f93003443d478b801a4b3a2e0c00d24a50576006815c86cb003492b4327801a493a010c00d00410c6600685c0833705e409c81ef0d62055c17983270faa1f443c587c90fb6066c18c82ad06c91ef63de82a727951ef685482a91f551ebe00692730c520682385c70b0b490afe15f90b08f1b450c12891068ee3083c1088b6c8eaf08541078211062e5712387c215041e084481990188e03275c45b848313a11bc61a3835111dd0ea630483a88d6b1d0c332449584961252344c58d197919a637b8a688b072bdc577451585ce325a08bc1170a290c0e0fb830285eb1ad42c1418b83160bd231bc0370ee10bb62f482ec8957194425545fbaaca07222fbc0a51a31012e02583b88bcf000477345bf801a0b040e493308b770d2c4b945b78ea2) (ReplayFast.packedGroup 6 0x233473c431d800a5082163c0151dee1b2c16342b5802a3bdc36582b5058f0c3478142b59d2239e2149c7f3104a1302013c027006a00ac70840279ca2009c70b41c38b1a163c0ccc5e107c1052670f83e91d7d00ee01d8148830b23347484177865a0d820a0d2c91d9d03de71e8e7905663a7a063c84f0ee6030200ac5890b1605040638dd91a1214cc2c6858f002a03dcaa5818527b2089c92d831d000e30b4214819902ed06162c5858d01ee552c00a85890282031c6ec8d090b1e070c9608ea5073a0ad474d850f1d2d03de00a87450a6603dc39582c703ba078caae818481ef00542c48141018e163c6e18d090b1a375429980f7063a0a4c3fa80111cf2086464f87fb1b4a0f6c1df8ece852714cc07b831d002a16242c58141018e376468482930387070c19595630fda39f41588e6486573a9415c839c852714cc07b831d0b12162c0a080c71bb2163c960839d0526143c75481b90616396a149cea703720c2c72b41c39c8a38ac71c82af0a1e38b207bc0150b12162c0a080c71bb234242c78c2d01ee4f64113925b0332001c00484290fea05de71a850f1c7103de2c480c702820054684858b0b1e03dc19d817681ef031c0a08589185a03dc00a8d0909be1fd45708199038638aa0ccc1990525070e7178e2682ef16242c58141018e3764616817b1a1200542c68dd503ba3a941ce82b907222e7c1a28fba802b0504063853302ee070c1d3831d070600542da87fc802b1624510832b002a35f21c1c74503c60e0ca98837c86571d140f38749067e0d0c11488dd005a204c2b540158b1234246c9858b1bb216346ea86b302b650fc17987dd1cce1f4c10c92dd0656327c1148014874f05dc39282c6873b39bc2878e7482ef14cc0bb82c7063a070c0c2431d83ba078caae41c38282031c2c4858b0b1e551c6ec858d2a960f020c2ce791cd63c0a0bbc5890282031c5cf85890282031c0bb8385185905de2c681410b12031c6ea81590b163764684817b02ee0ba4b19417783d216240ee80b3016e044457e40c78282070c16380c70b160c740bb8185185605640f481dd070236440bc8ee909062bec9a78111068a02ccb19436b86b250e20c2c141038605dc163853b17c61d2c0f481dd07221994331838119960dac088851d03090dae5f18a87019a120c4058e36863b556459141c385d20e140a0858b03860e9c0f481e703ba078c64c839d063a0daa1cec35f07390f0676d850f1ddd0e9e0a085890ea61d2c0ee858b0b1e0e9c1c88359070a375c13686af03ee0f9c42695cd0cca0f04306858287cf21e42dd95d51afd0f063a581e903ba199408985ef24dd0e9e1d381410b160e141b543a78b160504124838503860c76111831c87432c0429c8afa873b52446f1436b994614e464e433baac64b04590431d843239e2174c1dd26d90b1e0a085890b160a9c6f08dd90a8e30b2153c233186214e461542938936398a136cba30a722e72119c53b0aa63772107cead040f0c2c73c41c39a0e14e468640f78282162c07b81c30a9a2a7a0e1cc2b0a6a309a0bbc1410b12162c2c78dc11b8614ec612414182ee163c2c58141084e3b6a0c4d5a30c85061674f8e8d054e39e20a0c14102ef10cc77441418282187c76d414b800a54320a0c1410296112c21f8ed282973b8c2198eea8283162c2c792c11dfe115c71e40f78b12162c07b8c3b185a14f462240f78b12162c404857d1b99031e9708df881271d449e0408d800e4b1a045c03927f900769cb96b7048500660da809280170a0c96d40038dbe3c92000c141011600043278003042a0074009820f0032002c331808902ee081c046814b115625a407b818903864314063868b070a25b20a5c14b042a007410785b90016093c86290b1061e40740c2814882ef022c2fd41418002193c023808b0e7e05040bb839d074105de455895500e223920a0c08b000617ec046408b8002083c108808b0c160b3c19d40f388ae4632045c177063a0b1c0008013041e084400582cf01160a342f782e90d6208cc07988a311ea26cc2d1890281e700041678003003a002c079807104da05240a0892484db0dfc1c289e1039e28420a0c1c902820b944be40f38526000c0e48215003a083c109800b01e609b40a488a7027220a4161870e84db0dfc1c2826c8467000c0e48215003a083c109800b0ec202340a48385046606e41728d350d16237a174c00b0026022c00181c9042a0074107890711b60ba450742938026002c14941778002004c0058359059e05da18ec0030002072410a801d0026083c00588b711de0b3c04589cb05d301c43b0808d02920b9411942cf8c9e4ea2163c01300160d14149cd29093254fa0cdc31720b903ce1a28359116e228c07988df07020e1445788bb0336229a079c003042a0074107800b039e1a2c45d90c506fe03ca136c8df039e22ea119c38506fe0daa103c215041e07c68b691af061a42ea0e1c215041e06967d18fc5061a3f5a0a5c215041e08440a54189a3760c3418b9049029206e47e280f722d9023610a820f02bd000e0468003031217ea001c0010c9e000a046c5bd011a062496e86a1070a0ba40e141898002193c5fe408d8002193c001808d11560004327801300160e8c4a6808911ca0d2433281890dbe25540388f54811b0004009820f0422002c3b88189117e02341d186df029e))) (q (q (ReplayFast.packedGroup 6 0x1142ab840f02911ee63bb866486bb0d7408a4479870e53f43ad837c86bb0d7423c866086bb51bc9a98227051a0a443dc871f06ba1a023dcc28d29fa1ebc12347b5853a001c92d47b1851e09c43d846e386be1b8a3d8c29129fe0a3a3d7c35905211e8600a83de8e9b13cc29483930e991e7e00295c300c51e5e031823e8f274d4c14694e11eed0d7638f835c8f1709c41d2435d866a0d7403b81dc8f13190438f87878cb207723b8c74106e60cfa1f3c05f0489028e06f958d04024a9444c83e7000a06ac05146f1801e1bc23b4d0d7218e0c3c8104765871e0cca160cae12541072616081c903ba0b7c32c85eb048901e606b80788ec709c4122475b8c3a1bf637e83188de3001437846c187161b0418c4757a4e24b7427945898f6a162486790fe8e9b30846d88daf1c3636b212bc6510582072412b474b9eee2bc2028cfb71e323f9c028900a8e93169c69346c3808648a235fd14f05523f821eec4b107b9196636186bf0631195616081c90cb219540d0959a8c4f189c0ee416d82da572a3a2c6db03b915a62b482da843b188418c418d843a3eb415490aa81f303e407d818c8e7b0b040e482a306ca1cf239fc375015a1a5239ec37503851c7638f81dc8e1f1e3c321470b9ea2458c884805122a51bce32186f306311b8e44886e28e0b02f405d8a848e03402c3c38fe6884710e4211864285db0bb420540a381464e1a164c5eb05911bfe19583390df710e418c4187848a061c0ae81c28de3004445a46ed808a19448f680cb2b16033a36bcd6509211b2e30683af079517562ea85c684af224412b46b3808a032a349c3310b651a461d383188b5f16bc0b545c78b8e5602343d27d28c1014602885d704de00ac2e387a10bf20b948d2468184e2091a319c3bf0195136e44886e6857f136c15f4481890218ca33dc71f07051926188831521fd18ae3a386628b6346ec85e830d22dd1206240862b19e512062d884811a2118ceb508abc89b70c5c26d46319546465a315c48319f5181e94b870a885f16a4309849f0a1a10ba2fdc6b92e11179615c861505ed1776a3085d98442198a2e2d17921a6092c89045bda1de48cc18691d08b7733748d345638eb6158a2dcd3a101661ef485d82ad227916ce19582fe8b1f1bdc0c9458d82d207722c5d0bd20a60c2c8b745898f6a0c5c2bec30b23a915be89690f9049646d22b5d2a30095155e1f181150f8a3ddc0f69081072f0e5ca3745559f92460c21b91808a8f2a245b98ad08a83400455791a30862463229ecacf101d14ee305933a87f31d4c0fc807307f1108621086ff104211da031c06300be070a287c12f0d02546a27ac861006e1fbca4944eb8ea6589c93587f6898b1944100934f01be4cac26281c3078256f433085ad04e2137e38f8642898b4dec9a7865106ea02b420e869505464cec36e8cea86670cd4199841d098302b40e144b78d76440a070c843073a0cac3d840658e8e17a407083dc802b0054032408b802a022a258c0150bc912a600a88d0893700543d74499802a339a21fc0150f8110e600a85c48857005425b4423802a1c7220ec0150f11105600a879e87d3005421140f1802a03c21f3c0150951063e00a818e87870054aa643c1802a338a1dfc0150dad0ebe00a8cda874f005465e43a5802a34ba1cec0151a8d0e5e00a8f78870700542ee433b802a4a6a195c0150cf504a600a812885d3005442a42e3802a1e4a163c01526690ad600a8880854f00543ef4271802a4bfa135c015112d097600a92cc84af00543c5420f802a49ca103c01524f107ae00a92b083d30054930411f802a047a0eec0150e99070e00a81ea830b0d14138826b15c505266468c8b18ca324464082e3191d050600a806507b903de00a86250f5d0266a3b82a68097016c13f9390804f51ac6e28aff0906377a00aceb7002a009c1cb8e82804f3a7c00a804b1a96095475b8015030a397c01381dd0b1a162c7818ead1d7e173caa5838319963bea025ceb7002a57b470f402d83ce06f418e401583ba3ab40168e5f0246005477b81bd0096387c73c8eb72b5a0c7495084bb09c638f475f80990386079c7678e830292093c07b404b83ba005477b802d1d5a397c09181bd007500b60138f03062e39e2013c1411cf23adc00a8ef70e4e083c0018efb1c9600b433b833b0096081c3658e712bda3c9435280270d9212ec12e8e171c26171c12b81e884bb3bec12e839c841f0774756404b8282005477b872703ba0f8c10784e100961a9433b8e66841f050400a8ef70e4e3adc0ee8ead1cf23afc00195ed058e3bea0a0c20f1df6050419d82b51d7e0b1e1fa8e1e856b0ad475f414182820cec75f4141841e3bec1d282b507c63b1c0a042b5841e00b477d8251058e085c10380151dee39c477784c501ef03dc39e420f802a3bdc3938eb703ba000c7564207802a3bdc3658e5e83d3501c1d741e784fa541a0f1c7690871077617481e903ce07740f18c99056a0bc410795ed056a081c1958223056a005477b8e711df6092419d8e1f073b0e742e38ebe873b3afc1c1ce4b07ea54f425888848677005420e8ef68657081c77d830f1c46088c12482751d0e3a8c1138e470656352c764432b81ea01442e383f50ec61d9421e83c2840f332c10342c7802a3bdc39385890b1606fc2bc42b59cbe0ba416382b527b239a215ac2b5058e) (ReplayFast.packedGroup 6 0xe440ed93450c16006417286be81670b4c02880b303121cfc1c783c1015204f434a40b383120b4c31080510cba028c000839103b2076c93285e306320cac0598659067d02ce0c4839100a2028c00082d303b649942f18621063202cc09e837c8167014493285e30452168c00c82d3014600042f7860d0c16499c0e3827901661ef43d98479134e0acc7f783ed1e3111e65358af515aa224c579418985a64f3409ec3812a6102ce32e82c501d6508c29787c680330b4c028865d014600040c480b3027a47b423986b3003211e42929587080d1496300865d0a4a076c1c887bf241a47cc36583350df51496300865d001a1b2c93244798c224c841c185f72419006600c83911fea1e2c3cf8cc2827b028c401813c811700e4963808a827b0b4c05180cd070a190c2da8051027a180430480b325860b4c051865d0002204c0668d3306fe0c04292413d8166028c09e82d324e20144961865d00020244407882b100656841c88ff50dbe1b742c685ae8167028c1698051031256742ce80b30cba0004306860b0c0649c4385880308f211cc162880f0da209f42b4920d05361d6c1bf8381063212141d7874c8da349c4059839125aa076c9a2800d0bee0ebc1d3874c88f30b4ca3180510146197430681892b3a167423c82830f4211bc36847a188f20e3c02886030c1a028c16981890cba00043e6885f03c207943d087fd02fb0c640be83af0a0d1ff602882d30146197423c83590506182c32094f11a6616cc2c441898c3e06223e6c1412b9254e23dfc73f0c4217dc00a831903920e2c96246d18b061efa343c41d000e003c00b8cc311710df61518ccd0bc6337a169c7cd044649243e692c306fa1a1c3fe83b10146014405285f704ba0b4c16a86d08ffb1f34051805106fa1a1c1c8801983b600042ff8651268a49940708019000a330a343c37d00a21f3496184790dba1a1c1d847f5954e01c4649408b907e022a3c5c25d0bee0b6a39dc36f05fa16d4a694479a5aa11e2172c0a321ca0b943c583550e751f36028860b06f91e2e3c58b7088f3028c06640ad815a0a8a051c47901464b4a23cc47901461f3401e818d014605fc3f6c2010e951f3623c80a3044649221bec0770cc50b7e3218ae10b6a187475d418784c2095484f40a380a211e49a7837d030e037c3f6838105be1f3441e87f505a60b2c05147f5a6fe17dc12e4187ad4a037c0fd80c3035603140c3949c8fdb0df49a7805108f24b0ca3782c1070e0b7c36f883d198656341b7858885bf01dc8f680df00ee0d8416f937f066a1072343c0a52e6e107226fc07d27390df69a780510fda19741be86dd09be09721bec0510fda19749a7847925860df40dc8361070a12143218439066216221bec0510fda1974a31934f08f20d843ed8a990cf618040f583870e3e1a1a0f5c75b03d60cc41be47f385c65bd23f6c7dd08f21f7e96183b08fbb5cdc33141878bc6018c0c347dbabde07b233dcceb0c2219ec3214479a69e11e43ed805088f33b5c23c411f8212047c193447988f201449a787db850e045223cd4a100ee01449a78359050611e41c2837f09321496242858888f34d3ca50807706b211e424c838700a20a0c29287250b1114969a794a100ee014413e852529860a0cad54479870201449a78287294201dc13e852506b21f6ca3181ed15c22a642d984788fb70e04028934f294201dc13e852506b20a0c1d887d395c216cc97694f10b111f0681283d50ec2215cad947bfad6a456a3d8c7470dc91bf62f08d1c83d707740f586fc8d0f190432c82068a5f1d6c1c54529a3be47941f98f7089bf10e426f405180a214a434380910a5e014401c85290d0e5bd408595b905c514be02885290d0e574c9a9852f0f7e5a5c11086608e97518439f80db038514be3438051250a14a49a995d30a5d1a1e3d880510e961a1a385c0390e151b8644886e08d0f014434393f524911a1e3d8852900a24d4c3df868703191efe9fa80508f7b436c87747b1a94218123c9c0c307d622c2340c05b0d011e2e1a58b608aaf18a42ab474b807214a4385d5c324fa271c41f82e28dc71c0caf242a9a2b60aa47ff45af89321622045c0392b86022a294c6670c0a1ee439286ce819f0efc0674485874e1a82028c0510ccd052632581a1204d01463dc8641029201441c280cd26a6088c1c0829f0319102e54b834914c10bb60e18247866e0772028c14900024d4c17687b90e4a1c7c32086e300ee077432c824700a21ec2123c20b076e0a34002868080a3052400087b90c821c7c39286e300ee0774176824724b609d4002840b02921ee41c280cd07024d4c320829f1eee1c2c1548050881712c41ef86bd1025091e0a480010f72190438f87250dc601dc0ee8659070a1ca41769353051a1e4ca708271048e204c18e83af09e205249a983930e960b946a142ed829200049a987b90e4a1c7c32086e300ee077432c87b1029200043dc86410e4a1b8c03b83810e3e07749a983850e520b3c1c78485051a352c92d8005000e002422d82ed2a5a070c0c98529075e204c2f4840a890b19040ee865904e21e2c4098247075e003c008952d0909155e1bb829e82930524333452fa8c206320a4c149070a1ee21aec35907490526333811506ba4b0c3dc87290e3e0e0454c8ae1295e080415294f526a607b42d7866502260074297887715be)) (q (ReplayFast.packedGroup 6 0x325213bc3a70d3d091e59c8ca1193e102464d422dab724e1a104c01922f107fe2bc82090ae505962338b58814719445b1402381ba013c3dc804f0046028c0b283ff2af653d41f180dd00ca0064077872926a619945b1835d033b0f248d341658046028c03e87db01ba04240858247038606740b28527080906760278023048e193ca7a865100ca2d8c32580a307c6190c032846901ba013c00c872902de0d84886917b216606748ba40a38fb6042c03287f28047008c04182470ca201945b18747014504d6032882681470374032882702fe0d0c386821510ee0be40b54023848e55d4328806516c6193c06e801901de208c50d95d317522dec54482210e1216e417a813d072a07fc3868201171a3504645832510ee0ba4116802301460eb43f38219026a3e8c04b90a2848f199406ec0dd009e1974059824683e322442c640dd809e09dc176826729ea4d3c100865d00ca006407783c10226486c06e939105be06fc05994fd0cf612141b0820707c61b1419881f107c20f241ae4325a2264444192910685bf013c13b82ed0782486ca3181ed269e19741f594fd070e07ac16f43c18402013c01c810907b2030c0d580b30c860fac0e182070b6a0f021ecc201269e019401c804f0166033c103833706c10f268ce843323690f1e44a8f5686bb0f248d342ed84ee013c32e80650e3e08041c283831532067e0b3819e84ef09dc176812885eb00647e490b5055a44da051d04f1f364134051903885db54c402742a9880220aa13bc04f0c824b4c38696cf0251013e0278666838f14d4623419d806e175c12885c6814710dc192404f80ca028c96182ed0c124a8c02786630c9e5cdc5b982a8809f013c03280a325860064861957b0146067405387090cc5067602792a300ca028c961801901de198cb9b90b72172428c2b18435064a0fb41f28f2f297e09da0b8c9a721dd013e051804f014e198c3278708809f0bb430480a324e205c40ce85232b224a8c0328bcd009e0064077854108bd05c617692a3033a148c0b886092a72001460b85ff07b256440e3804f00ca028c96180190cc6192c5df8f6505ea0fcc1dc827682e31824a9c800f044205c20cec04f038e10c40ce82ed0c12019405192c305510676abd80a3003215aca5f9145232e463488e866307ca0d740ce91a2838f013c00c91ac809f0bb495180a300ca03bc1e3804f038d0abe7a883f322a5013e934804e838f4a8c0e380a3014e11e20e3c3c705da4a8c051806501de148c248804f8c1254e4007804f000a305c2ff83d92b222f3415792c30032198c2ee8f4f0836192c5df910705ea093c1dc81c7226d124617686092a72003c95180a308f3019496185dd0ac50f1e15783c705da182403280a32586198c951973705510f1eabd806501464b0c00c80ef007215aca5f866325465cdc31891070836158c13b83e5078e067489d445fa31a3d9488e85d3049e42b2192c45f0922201458c42ed85da0c943008065014610c49bd801c886310c4176444bab160072218c0a3014a2b14331441b8032158c2258435228244ec0df93748793445c8c983c723390f061b283c885db0f0417643c982ba0aca1e3c3c908be1b5a1e0c0a326561f721ddc201272d0d7621883278c32027c22f841b07910c96051806525860ec403280a319d64a8c97642ed80ca1f7c0514277803209da0b8c2130bfe18240b883d90d721632172cc77193e2ce42758ca0848f09749a740f181e2155c1ba82ec81e30a7c0788629048d0b4e5a38355197d0b0668d894a84ef09dc8c642b38bbe1b1a11cccdf053d05c614f829d0b5a05c20e3c3f30ecd0636084810b2af6148ca6b879326e906268db83f1230d059e32085c10f0d02ce38f8cd280cb52840c4822702ce02cc9bd806505220a340f686b504e2071a032c2390312183493881670f8a07b49a780b300320e5c15986430b6a187430f843900ca203c1ac92dd031a06fc0dc816f0eae2cb46cf42b3847219740c4860d24e2059c9a7860301de092400c87250e522bac100835907020e1456782c1064a12643e042a98f8a07b41cb8a1b1806158c00c92690cc60f743258631101e48042a08d9d08be44ec8d182af217109de00c8aa882cf06241dd934f010e199c93881090216020403d801906b2199430d864f0a8e059c321418d95c23aec1c341678c9e53d432695b9038649c400c87250e520e14192816f15c22a6440a8d9f031a059a11cc0b3076106260c48114838f08041ae4189a7ea06220c6c7291026128c2784189816604a209ec555089210c47e5412980320f1a08fc019227e46e41588fce821b44d48be82b11f8d02ce059810d28c64cac90d94630472037c28e80a50c42084c1248019010e020413b827f02160c9c08f927125321cf409494ab29ae53745449193236e42f4485918702de1752086c0b3027a4a9408687ec827b02cc9a7862104f64cacb67870c806b00d480e40b381661944995934f04fa1982059d34f06b202ccb9b94c3044e0dfc1c082c10fa502ce9a782010146198408b95f10219028e9a780519996492200cc05101460064059954f0319028e05180b30032088c0c640a381660144051801919960632051c0b300a2006405182790319028e02882d30722076c0ec92a90c1a02cc00c865d0146000409e83410cb21ecc154861f10be273a09ec0510166) (q (ReplayFast.packedGroup 6 0x4a9c2de407b80f603740628359004600744a2811503da1f1433386b502d6199406d86970c9e0e5c81383dd18a6286c7bb40c581ba0d64011801d165e01ec06e80c5178604e463181150f8a15fc1a1810918c23c94332868b253a027482d410986b60372062c0dd00f60d6400e802318c6007401181fb054a315c4a2932b022a1f1433386b50afe044c062946329ea0d0c43b8c5505e2062c0978c512a46317419087e325650376100807b022a0374113828c81bb045400e8023128a0d84332864d01ba05244c740dd822a00740118c5324e214f203dc20100f6199c1ad80d106b2036e1a2801d00462cbc6308c55070a1ca45e194af0272317c3a985512c0903463dc8666811f247417d4087969e33f466b972b19f502064488c4a80f703740688667011e01eca7a808724e2008c332864b013a208c2a38cfd19e633c40b78d8b20061ca4011868b19fd01ee3338087010201ec2919375070a53f40c640d1811e021c14081110bfa036c333801d0046286ca968665013a208c2a38cf1009e2fe42aa813d224e172406885f881bb528404740d1a7ae18da047c361004600745978c4f02ae01a41a2808f01a21994629805d24e202742a340d1803a008c06886650c9e315a047c6b5004600745978c4f02ae01a41a295750bfa0b8c62b836101a21994629808f07ba027401f8a8881a3008c00e8945253e199462f864d02923164a3e8779109a0c0c62a4059901e33f4679805919e9033e67e8cf119f65b8c67f40c38ca22c52041c14f092a098412f8f4480fb08443a0865904d501961b982fc807b018c1214039864645e200ec5a3049200e408a80652586008c04e86510c9a00f41ca938d003a0342032c249007a0e5401c81150cca4b0c0c3403d8b4600f202cc68d200500f602c8249007a00e408a80650ca2193400e807d007a0e5402c8039022a1f14032865d0bde193c011809d0c9a192c3a1874703da0d041a1820107020e141a282152e02137c1df831905f2008402292010a8214c46858d0919d22f8ca028d0680fb092401c83c880cb1994331860102ce0e1454c40398b460924032810b00725bd43ed82e28073092402c8083250a0194328973716c6008c04e87470212042c01c8707007a0f8c03e80dd03d2030c32e94bf0b7644fc8dc9187217a185c223889a8187016401e866704b6033c1978725057e3e3480e82512061020e1ca82490106092402c83950cca0aa4abd86632a9e00f4011860102ce08444c28995130211ec2dd406580b24d3caf68381049200f41ca8065098a2ea40bf80830e8e2d8c1a18301093a2db2041c6650cf6198a032c08302fe4b4c38680650e8e192c3268b63068608540f5887680cb008c3328663297e18040b386410e52197c452898080b3168c02c80c300ca193c011809d0ca21934124811507764b0c06840598b46092401e80650e8e030c10081df2dea1fcc02c81ab06e20e1a0efc03d00ca4d3c10080c304922dec5d495d30e8e19445b192850c9e008c04e817f2aea0d0c17481df000643c485d9051062e46ba0efc065018609243288b63250a193c01181f08187019401e81df0ca20454b9b87c50c9a1d1c12482010776137c1a182150fe2346c17c80c3070d077e03e80650ca209245b18023013a1d0c3a3803d269e080419b81092e6e03741c38d1b1296077c4cc40dd859a037219bc065007a020c03e865104922d8c326864b0e8e05fc386834301b6085401081eb85f20c620c3d32104a5019633283950492019467586430cc5030e06180c500410196332824900ca045496187c503da17bc1ca803d0046180419b934f0402099c90d86632a6202cc1a29351077e1214a9683eb03ba07ac3548331070e06fc0dc94af27163cac0c38d0b1a122d446868d070a7255ca0c3c16f0ec20f542228186866f18043e2811503da0e5c12492c3008a094c9c8844b0b3109be0c38f4b04963cea129c7cb15b90196332806500961c3c33140658cc60924332839500ca33ac32140658cc6199401e954f04a61714041807d040209bc01e83950cca008c2d184012a9e1214100957b010601f4300932b297e05fcaba870d0e96036c12985c507d6190ca96802103d610e41c383310b1206f40a288a50ade0194684426f82120fac321841508720cdc067426384de098c79c43c9822a4b0c56f840d081e1bb45e643c186e60f0a1cac83d00790df612985c483e343c459440d1a1e2034201ec249104e092401181f106fa182401e820100ba168c87885ba86fb09240f8835d84462db2191cf7104c2434a0f8c21106464dec32892a30f1e4d4c0f8837c84b7092401e825a80bb17f4abd805d05490c9630486ce85eb1bdc0ee424d8cee1fc2116c265049a3d220b2c27104810196b6b96248047008c032822282bb059c12040dd818603140ae8021038604ac1a1404f88ce05947d34023804608b402783eb0e4a0374acd8664845b008c027822d0c82037439286e0845b013c06e822c85bf1d449a4422da63205aa0c2c1851ee5008e94f8022826b00141168062804704d401180dd05be04542bf81ed0f8a1bb4022839705ea0d0c10a820102d6070c17c887685eb0194583866485db188409442df80460374207802304020a9406e804f0c5a019400c84c515a2199408a864d29ea4e5c56f8c8b05be1ca40b742df9916324459b8c932d3a) (ReplayFast.packedGroup 6 0x2ccc59f8333168e1a741c28b1b016e03341da8700866729840fc848b0ea2166c426883527460ef47bb9271076e2ce4002854f01760fba193d2e52bae0d2418f826702db11c4373840b0d7201c40b683111e710c869a782ed04460c9c2848f391ebe0c44182807d06410c9e1768087a69e021a190c20f074e3ca47b583730b85021e36c8001064217fc043801904461a943398677040e162c191c80324910c8600086990fe21a640008223041e17fc447849b0c3a0ec2133c349073a1a7463c838504ce2f1a18fc47118f90bb617682ee85f3088c7b9932115950bb617682f9063e0bf600e82fc863f007413a8019044a0bc45a2867b15050be6176801d05f20bf61a88353044a2e540398a7685f30bb413a801d044a0bc459b8a61168a2d0c2458a1310961e1417b82d30e560e1437b8b1b168202dc9d942f7803215b2178c3550fe908967ca8313062a3ce41128f2884eb09d41a8835316b90ace1598c9285db0bb4177cf71003a082428442ed84461ec423082e90032207c85e42eb966e0d2463a416d869201c463f8c7d18f6122c3a8815902d90ba61ce82e585ca0d441a38b4a85cb2cbc1a48c4e85c70e7c79c42cd8a123dc2165c88b08dd071e087854b038d0b1e3a8866c857f20c486e413f828604fc59141eb865e0dc40e141ab836a06ac0e1419d833a07aa15ad1b9230e111c8d342b386aa2cda156c26b084d0aa6a4a85b509590a96351812b8cee162a093c12b024e070a119d10f09d103ce1198fc901e64622119c23308a2114c7ea4233a37e11547e8401f8466007a13acc6106aa2cba137c35522f109ae3118626826f04dc860418f831e56f41634267829a2a0212fc12314f107a635d81e884b71c6c1c14257a17a2a3c8c34137a0ae0c5c8e140c5818a04da106c20d0541094612b825b04a23f5212dc44f086a3f2a12bcfcd2336110c8d64251886e468a119c23327c63f52119c43b08863f22106d4650241080625e923683f746ec8c384c92369068636d8439034107c668b8ab70906343a0f4c35b12c9075603e8664833f190412b41498c9a05220c6c48b07f105fe2a8823282df1594253413d8032142a051c64b0a31027618f87d081370064177408d80320baa032c67f00c9022e32984208113083404d40798b96107a02dc2b905ed015e1cc8794807f0064574400d803a0234ac3800d01164a1400e809107c6023405183ff007e022402b93f300b64994a9694610b46007403c812903d2027433240a3801a15fc045801d0122199421c864d027a028a03ec019013901e603e801900f104f62bf801d0002537c0b587552631028e2d1801d011a0034332864f0e1201dc09e86510442028c942812900fb31546848ab30a5a340203cc5b902fe012c5a982ad0f19012e2328c9e801b00740469587001a0d1400e809108021804304808b0cba17bc94285a300f2012c0ea836080970074046808b012210049428403001a01e4a9685a30cba04f40b786430c4210e40c6804b003201f20c6c6f1059248320b7c019003a0234a9680910806180432e92850002059c165807d8b0a2dbc0b7846518bd01e630086090cba0074000846f2596187c0ed819f0c85003600e808d2b0e0074048840101160e440ed92cb03fa168c20186010c1217bc942808d00d20004a9680b3040e01e403e85b50c420034025818c83db0064672418d82520df462a407d80d201f432c818c80f30f5c09e804f0032097c6308a9518be315c5e1875300f1075600e8001019e485432182ed03a907ae8c9913f234e4674193911683d33f3c8d38437233905fe85b909302fe42e20efc579245d04f609e8555233610f47e641d59a1634245598d051a0207e4241851281db03b40e14197a16a463415c8fc88117007404586672a9e04bc201860907c6065c3318077022642f47e79187237244fc2e9957925124a3a0cbc01d254602342ec418d86fa0b920c5cdcd1b7a120c57c4187a16e42e484990bb02ff0c9c8514179a09642d4185916a82df43741259124829f0c5c8dd413589de13cc2b384b8825f00740484115aa823e4a089c1131faa4dcc7e641138226460c22a91ac8227113c224918c8223097c7af410b801e090a084d52710d649fa07fc44d201248bc224920681bf16d431482b303b903761b2850681b709bc7b09119049e42fa00ec01d269d036640985c1071501ee305866500f6199a043c2b50ea901ee39287a480b32d3c02c8cfa80bb1fc40ee405999fa134466b40238d82077200ec01d04020164011827b04ea09f43d793c903da15dc332405980b604d2011c201003a084401182c926f6194406f935306661a1a011d39727221ad4138401d804601ec00e82870c1a182c301805d2e6208041528087295e07546a48115159e49c439496e92582198c04e8058810f08043068603159e0a943058023143643c44078086819f059c331405d8b460172062c133057d017603d801d0c1618343018287068a080456782670046286c878880f019d007603d932b068a00740118c4d165e0e3402e80dd018a036c1c2926907022f0c62b8c5103de04e40bc858701b250440ac8c0718b50376011801d165e17bc1a28c63018a318434586d310fa21443eb801d0046065c62a40c586b601761118023003a3134627836104021b7c30485ff00ba168c6298c5718be03fc23f8c5b0bf6))))) (q (q (q (ReplayFast.packedGroup 6 0x13ca0a3cf9509863e3a047d4ef09320b5c047414586b20e941464015828a051c00a42b384d22f32063c0c70b250ac61858f528537304c14cd1b1097a461a13ad38924ee5382134d36700ce027460a82d8847f42fc8de82691ec1017e5e6823f162a017c23b40e581ca2362135c47501ca1092133c0072995096e28f8682840348bc91984c923f906de4768201099206da100c20124150966624853f1889040605c8100849b1d043a38022836f12fc90241af835e18ca0d6c1b7035a10fa0e1c24d0c71050612082710df2090411f879704e2003c008858e8043003c34a4015802a070c0a080e50041089605484c08413048c1e141d38dc60a843fc40e9a5d61c1426640b181620f7c00780e9084a217a00dd2a90036099a0b8c85f059603a41ef40cb97da29f42418be4817702ec5e580b71539006e00d860b0375016600c8058819310e4321404383f2032200dc01b04cd00e67e983f51e19006e01c86030512006c021801d27b2089c92d800500120f8c561880f01962f3c1ef40f580fa198a065c07d0b66032c7ce83071fb1032e03e90e50b6603d479483071ed501e60e988728037099c01c860d003a01e400d8f7f1561006e01c828900f24f64306801d00323dfc00d8a6a80f34b540b44059a0b240e41588f9a8087099c294804302e2096c00e82091561010e03c825b008614a400c865d003a016490686571989016600094630a3a509c112848100b20962021c0790cba096c00e91751eaa45dc1f985831aa2032c0218acb05122a6c648848915d9096e12d8267851e00e212dc60d007101e603c8209003a3dc412d917880f306ec1448043003a477c8f4917900321b0c065914f0cae029c03c42658c1a06ea12cd2c31596096212dcfe12e3256da12cc5091655093694483ac84631d4c336422d9a1234042418ab2844b0a6c3c3865906f60cf20e9d2890ab5012e0e9804a843f1a6c18c417d8dfa05f203cc07923c5086e2e68607043d018603080b0841f2a7464f8ca10096326c0fc851283a7119433e8aa48223004408841bba55200e201ec271007906160dd80cc803745e400d905282e33c445339176817b0e0c18c408b81162b2a05dc0bd017629ea0b6c80d02da3e4c1f88f7a82db0fdc1f9920882d30074066415b8bc612d2088c00f0326018a060cf651e5e0ae4786408380322a0a01cc083022209d406082170072020c0888275003a317c54a91e509123152088c0190446056c088820882b7056c104801d14c2088c00c90bd234e3e0c188880320a5056e1048355010608241a8801d19762a9c23680bb09123ffc40187e081ef00648d340c18446434a041c08307c61b2406095d725ca088c07b82e923ce3dc4869876b03a61e6c8f087590462448423891f281ef020c06095d718da1aec00e86e90d0a4b9407b82090816056c0b6869d02d20e1459e8b39029a033458d80bb02863e720b6c01d081607e40b68b47167218d42a7829882db0d2463f8c770c6a16da0b4c72704cd056e5a18349063d03de06080f682233d7c13290bc81831824041408b845a0b8a043c0632721020e04382ed010e020c08882e50d76088c372934f0a123ce4188868f1e51021e043815b01160064041853305de083c112801d05e22d145a18a610ea6122ca52884f0ee60bdc1698385163602dc56981cd0181056e045808705fa0be2045c0870116020c104825b168a2d0c1a58b3302b60b34159415b803a0004675849d0d421fc438c87868117021c04180f7093a086a043c16d010e088c3d8846102d2082404185330c9205c44728b4303ba0e7435486b916662cfc0ad801d1122298424581f90e62165459d884d1092212c41a87d90f0a13e427b83bd092e022c5a0943f15222cd41bf8b1a82e3021c104816902da08943d8846100e20e749a7840a82db021c11181690412020c10c8649044a40a412c95ad09b2138c84e81712b69021e1048169010e03dc11180830a6605b45a184710dce2ccc35c8b3f003a298424581f90b2a213441a93a3077a3ddc0c0c4e1076905b69a7872702d905c60c2938882d308240b884710d7605a4372417185d60d1c1a88b7482d30824041868502d2255459b8c91069207dc63a85ff049a1c6419341698412020c00e80010db21a14299834706a22dd45c98a6b0b0207e42ff824d0dd61d0c339871902d2169c18c8b9717022e44135875103021c44446888310a2503474980d310be2e3a041c08302e20bb613a811082e30bb40418171041203dc166825b168a0acc5a142cd8ca219843928484856700745308b3106c62ce212dc01d00320bc47af420f85660d441a98b94830b49dc8f985030a0a17ac7d741718106127417686a104b6184207bc2230309020e07b80830223007416640f78412020e17682230642020c0c280f706a22d3a07bc2ed0642020c00e800102e1020e111801d010614240888f388107061400086d90bfe020c33988a906321a9421c80f7076105c600c8223068e0d4410c8b750bfe09342d388a90665020e2ff86d9041e1fc432881710cee020c3178b14866742fc1c881fd164d05c63f8864f0cea2a4c0b8432185da1a149a7800106422a6c59b8c9103f20d2463a84710bfe09344548327864e3252126c20f049a210a193c6eb0b4e2354a1a4321a69e0bb411183212bae4b94174832716862984373839d0d72) (ReplayFast.packedGroup 6 0x8a430480cb06ba2f0a0a4c15710721df49d1947d077a01a40dd86dd0819032e06e80cb02fa2fba065c14901ae1a74065417d8b4605145f64149829201ec5f741498bde168c5f681f70086244c142972b06aa2f742898be925022f3c36288ad06560a9a06bc5a317da035c5e1807b17de051612b8be280f70d7c03d40d7803a03742d18bed17ce07dc12480d717de05245f0817d17ba0514b63417d86b605420a2c779109a05142ca414981ba035c5f786090b462fb45f384712b2e2f741a896c5028b15245f140dd8b4609ba06bc357003a29f403785a317da1d4cacb93e881970d7c37440c782b22c7a051c20f01b902260488f5e80d718fc051817d0cc9010e58e85a30085014e0a6905280872fb40448bef00862f9c489801d0c9e0524029806a81132fb403e864f0ca2014c5f282d317b501ae53e8be501ae07e403e864517c201c433692930ea61d443b6877317de2fc4408884f0d3a118c2ca82ed17c6033422080911e2d010e2c8807d0386010c5f0801d14fa01c432782fb17ca0b1c5f84053803a193c065404387c612ec0fb85910b0201f43228915003a193c32882fb14fa2f945ed8bf1028a035c1c68751008626dc063866d102e2124029802500de1edc5e1887f27b60bb403586190d0a1dfcacb808903c60aea17dcbed03ee01f4489801d0c9e192c328864d14fa032c5f28bdb01ae0b4c5f7875505da2f0c03781050ee6213c1818be285db182c94a42d3803a29f43a98a130cda2124034807100de1edc5f08bc3194e183414293ec85832f8424581b084df2fb40e1c1c317c5095e1aa81c32b9a213443c826f050a13445ee807d0ea6244c12b8bf106ce1e240ee86610d522d32137c1c3050a09bc58e428586b22c74b958bdc84af153c1c48b1c838712240d8c01d14f906660cc840e83130d44a3e40558bb601520a8c091037502be00681ba805b00b416082d316da062412b402d85ca0a147af8253015e054401685b082a316c40f3832d0a1e048c22c800500c613a40d88150815f42f48c380370ba61b7c462957d197246c48b7801d07c6013c08e886f23721f9c3f487eb0386209440e92870c2a185c17e85a5233a44fc8da80af097a10bca89845d0a7212348d342c181da2b4412b42a584f206ea053c0a705c10a16561825685030774198849884f709e4142801a84c7188432784732d9e217a074c0e91f9d097e2b8944d17b1096658e8bed17ba58dc5f7424b963a2fb45ee8bef00e24892123c335048108ce03182c8841f1d0c2fb937e8407544c93a906480ab0b0c02a82028413006467a41bd89f617a433c86c6824f0dbc09341938b9a2aec5e9417789620f7a0a2c1450a9a152c5f841459a5615645f641159ea2214c7c340ed959a098c08a40dda70e4a943cb4095809e03741c08669041e0e140b1831d071e025412f94390412064c197864f0ca203b206ec20f012a097c02780dd037a0e3c12c8867007605141b0817706620cbc0ee864b0c9e194422d968905820e1a0a2c60d028906f60de837f0465025602780dd00021fec3319269012a21ea0a2c12306b219841c7933b05f61164326837f25ce0512107c04f09de000433383250cc649a430686010c965c0404ac7f109460d8400684072616025206ec60901b904d65568abf0d6204d453141d58ea2166a09acabd2ae62afa06ed44329bd01fe1e388951e6a092c7a3404f80fe013c0ea8281010a09ec1438249000215fc09a824701ba083c152816b0d2e4c62107cae707c6083a123c04f03aa0a1c1f1824904f60a0409a84bb041f42f48c384f5064101fe02781d500fe0a1c3f2840483db3c8c1768f6683ab0c9c02741af819a01040d74135809e18340ea404f809e182409a4161a68a0f9c16d404f809e197409ac00d081d02563a384dd06860584293404f809e000404a80b3a6321a82027c00d009e000458580958cca18040b38360809f00341b0804f0d8a0322027c40f067a0e3c1b082230cba17bc1a286432a6202cc30f82ef241a083c2d1804f026606f440188a504a6091a027c5a306fe4c64111862d009e34ccace81352c1210ac1c98094809f088c31680c500320cdc0f6804f04c21d82107c387019a134c37181e1091e15742ce88a5041e026406d409584a6025219ec65d067a190a0bec1d902f90cf63108439066a056a04accad196232ac29c8095190632b465890f505bf1bbc16f433798aa2cbc62f8c612d3a318a199c6e306624ab2193c60d081d0c868db91170bae3c2218fc099236905fe93b96f2813305fc04c8c2d1892150c622426784ce2c4418f8afc84cf099c1d0431f8a862c5a188c0af098d0b361668b0908fa3792166c47b09122c0a133c54f0a6e2c4a06ec267298203720ccc199080d065e00c819682ff05fc16642fd89ca5ba216ac62505a90876109821c82bb08440ae40df8c4a037a17cc2150dfd09663a183c0838f30e40e3825881cb0f4407242ab86ae0aaa17bc73905410b5616a96ce85e314dc5de4127824e0bea166c78305990bbe198843885db0c5c797405fa3e6211402f41c1ac160702175d6130a090ba6033847304e90b96143800c85c70024b0a41a183421a92072c0e508e906260c491a685a709ec006403980723f22075c26929c1039e3e380e701d60f6a127d0c5223e093c7b342cd9bc2151470542cb83f656b457342b9933a)) (q (ReplayFast.packedGroup 6 0x197400e80010016180c06c860b0c1a0184242805480c3197400e80010016180c06c860b0c1a0ed413b81b70c86187c6b8800b0c1a0ed4011828715160104104405589d24aac27640238b46002c05c80210016180c305860d0cba0074000802301d6081c02a86c700c20cac1d38417010d015600e80010016180c07580230c1a197406c8055082e160c96a839103ae4e9c04c81de80ab0074000800b0c0603ac103824d0c421974011860d01360a24ac883cf10bd008e00586030c1a197400e80010c3e015497c82a110ca008c073820c80ab002c306865d003a0004301861f06320ebc1d3805501d6190c011809f02de49540668419025206dc07f8d02813f02c4135954680ab187c95583b7076a190c00384ed0aca10b2010c021003a000432e800b0c06059c30680eb0c864c6410386130c3e1884362817100c251b405c860d049200742c180a7067203dc8d39213242e456c894809f00a902e6306820b0361029e8e890ef060a4792043c5830b7900861ac800b8172029c00e80af009e0ff4005802101f6182432e86430c3e0bbc20b85a3010e121402585bc817302bc08a80a6804302bc32e80a70c02007400080cf01f6013c005840301720e0401087ca81f7029c05780fb022b18241b040fb815e029c00e804f07fa002c32e80010f121804304848501d6190ca9882070c3e0bbc19a80fb26b2031207dc3e3033903e6126850281d7187437940dd8b06469a065cf7f02522ac2053c0cb0c861c7c05340cb803a10e467586dd02a1029e00e8001040e0e0c44886108043330c010815a811b17841db83b5000a54e41ef8bf503ca12a442f4041811a010446682a50035010640785e10cba007400083e3014e188410e83af074e0cac02080cb01ce0ba4126874906210106af48ac30032203c1f1946304ea094c45e8041057e0fcc78c814708922322053d5e9011a2b0c00c880f003a0f8c134809b04a622f402082af05862aac56180191efe03ec7bd86370f321eac0538114811b2b0c00c880f0cba0f8c07595e901f209a404d801b04a622f4020808d090e03ec7bd8f2911920c5c25d84cb1f2a3e4436f80dc81f3203c07585e10cba03e2075c1b1044502360b6865d1586203c2f083e3042e03e413482af013622f4161808c813709a432e85e1056609d49c480eb04fa13f427d82f9067d023600e80191555010600e800102da1974af48ac30032203c2f091fd0c6e1e643ce87ab104a1f0c020809b1efe0234161915b01f308741d3832b0b11026e00c946322b60b0c429921729ba187c2868319075e0e9c195922b2466133c1014041803218dc3cc87ab003a026c7bf804128c6456c16188532bee485a04dc0190c6e1e743e1809a8193018c6614087844600340438adf066a0322043c00d0446021c1968252810f057403e835b090a003411180f903fa094c04381a70b1103e600c8043003a00341a28223039204cc18e816327224e7c56484dd01f22ae45608abf14c60564357874f0d1607bcb4541c9801a007400c87611e5603ec5608abf14c6216c2b0415d801a088c0ae807d0f960b443b2415d80fa08ec16d82c9019102e605c838102b902e600e807d0f76006454a8385008601f416d8c550172033462693bb18be122438a8fb482bb01f40e581c905ba05742f5871c8393190403e93cd0546003c0e487c90d69072e0f081db04661c720e0d7352b9906c6141827a834301c454e418d838234cc1804189851600320bec02f00523c320aacd1905aa077201dc03b02930a440dd40dd8e4609da05ec7170c8219741d380bc81af4a9ca5594448197509c1624095803a0252063c27d0591024e114942680872c742d18bed018e2fc43a880431226007453e826f01962fbc06e8be90292035c5e1806f02fa2f8404995c102aa2f741ce835b0ee20e1a0bec60910820ea4330868929fa06820a4c0cb17de03745f486b9068a052430586e681bb168c137801d14fa2fb40638bf10ea207dc0ac859b109a1de406b8bc300de062206bc0cb17de182c02186648197168c137801d14fa2fb40638bf101962fa40ac80dd01ad05160fb84b281bb01bc1ab95428197168c13785a317da007453e80cb01af05145e140cb8b462fb40638bf10ea207dc2cd8849107621343bc806f06ae5914155954317ba072cacb92770942125c5f594870a2d031e2d18bed03ee010c0658bc301ba2f841608075003a29f40638bef04961d4c1ab818d0bea06c4ad795cd277e4fa41de8be90d521cdc35686ab109a212442781d10396520c17a833b0ffe21e43ec883b0ee6041424b8beb17be0fec36982e70a360c3c2e7805706d9031e06b804312261a740638be90d7231cc45481dc818f244c02185a317da03740658bc301ae1a740e18bdd02fa2f840fb80c70eea1f3c1c0820517bd070e1ce88a9096d05f6065814986a22f0a06ec0dd0b462fb40a48bef01ae06c45f4817d0dea032c5e18913003a29f4b228bdd07a648520d8c0cb17860d5c2d18bed0ea60374ac2806f036105f6065800d02fa052406581bb01ba08a42d1804304b20cd40ee417d81962f0c0e1817d15be4b6c20741c381ba17bc0658bc302922fbc1ab85a317da1d4c0fb80430b36213443c86d50d5207720bec0cb001905260658bc301ae168c5f6804312260adc1ce8bdd03ba055c1a686a90d722fa40a487d50652) (q (ReplayFast.packedGroup 6 0x574305860d197209fc00a816b1efe00745318abf15660d54b8c416b8c1a4aaa0aec15d003a4e7c00b92a102bb182c3068cb925a900d601a817900f20572099c60b0d4d035e13082552031033e02b91a6815b0cc419c828880130024393872502da05ba004c6770d461c9410a867700120da433b816b0dbe088c0068132801319dc38d8171001208543f8839c80a75bb4029400982e20e14393871b0e4a033c33b92472b12533c17f92a701ae14841b78009002205dc92d83b9003a568c1718b2100865bb4b8f80ac82e31c940b686770d461c9c0b7c381110d05b633b83810602002438d82150fe20a041db8661080609920b5c60f0d45059e138824282bf0a2c340829082bb45c4861830b20b1056e2f394ba82ab179c3c841498bce1e020a3c71b03b900d60a380352169051e01b8033209504ce0dd860f0291049e32080d882470cb40b24117868a4b52087c07103ea213442787790ee605cc0e8807e821310345e680f6820f167405d87fb0c96542a03bc077017503fe6a5829081f703ec61340e380c61d8a06fd4671bf9036e3b480db0afa422a06dc30d0335030e5438c2f184a08c4616408790ba4b6c0028086817b071ca46810f1bf6154c6fb40ad99ea33dc8428cf880ff07d49e14057803a160a024c04906b20d7c66c8d0b00ae34340e78ce906fe03fc021405780920d7c6858b5106b233641c08ce9003a18341798ab304be33c2024c0ad009231540348ccb04a50126006812519963cbc024801d18aa2604056838f16a2015c3838385017a1c9c06680431eca036c78681390b4a3c8c43488c50f5a1fbc7ae810700fd015e00e86df1a16315466585ef068a121432e800324d218fc099404998aa02b4665838f024a00347a0804900ae33641158cc701860b6202bcc55015a332c0928f41049e012466c822b045e331c071875d1eb2049479785d102be0c5c9538f231eba50e4335836f00ae3d3a024cccb18aa0494056824f1e5e07a4685815f062e1a2c3468f231a1a340c09183852b4a012404a849c81870494093815e815b09f40568c550452332c2f78345024a0074559800d16a201bc79782730f521df406180df02e9030e2f78125068a09f40568c5504522d4400e8ab300de09cc3d387cf0bc6330c66c92fd07ce030c007815702c2351420e40df824a0cb415840ad8c7609f4665838f024a02b41df82e101be3fd4196801d019a052c1c281ab27220b5c24280c481bf330c3d180c8815b02b413e800a815b18ec13e8ccb071e2c8408b8225083a1b7419a823306ea02b439980de81ff042407f413395662d44684802300de1d4c9f481c102663c8209fd26501c6055209ad3530253005495140dd8ca23fd406e8958824b01f405d4115ae56302a084cb511a16216c48d8d090abe341a07fc195029a03ec2358a5e81f7065409c813f173503e632780ba81db003407640f784920d72024c04910cd03ae86190b9086a061a03ac60d076901ce1248aed00e601d453640e789aa4ccc00380090551008e00e802281b3005426d401380260362072c7470d25038600e922880bb0074000805c81bb084c07040d9800a0392067c69d0e55032e0e682bc8177199400a86628163303c00e80010e561a6c1b440a78176010cb008a94813f0054934409b88860422040c25d037500ee01d80150e520074332864f00fa167406e403b803a02040278641002a000404d803b0e2e087c13893f5031100ee394803a81370054207403b803a020402792d501020ae4279801d009e0054973803a8103026c9ec93590b3a190400a801d0002020425784e7011a181404e86510c9e21ecb4491a70252008a04ec0150cc9026e3208015003a000404083b324b618140b5869b16d1023600e95a2810f4e4400d406b84da153c1784061853246d202ac4e70925010602295f6804708b40118abd08f62ad2011c47d09123442010c74104e2091a00ac00b004609f400a86210c860bdc9dd800b0c1a007400a8603004619741318583043a0e9c19582830b7900560058041002a0084301860b003a000407580cd040e1b1c1c2931880830054005802305060a1c01086030c16183432e801d0002018407582070d8e0ebc1d38055076a01040654061802a002c01086030c16197421186c70e524c6200ac00b00460a0c143827d0042180c305860d0cba17bc00e800100c214cc00a83af0632087404e861f087206f427f8417010e168c1a2858300d5021e0a581ad0199005603085330cba0074000800b0c0603640118283050e0d14010860b0c1a17bc0468319043a187c30e801505d6105ca92858300d649c40c2808709dd01ae2dc809e802b0074000800b0c06023418c861d0c3e008c03085330cba03641418287068a0084305860d0bde005493892ab076e0604002953900d604942bc809b0032027e7bf813481370dfc14080c4802b0074000800b0c06023418c84390a02187430f80610cba036430680870b46549400084ef0e2606cc0d48014811b018432e801d0002002c30180d90c1a16d41d3838b0d7a03e42d39709011a01ac0ff40618b3a197400e80010016180c06c802305060a1c010860b0c1a01841d78319043a187c21c81bd09fe105c2c1808701360ed440780f7040233d204dc4a1013649c47bf8267245d026e40784f3035e22942dc8cf0810f1974305848480c3) (ReplayFast.packedGroup 6 0x11c0d1405b809a2f5c0e68ad2809b3284630837f070a321c65f86ef009a0074553404d83f212249ca4047968a04e45eb4039809a0e14023801d14da2d4405b80cd0702049401c8fa304322ce4014807b1742016c3928b210cc24cec74c405b9f4606947eb8a8d062e3f1c1b58f9a807301341c28047003a29b45a880b7019a04946a5805b1fae01ac7e9822300f62e84366868d1f8e2e6caf6809500722e32035c0290445016e00e804d070a03340238a6d16a202dc0928d4b1f921c9c11193d91fa2016c7cd84cb1735013602685a3173d01365d1809703fa0dfc5a88b83009a14cc2a5806b173602641798b77011e2d4459c8219024a088c85e4099803a07f41bf8b49013204948b740998b860632026c6ef003a29b40fc94350d162e84a4f809905e6013204cc01d14da07e43a8935710921f6416f862d22be0a549518b66812f2e8c0238b51003a29b409280b728ae03e45cc407f80fe006a015c029025d009601595191e6a00947d340938ca21934327810b0e110246166818a811f0d6496a4089824a469a03fc129272101d6014800d0c7606ea039caed00e6068459c407187060192036c0150b3a1ca4068406580521842031d4bf037500be30b85cd005e18f40c980bf10c601b404b402d8ca24d4c00e800100c609742ff802900ca058431486dd0b1a00b2032c35b00c74d4c3048029003a0542026cff5166600c60188249001a088c129403784421072018c249001a06ec1248223024a0e3c038837f009a00c40f0803700e900c6124838f00e20e041bf8223001a049406480e30e063014018868f01110136032845901c500c6124838f00e20e04018837f0446003409286df00fe038c031874306ee1c0c051824505ba129404483730099022611f85a1013101360f284d709c204c42df80cd009901fe36d86df07020dfc1c78249001a04941bc819103ba19542bd823f0b4202f2038c38f0492088c092808f00e201d6062824904461b7c0764071849204941c78071070a47cc10881a701c6018c1198797048a4b6403a84a528ea22cc1f4407584920e3c0928071034e038c0648c0480e3023c1118211070e050403880c5063a053466182c9189501c636d81470d2e21c201bc31d02c61d8c68c8898806309043cb882f02c900ae018802b006e3c2a02dc029007602c202ac0290ccd011e0218b23008e016c614801d150e01545e5806f00e207d49c787751066526424b8779109a1dec3b9852b077a056435786c9124e24ac09285a3185a030c2cb92cb28ca14cc06981e117ee03f41c680b502921d4c48784bf023634fc288866b052e17c42f98c2b105a1d7c0a981830b5630c4323815a80ab01d4591946d020e01546054075808e1b24591801d150e07d4066804300b630a40ac8071024a30b43a9807f1a26307c6138029059e3094061848300d20514b958c31181600ec1c0926706b21ebc3da810c80e3011c1aa8b2280b701d4044834500b64aa4616405b80b6011c04483450122302c60f81250ea607e424594a507222c8c42781db00e20d5c3b98105179603542558bf68113016c60f8047024a02246168753091652940878b22811303bc02d8c1f164601c402d809118160494a3680888123016c5918055983e011c1a7815700aa01fe0238753278201d600e8a8680b7011c2d18c2d0ea60074543805b16460b3c61284831a4a21243db8115024a0d649338bcf100e2fda02dc5a3185a007454380470d9204945e58b2300de030c1e68c3d25962fdc0f2805b2572302a02dc3570d621fdc0ab822b2c19011e5918c2f00ea3094327804700b601fc5e58093003a024409283511ea901fe03a8c250c9e00a4332407580b600745438055185e0494241807500d2024c5e5807b072200a403f828f03b6212411487b7194e2fdc18d853a81270074543806f164501d6617805b003a2a1c02a848303f20494949876d0f6e1dcc427807f179601d46058391024a07640968229194e2fdc11e80dc80ff015400e8a8703f230bc03d81d5186101d60928249001a2c8c1a68f5480b7015400e8a87185e0d6c1af8b2318162f2c037805b003a2a1c0fc81250ca2193c5fb8c250a2a120c9d8929280b730bc1ad8c0b1646055c00e8a8706be2f2c037834500aa07e4092947d0eea1dec3bc87cf0ee6213402d8c1f0916529403f92930e5e0354612832901262fda02dc047185d01562d18c2c807f00a41464033803a052a016c239054500a60168125017200a2016c1250c1a00b4105802d20a600548dc80750c1a092485e803324e23f3c924805b17a616a430a86170f32467489f8825007e46ec10d91b501ce0ed42f691b10976046201fc075002a46e4124860d0c0600b493890bd1f9e0074000805b0c2604ac18c402da0a600548dc81b1230e42f401f802d249100fe2e9807504920714464879d09762b9c9439529026500b60d890bd002a00fc2c5801d0c1a1c2c05281b106de1cec14e80ad046a04fa014c16f02ba0a2403a860d002a092400e91b9217a0c8c7af802d0052124c02a84e32376086c8da416f8c160a1c85e917906260c148dd916f029f00247924075824a183400a807524e20ad203ac1250172183400a91b91f9e42f40898457255601d48da905309c2053a08cc50d023105ae092917881830064060415d82ba09e400a924902d505b60928ac282d7)))) (q (q (ReplayFast.packedGroup 5 0x19600a840f006e03fa02bc0df010607c2026c015009a12bc00e800100ae21ec3324057803a000402b404d806e01342bf80370dce1c94059405b806e199a02bc03709ce1c9435383c501b1000e02d87270b3a007400180cd00c2332c01b80570cc5018601b926880b7000c36f814f0d420e1c33a86730ce2077403e805b0cb6074c2d18579063d016e36f86a10ce6000c33881dd003a033466580370b46015e03e91a72492008a001c0570dbe5ba401b85ef09c2007407a959d0005015e36f8037070a53c42ce837f1996121403e92a324d2469c14f83b10045013e00e94db00fd004e02783e300ae004c04c8cc90049004e009816c80af00dc02b404f802a007400083e30cc618ac325864d009e1b9402bcc0307c601c2027c75500c900de01b800b0b460d7c05d80770c9e033a01bc037007f1ddc05d40378016013c6a5803b2666021401f800506b202ec09a95208017168c0058088806300c41b0400b801600dc00e928b009500de9a98037001a042201bc015006b4a2c02b402f8112168c00e80f90121009604f80570111003e00e80010dba1632001c05b0006332c38386df0e4e053c0798025001e00bc3098034805f1b7c3938025001e1c6c1c1801d00021a4410f864f234e16740484025a372332c17280250dbe230439380610e3601c41f1838301e6053c1c28707003a0004017819700f2184c10f814c805f009403080f30b4a218c43488250fde0eac8c490b51f9245ac8c28f57073619bc08e8293093e00bc8c0850d0bda44da007c4bb29920a6a001c6df00b6000c350933f0cea19c400795ed005212742039269079605fc1b0400f80b61b7c08986a10ce21a9c0248029093a2c84951803706c20034934800f21e6066202dc015236d013e00e804e809b036c026831300b5017e0888166808f317c0238c550912023a023c05f0086317c0f981250a66007454a80a30aca1bdc62a80a718b2050c056810102064fc403481cd01aa315c5ab8c4d0cb61d4c17a80470d6e02040cf8660815b07cc9e940a3803a2a540218c5f024a318c62a87510196515202fc05f011f007454a405f8aea03bc2bc804318ba317c0f9853318aa029c24480a30e5a1cd43a980470d3a017c9a0884680bf05ec09284110826315c327808f189e017c056815502ae2cba056c0d301aa499462640a398be315462e817b0579026630483b4807b0394062402b846600f2009c609005500460088012812f00a4330403d831e00f2047c3a3038501ee06b92bc80b70c2418a901e809b422c8ea830701b5011e02385a31975011e00e8aa719421224630804d17ae154405b812503e6016c081876f0f0a) (ReplayFast.packedGroup 4 0xa403080090066006c070801300ea007407591a6803b00ec09b81e70189006e00e8040802b00740534013803a18ca004c01d0095001e00e8072800b002c33040018002004c1c8800903b20014057800b00520a4400a9443100100161c881d9001601ac6a593f50446025c92d933b2886006c0028818800300840058013000604f499d808d003a00041c286610c9a192c10f814d0056352c1b4925b0cea001c11080590e4e03cc14d80fa80572c841c08e988043002c0098003027a007400083850cc21934325821f00a5004e0138013005202ba009c5a30016004c601872a8027004c390806b00520e14046800b0ca200b40ee8237018e492401f40138e420e3c01483850702004c02f81230056008412d805c80270e3c0358029070a023400580130c120d8401f8b21053a3a6405480f0807f00341298046802704940098385011a0074074403b849e07b418b807a802b002c00a8029181e057a01ad54f0052021a013c00b0ccd00660058054802b00a499d400b807600d4044800b003a00dc00a840500da206c0118d4b004e0064541814f009900ee327809c806b0054044806d0069002e0058015003a000401b806500ce01b41ff803f024e1c94394803b00ee007416791a703f6015a033c065104602ea032c065002a00dc14780f900cd)) (q (ReplayFast.packedGroup 3 0x2400a813b165d00060008125000603141c3838f03d500160008019000a0e1c007833306c1005e0108125084e30442148b89002e058c00082ad003600f200ec00d0039004e00980090016047a010c0190445004e090800d003206ec004800b00a24a2a004c009001b0064006400980260064004802702d6045c027401d803206ea004d2d5004e571c05280a1268a51bc0228019076e4e440088089006a022c954800880371d14a784011804e018401480630052193c008800d005201fa009c125004e05a40dc8013000606fc59684f3005d004e0b481b9036a00dc022822700b617bc00194bf24e20ff41f1859f234e) (q (ReplayFast.packedGroup 2 0x12400380c0800700740018125012a0b2c01740058012002c0028f5f233a3f3c85e91b90bca1734037809a800b05f485e4001800a4a2c00040058b4600040088024800300640578001002602ec5c4808923de008a000c017003204840108013000a024c38480ab02c6003c07b80010061003e0218019024a) (ReplayFast.packedGroup 1 0xd0032000c96d8125000200240058251007249240024003804e002c00c81250002002400f82230006007400480190016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31832 : (runProg 6 (evenMask 217) (s31832,get4 s31832 0) p31832).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h26 h44 h76 h86 h88 h90 h94 h96 h102 h104 h108 h114 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u120 (R u96 Z3299 96) 120) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s31832 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3656,(R Z7020 u104 104),(R u1 Z4 1)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z4556 u102 102),(R Z7752 u104 104),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1854,Z5098,Z1854,Z1854⟩,⟨(R u120 Z2679 120),Z5852,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z179,Z3868,(R Z7157 u104 104),Z179⟩,⟨Z1010,Z4755,Z1010,Z1010⟩,⟨Z2037,Z5248,Z2037,Z2037⟩,⟨(R u113 Z2958 113),Z6255,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z376,(R Z4104 u76 76),Z7289,Z376⟩,⟨(R Z1286 u90 90),(R Z4875 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2235,(R (R Z5382 u86 86) u102 102),Z2235,Z2235⟩,⟨(R u127 Z3165 127),(R (R Z6687 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4278 u86 86) u102 102),(R Z7523 u88 88),(R u15 Z634 15)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z4992 u76 76),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5628,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3449,(R (R Z6851 u44 44) u108 108),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3692,Z7041,(R u65 Z34 65)⟩,⟨(R (R Z911 u86 86) u90 90),(R Z4606 u102 102),(R (R Z7808 u44 44) u108 108),(R (R Z911 u86 86) u90 90)⟩,⟨Z1911,Z5150,Z1911,Z1911⟩,⟨(R u113 Z2733 113),Z6025,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3959,Z7185,(R u65 Z221 65)⟩,⟨(R Z1072 u86 86),Z4777,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2110,(R Z5283 u102 102),Z2110,Z2110⟩,⟨(R (R Z3013 u90 90) u114 114),(R Z6387 u88 88),(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z437 65),Z4142,(R (R Z7338 u44 44) u108 108),(R u65 Z437 65)⟩,⟨Z1341,(R Z4911 u76 76),Z1341,Z1341⟩,⟨Z2329,(R Z5407 u86 86),Z2329,Z2329⟩,⟨(R u94 Z3213 94),Z6731,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4310 u86 86),(R Z7543 u88 88),(R Z695 u30 30)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5027 u76 76) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z5755 u102 102),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3498,Z6902,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3743,(R (R Z7077 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z965,Z4672,Z965,Z965⟩,⟨Z1933,Z5178,Z1933,Z1933⟩,⟨(R u120 Z2781 120),Z6091,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z272,Z4012,(R Z7212 u88 88),Z272⟩,⟨Z1129,(R Z4798 u86 86),Z1129,Z1129⟩,⟨Z2143,(R Z5314 u86 86),Z2143,Z2143⟩,⟨(R u127 Z3061 127),Z6555,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u26 Z476 26),Z4186,(R Z7407 u88 88),(R u26 Z476 26)⟩,⟨(R Z1392 u95 95),(R Z4932 u76 76),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2355,(R Z5464 u102 102),Z2355,Z2355⟩,⟨(R u127 Z3253 127),(R Z6765 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z719,Z4362,(R Z7563 u88 88),Z719⟩,⟨Z1782,(R Z5053 u76 76),Z1782,Z1782⟩,⟨(R (R u113 Z2540 113) u114 114),(R Z5791 u102 102),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3543,Z6944,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,Z7098,(R u65 Z127 65)⟩,⟨Z982,(R Z4734 u76 76),Z982,Z982⟩,⟨Z1989,(R Z5206 u86 86),Z1989,Z1989⟩,⟨(R (R u120 (R Z2907 u88 88) 120) u128 128),Z6163,(R (R u120 (R Z2907 u88 88) 120) u128 128),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u79 Z335 79),Z4048,(R Z7258 u104 104),(R u79 Z335 79)⟩,⟨(R Z1181 u95 95),Z4837,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2179,(R Z5347 u86 86),Z2179,Z2179⟩,⟨(R (R Z3118 u108 108) u128 128),Z6619,(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z555 79),Z4232,(R Z7472 u104 104),(R u79 Z555 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z4953 u76 76),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2377,Z5493,Z2377,Z2377⟩,⟨Z3325,(R Z6802 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z748 79),Z4474,(R (R Z7655 u44 44) u108 108),(R u79 Z748 79)⟩,⟨Z1817,(R Z5078 u86 86),Z1817,Z1817⟩,⟨(R u113 Z2623 113),(R Z5813 u102 102),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3595,(R (R Z6977 u44 44) u108 108),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3666,(R (R Z7027 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4572,(R (R Z7760 u44 44) u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1867 u104 104),Z5117,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u120 Z2690 120),Z5864,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R Z188 u76 76),Z3876,(R (R Z7164 u44 44) u108 108),(R Z188 u76 76)⟩,⟨(R Z1017 u88 88),Z4760,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2045,Z5257,Z2045,Z2045⟩,⟨Z2977,Z6311,Z2977,Z2977⟩⟩,⟨⟨Z380,(R Z4116 u76 76),(R (R Z7302 u44 44) u108 108),Z380⟩,⟨(R u26 Z1292 26),Z4885,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2240 u108 108),(R (R Z5386 u86 86) u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3185,Z6713,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z648 79),(R Z4286 u86 86),(R Z7527 u88 88),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5000 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5643,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3455,Z6862,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3701,(R (R Z7048 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z917,(R Z4620 u102 102),Z7817,Z917⟩,⟨(R Z1919 u102 102),(R Z5159 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2744 113),Z6035,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3980,(R Z7195 u104 104),(R u65 Z232 65)⟩,⟨Z1079,Z4783,Z1079,Z1079⟩,⟨Z2116,Z5291,Z2116,Z2116⟩,⟨Z3018,Z6428,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),(R Z4154 u102 102),(R (R (R Z7378 u44 44) u104 104) u108 108),(R u65 Z447 65)⟩,⟨Z1366,(R Z4917 u76 76),Z1366,Z1366⟩,⟨Z2342,(R Z5413 u86 86),Z2342,Z2342⟩,⟨(R u94 Z3223 94),(R (R Z6743 u44 44) u108 108),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z704,Z4322,(R (R Z7548 u88 88) u104 104),Z704⟩,⟨Z1733,(R Z5034 u76 76),Z1733,Z1733⟩,⟨(R u49 Z2518 49),Z5764,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3514,Z6909,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R Z7082 u88 88),(R u65 Z70 65)⟩,⟨Z970,Z4692,Z970,Z970⟩,⟨Z1937,Z5189,Z1937,Z1937⟩,⟨(R u63 Z2826 63),Z6104,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z295 u102 102),Z4020,Z7217,(R Z295 u102 102)⟩,⟨Z1151,(R Z4804 u102 102),Z1151,Z1151⟩,⟨Z2153,(R Z5319 u86 86),Z2153,Z2153⟩,⟨Z3071,Z6568,Z3071,Z3071⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4194,Z7419,(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1397 26),(R (R Z4937 u76 76) u86 86),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2359,(R Z5474 u102 102),Z2359,Z2359⟩,⟨(R u127 Z3258 127),(R (R Z6774 u44 44) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4422,Z7596,(R u15 Z730 15)⟩,⟨Z1788,Z5061,Z1788,Z1788⟩,⟨(R u49 Z2545 49),(R Z5796 u102 102),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3564,(R Z6949 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z141,Z3816,(R (R Z7113 u44 44) u108 108),Z141⟩,⟨Z986,(R Z4739 u76 76),Z986,Z986⟩,⟨Z2016,Z5214,Z2016,Z2016⟩,⟨Z2912,Z6188,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4060 u76 76) u86 86),(R (R Z7267 u44 44) u108 108),(R u79 Z344 79)⟩,⟨Z1194,Z4847,Z1194,Z1194⟩,⟨(R Z2183 u108 108),(R (R Z5354 u86 86) u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3123 u108 108) u128 128),(R (R (R Z6636 u44 44) u104 104) u108 108),(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨Z579,Z4246,Z7488,Z579⟩,⟨(R Z1470 u30 30),(R Z4958 u76 76),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2384,Z5499,Z2384,Z2384⟩,⟨Z3372,Z6806,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z755 79),Z4484,(R (R Z7680 u44 44) u108 108),(R u79 Z755 79)⟩,⟨Z1822,(R Z5082 u86 86),Z1822,Z1822⟩,⟨(R u113 Z2634 113),Z5822,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3633,Z6997,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,Z7031,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4586,Z7768,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,Z5121,Z1871,Z1871⟩,⟨(R Z2697 u114 114),Z5960,(R Z2697 u114 114),(R Z2697 u114 114)⟩⟩,⟨⟨(R Z192 u76 76),Z3880,Z7172,(R Z192 u76 76)⟩,⟨(R Z1022 u88 88),Z4766,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R Z2053 u56 56),Z5273,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u26 Z2983 26),Z6344,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4124,(R Z7311 u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1302 26),Z4894,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2302,(R Z5393 u86 86),Z2302,Z2302⟩,⟨(R Z3200 u30 30),Z6719,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4294 u86 86),(R (R Z7532 u88 88) u104 104),(R u79 Z660 79)⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R Z5016 u76 76),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨Z2454,(R Z5675 u102 102),Z2454,Z2454⟩,⟨Z3463,(R (R Z6874 u44 44) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R Z7054 u88 88),(R u1 Z42 1)⟩,⟨Z940,Z4636,(R (R (R Z7824 u44 44) u104 104) u108 108),Z940⟩,⟨Z1925,(R Z5164 u102 102),Z1925,Z1925⟩,⟨Z2762,Z6063,Z2762,Z2762⟩⟩,⟨⟨Z244,(R Z3988 u86 86),(R Z7202 u88 88),Z244⟩,⟨Z1086,(R Z4789 u86 86),Z1086,Z1086⟩,⟨Z2130,Z5297,Z2130,Z2130⟩,⟨(R u63 Z3025 63),(R (R Z6476 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z455,Z4160,(R (R Z7391 u44 44) u108 108),Z455⟩,⟨Z1371,(R Z4922 u76 76),Z1371,Z1371⟩,⟨Z2347,Z5436,Z2347,Z2347⟩,⟨(R u63 Z3234 63),Z6751,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4336 u102 102),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u94 Z709 94)⟩,⟨Z1737,(R Z5038 u76 76),Z1737,Z1737⟩,⟨(R u113 Z2532 113),Z5772,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3528,Z6916,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R (R Z7088 u88 88) u104 104),(R u1 Z91 1)⟩,⟨Z974,Z4706,Z974,Z974⟩,⟨Z1941,(R Z5196 u86 86),Z1941,Z1941⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6132,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4028,Z7224,(R (R Z299 u86 86) u102 102)⟩,⟨Z1167,Z4811,Z1167,Z1167⟩,⟨(R Z2159 u44 44),(R Z5325 u86 86),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3094 u44 44),Z6587,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z510 u90 90),Z4206,(R Z7446 u104 104),(R Z510 u90 90)⟩,⟨(R u26 Z1408 26),(R (R (R Z4943 u76 76) u86 86) u102 102),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2363,(R Z5480 u102 102),Z2363,Z2363⟩,⟨(R u63 Z3267 63),(R (R Z6788 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4438,(R (R (R Z7613 u44 44) u104 104) u108 108),(R u15 Z735 15)⟩,⟨Z1798,Z5067,Z1798,Z1798⟩,⟨(R u49 Z2550 49),(R Z5801 u102 102),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3574,(R Z6955 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z159,Z3847,Z7136,Z159⟩,⟨Z990,(R Z4744 u76 76),Z990,Z990⟩,⟨(R Z2025 u104 104),Z5220,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2940 113),(R Z6208 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z356,(R Z4074 u76 76),(R Z7275 u104 104),Z356⟩,⟨Z1235,Z4861,Z1235,Z1235⟩,⟨Z2187,(R (R Z5373 u86 86) u102 102),Z2187,Z2187⟩,⟨(R u63 Z3140 63),Z6659,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4254 u86 86),(R Z7499 u88 88),(R Z589 u44 44)⟩,⟨(R u94 Z1479 94),(R Z4964 u76 76),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2393,Z5505,Z2393,Z2393⟩,⟨Z3394,(R (R Z6824 u44 44) u108 108),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z760 15),Z4494,Z7740,(R u15 Z760 15)⟩,⟨Z1830,(R Z5087 u86 86),Z1830,Z1830⟩,⟨Z2656,Z5834,Z2656,Z2656⟩,⟨Z3641,Z7005,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3686,Z7037,(R u65 Z29 65)⟩,⟨(R u26 Z875 26),(R Z4596 u102 102),(R Z7799 u104 104),(R u26 Z875 26)⟩,⟨Z1893,Z5128,Z1893,Z1893⟩,⟨(R u49 Z2719 49),Z5999,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3885,Z7178,(R u1 Z201 1)⟩,⟨Z1048,Z4772,Z1048,Z1048⟩,⟨Z2084,(R Z5278 u102 102),Z2084,Z2084⟩,⟨Z2994,(R (R Z6376 u88 88) u104 104),Z2994,Z2994⟩⟩,⟨⟨(R u1 Z415 1),Z4130,(R Z7316 u88 88),(R u1 Z415 1)⟩,⟨(R (R u26 Z1309 26) u30 30),Z4903,(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,⟨Z2319,(R Z5401 u86 86),Z2319,Z2319⟩,⟨Z3209,(R (R Z6726 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨Z689,(R Z4305 u86 86),(R Z7538 u88 88),Z689⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5021 u76 76) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2478,Z5698,Z2478,Z2478⟩,⟨Z3488,Z6886,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R Z7068 u88 88),(R u65 Z62 65)⟩,⟨Z950,Z4656,Z7839,Z950⟩,⟨Z1929,Z5173,Z1929,Z1929⟩,⟨(R Z2776 u56 56),Z6080,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z262,Z4000,(R Z7207 u88 88),Z262⟩,⟨Z1095,(R Z4793 u86 86),Z1095,Z1095⟩,⟨Z2135,Z5306,Z2135,Z2135⟩,⟨(R u127 Z3050 127),Z6547,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u26 Z471 26),Z4172,(R Z7402 u88 88),(R u26 Z471 26)⟩,⟨Z1382,(R (R Z4928 u76 76) u102 102),Z1382,Z1382⟩,⟨Z2351,Z5442,Z2351,Z2351⟩,⟨(R u63 Z3239 63),(R (R Z6759 u44 44) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u94 Z714 94),Z4346,(R (R (R Z7559 u44 44) u88 88) u108 108),(R u94 Z714 94)⟩,⟨(R Z1762 u114 114),(R Z5046 u76 76),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u113 Z2536 113),Z5785,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3538,(R Z6932 u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3773,(R Z7093 u88 88),(R u65 Z116 65)⟩,⟨Z978,Z4718,Z978,Z978⟩,⟨Z1946,(R Z5201 u86 86),Z1946,Z1946⟩,⟨(R u127 Z2850 127),Z6147,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4036,Z7249,(R u15 Z320 15)⟩,⟨(R (R Z1176 u88 88) u95 95),Z4831,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2169,(R (R Z5343 u86 86) u102 102),Z2169,Z2169⟩,⟨Z3099,(R (R Z6611 u44 44) u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z519 15),(R Z4218 u102 102),Z7466,(R u15 Z519 15)⟩,⟨(R u96 Z1425 96),(R (R Z4947 u76 76) u86 86),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2367,Z5486,Z2367,Z2367⟩,⟨Z3320,(R Z6798 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z743 79),Z4456,Z7631,(R u79 Z743 79)⟩,⟨Z1812,Z5072,Z1812,Z1812⟩,⟨(R u49 Z2608 49),(R Z5807 u102 102),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3589,(R (R Z6966 u44 44) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z165,Z3860,(R (R Z7147 u44 44) u108 108),Z165⟩,⟨Z1000,(R Z4750 u76 76),Z1000,Z1000⟩,⟨Z2031,Z5240,Z2031,Z2031⟩,⟨(R u113 Z2952 113),(R (R Z6216 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z369,(R (R Z4088 u76 76) u102 102),(R (R Z7283 u44 44) u108 108),Z369⟩,⟨Z1277,(R Z4869 u102 102),Z1277,Z1277⟩,⟨(R Z2214 u44 44),(R Z5377 u86 86),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3154 127),(R (R Z6679 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4266 u86 86),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u15 Z621 15)⟩,⟨(R u94 Z1483 94),(R Z4984 u76 76),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2398 u102 102),Z5613,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3434,(R Z6841 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z767 15),Z4506,Z7746,(R u15 Z767 15)⟩,⟨(R Z1843 u44 44),Z5094,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2670 u56 56),Z5845,(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3647,Z7012,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3661,(R Z7021 u104 104),(R u1 Z18 1)⟩,⟨(R u79 Z793 79),Z4560,(R Z7753 u104 104),(R u79 Z793 79)⟩,⟨Z1860,Z5100,Z1860,Z1860⟩,⟨(R u120 Z2680 120),Z5853,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z180,Z3873,(R (R Z7158 u44 44) u108 108),Z180⟩,⟨Z1011,Z4756,Z1011,Z1011⟩,⟨Z2039,Z5251,Z2039,Z2039⟩,⟨Z2961,(R (R Z6276 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨Z377,(R Z4106 u76 76),Z7291,Z377⟩,⟨Z1287,Z4876,Z1287,Z1287⟩,⟨(R Z2236 u108 108),(R (R Z5383 u86 86) u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3166 127),(R (R Z6688 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z643,(R (R Z4280 u86 86) u102 102),(R (R Z7524 u88 88) u104 104),Z643⟩,⟨(R u94 Z1536 94),(R (R Z4993 u76 76) u102 102),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5631,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3451,Z6853,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3694,Z7043,Z35⟩,⟨(R (R (R Z912 u86 86) u90 90) u114 114),(R Z4608 u102 102),(R (R Z7811 u44 44) u108 108),(R (R (R Z912 u86 86) u90 90) u114 114)⟩,⟨Z1912,Z5153,Z1912,Z1912⟩,⟨(R u113 Z2738 113),Z6028,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3974 u76 76),(R Z7188 u88 88),(R u65 Z225 65)⟩,⟨(R Z1074 u86 86),Z4779,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2112,(R Z5284 u102 102),Z2112,Z2112⟩,⟨(R (R Z3015 u90 90) u114 114),(R Z6400 u88 88),(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z440 65),Z4144,Z7340,(R u65 Z440 65)⟩,⟨Z1362,(R (R Z4912 u76 76) u102 102),Z1362,Z1362⟩,⟨Z2330,(R Z5408 u86 86),Z2330,Z2330⟩,⟨Z3220,(R Z6734 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R Z696 u30 30),(R Z4312 u86 86),(R Z7544 u88 88),(R Z696 u30 30)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5028 u76 76) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z5756 u102 102),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,⟨Z3500,(R Z6903 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3745,Z7078,(R u65 Z67 65)⟩,⟨Z966,Z4676,Z966,Z966⟩,⟨Z1934,Z5179,Z1934,Z1934⟩,⟨(R (R (R Z2804 u86 86) u102 102) u114 114),Z6095,(R (R (R Z2804 u86 86) u102 102) u114 114),(R (R (R Z2804 u86 86) u102 102) u114 114)⟩⟩,⟨⟨Z275,(R Z4014 u102 102),(R Z7213 u88 88),Z275⟩,⟨Z1130,Z4800,Z1130,Z1130⟩,⟨Z2144,(R Z5315 u86 86),Z2144,Z2144⟩,⟨(R u127 Z3062 127),Z6559,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u26 Z478 26),Z4188,(R Z7408 u88 88),(R u26 Z478 26)⟩,⟨(R Z1393 u95 95),(R Z4933 u76 76),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2356,Z5466,Z2356,Z2356⟩,⟨(R u127 Z3254 127),Z6766,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4364,(R Z7565 u88 88),(R u15 Z726 15)⟩,⟨Z1783,(R Z5057 u86 86),Z1783,Z1783⟩,⟨(R u49 Z2542 49),(R Z5792 u102 102),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3547,Z6945,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,(R Z7100 u104 104),(R u65 Z128 65)⟩,⟨Z983,(R (R Z4735 u76 76) u86 86),Z983,Z983⟩,⟨Z2001,(R Z5207 u86 86),Z2001,Z2001⟩,⟨(R (R u120 (R (R Z2909 u88 88) u104 104) 120) u128 128),Z6164,(R (R u120 (R (R Z2909 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2909 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4052 u76 76),(R (R Z7260 u44 44) u108 108),(R u79 Z340 79)⟩,⟨Z1183,Z4842,Z1183,Z1183⟩,⟨Z2180,(R Z5348 u86 86),Z2180,Z2180⟩,⟨(R Z3119 u128 128),Z6624,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u79 Z556 79),Z4236,(R (R Z7480 u44 44) u108 108),(R u79 Z556 79)⟩,⟨Z1447,(R Z4954 u76 76),Z1447,Z1447⟩,⟨Z2378,Z5495,Z2378,Z2378⟩,⟨Z3351,(R Z6803 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z750 79),Z4476,(R (R Z7662 u44 44) u108 108),(R u79 Z750 79)⟩,⟨Z1818,(R (R Z5079 u86 86) u102 102),Z1818,Z1818⟩,⟨(R u113 Z2624 113),(R Z5816 u102 102),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3613,Z6993,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3670,(R (R Z7028 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4574,(R (R Z7762 u44 44) u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1868 u108 108),(R Z5118 u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u120 Z2691 120),Z5865,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R Z189 u76 76),Z3877,(R (R Z7166 u44 44) u108 108),(R Z189 u76 76)⟩,⟨(R Z1018 u88 88),Z4761,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2048,(R Z5268 u102 102),Z2048,Z2048⟩,⟨(R u26 Z2978 26),(R (R Z6331 u44 44) u108 108),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z390,(R Z4118 u76 76),(R Z7307 u88 88),Z390⟩,⟨(R u26 Z1296 26),Z4887,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2241,(R (R Z5388 u86 86) u102 102),Z2241,Z2241⟩,⟨Z3194,Z6714,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z656 79),(R Z4288 u86 86),(R Z7528 u88 88),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5001 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5646,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3456,(R (R (R Z6864 u44 44) u104 104) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3703,Z7050,(R u1 Z39 1)⟩,⟨Z922,Z4628,(R (R (R Z7818 u44 44) u104 104) u108 108),Z922⟩,⟨(R Z1920 u102 102),(R Z5160 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2745 113),Z6036,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3982,(R (R Z7197 u44 44) u108 108),(R u65 Z233 65)⟩,⟨Z1080,(R Z4784 u86 86),Z1080,Z1080⟩,⟨Z2121,Z5293,Z2121,Z2121⟩,⟨(R u63 Z3019 63),(R (R Z6431 u44 44) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4155 u102 102),(R Z7380 u104 104),(R u65 Z449 65)⟩,⟨Z1367,(R Z4919 u76 76),Z1367,Z1367⟩,⟨Z2343,(R Z5414 u86 86),Z2343,Z2343⟩,⟨(R Z3224 u128 128),Z6747,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u94 Z705 94),Z4330,(R (R Z7549 u88 88) u104 104),(R u94 Z705 94)⟩,⟨Z1734,(R Z5035 u76 76),Z1734,Z1734⟩,⟨(R u49 Z2524 49),Z5767,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3517,(R Z6910 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R Z7085 u88 88),(R u65 Z71 65)⟩,⟨Z971,Z4694,Z971,Z971⟩,⟨Z1938,Z5192,Z1938,Z1938⟩,⟨(R u127 (R u120 Z2834 120) 127),(R Z6116 u88 88),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4022,Z7218,(R (R Z296 u86 86) u102 102)⟩,⟨Z1153,Z4806,Z1153,Z1153⟩,⟨Z2154,(R Z5320 u86 86),Z2154,Z2154⟩,⟨Z3082,Z6571,Z3082,Z3082⟩⟩,⟨⟨(R Z507 u76 76),Z4196,Z7421,(R Z507 u76 76)⟩,⟨(R u26 Z1398 26),(R (R Z4939 u76 76) u86 86),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2360,(R Z5476 u102 102),Z2360,Z2360⟩,⟨(R u127 Z3260 127),Z6775,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4430,Z7601,(R u15 Z731 15)⟩,⟨Z1789,(R Z5064 u102 102),Z1789,Z1789⟩,⟨(R u49 Z2547 49),(R Z5797 u102 102),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3566,(R Z6951 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z146,Z3817,Z7117,Z146⟩,⟨Z987,(R Z4741 u76 76),Z987,Z987⟩,⟨Z2019,Z5215,Z2019,Z2019⟩,⟨(R u49 Z2920 49),Z6196,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4062 u76 76),Z7268,(R u79 Z346 79)⟩,⟨(R Z1205 u56 56),Z4848,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2184 u108 108),(R Z5356 u86 86),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3124,(R Z6648 u104 104),Z3124,Z3124⟩⟩,⟨⟨Z586,Z4248,(R Z7491 u88 88),Z586⟩,⟨(R Z1471 u30 30),(R Z4959 u76 76),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2386,Z5501,Z2386,Z2386⟩,⟨Z3380,(R (R Z6813 u44 44) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4486,(R Z7734 u104 104),(R (R u79 Z757 79) u95 95)⟩,⟨Z1824,(R Z5083 u86 86),Z1824,Z1824⟩,⟨(R u113 Z2635 113),Z5824,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3635,Z6999,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3682,Z7032,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4588,(R (R (R Z7777 u44 44) u104 104) u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1873,Z5122,Z1873,Z1873⟩,⟨Z2700,(R Z5976 u88 88),Z2700,Z2700⟩⟩,⟨⟨(R Z193 u76 76),Z3881,(R Z7174 u88 88),(R Z193 u76 76)⟩,⟨Z1023,Z4767,Z1023,Z1023⟩,⟨(R Z2054 u56 56),Z5275,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u26 Z2984 26),Z6348,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4126 u86 86),(R Z7312 u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1303 26),Z4897,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2304,(R Z5395 u86 86),Z2304,Z2304⟩,⟨(R Z3201 u30 30),Z6721,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z669,(R Z4296 u86 86),(R (R (R Z7534 u44 44) u88 88) u108 108),Z669⟩,⟨Z1659,(R Z5017 u76 76),Z1659,Z1659⟩,⟨(R Z2475 u44 44),(R Z5676 u102 102),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3464,(R (R Z6875 u44 44) u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,Z7055,(R u1 Z43 1)⟩,⟨Z941,Z4644,(R (R (R Z7826 u44 44) u104 104) u108 108),Z941⟩,⟨Z1926,Z5165,Z1926,Z1926⟩,⟨Z2771,Z6071,Z2771,Z2771⟩⟩,⟨⟨Z247,Z3990,(R Z7203 u88 88),Z247⟩,⟨Z1088,(R (R Z4790 u86 86) u102 102),Z1088,Z1088⟩,⟨Z2131,Z5299,Z2131,Z2131⟩,⟨(R u63 Z3037 63),Z6535,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z459,Z4164,(R Z7398 u88 88),Z459⟩,⟨Z1375,(R Z4924 u76 76),Z1375,Z1375⟩,⟨Z2348,Z5438,Z2348,Z2348⟩,⟨(R u63 Z3235 63),Z6752,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z710,Z4338,(R Z7553 u88 88),Z710⟩,⟨Z1753,(R Z5040 u76 76),Z1753,Z1753⟩,⟨(R u113 Z2533 113),Z5773,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3530,(R Z6918 u88 88),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R (R (R Z7090 u44 44) u88 88) u108 108),(R u1 Z92 1)⟩,⟨Z975,Z4708,Z975,Z975⟩,⟨Z1942,(R Z5198 u86 86),Z1942,Z1942⟩,⟨(R u127 Z2846 127),Z6135,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z300,Z4030,(R (R Z7233 u44 44) u108 108),Z300⟩,⟨Z1168,Z4812,Z1168,Z1168⟩,⟨(R Z2162 u44 44),(R Z5326 u86 86),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3095 u44 44),(R Z6604 u104 104),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4208,(R (R Z7448 u44 44) u108 108),(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1409 26),(R (R Z4944 u76 76) u86 86),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2364,Z5481,Z2364,Z2364⟩,⟨(R u63 Z3270 63),(R Z6793 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4440,(R Z7617 u104 104),(R u15 Z737 15)⟩,⟨Z1799,Z5068,Z1799,Z1799⟩,⟨(R u49 Z2551 49),(R Z5802 u102 102),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3575,(R Z6956 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z160,Z3854,(R (R Z7140 u44 44) u108 108),Z160⟩,⟨Z995,(R Z4746 u76 76),Z995,Z995⟩,⟨(R Z2027 u104 104),Z5221,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2943 113),Z6211,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z359,(R Z4076 u76 76),(R Z7276 u104 104),Z359⟩,⟨(R u26 Z1236 26),Z4864,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2188 u108 108),(R Z5374 u86 86),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3151 127),Z6668,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4256 u86 86),(R Z7500 u88 88),(R Z590 u44 44)⟩,⟨(R u94 Z1480 94),(R Z4965 u76 76),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2395 u102 102),Z5508,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3395,Z6826,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z762 15),Z4496,(R Z7741 u104 104),(R u15 Z762 15)⟩,⟨Z1831,Z5089,Z1831,Z1831⟩,⟨Z2662,Z5837,Z2662,Z2662⟩,⟨Z3642,Z7008,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3689,Z7038,(R u65 Z30 65)⟩,⟨(R u26 Z881 26),(R Z4598 u102 102),(R Z7801 u104 104),(R u26 Z881 26)⟩,⟨Z1894,Z5130,Z1894,Z1894⟩,⟨(R u113 Z2727 113),Z6008,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3886,(R Z7181 u104 104),(R u1 Z211 1)⟩,⟨Z1064,Z4774,Z1064,Z1064⟩,⟨Z2096,(R Z5279 u102 102),Z2096,Z2096⟩,⟨Z2997,(R Z6380 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u1 Z424 1),Z4132,(R Z7317 u88 88),(R u1 Z424 1)⟩,⟨(R (R u26 Z1310 26) u30 30),(R Z4904 u76 76),(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨Z2321,(R Z5402 u86 86),Z2321,Z2321⟩,⟨(R u94 Z3210 94),Z6727,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4306 u86 86),(R (R Z7539 u88 88) u104 104),(R Z692 u30 30)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5022 u76 76) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2479 u44 44),Z5704,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3489,(R Z6887 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,Z7069,(R u65 Z63 65)⟩,⟨Z960,Z4658,(R (R Z7845 u44 44) u108 108),Z960⟩,⟨Z1930,Z5174,Z1930,Z1930⟩,⟨(R Z2777 u56 56),(R (R Z6083 u44 44) u108 108),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z263,Z4002,(R (R Z7208 u88 88) u104 104),Z263⟩,⟨(R Z1098 u30 30),(R Z4794 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2136,Z5308,Z2136,Z2136⟩,⟨(R u127 Z3051 127),Z6548,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z472,Z4174,(R Z7403 u88 88),Z472⟩,⟨(R Z1388 u95 95),(R Z4929 u76 76),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2352,(R Z5445 u102 102),Z2352,Z2352⟩,⟨(R u63 Z3241 63),Z6760,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z715,Z4352,(R (R (R Z7560 u44 44) u88 88) u108 108),Z715⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5047 u76 76),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u113 Z2537 113),Z5788,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3539,Z6934,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,(R Z7094 u88 88),(R u65 Z117 65)⟩,⟨Z979,Z4720,Z979,Z979⟩,⟨Z1950,(R Z5202 u86 86),Z1950,Z1950⟩,⟨(R u127 Z2852 127),Z6148,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4042,(R Z7250 u104 104),(R u79 Z328 79)⟩,⟨(R (R Z1177 u88 88) u95 95),Z4833,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2170,(R Z5344 u86 86),Z2170,Z2170⟩,⟨Z3101,(R (R Z6612 u44 44) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z531 15),(R Z4220 u102 102),(R (R (R Z7469 u44 44) u104 104) u108 108),(R u15 Z531 15)⟩,⟨(R u96 Z1427 96),(R (R Z4948 u76 76) u86 86),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2368,Z5487,Z2368,Z2368⟩,⟨Z3321,(R (R Z6799 u88 88) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z744 79),Z4464,Z7644,(R u79 Z744 79)⟩,⟨Z1813,(R Z5073 u86 86),Z1813,Z1813⟩,⟨(R u49 Z2610 49),(R Z5809 u102 102),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3591,Z6972,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z173,Z3861,Z7148,Z173⟩,⟨Z1004,Z4751,Z1004,Z1004⟩,⟨Z2032,Z5241,Z2032,Z2032⟩,⟨(R u113 Z2953 113),Z6219,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z372,(R Z4092 u76 76),(R (R Z7284 u44 44) u108 108),Z372⟩,⟨(R Z1282 u90 90),(R Z4871 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2229,(R Z5378 u86 86),Z2229,Z2229⟩,⟨(R u127 Z3162 127),(R (R Z6680 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4268 u86 86),(R Z7509 u88 88),(R u15 Z622 15)⟩,⟨Z1491,(R Z4987 u76 76),Z1491,Z1491⟩,⟨(R Z2399 u102 102),(R Z5620 u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3436,(R (R Z6843 u44 44) u108 108),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z786 79),Z4508,Z7747,(R u79 Z786 79)⟩,⟨(R Z1844 u44 44),Z5095,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2671,Z5846,Z2671,Z2671⟩,⟨Z3649,Z7014,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R (R Z7022 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4564,(R (R Z7754 u44 44) u108 108),(R u96 (R u79 Z794 79) 96)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5101,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2681,Z5858,Z2681,Z2681⟩⟩,⟨⟨Z183,Z3874,Z7159,Z183⟩,⟨Z1012,Z4758,Z1012,Z1012⟩,⟨Z2041,Z5254,Z2041,Z2041⟩,⟨Z2965,Z6287,Z2965,Z2965⟩⟩,⟨⟨Z378,(R Z4108 u76 76),Z7292,Z378⟩,⟨(R u26 Z1290 26),Z4879,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2237 u108 108),(R (R Z5384 u86 86) u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3175,Z6695,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z645 79),(R Z4282 u86 86),(R Z7525 u88 88),(R u79 Z645 79)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R Z4995 u76 76),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5637,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3452,Z6855,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3697,Z7044,(R u1 Z36 1)⟩,⟨(R (R Z914 u90 90) u114 114),(R Z4616 u102 102),Z7813,(R (R Z914 u90 90) u114 114)⟩,⟨Z1917,(R Z5157 u102 102),Z1917,Z1917⟩,⟨(R u113 Z2739 113),Z6031,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3976 u76 76),Z7189,(R u65 Z226 65)⟩,⟨Z1075,Z4780,Z1075,Z1075⟩,⟨Z2113,Z5288,Z2113,Z2113⟩,⟨(R (R Z3016 u90 90) u114 114),Z6412,(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z441 65),Z4150,(R (R Z7357 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1363,(R Z4914 u76 76),Z1363,Z1363⟩,⟨Z2338,(R Z5410 u86 86),Z2338,Z2338⟩,⟨(R u94 Z3221 94),Z6735,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R Z697 u30 30),Z4318,(R Z7545 u88 88),(R Z697 u30 30)⟩,⟨Z1712,(R Z5029 u76 76),Z1712,Z1712⟩,⟨(R u49 Z2510 49),(R Z5757 u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3505,Z6905,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3746,Z7080,(R u65 Z68 65)⟩,⟨Z967,Z4678,Z967,Z967⟩,⟨Z1935,Z5183,Z1935,Z1935⟩,⟨Z2806,Z6096,Z2806,Z2806⟩⟩,⟨⟨Z284,(R Z4016 u102 102),(R Z7214 u88 88),Z284⟩,⟨Z1135,Z4801,Z1135,Z1135⟩,⟨Z2145,(R Z5317 u86 86),Z2145,Z2145⟩,⟨(R u127 Z3063 127),Z6563,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z492,(R Z4190 u86 86),(R Z7409 u88 88),Z492⟩,⟨Z1394,(R Z4935 u76 76),Z1394,Z1394⟩,⟨Z2357,Z5471,Z2357,Z2357⟩,⟨(R u127 Z3255 127),Z6767,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4366,(R (R Z7573 u44 44) u108 108),(R u15 Z727 15)⟩,⟨Z1786,Z5058,Z1786,Z1786⟩,⟨(R u49 Z2543 49),(R Z5794 u102 102),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3550,(R Z6946 u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3811,(R (R Z7102 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z984,(R Z4736 u76 76),Z984,Z984⟩,⟨Z2002,Z5212,Z2002,Z2002⟩,⟨(R (R u120 (R (R Z2910 u88 88) u104 104) 120) u128 128),Z6176,(R (R u120 (R (R Z2910 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2910 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4054 u76 76),Z7264,(R u79 Z341 79)⟩,⟨Z1185,Z4844,Z1185,Z1185⟩,⟨Z2181,(R Z5350 u86 86),Z2181,Z2181⟩,⟨(R (R Z3120 u108 108) u128 128),Z6628,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z557 79),Z4238,(R (R Z7481 u44 44) u108 108),(R u79 Z557 79)⟩,⟨(R Z1468 u30 30),(R Z4956 u76 76),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2380,Z5497,Z2380,Z2380⟩,⟨Z3352,(R Z6804 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z751 79),(R Z4478 u102 102),(R (R (R Z7668 u44 44) u104 104) u108 108),(R u79 Z751 79)⟩,⟨Z1819,(R Z5080 u86 86),Z1819,Z1819⟩,⟨(R u113 Z2632 113),Z5819,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3620,(R Z6994 u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,(R (R Z7029 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4576,Z7764,(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5119,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u120 Z2692 120),Z5868,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z190,Z3878,Z7169,Z190⟩,⟨(R Z1019 u88 88),Z4763,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R Z2051 u56 56),Z5269,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u26 Z2981 26),(R (R Z6332 u44 44) u108 108),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4120 u76 76),(R Z7308 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1297 26),Z4888,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2295,(R (R Z5389 u86 86) u102 102),Z2295,Z2295⟩,⟨Z3198,(R Z6717 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z657 79),(R Z4290 u86 86),(R Z7529 u88 88),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5012 u76 76) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5649,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3458,(R Z6866 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3706,Z7051,(R u1 Z40 1)⟩,⟨Z923,Z4632,(R Z7822 u104 104),Z923⟩,⟨(R Z1922 u102 102),(R Z5161 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2753,Z6044,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z237 65),Z3984,Z7200,(R u65 Z237 65)⟩,⟨Z1082,(R Z4786 u86 86),Z1082,Z1082⟩,⟨Z2122,Z5294,Z2122,Z2122⟩,⟨(R u63 Z3023 63),(R (R Z6432 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4156 u102 102),(R (R Z7388 u44 44) u108 108),(R u65 Z450 65)⟩,⟨Z1369,(R Z4920 u76 76),Z1369,Z1369⟩,⟨Z2344,(R Z5417 u86 86),Z2344,Z2344⟩,⟨(R u63 Z3232 63),Z6748,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z706,Z4332,(R (R Z7550 u88 88) u104 104),Z706⟩,⟨Z1735,(R Z5036 u76 76),Z1735,Z1735⟩,⟨(R u113 Z2530 113),Z5769,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3519,(R (R Z6912 u44 44) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z87,Z3760,(R Z7086 u88 88),Z87⟩,⟨Z972,Z4696,Z972,Z972⟩,⟨Z1939,(R Z5193 u86 86),Z1939,Z1939⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6123,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4024,(R Z7220 u104 104),(R (R Z297 u86 86) u102 102)⟩,⟨Z1154,Z4808,Z1154,Z1154⟩,⟨Z2155,(R Z5321 u86 86),Z2155,Z2155⟩,⟨Z3086,(R (R Z6583 u44 44) u108 108),Z3086,Z3086⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4202,Z7422,(R (R Z508 u76 76) u90 90)⟩,⟨Z1402,(R (R Z4940 u76 76) u86 86),Z1402,Z1402⟩,⟨Z2361,(R Z5477 u102 102),Z2361,Z2361⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),Z6776,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R u15 Z732 15),Z4432,Z7604,(R u15 Z732 15)⟩,⟨Z1796,Z5065,Z1796,Z1796⟩,⟨(R u49 Z2548 49),(R Z5798 u102 102),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3569,(R (R Z6952 u88 88) u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z147,Z3823,(R (R Z7132 u44 44) u108 108),Z147⟩,⟨Z988,(R (R Z4742 u76 76) u102 102),Z988,Z988⟩,⟨Z2022,Z5217,Z2022,Z2022⟩,⟨(R u49 Z2921 49),Z6203,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z349,(R Z4064 u76 76),Z7270,Z349⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z4859 u102 102),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R Z2185 u108 108),(R Z5359 u86 86),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3127 63),(R (R Z6655 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4250,(R (R Z7494 u88 88) u104 104),(R Z587 u44 44)⟩,⟨Z1473,(R Z4961 u76 76),Z1473,Z1473⟩,⟨Z2387,Z5502,Z2387,Z2387⟩,⟨Z3392,Z6817,Z3392,Z3392⟩⟩,⟨⟨Z758,Z4488,(R (R Z7736 u44 44) u108 108),Z758⟩,⟨Z1825,(R Z5084 u86 86),Z1825,Z1825⟩,⟨(R u113 Z2636 113),Z5828,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3637,Z7000,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3683,Z7033,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4590 u102 102),(R (R Z7788 u44 44) u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1886,Z5123,Z1886,Z1886⟩,⟨(R u49 Z2706 49),Z5991,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z194,Z3882,Z7175,Z194⟩,⟨Z1025,(R Z4768 u86 86),Z1025,Z1025⟩,⟨(R Z2055 u56 56),Z5276,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2986,(R Z6363 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4127 u86 86),(R (R Z7313 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1304 26),Z4899,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2315,(R Z5396 u86 86),Z2315,Z2315⟩,⟨(R Z3203 u30 30),Z6722,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z671,(R Z4298 u86 86),(R Z7536 u88 88),Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5019 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2476 u44 44),Z5683,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3465,(R (R Z6877 u44 44) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R (R Z7063 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z948,Z4646,(R (R Z7833 u44 44) u108 108),Z948⟩,⟨Z1927,Z5168,Z1927,Z1927⟩,⟨Z2773,Z6072,Z2773,Z2773⟩⟩,⟨⟨Z250,Z3992,(R Z7205 u88 88),Z250⟩,⟨Z1089,(R Z4791 u86 86),Z1089,Z1089⟩,⟨Z2133,Z5301,Z2133,Z2133⟩,⟨(R u127 Z3045 127),Z6539,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u26 Z462 26),Z4168,(R Z7399 u88 88),(R u26 Z462 26)⟩,⟨Z1376,(R Z4925 u76 76),Z1376,Z1376⟩,⟨Z2349,Z5439,Z2349,Z2349⟩,⟨(R u63 Z3236 63),Z6754,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u94 Z711 94),Z4341,(R (R (R Z7557 u44 44) u88 88) u108 108),(R u94 Z711 94)⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z5041 u76 76),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R u113 Z2534 113),Z5775,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3531,(R Z6925 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,(R Z7091 u88 88),(R u1 Z104 1)⟩,⟨Z976,Z4714,Z976,Z976⟩,⟨Z1943,(R (R Z5199 u86 86) u102 102),Z1943,Z1943⟩,⟨(R u127 Z2847 127),Z6139,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4032,Z7235,(R u15 Z308 15)⟩,⟨Z1171,Z4828,Z1171,Z1171⟩,⟨Z2167,(R Z5340 u86 86),Z2167,Z2167⟩,⟨(R Z3096 u44 44),Z6607,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z512,Z4214,(R Z7454 u104 104),Z512⟩,⟨(R u26 Z1410 26),(R (R Z4945 u76 76) u86 86),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2365,Z5483,Z2365,Z2365⟩,⟨Z3317,(R Z6794 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z741 15),Z4452,(R (R Z7626 u44 44) u108 108),(R u15 Z741 15)⟩,⟨Z1800,Z5069,Z1800,Z1800⟩,⟨(R u49 Z2597 49),(R Z5803 u102 102),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3578,(R Z6957 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z161,Z3858,Z7144,Z161⟩,⟨Z998,(R Z4747 u76 76),Z998,Z998⟩,⟨(R Z2028 u104 104),Z5237,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2946 113),Z6212,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z365,(R Z4082 u76 76),(R Z7277 u104 104),Z365⟩,⟨Z1273,Z4866,Z1273,Z1273⟩,⟨Z2189,(R Z5375 u86 86),Z2189,Z2189⟩,⟨(R u127 Z3152 127),(R (R Z6675 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4262 u86 86),(R Z7502 u88 88),(R Z591 u44 44)⟩,⟨(R u94 Z1481 94),(R Z4981 u76 76),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2396 u102 102),(R Z5589 u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3432,Z6828,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z763 15),Z4498,(R (R Z7743 u44 44) u108 108),(R u15 Z763 15)⟩,⟨Z1834,Z5090,Z1834,Z1834⟩,⟨Z2667,Z5839,Z2667,Z2667⟩,⟨Z3644,(R Z7009 u104 104),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3690,(R Z7039 u88 88),(R u65 Z31 65)⟩,⟨(R u26 Z882 26),(R Z4602 u102 102),Z7804,(R u26 Z882 26)⟩,⟨Z1896,Z5134,Z1896,Z1896⟩,⟨(R u113 Z2731 113),(R (R Z6011 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3895,(R (R Z7183 u44 44) u108 108),(R u1 Z212 1)⟩,⟨(R Z1070 u86 86),(R Z4775 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2104,(R Z5280 u102 102),Z2104,Z2104⟩,⟨Z3003,(R (R (R Z6383 u44 44) u88 88) u108 108),Z3003,Z3003⟩⟩,⟨⟨(R u1 Z426 1),Z4138,(R Z7318 u88 88),(R u1 Z426 1)⟩,⟨(R (R u26 Z1311 26) u30 30),(R (R Z4905 u76 76) u86 86),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨Z2326,(R Z5404 u86 86),Z2326,Z2326⟩,⟨Z3211,Z6728,Z3211,Z3211⟩⟩,⟨⟨Z693,(R Z4307 u86 86),(R (R (R Z7541 u44 44) u88 88) u108 108),Z693⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5024 u76 76) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z5753 u102 102),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3491,(R (R Z6896 u44 44) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,Z7070,(R u65 Z64 65)⟩,⟨Z961,Z4660,(R (R Z7847 u44 44) u108 108),Z961⟩,⟨Z1931,Z5176,Z1931,Z1931⟩,⟨Z2778,(R (R Z6084 u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨Z267,Z4004,(R (R (R Z7210 u44 44) u88 88) u108 108),Z267⟩,⟨(R Z1101 u30 30),(R Z4795 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2141,Z5309,Z2141,Z2141⟩,⟨(R u127 Z3056 127),(R (R Z6551 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u26 Z473 26),Z4176,(R (R Z7404 u88 88) u104 104),(R u26 Z473 26)⟩,⟨(R Z1389 u95 95),(R Z4930 u76 76),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2353,Z5450,Z2353,Z2353⟩,⟨(R u63 Z3242 63),Z6761,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u94 Z716 94),Z4354,(R Z7561 u88 88),(R u94 Z716 94)⟩,⟨Z1765,(R Z5050 u76 76),Z1765,Z1765⟩,⟨(R u113 Z2538 113),(R Z5789 u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3540,(R Z6939 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3793,Z7095,(R u65 Z118 65)⟩,⟨Z980,Z4732,Z980,Z980⟩,⟨Z1977,(R Z5203 u86 86),Z1977,Z1977⟩,⟨(R u120 Z2886 120),(R (R Z6151 u44 44) u108 108),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u79 Z331 79),Z4044,(R (R Z7252 u44 44) u108 108),(R u79 Z331 79)⟩,⟨(R (R Z1179 u88 88) u95 95),Z4834,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2171,(R Z5345 u86 86),Z2171,Z2171⟩,⟨Z3106,Z6615,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z550 79),Z4224,(R Z7470 u104 104),(R u79 Z550 79)⟩,⟨Z1429,(R (R Z4950 u76 76) u86 86),Z1429,Z1429⟩,⟨Z2369,Z5490,Z2369,Z2369⟩,⟨Z3322,(R Z6800 u88 88),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z746 79),Z4466,(R Z7645 u104 104),(R u79 Z746 79)⟩,⟨Z1814,(R Z5075 u86 86),Z1814,Z1814⟩,⟨(R u113 Z2621 113),(R Z5810 u102 102),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3593,Z6974,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z174,Z3863,Z7151,Z174⟩,⟨Z1005,(R Z4752 u86 86),Z1005,Z1005⟩,⟨Z2034,Z5243,Z2034,Z2034⟩,⟨(R u113 Z2955 113),Z6228,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z374,(R Z4094 u76 76),(R (R Z7285 u44 44) u108 108),Z374⟩,⟨(R Z1283 u90 90),(R Z4872 u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2230,(R Z5380 u86 86),Z2230,Z2230⟩,⟨(R u127 Z3163 127),(R (R Z6683 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4274 u86 86),(R Z7510 u88 88),(R u15 Z630 15)⟩,⟨(R Z1499 u95 95),(R Z4989 u76 76),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2400 u102 102),(R Z5621 u102 102),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3437,Z6845,Z3437,Z3437⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z4510,(R (R (R Z7749 u44 44) u104 104) u108 108),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1847,Z5096,Z1847,Z1847⟩,⟨(R Z2673 u56 56),Z5848,(R Z2673 u56 56),(R Z2673 u56 56)⟩,⟨Z3651,Z7015,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3665,Z7026,(R u65 Z20 65)⟩,⟨Z811,Z4568,(R (R Z7759 u44 44) u108 108),Z811⟩,⟨(R (R Z1866 u104 104) u108 108),Z5115,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2683,Z5859,Z2683,Z2683⟩⟩,⟨⟨Z186,Z3875,(R (R Z7163 u44 44) u108 108),Z186⟩,⟨Z1016,(R Z4759 u102 102),Z1016,Z1016⟩,⟨Z2043,Z5256,Z2043,Z2043⟩,⟨(R u26 Z2972 26),Z6292,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z379,(R Z4114 u76 76),(R Z7293 u88 88),Z379⟩,⟨(R u26 Z1291 26),Z4881,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2238 u108 108),(R (R Z5385 u86 86) u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3177,Z6703,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z646 79),(R Z4284 u86 86),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u79 Z646 79)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R Z4998 u76 76),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5639,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3454,(R (R Z6858 u44 44) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3699,(R Z7046 u104 104),(R u1 Z37 1)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R Z4618 u102 102),Z7814,(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨(R Z1918 u102 102),(R Z5158 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2743 113),Z6032,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3978,Z7190,(R u65 Z227 65)⟩,⟨Z1077,Z4782,Z1077,Z1077⟩,⟨Z2115,Z5290,Z2115,Z2115⟩,⟨(R (R Z3017 u90 90) u114 114),Z6420,(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4153 u102 102),(R Z7363 u104 104),(R u65 Z446 65)⟩,⟨Z1364,(R Z4916 u76 76),Z1364,Z1364⟩,⟨Z2339,(R Z5411 u86 86),Z2339,Z2339⟩,⟨(R u94 Z3222 94),Z6736,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u94 Z703 94),Z4320,(R (R (R (R Z7547 u44 44) u88 88) u104 104) u108 108),(R u94 Z703 94)⟩,⟨Z1723,(R Z5032 u76 76),Z1723,Z1723⟩,⟨(R u49 Z2514 49),(R Z5760 u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3508,Z6907,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,Z7081,(R u65 Z69 65)⟩,⟨Z969,Z4680,Z969,Z969⟩,⟨Z1936,Z5186,Z1936,Z1936⟩,⟨(R u63 Z2821 63),Z6100,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z294 u86 86),Z4018,Z7215,(R Z294 u86 86)⟩,⟨Z1150,Z4803,Z1150,Z1150⟩,⟨Z2146,(R (R Z5318 u86 86) u102 102),Z2146,Z2146⟩,⟨Z3068,Z6564,Z3068,Z3068⟩⟩,⟨⟨Z503,(R Z4192 u86 86),(R Z7410 u88 88),Z503⟩,⟨(R u26 Z1396 26),(R Z4936 u76 76),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2358,Z5472,Z2358,Z2358⟩,⟨(R u127 Z3257 127),Z6769,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4368,(R (R Z7592 u44 44) u108 108),(R u15 Z728 15)⟩,⟨Z1787,Z5060,Z1787,Z1787⟩,⟨(R u49 Z2544 49),(R Z5795 u102 102),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3563,(R Z6947 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,Z7104,(R u65 Z130 65)⟩,⟨Z985,(R Z4738 u76 76),Z985,Z985⟩,⟨Z2015,(R Z5213 u102 102),Z2015,Z2015⟩,⟨(R (R u120 (R (R Z2911 u88 88) u104 104) 120) u128 128),Z6184,(R (R u120 (R (R Z2911 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2911 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4058 u76 76) u86 86),(R Z7265 u104 104),(R u79 Z343 79)⟩,⟨Z1188,Z4845,Z1188,Z1188⟩,⟨Z2182,(R Z5351 u86 86),Z2182,Z2182⟩,⟨(R (R Z3122 u108 108) u128 128),(R (R (R Z6635 u44 44) u104 104) u108 108),(R (R Z3122 u108 108) u128 128),(R (R Z3122 u108 108) u128 128)⟩⟩,⟨⟨(R Z562 u76 76),Z4240,(R (R Z7482 u44 44) u108 108),(R Z562 u76 76)⟩,⟨(R Z1469 u30 30),(R (R Z4957 u76 76) u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2381,Z5498,Z2381,Z2381⟩,⟨Z3357,(R Z6805 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z753 79),Z4482,(R (R Z7679 u44 44) u108 108),(R u79 Z753 79)⟩,⟨Z1821,(R Z5081 u86 86),Z1821,Z1821⟩,⟨(R u113 Z2633 113),Z5821,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3632,(R (R Z6996 u44 44) u108 108),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R (R Z7030 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4582,Z7765,(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5120,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2693,Z5871,Z2693,Z2693⟩⟩,⟨⟨(R Z191 u76 76),Z3879,Z7171,(R Z191 u76 76)⟩,⟨(R Z1021 u88 88),Z4764,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2052,Z5272,Z2052,Z2052⟩,⟨Z2982,Z6335,Z2982,Z2982⟩⟩,⟨⟨(R Z401 u104 104),Z4122,(R Z7310 u88 88),(R Z401 u104 104)⟩,⟨(R u26 Z1298 26),Z4890,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2300,(R Z5390 u86 86),Z2300,Z2300⟩,⟨(R Z3199 u30 30),Z6718,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4292 u86 86),(R Z7530 u88 88),(R u79 Z659 79)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5013 u76 76),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5668,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3460,(R (R Z6869 u44 44) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,Z7052,(R u1 Z41 1)⟩,⟨Z926,Z4634,(R (R (R Z7823 u44 44) u104 104) u108 108),Z926⟩,⟨Z1923,(R Z5163 u102 102),Z1923,Z1923⟩,⟨Z2761,Z6052,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z239 65),(R Z3986 u86 86),Z7201,(R u65 Z239 65)⟩,⟨Z1083,(R Z4787 u86 86),Z1083,Z1083⟩,⟨Z2125,Z5296,Z2125,Z2125⟩,⟨(R u63 Z3024 63),(R (R Z6475 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4158,(R (R Z7389 u44 44) u108 108),(R u65 Z452 65)⟩,⟨Z1370,(R (R Z4921 u76 76) u86 86),Z1370,Z1370⟩,⟨Z2345,Z5435,Z2345,Z2345⟩,⟨(R u63 Z3233 63),(R Z6750 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z708,(R Z4334 u102 102),(R (R Z7551 u88 88) u104 104),Z708⟩,⟨Z1736,(R Z5037 u76 76),Z1736,Z1736⟩,⟨(R u113 Z2531 113),Z5770,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3525,Z6915,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z88,Z3761,(R Z7087 u88 88),Z88⟩,⟨Z973,Z4704,Z973,Z973⟩,⟨Z1940,(R Z5195 u86 86),Z1940,Z1940⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6131,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4026,(R (R Z7222 u44 44) u108 108),(R (R Z298 u86 86) u102 102)⟩,⟨Z1155,Z4809,Z1155,Z1155⟩,⟨Z2156,(R Z5323 u86 86),Z2156,Z2156⟩,⟨Z3093,(R (R Z6584 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4204,(R (R Z7429 u44 44) u108 108),(R (R Z509 u76 76) u90 90)⟩,⟨Z1404,(R (R Z4942 u76 76) u86 86),Z1404,Z1404⟩,⟨Z2362,(R Z5479 u102 102),Z2362,Z2362⟩,⟨(R u63 Z3265 63),(R Z6779 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4434 u102 102),Z7608,(R u15 Z734 15)⟩,⟨Z1797,Z5066,Z1797,Z1797⟩,⟨(R u49 Z2549 49),(R Z5800 u102 102),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3572,(R (R (R Z6954 u44 44) u88 88) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z158,Z3830,Z7133,Z158⟩,⟨Z989,(R Z4743 u76 76),Z989,Z989⟩,⟨(R Z2024 u104 104),Z5218,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2932 49),Z6204,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z353,(R Z4070 u76 76),(R (R (R Z7273 u44 44) u104 104) u108 108),Z353⟩,⟨(R (R Z1208 u32 32) u56 56),Z4860,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R Z2186 u108 108),(R Z5361 u86 86),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3128 63),(R (R Z6656 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4252,(R (R (R Z7496 u44 44) u88 88) u108 108),(R Z588 u44 44)⟩,⟨(R u94 Z1478 94),(R Z4962 u76 76),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2390,Z5504,Z2390,Z2390⟩,⟨Z3393,(R Z6822 u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z759 15),Z4490,Z7738,(R u15 Z759 15)⟩,⟨Z1828,(R Z5086 u86 86),Z1828,Z1828⟩,⟨Z2647,Z5833,Z2647,Z2647⟩,⟨Z3639,(R (R Z7004 u44 44) u108 108),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3684,Z7036,(R u65 Z28 65)⟩,⟨Z864,(R Z4592 u102 102),(R (R (R Z7798 u44 44) u104 104) u108 108),Z864⟩,⟨Z1892,Z5126,Z1892,Z1892⟩,⟨(R u49 Z2707 49),Z5992,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3883,Z7176,(R u1 Z200 1)⟩,⟨Z1046,Z4771,Z1046,Z1046⟩,⟨Z2083,(R Z5277 u102 102),Z2083,Z2083⟩,⟨Z2992,(R Z6372 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z411 1),(R Z4128 u86 86),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u1 Z411 1)⟩,⟨(R u26 Z1308 26),Z4900,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2318,(R Z5399 u86 86),Z2318,Z2318⟩,⟨Z3208,(R Z6724 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z680,(R Z4300 u86 86),(R Z7537 u88 88),Z680⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5020 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2477 u44 44),Z5694,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3467,Z6884,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3721,Z7067,(R u1 Z45 1)⟩,⟨Z949,Z4648,(R (R Z7836 u44 44) u108 108),Z949⟩,⟨Z1928,Z5171,Z1928,Z1928⟩,⟨(R Z2774 u56 56),(R Z6076 u104 104),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨Z261,Z3998,(R Z7206 u88 88),Z261⟩,⟨Z1092,(R Z4792 u86 86),Z1092,Z1092⟩,⟨Z2134,Z5303,Z2134,Z2134⟩,⟨(R u127 Z3049 127),Z6540,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u26 Z465 26),Z4170,(R Z7401 u88 88),(R u26 Z465 26)⟩,⟨Z1377,(R Z4927 u76 76),Z1377,Z1377⟩,⟨Z2350,Z5441,Z2350,Z2350⟩,⟨(R u63 Z3237 63),Z6756,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z712,Z4343,(R (R (R Z7558 u44 44) u88 88) u108 108),Z712⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5043 u76 76),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u113 Z2535 113),Z5779,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3536,(R (R Z6927 u44 44) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3771,(R Z7092 u88 88),(R u65 Z115 65)⟩,⟨Z977,Z4716,Z977,Z977⟩,⟨Z1944,(R Z5200 u86 86),Z1944,Z1944⟩,⟨(R u127 Z2849 127),Z6140,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4034,Z7237,(R u15 Z309 15)⟩,⟨Z1174,(R Z4829 u102 102),Z1174,Z1174⟩,⟨Z2168,(R Z5342 u86 86),Z2168,Z2168⟩,⟨(R Z3097 u44 44),Z6608,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z518 15),Z4216,Z7464,(R u15 Z518 15)⟩,⟨Z1414,(R (R Z4946 u76 76) u86 86),Z1414,Z1414⟩,⟨Z2366,Z5484,Z2366,Z2366⟩,⟨Z3318,(R Z6796 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z742 79),Z4454,Z7629,(R u79 Z742 79)⟩,⟨Z1808,Z5071,Z1808,Z1808⟩,⟨(R u49 Z2598 49),(R Z5806 u102 102),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3579,(R Z6958 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z164,Z3859,(R Z7145 u104 104),Z164⟩,⟨Z999,(R Z4749 u76 76),Z999,Z999⟩,⟨Z2029,(R Z5238 u102 102),Z2029,Z2029⟩,⟨(R u113 Z2947 113),(R (R Z6215 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z366,(R (R Z4086 u76 76) u102 102),(R (R Z7278 u44 44) u108 108),Z366⟩,⟨Z1274,(R Z4868 u102 102),Z1274,Z1274⟩,⟨(R Z2212 u44 44),(R Z5376 u86 86),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3153 127),(R (R Z6676 u44 44) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z618,(R Z4264 u86 86),(R (R Z7505 u88 88) u104 104),Z618⟩,⟨(R u94 Z1482 94),(R (R Z4982 u76 76) u102 102),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2397,Z5594,Z2397,Z2397⟩,⟨Z3433,Z6839,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z765 15),Z4500,Z7744,(R u15 Z765 15)⟩,⟨Z1837,(R Z5093 u102 102),Z1837,Z1837⟩,⟨(R Z2668 u56 56),Z5843,(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3645,(R (R Z7011 u44 44) u108 108),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3691,Z7040,(R u65 Z32 65)⟩,⟨Z887,(R Z4604 u102 102),Z7807,Z887⟩,⟨Z1897,(R Z5148 u102 102),Z1897,Z1897⟩,⟨(R u113 Z2732 113),(R (R Z6012 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z3911 u86 86),Z7184,(R u1 Z213 1)⟩,⟨(R Z1071 u86 86),Z4776,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2108,(R Z5281 u102 102),Z2108,Z2108⟩,⟨(R Z3012 u114 114),(R (R (R Z6384 u44 44) u88 88) u108 108),(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u65 Z434 65),Z4140,(R Z7319 u88 88),(R u65 Z434 65)⟩,⟨(R (R u26 Z1314 26) u30 30),(R Z4906 u76 76),(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨Z2328,(R Z5406 u86 86),Z2328,Z2328⟩,⟨(R u94 Z3212 94),Z6730,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4308 u86 86),(R Z7542 u88 88),(R Z694 u30 30)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5025 u76 76) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z5754 u102 102),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3496,Z6900,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,Z7072,(R u65 Z65 65)⟩,⟨Z964,Z4668,Z7851,Z964⟩,⟨Z1932,Z5177,Z1932,Z1932⟩,⟨(R Z2779 u56 56),Z6087,(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z270,Z4010,(R Z7211 u88 88),Z270⟩,⟨(R Z1102 u30 30),(R Z4797 u86 86),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2142,Z5312,Z2142,Z2142⟩,⟨(R u127 Z3057 127),(R (R Z6552 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u26 Z475 26),Z4184,(R (R (R Z7406 u44 44) u88 88) u108 108),(R u26 Z475 26)⟩,⟨(R Z1390 u95 95),(R Z4931 u76 76),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2354,Z5452,Z2354,Z2354⟩,⟨(R u63 Z3247 63),Z6763,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u94 Z717 94),Z4356,(R Z7562 u88 88),(R u94 Z717 94)⟩,⟨Z1770,(R Z5052 u76 76),Z1770,Z1770⟩,⟨(R u113 Z2539 113),(R Z5790 u102 102),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3542,(R (R Z6941 u44 44) u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,Z7097,(R u65 Z126 65)⟩,⟨Z981,(R Z4733 u76 76),Z981,Z981⟩,⟨Z1978,(R Z5204 u86 86),Z1978,Z1978⟩,⟨(R (R u120 (R Z2906 u104 104) 120) u128 128),(R (R Z6152 u44 44) u108 108),(R (R u120 (R Z2906 u104 104) 120) u128 128),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u79 Z334 79),Z4046,Z7256,(R u79 Z334 79)⟩,⟨(R (R Z1180 u88 88) u95 95),Z4836,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2172,(R Z5346 u86 86),Z2172,Z2172⟩,⟨Z3112,Z6616,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z551 79),Z4228,(R Z7471 u104 104),(R u79 Z551 79)⟩,⟨(R u96 Z1438 96),(R (R Z4951 u76 76) u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2375,Z5492,Z2375,Z2375⟩,⟨Z3324,(R (R (R Z6801 u44 44) u88 88) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z747 79),Z4468,(R (R Z7647 u44 44) u108 108),(R u79 Z747 79)⟩,⟨Z1815,(R Z5076 u86 86),Z1815,Z1815⟩,⟨(R u113 Z2622 113),(R Z5812 u102 102),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3594,(R Z6975 u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z177,Z3866,(R (R (R Z7153 u44 44) u104 104) u108 108),Z177⟩,⟨Z1006,Z4753,Z1006,Z1006⟩,⟨Z2035,Z5246,Z2035,Z2035⟩,⟨(R u113 Z2956 113),Z6232,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z375,(R Z4096 u76 76),(R (R Z7286 u44 44) u108 108),Z375⟩,⟨(R Z1285 u90 90),(R Z4874 u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2231,(R Z5381 u86 86),Z2231,Z2231⟩,⟨(R u127 Z3164 127),(R (R Z6684 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4276 u86 86),(R Z7522 u88 88),(R u15 Z632 15)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z4990 u76 76),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨Z2401,(R Z5624 u102 102),Z2401,Z2401⟩,⟨Z3445,(R Z6849 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z788 79),Z4512,(R Z7751 u104 104),(R u79 Z788 79)⟩,⟨Z1848,Z5097,Z1848,Z1848⟩,⟨(R u120 Z2678 120),Z5849,(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3654,(R (R (R Z7017 u44 44) u104 104) u108 108),Z3654,Z3654⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31832 ok31832)
