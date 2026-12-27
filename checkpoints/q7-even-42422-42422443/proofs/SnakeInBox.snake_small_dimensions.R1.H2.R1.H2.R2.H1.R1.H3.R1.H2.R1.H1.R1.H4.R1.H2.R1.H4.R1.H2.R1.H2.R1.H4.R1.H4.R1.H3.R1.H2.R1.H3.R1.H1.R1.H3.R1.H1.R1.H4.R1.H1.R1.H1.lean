import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s32431 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506545) (lf 801731996492808228) (lf 90117)) (node (lf 1826971) (lf 138550545711128) (lf 1826971) (lf 1826971)) (node (lf 8043708269824413548682) (lf 8265069186607118663734) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577880243) (lf 1098983324787834936) (lf 16577880243) (lf 16577880243))) (node (node (lf 79791760605869319544422404) (lf 89620667236380) (lf 8707664934791293583398) (lf 79791760605869319544422404)) (node (lf 11745452171) (lf 1008905283047260188) (lf 11745452171) (lf 11745452171)) (node (lf 53332287348809) (lf 16912449608) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329235005) (lf 6567671468958578475016) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 44531361882121) (lf 1597512) (lf 990893079265771576) (lf 44531361882121)) (node (lf 31339772698647) (lf 864793387331960872) (lf 31339772698647) (lf 31339772698647)) (node (lf 9445746397716005191840) (lf 1004421473286946824) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3318163) (lf 882780298319200264) (lf 3318163) (lf 3318163))) (node (node (lf 84628054144109948558278664) (lf 7084387473004291375120) (lf 1098987168514834502) (lf 84628054144109948558278664)) (node (lf 1564847) (lf 131953073193006) (lf 1564847) (lf 1564847)) (node (lf 16040943787) (lf 129755190755364) (lf 16040943787) (lf 16040943787)) (node (lf 3277117) (lf 7969822179145682452492) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1597575) (lf 3359103) (lf 97860561813540) (lf 1597575)) (node (lf 6509830161) (lf 1008911876090232856) (lf 6509830161) (lf 6509830161)) (node (lf 1062962225558880396) (lf 13691732026) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16443547829) (lf 972885284470063172) (lf 16443547829) (lf 16443547829))) (node (node (lf 13624254603) (lf 119857706909736) (lf 8117450189224807006246) (lf 13624254603)) (node (lf 11142328850567594852366) (lf 927827290380369948) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 120410684874907) (lf 1135026966556016730) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606975708) (lf 7453151213295266594824) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3422773267) (lf 15033720928) (lf 7969903268128231079992) (lf 3422773267)) (node (lf 9076653869361651925158) (lf 119852807815208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990887) (lf 1004410478438940684) (lf 1990887) (lf 1990887)) (node (lf 3522833) (lf 7969885227341442498568) (lf 3522833) (lf 3522833))) (node (node (lf 14698111123) (lf 927853683088670736) (lf 14698111123) (lf 14698111123)) (node (lf 1663171) (lf 105565196451904) (lf 1663171) (lf 1663171)) (node (lf 15906726093) (lf 945860936248999974) (lf 15906726093) (lf 15906726093)) (node (lf 3211591) (lf 747678904554389524) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9463472261) (lf 98966986424336) (lf 891820483057057828) (lf 9463472261)) (node (lf 1466531) (lf 14362001432) (lf 1466531) (lf 1466531)) (node (lf 62128917192783) (lf 1008918479602712640) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023669) (lf 111063492853834) (lf 2023669) (lf 2023669))) (node (node (lf 9731940491) (lf 837769597188259894) (lf 828755795293700138) (lf 9731940491)) (node (lf 131954281660560) (lf 131951865233436) (lf 131954281660560) (lf 131954281660560)) (node (lf 139103053766861) (lf 131956025983066) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056431) (lf 972852292208590856) (lf 2056431) (lf 2056431))) (node (node (lf 10182728842672787832836) (lf 9663873040) (lf 107757508788284) (lf 10182728842672787832836)) (node (lf 1531963) (lf 16912449576) (lf 1531963) (lf 1531963)) (node (lf 1941733) (lf 1004403881905946644) (lf 1941733) (lf 1941733)) (node (lf 3440927) (lf 9003001974662858768392) (lf 3440927) (lf 3440927))) (node (node (lf 85837127663781805736280076) (lf 98966515712024) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217785703672605851654) (lf 123158993993824) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449731119) (lf 1004421475568648234) (lf 7449731119) (lf 7449731119)) (node (lf 3342675) (lf 7231952420594004721684) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13355835527) (lf 105564055535640) (lf 1099008059235991588) (lf 13355835527)) (node (lf 1035923583015338118) (lf 1080949679992406044) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1089990970752647314) (lf 9298167925027583557696) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599027) (lf 1004421478253002834) (lf 16980599027) (lf 16980599027))) (node (node (lf 3154255887) (lf 981886984287633466) (lf 9002839868166017318962) (lf 3154255887)) (node (lf 8929043885775664726162) (lf 105565196386344) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778319) (lf 1004393985495842824) (lf 778319) (lf 778319)) (node (lf 2105597) (lf 765686708812726280) (lf 2105597) (lf 2105597))) (node (node (lf 3691175955) (lf 927820693310341136) (lf 7969885260326791331908) (lf 3691175955)) (node (lf 9224227823600260169882) (lf 105564793733166) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781927) (lf 122607894986788) (lf 16577781927) (lf 16577781927)) (node (lf 3309867) (lf 6272640659568023879692) (lf 3309867) (lf 3309867))) (node (node (lf 270363) (lf 327704) (lf 270363) (lf 270363)) (node (lf 44535120437257) (lf 1135039059573309552) (lf 44535120437257) (lf 44535120437257)) (node (lf 1657395039200706640) (lf 1098983324385181746) (lf 1657395039200706640) (lf 1657395039200706640)) (node (lf 3514795) (lf 7305793440084505690132) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 90119) (lf 3277173) (lf 909818389160312868) (lf 90119)) (node (lf 1564815) (lf 1008906378532012056) (lf 1564815) (lf 1564815)) (node (lf 121509793849541) (lf 123157516910646) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007157) (lf 12818448444) (lf 2007157) (lf 2007157))) (node (node (lf 9195012228) (lf 981874339434151964) (lf 828753596270444582) (lf 9195012228)) (node (lf 15771984011) (lf 7084369465202851627036) (lf 15771984011) (lf 15771984011)) (node (lf 15101272279) (lf 1135030259721961544) (lf 15101272279) (lf 15101272279)) (node (lf 114852675792889672658288700) (lf 7305541231908302716936) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10035389081661512728584) (lf 113263389204558) (lf 7453367412465659838520) (lf 10035389081661512728584)) (node (lf 65424633258007) (lf 1135009369000722472) (lf 65424633258007) (lf 65424633258007)) (node (lf 942181) (lf 1098983321566609416) (lf 942181) (lf 942181)) (node (lf 3260681) (lf 972852292208787464) (lf 3260681) (lf 3260681))) (node (node (lf 84628054252200188107194376) (lf 7600923328666862616592) (lf 1098989367538090058) (lf 84628054252200188107194376)) (node (lf 11806492703664705601592) (lf 100067638313014) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9224444023324234301610) (lf 860280998456541222) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440961) (lf 972854491232043020) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 891813885987192868) (lf 7158066364012550996100)) (node (lf 15100813469) (lf 113254932742168) (lf 15100813469) (lf 15100813469)) (node (lf 44535523139655) (lf 138550948364346) (lf 44535523139655) (lf 44535523139655)) (node (lf 7986896951) (lf 1062957277017636932) (lf 7986896951) (lf 7986896951))) (node (node (lf 13624369291) (lf 107214061240366) (lf 8707773021182350671910) (lf 13624369291)) (node (lf 16040452267) (lf 1080949679992668188) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956933029675162) (lf 123159127523406) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 8707529810309797806088) (lf 1056891) (lf 1056891))) (node (node (lf 10403094675) (lf 1008923975214694486) (lf 990893079265935416) (lf 10403094675)) (node (lf 1515577) (lf 113263388508200) (lf 1515577) (lf 1515577)) (node (lf 1925315) (lf 945860934504169484) (lf 1925315) (lf 1925315)) (node (lf 3293461) (lf 8117477194329896861704) (lf 3293461) (lf 3293461))) (node (node (lf 8043618171440365453450) (lf 113259361976336) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1459205866317692932) (lf 1008911881727639616) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 139104127590605) (lf 1004423674323501094) (lf 139104127590605) (lf 139104127590605)) (node (lf 3162443) (lf 81369229459476) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221601413) (lf 107212047974416) (lf 1098986069003108388) (lf 13221601413)) (node (lf 1315106069256880132) (lf 16912449560) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 53331750363153) (lf 8855365002464456196160) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007257) (lf 1004423676739420234) (lf 2007257) (lf 2007257))) (node (node (lf 9731940485) (lf 13087719478) (lf 1098971775351881770) (lf 9731940485)) (node (lf 11289668611578869858322) (lf 8855446047466539712540) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 123709890863261) (lf 138554572243056) (lf 123709890863261) (lf 123709890863261)) (node (lf 2023647) (lf 6272640657369000624136) (lf 2023647) (lf 2023647))) (node (node (lf 1243008891927830532) (lf 810733704497561616) (lf 1098986069003108412) (lf 1243008891927830532)) (node (lf 67623924883483) (lf 837768498414829614) (lf 67623924883483) (lf 67623924883483)) (node (lf 15906676933) (lf 122605479264276) (lf 15906676933) (lf 15906676933)) (node (lf 3195173) (lf 6789068428839538032652) (lf 3195173) (lf 3195173))) (node (node (lf 121506572230805) (lf 85766739034136) (lf 121506572230805) (lf 121506572230805)) (node (lf 1035945575865442498) (lf 1008919578309034062) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175194287) (lf 860288695843356722) (lf 16175194287) (lf 16175194287)) (node (lf 3440987) (lf 7969822183543728963604) (lf 3440987) (lf 3440987)))) (node (node (node (lf 7305658333200028598407) (lf 117658683621400) (lf 7231889380094826070054) (lf 7305658333200028598407)) (node (lf 31338833174537) (lf 7084333436405832597532) (lf 31338833174537) (lf 31338833174537)) (node (lf 65426781003799) (lf 123158993305672) (lf 65426781003799) (lf 65426781003799)) (node (lf 16846315739) (lf 1099000918718709842) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301985295) (lf 105564055601216) (lf 882803388868755506) (lf 5301985295)) (node (lf 134702591025331) (lf 1474600) (lf 134702591025331) (lf 134702591025331)) (node (lf 1827023) (lf 1004403881100640264) (lf 1827023) (lf 1827023)) (node (lf 2105585) (lf 7748434226463977652232) (lf 2105585) (lf 2105585))) (node (node (lf 14429642899) (lf 1134986279256391696) (lf 945863679390908484) (lf 14429642899)) (node (lf 68723839311901) (lf 11677532206) (lf 68723839311901) (lf 68723839311901)) (node (lf 16108011748) (lf 122608700391460) (lf 16108011748) (lf 16108011748)) (node (lf 3506479) (lf 7231871351402665394188) (lf 3506479) (lf 3506479))) (node (node (lf 221199) (lf 11677319192) (lf 221199) (lf 221199)) (node (lf 12101460473106039078920) (lf 918839889314185270) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2105585) (lf 1004410481391730744) (lf 2105585) (lf 2105585)) (node (lf 3342691) (lf 7969885233938512265236) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1062940778772611108) (lf 1106053)) (node (lf 2214830105) (lf 102259413696536) (lf 2214830105) (lf 2214830105)) (node (lf 121509793849485) (lf 864793387868880954) (lf 121509793849485) (lf 121509793849485)) (node (lf 204517015437412) (lf 134155384815676) (lf 204517015437412) (lf 204517015437412))) (node (node (lf 1812045835) (lf 12080930856) (lf 882796790993616934) (lf 1812045835)) (node (lf 1941645) (lf 8855274910680699322396) (lf 1941645) (lf 1941645)) (node (lf 104576584825608357357961242) (lf 1080977173957705806) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245789) (lf 7969624018563054534664) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 9731940489) (lf 119860458971226) (lf 8707746009480191049784) (lf 9731940489)) (node (lf 101717107957927) (lf 12885426216) (lf 101717107957927) (lf 101717107957927)) (node (lf 942187) (lf 122604942032908) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 7305793433487435923464) (lf 3244301) (lf 3244301))) (node (node (lf 3959644171) (lf 8855301925681393827856) (lf 1062968266563715152) (lf 3959644171)) (node (lf 12953526433) (lf 1080963978207559734) (lf 12953526433) (lf 12953526433)) (node (lf 13429788193594314408036) (lf 105014501015590) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3547567) (lf 891789697402585100) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 105564055560256) (lf 972878680487821348) (lf 2483101701)) (node (lf 1008911880453062800) (lf 123151745351704) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1071978770998051014) (lf 927847081589669952) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023655) (lf 909835989198389318) (lf 2023655) (lf 2023655))) (node (node (lf 15944059559947) (lf 102266662314042) (lf 1098969576328790054) (lf 15944059559947)) (node (lf 1581231) (lf 1008918477186793500) (lf 1581231) (lf 1581231)) (node (lf 68725987057755) (lf 8855446074954330406990) (lf 68725987057755) (lf 68725987057755)) (node (lf 974959) (lf 801715503818375176) (lf 974959) (lf 974959))) (node (node (lf 14161207443) (lf 1080987068958376032) (lf 9002956965054864048184) (lf 14161207443)) (node (lf 35737953443865) (lf 138552156323880) (lf 35737953443865) (lf 35737953443865)) (node (lf 8929278100447367282850) (lf 1004423672578670604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473689) (lf 990866690986868744) (lf 3473689) (lf 3473689))) (node (node (lf 33537319477261) (lf 9298086833846011674640) (lf 33537319477261) (lf 33537319477261)) (node (lf 125358017388738) (lf 1474632) (lf 125358017388738) (lf 125358017388738)) (node (lf 9298240007368016167116) (lf 1004400584847409194) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3359055) (lf 8707610881700160389140) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617319431) (lf 1080971122617221136) (lf 945866977925742628) (lf 2617319431)) (node (lf 56628003282983) (lf 783712100156768284) (lf 56628003282983) (lf 56628003282983)) (node (lf 1728595) (lf 123158187999296) (lf 1728595) (lf 1728595)) (node (lf 2105529) (lf 118760074313808) (lf 2105529) (lf 2105529))) (node (node (lf 10537246853) (lf 1080971125167358006) (lf 909820588586516522) (lf 10537246853)) (node (lf 102816619602099) (lf 864786790262095912) (lf 102816619602099) (lf 102816619602099)) (node (lf 1008927827197264028) (lf 107764958093380) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 9445859000902036996286) (lf 747672310303211528) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85771907383428) (lf 85771570872336) (lf 115454224498748) (lf 85771907383428)) (node (lf 102816351084699) (lf 927840490962403374) (lf 102816351084699) (lf 102816351084699)) (node (lf 13208400242012120989734) (lf 1062954525352886292) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3326245) (lf 7969660049559096819724) (lf 3326245) (lf 3326245))) (node (node (lf 121506840682637) (lf 1080949679992307736) (lf 121506840682637) (lf 121506840682637)) (node (lf 8486466157489704943750) (lf 14631207002) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911023) (lf 1004410480989077554) (lf 16040911023) (lf 16040911023)) (node (lf 3244381) (lf 882786895388966932) (lf 3244381) (lf 3244381)))) (node (node (node (lf 22541129293829) (lf 131952334995480) (lf 8117333095634495160358) (lf 22541129293829)) (node (lf 1400875) (lf 819754098697355292) (lf 1400875) (lf 1400875)) (node (lf 119311441649815) (lf 963883575726948424) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846119099) (lf 1098997069152944216) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892722831) (lf 12886237248) (lf 1098976173398556722) (lf 13892722831)) (node (lf 134152768102578) (lf 837769590141796392) (lf 134152768102578) (lf 134152768102578)) (node (lf 106389051217826615441096736) (lf 1004411577682149384) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 17248821441) (lf 7305739390291907379208) (lf 17248821441) (lf 17248821441))) (node (node (lf 963870385950048390) (lf 864790094165835792) (lf 1098986069003206724) (lf 963870385950048390)) (node (lf 1564735) (lf 13691633710) (lf 1564735) (lf 1564735)) (node (lf 7449960491) (lf 122609103093796) (lf 7449960491) (lf 7449960491)) (node (lf 3277107) (lf 9002758782482003574796) (lf 3277107) (lf 3277107))) (node (node (lf 1319067) (lf 12080185368) (lf 1319067) (lf 1319067)) (node (lf 12175328513094792527882) (lf 9298023804341949300790) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7986896947) (lf 1004413779926663224) (lf 7986896947) (lf 7986896947)) (node (lf 3260781) (lf 990873288056635412) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 909820588183601188) (lf 1597573)) (node (lf 2214797329) (lf 112163071459352) (lf 2214797329) (lf 2214797329)) (node (lf 130305886822541) (lf 8265006138411358617658) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662517) (lf 107764957970500) (lf 16443662517) (lf 16443662517))) (node (node (lf 5033517067) (lf 13691543592) (lf 990883183661121574) (lf 5033517067)) (node (lf 61026049810471) (lf 8043645193033766928412) (lf 61026049810471) (lf 61026049810471)) (node (lf 138003542139083) (lf 16107798640) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224653533) (lf 6789068426640514777096) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1204243) (lf 1080977173353726030) (lf 8117459206319666413624) (lf 1204243)) (node (lf 135802102669479) (lf 13690798120) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990885) (lf 860288693293219852) (lf 1990885) (lf 1990885)) (node (lf 3375377) (lf 8707745983091911983112) (lf 3375377) (lf 3375377))) (node (node (lf 10537361547) (lf 9664266256) (lf 1099008059235991632) (lf 10537361547)) (node (lf 614467) (lf 112162669756474) (lf 614467) (lf 614467)) (node (lf 1639378441399517284) (lf 909832139229970470) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3260741) (lf 990868890010124300) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630618117) (lf 734172510832263184) (lf 5369200676) (lf 4630618117)) (node (lf 352291) (lf 123158993305624) (lf 352291) (lf 352291)) (node (lf 8781650092016033906830) (lf 1080969471201968192) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880247) (lf 1004418178912763974) (lf 16577880247) (lf 16577880247))) (node (node (lf 1206973497100812292) (lf 123157383241824) (lf 9002812842170206535722) (lf 1206973497100812292)) (node (lf 1581201) (lf 8855364982673246896156) (lf 1581201) (lf 1581201)) (node (lf 1567305453124927516) (lf 123159664394326) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2105583) (lf 891787497707962376) (lf 2105583) (lf 2105583))) (node (node (lf 7748434236364146507923) (lf 98965710372880) (lf 8707854095871248138296) (lf 7748434236364146507923)) (node (lf 12416639157) (lf 14362001448) (lf 12416639157) (lf 12416639157)) (node (lf 7315693605) (lf 105013292859412) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 8117513223126915891208) (lf 3391773) (lf 3391773))) (node (node (lf 51131384569869) (lf 138548129792016) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630279) (lf 138550545711176) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 1004410480452206634) (lf 7584211023) (lf 7584211023)) (node (lf 3162451) (lf 7453250299084138692628) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10134560903) (lf 13086556184) (lf 120952453726244) (lf 10134560903)) (node (lf 88859811120682653817520134) (lf 864776894657396764) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 133605361377491) (lf 8855401031261475225664) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615707) (lf 129755190755408) (lf 8389615707) (lf 8389615707))) (node (node (lf 7526974222789667537028) (lf 102265520717882) (lf 972870983906623530) (lf 7526974222789667537028)) (node (lf 133603213615283) (lf 981880382318559272) (lf 133603213615283) (lf 133603213615283)) (node (lf 1135030266232406172) (lf 1004384089891045384) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 8658067521) (lf 6789167505832317108232) (lf 8658067521) (lf 8658067521))) (node (node (lf 98966516703364) (lf 837748699420753936) (lf 134148203872316) (lf 98966516703364)) (node (lf 855786745484361882) (lf 100067235512366) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892519) (lf 105014769303588) (lf 1892519) (lf 1892519)) (node (lf 3457321) (lf 76969840771084) (lf 3457321) (lf 3457321))) (node (node (lf 990879889489084564) (lf 105557411561496) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 48933703852103) (lf 1135024765922148438) (lf 48933703852103) (lf 48933703852103)) (node (lf 1657395039200723052) (lf 1004418177570586674) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3408225) (lf 945837291111677972) (lf 3408225) (lf 3408225)))) (node (node (node (lf 40134926082057) (lf 98966986522652) (lf 7231925408891845099558) (lf 40134926082057)) (node (lf 10994736881380318601250) (lf 112162266906652) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 9076798002144061571222) (lf 14362001480) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926889558077) (lf 1099008064269221996) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 13892706439) (lf 1080969474624847936) (lf 9003074055346641010738) (lf 13892706439)) (node (lf 134152768102548) (lf 12214255656) (lf 134152768102548) (lf 134152768102548)) (node (lf 141302345474265) (lf 122604673957896) (lf 141302345474265) (lf 141302345474265)) (node (lf 3227907) (lf 7969822176946659196936) (lf 3227907) (lf 3227907))) (node (node (lf 48932092846101) (lf 12080775184) (lf 909835981749305414) (lf 48932092846101)) (node (lf 516143) (lf 9298086850338686091310) (lf 516143) (lf 516143)) (node (lf 16846266603) (lf 118760074313764) (lf 16846266603) (lf 16846266603)) (node (lf 3277113) (lf 9002812825677532119052) (lf 3277113) (lf 3277113))) (node (node (lf 1826977) (lf 117659824472088) (lf 1826977) (lf 1826977)) (node (lf 113813212455051) (lf 1008906378532159542) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846332147) (lf 972882535221231672) (lf 16846332147) (lf 16846332147)) (node (lf 3375473) (lf 8117540251321749930004) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 155653) (lf 3539313) (lf 828753594659684388) (lf 155653)) (node (lf 1237135) (lf 837769590141796376) (lf 1237135) (lf 1237135)) (node (lf 8634004080183119200394) (lf 8855364996966898057270) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846315731) (lf 1099000916973879352) (lf 16846315731) (lf 16846315731))) (node (node (lf 79174032212100) (lf 112161126055964) (lf 9002812839971183280166) (lf 79174032212100)) (node (lf 15772016811) (lf 1080962877085319196) (lf 15772016811) (lf 15772016811)) (node (lf 53332287348761) (lf 1135024762163740744) (lf 53332287348761) (lf 53332287348761)) (node (lf 68726792364093) (lf 6789032397843495747592) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10035172900632860393480) (lf 117660831105096) (lf 1062950674377441336) (lf 10035172900632860393480)) (node (lf 65424767508519) (lf 12482723880) (lf 65424767508519) (lf 65424767508519)) (node (lf 1153045214564941984) (lf 1004423672310235144) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178761) (lf 891787497708158984) (lf 3178761) (lf 3178761))) (node (node (lf 84628054252200188107210772) (lf 837748700360425488) (lf 972888576092667978) (lf 84628054252200188107210772)) (node (lf 1581121) (lf 138550143057966) (lf 1581121) (lf 1581121)) (node (lf 16846250187) (lf 129757338239012) (lf 16846250187) (lf 16846250187)) (node (lf 3350935) (lf 8117396131735627300876) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3383707) (lf 1098976173398310948) (lf 1204363)) (node (lf 6510092321) (lf 1080969471201902616) (lf 6510092321) (lf 6510092321)) (node (lf 1062970472097464460) (lf 117660227125306) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104664461493) (lf 1004421477313478724) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11476787339) (lf 123156241842216) (lf 8707745999584586399782) (lf 11476787339)) (node (lf 11142328850567594819598) (lf 10469572636) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 138003407855771) (lf 1080987069562355808) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606910172) (lf 666607517010395144) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 5570256915) (lf 15033172035) (lf 8707773031077955321912) (lf 5570256915)) (node (lf 9076653869361651925142) (lf 123151745351720) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892547) (lf 891817738975625228) (lf 1892547) (lf 1892547)) (node (lf 3178773) (lf 9002902895471056437256) (lf 3178773) (lf 3178773))) (node (node (lf 12550627467) (lf 13691387920) (lf 12550627467) (lf 12550627467)) (node (lf 1728707) (lf 112163072409664) (lf 1728707) (lf 1728707)) (node (lf 16175177957) (lf 1004418176765280294) (lf 16175177957) (lf 16175177957)) (node (lf 3260743) (lf 828743699055018004) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000343173) (lf 819744752043212816) (lf 107757508788260) (lf 10000343173)) (node (lf 1315073083908046852) (lf 14630469656) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 53331750412305) (lf 1080976073640771648) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023641) (lf 1004418179181199434) (lf 2023641) (lf 2023641))) (node (node (lf 10537246859) (lf 864791194952532022) (lf 7969822195638356869162) (lf 10537246859)) (node (lf 1466419) (lf 138548935098396) (lf 1466419) (lf 1466419)) (node (lf 121510733389981) (lf 138553095848026) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056415) (lf 990866690986508296) (lf 2056415) (lf 2056415))) (node (node (lf 1243008891927830546) (lf 1008885487810838544) (lf 972885277557686332) (lf 1243008891927830546)) (node (lf 33539064487979) (lf 1008926169741606952) (lf 33539064487979) (lf 33539064487979)) (node (lf 2007269) (lf 882810540257738772) (lf 2007269) (lf 2007269)) (node (lf 3490079) (lf 9003074032256896827400) (lf 3490079) (lf 3490079))) (node (node (lf 85837127663780156267462668) (lf 819740897712504856) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 98531217821732469624815622) (lf 131955087016048) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194347) (lf 1004423674591936554) (lf 16175194347) (lf 16175194347)) (node (lf 3359063) (lf 7305739396888977145876) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208417415) (lf 13086818328) (lf 6567806593440074252326) (lf 11208417415)) (node (lf 1035927981061849222) (lf 1134992876326158364) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8929206034056095482002) (lf 9298239982621621616704) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599019) (lf 1004423677276291154) (lf 16980599019) (lf 16980599019))) (node (node (lf 5301739535) (lf 1008908582051905594) (lf 97861904072754) (lf 5301739535)) (node (lf 8929061900174174208146) (lf 12080185384) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1843423) (lf 860285394489851912) (lf 1843423) (lf 1843423)) (node (lf 17249050865) (lf 7969759126551875895304) (lf 17249050865) (lf 17249050865))) (node (node (lf 5838659591) (lf 9664004112) (lf 9002902928456405270596) (lf 5838659591)) (node (lf 35738222026781) (lf 7896071250339426730030) (lf 35738222026781) (lf 35738222026781)) (node (lf 15503777959) (lf 12818284580) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 6567788564747913576460) (lf 3359023) (lf 3359023))) (node (node (lf 270359) (lf 123151745089560) (lf 270359) (lf 270359)) (node (lf 48933166948361) (lf 7084387493895012302902) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194349) (lf 1099000916571226162) (lf 16175194349) (lf 16175194349)) (node (lf 3539297) (lf 882786896194338836) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 155655) (lf 3309941) (lf 91264834125860) (lf 155655)) (node (lf 1826959) (lf 1080963973643681816) (lf 1826959) (lf 1826959)) (node (lf 130305886871749) (lf 131953610063926) (lf 130305886871749) (lf 130305886871749)) (node (lf 1675407238955417700) (lf 122609640030268) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 9664798854) (lf 1008895937198424092) (lf 7969822193439333613606) (lf 9664798854)) (node (lf 8633913991695749628042) (lf 837755297430192156) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15034163414) (lf 1135039055815114824) (lf 15034163414) (lf 15034163414)) (node (lf 114852675792889672121417788) (lf 7453115184498247565320) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10035389081661512712200) (lf 1671203) (lf 882806687403638840) (lf 10035389081661512712200)) (node (lf 93694038668630720082395158) (lf 105557948629032) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 827459) (lf 1099000913752653832) (lf 827459) (lf 827459)) (node (lf 3293449) (lf 990866690986704904) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 105562780467216) (lf 972892974139195472) (lf 1269787)) (node (lf 96718788228421268288241696) (lf 112162401321014) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1941613) (lf 860285396503117862) (lf 1941613) (lf 1941613)) (node (lf 3473729) (lf 990868890009960460) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1089541) (lf 89619861889040) (lf 909828284765110308) (lf 1089541)) (node (lf 12953329809) (lf 589848) (lf 12953329809) (lf 12953329809)) (node (lf 100949364644900102929465358) (lf 9298167921729048674362) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986798647) (lf 1062972120760156228) (lf 7986798647) (lf 7986798647))) (node (node (lf 13624500363) (lf 11677319203) (lf 972868784883367974) (lf 13624500363)) (node (lf 11745419407) (lf 1134992876326420508) (lf 11745419407) (lf 11745419407)) (node (lf 9224371956933029609626) (lf 131955220676686) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056887) (lf 9002677715489687502856) (lf 1056887) (lf 1056887))) (node (node (lf 12013707411) (lf 1080981571400237142) (lf 1062950674377605176) (lf 12013707411)) (node (lf 35737953558569) (lf 1671208) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925283) (lf 1004418175020449804) (lf 1925283) (lf 1925283)) (node (lf 3326229) (lf 9002920909869565952008) (lf 3326229) (lf 3326229))) (node (node (lf 1286173) (lf 7896134284241535614992) (lf 1286173) (lf 1286173)) (node (lf 11953940559313576148996) (lf 1080969475765698624) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16980484325) (lf 1062954526560845862) (lf 16980484325) (lf 16980484325)) (node (lf 3195211) (lf 1098959680723779604) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221666949) (lf 112161125957648) (lf 108857020432420) (lf 13221666949)) (node (lf 1368103) (lf 1135024762163740696) (lf 1368103) (lf 1368103)) (node (lf 62127843385361) (lf 9298086860234290741312) (lf 62127843385361) (lf 62127843385361)) (node (lf 2007225) (lf 1062960575552520266) (lf 2007225) (lf 2007225))) (node (node (lf 10537279629) (lf 981884785264377910) (lf 7453367404769078444074) (lf 10537279629)) (node (lf 11289920815357227327522) (lf 9298167905236374257692) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 139103322218653) (lf 9298167937122211463254) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023615) (lf 6789149491433807593480) (lf 2023615) (lf 2023615))) (node (node (lf 99516339626131) (lf 6862891436130552741904) (lf 108857020432444) (lf 99516339626131)) (node (lf 94905178124558541550665754) (lf 864790096179101742) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443547845) (lf 945860935041040404) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 666609714691473420) (lf 3227941) (lf 3227941))) (node (node (lf 121506572230797) (lf 10469212184) (lf 121506572230797) (lf 121506572230797)) (node (lf 963883583311200390) (lf 1080977172347093070) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943823) (lf 105015306321970) (lf 16040943823) (lf 16040943823)) (node (lf 3473755) (lf 8117396136133673811988) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122313) (lf 117660831105048) (lf 7453250308979743342630) (lf 1122313)) (node (lf 31338833158153) (lf 7600842270470639566876) (lf 31338833158153) (lf 31338833158153)) (node (lf 103367511432038939215052822) (lf 131955086458952) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315707) (lf 990910678095855704) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731956875) (lf 112163072270400) (lf 9002893911361545863218) (lf 9731956875)) (node (lf 134702322573461) (lf 123157382692904) (lf 134702322573461) (lf 134702322573461)) (node (lf 1843297) (lf 105012487749640) (lf 1843297) (lf 1843297)) (node (lf 2105569) (lf 9002812823478508863496) (lf 2105569) (lf 2105569))) (node (node (lf 12282159239) (lf 810743600102359056) (lf 972885277557784644) (lf 12282159239)) (node (lf 1423172670715281436) (lf 1008901980485648430) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1925227) (lf 108864469516324) (lf 1925227) (lf 1925227)) (node (lf 3522863) (lf 7453232280287582666764) (lf 3522863) (lf 3522863))) (node (node (lf 188431) (lf 100067638165528) (lf 188431) (lf 188431)) (node (lf 1663051) (lf 105565330604086) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 891817741928415288) (lf 1990771) (lf 1990771)) (node (lf 3539303) (lf 9002902902068126203924) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1098969576328445988) (lf 1138821)) (node (lf 2214830097) (lf 12482723864) (lf 2214830097) (lf 2214830097)) (node (lf 130305886871693) (lf 918839889582620730) (lf 130305886871693) (lf 130305886871693)) (node (lf 1675407238955417700) (lf 1004411581708681284) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 2885787659) (lf 102265520603176) (lf 909818389160493094) (lf 2885787659)) (node (lf 15839084684) (lf 864776895194464284) (lf 15839084684) (lf 15839084684)) (node (lf 104576584825608357357895706) (lf 14362968150) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067180253) (lf 8117197971152999383048) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10805715085) (lf 123158993854560) (lf 9002893914660080746552) (lf 10805715085)) (node (lf 101717107957911) (lf 1008911876090232872) (lf 101717107957911) (lf 101717107957911)) (node (lf 106994141370981130044981282) (lf 860278797688422412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260685) (lf 7453367386077380771848) (lf 3260685) (lf 3260685))) (node (node (lf 6107389979) (lf 9298023783451228373008) (lf 1098997064119550032) (lf 6107389979)) (node (lf 1153027620231119008) (lf 1135007173736103990) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13429788193594314408036) (lf 882810541465698342) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178821) (lf 909804095912099852) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630585349) (lf 13691543619) (lf 1062950674377408548) (lf 4630585349)) (node (lf 1335331) (lf 131948912115736) (lf 1335331) (lf 1335331)) (node (lf 999912930287337614) (lf 12885491776) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2023639) (lf 1004413780866187334) (lf 2023639) (lf 2023639))) (node (node (lf 15944059559941) (lf 105565197197376) (lf 8707854085975643488294) (lf 15944059559941)) (node (lf 1433745) (lf 1135019266753396764) (lf 1433745) (lf 1433745)) (node (lf 53332555816989) (lf 9298167932724164952142) (lf 53332555816989) (lf 53332555816989)) (node (lf 115457138689183988937637950) (lf 828737101985251336) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12013756563) (lf 1135030262339436640) (lf 8117540271112959230008) (lf 12013756563)) (node (lf 1405158271937331240) (lf 13825065000) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1876069) (lf 1062954524816015372) (lf 1876069) (lf 1876069)) (node (lf 3490073) (lf 1062924286098538504) (lf 3490073) (lf 3490073))) (node (node (lf 33537050976269) (lf 119856431841296) (lf 33537050976269) (lf 33537050976269)) (node (lf 112163408068740) (lf 119858847760456) (lf 112163408068740) (lf 112163408068740)) (node (lf 1957999) (lf 860288695306485802) (lf 1957999) (lf 1957999)) (node (lf 3457359) (lf 9002758786880050085908) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4764803079) (lf 1134996725959720976) (lf 972888576092618788) (lf 4764803079)) (node (lf 30239724199943) (lf 98966515810332) (lf 30239724199943) (lf 30239724199943)) (node (lf 50033618214931) (lf 131954281152576) (lf 50033618214931) (lf 50033618214931)) (node (lf 1777849) (lf 122610042732624) (lf 1777849) (lf 1777849))) (node (node (lf 112710479093893) (lf 1135007172595253302) (lf 7748542331546732412970) (lf 112710479093893)) (node (lf 100617462112403) (lf 112161863352360) (lf 100617462112403) (lf 100617462112403)) (node (lf 1135030266232520860) (lf 860264503768612872) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105473) (lf 7969741112153366380552) (lf 2105473) (lf 2105473))) (node (node (lf 98966516703378) (lf 8264843985735028801552) (lf 118753162035260) (lf 98966516703378)) (node (lf 138001260109995) (lf 12081020974) (lf 138001260109995) (lf 138001260109995)) (node (lf 1958119) (lf 1098983322371915796) (lf 1958119) (lf 1958119)) (node (lf 3162407) (lf 9002677717688710758412) (lf 3162407) (lf 3162407))) (node (node (lf 121506572181645) (lf 1134992876326060056) (lf 121506572181645) (lf 121506572181645)) (node (lf 44535120453701) (lf 15033860192) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040714415) (lf 1004411580500721714) (lf 16040714415) (lf 16040714415)) (node (lf 3342685) (lf 891794094777925652) (lf 3342685) (lf 3342685)))) (node (node (node (lf 22541666230281) (lf 131954482479128) (lf 8707628905994274553894) (lf 22541666230281)) (node (lf 32438747488267) (lf 837768497206870044) (lf 32438747488267) (lf 32438747488267)) (node (lf 135804116164807) (lf 1008919572671742024) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298289549712696230074) (lf 1099000919121363032) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11745222795) (lf 13087801408) (lf 8117540267814424346674) (lf 11745222795)) (node (lf 1098979476296319124) (lf 100060390408232) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 106390194929471084095537184) (lf 909832137216704520) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3162371) (lf 7453313342881852227592) (lf 3162371) (lf 3162371))) (node (node (lf 48929945346069) (lf 98965710766096) (lf 8117540277710028996676) (lf 48929945346069)) (node (lf 532543) (lf 1008918478394753070) (lf 532543) (lf 532543)) (node (lf 8255266859) (lf 12818448420) (lf 8255266859) (lf 8255266859)) (node (lf 3309875) (lf 765688906493804556) (lf 3309875) (lf 3309875))) (node (node (lf 1319063) (lf 13691682840) (lf 1319063) (lf 1319063)) (node (lf 12175328519691862294538) (lf 112162400436278) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8255332403) (lf 105015709139000) (lf 8255332403) (lf 8255332403)) (node (lf 3309933) (lf 1062930883168305172) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 93463857414180) (lf 1138823)) (node (lf 4362346521) (lf 927847081589604376) (lf 4362346521) (lf 4362346521)) (node (lf 130306960629901) (lf 8855301948771138011194) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104664576181) (lf 122608700489796) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9597722763) (lf 113262784528424) (lf 1062940778772791334) (lf 9597722763)) (node (lf 61026049810447) (lf 8265006121918684200988) (lf 61026049810447) (lf 61026049810447)) (node (lf 121510733373595) (lf 16913105020) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664527069) (lf 666607515668217864) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3422724115) (lf 14362894422) (lf 8707755016679445807160) (lf 3422724115)) (node (lf 100617327796375) (lf 113254932742184) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876163) (lf 1004403881369075724) (lf 1876163) (lf 1876163)) (node (lf 3440913) (lf 9002893888271801679880) (lf 3440913) (lf 3440913))) (node (node (lf 12550643867) (lf 1008885487811231760) (lf 12550643867) (lf 12550643867)) (node (lf 680003) (lf 12483723322) (lf 680003) (lf 680003)) (node (lf 1639378441600868452) (lf 1004413778718703654) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3293509) (lf 1062926485121794060) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483200005) (lf 702640711203520528) (lf 118753161871396) (lf 2483200005)) (node (lf 417827) (lf 13825064984) (lf 417827) (lf 417827)) (node (lf 53331750412361) (lf 1135012667535720512) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577781975) (lf 1004421477447696454) (lf 16577781975) (lf 16577781975))) (node (node (lf 1206980094371930122) (lf 131953476264048) (lf 828755793951522858) (lf 1206980094371930122)) (node (lf 1974465) (lf 117658213859356) (lf 1974465) (lf 1974465)) (node (lf 123709890977997) (lf 131955757547606) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105567) (lf 909801896485879816) (lf 2105567) (lf 2105567))) (node (node (lf 1220629) (lf 864770297587499024) (lf 9003002001051137835064) (lf 1220629)) (node (lf 12953526455) (lf 14630469672) (lf 12953526455) (lf 12953526455)) (node (lf 7852564549) (lf 122605478903828) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 9002956938666584981512) (lf 3490077) (lf 3490077))) (node (node (lf 85835946946058649289785356) (lf 8855446040869469945872) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 47834058006599) (lf 113263389343822) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584210991) (lf 105014769614890) (lf 7584210991) (lf 7584210991)) (node (lf 3227987) (lf 9002776801278559600660) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11208302727) (lf 12080930840) (lf 129749620490276) (lf 11208302727)) (node (lf 100617059360903) (lf 85766739132444) (lf 100617059360903) (lf 100617059360903)) (node (lf 1089990970954113218) (lf 8855419045659984740416) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389615675) (lf 134153237332048) (lf 8389615675) (lf 8389615675))) (node (node (lf 1171471) (lf 112162669617210) (lf 990885382684540970) (lf 1171471)) (node (lf 102816619585683) (lf 1008901980485435432) (lf 102816619585683) (lf 102816619585683)) (node (lf 794719) (lf 105012487553032) (lf 794719) (lf 794719)) (node (lf 8657969249) (lf 765686707470549000) (lf 8657969249) (lf 8657969249))) (node (node (lf 1237015) (lf 864770297587630096) (lf 990910671452045372) (lf 1237015)) (node (lf 1126004372998078634) (lf 7084387489496965791790) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16040911047) (lf 122606955348004) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 882782497342259212) (lf 3162411) (lf 3162411))) (node (node (lf 990879889489084556) (lf 4832165912) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 44535120453641) (lf 1080983769416859738) (lf 44535120453641) (lf 44535120453641)) (node (lf 1657386792662171728) (lf 972882534818578482) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3440993) (lf 972858889278554132) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79790579942186610048679940) (lf 819744752848519196) (lf 7453286337776762372134) (lf 79790579942186610048679940)) (node (lf 10994736874783047434250) (lf 927840489754443804) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9076798002144061472918) (lf 14630469704) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926889492541) (lf 1099008066416705644) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 13892968591) (lf 1135012670153392192) (lf 882806686598266936) (lf 13892968591)) (node (lf 1499191) (lf 963870381587218472) (lf 1499191) (lf 1499191)) (node (lf 123709890961569) (lf 945860934235734024) (lf 123709890961569) (lf 123709890961569)) (node (lf 3252619) (lf 8117396129536604045320) (lf 3252619) (lf 3252619))) (node (node (lf 48930482233353) (lf 1008905282241953808) (lf 972886377069412422) (lf 48930482233353)) (node (lf 1581247) (lf 117659421818926) (lf 1581247) (lf 1581247)) (node (lf 15906726091) (lf 122610042732580) (lf 15906726091) (lf 15906726091)) (node (lf 3359035) (lf 828739301277106188) (lf 3359035) (lf 3359035))) (node (node (lf 1269911) (lf 119858847760408) (lf 1269911) (lf 1269911)) (node (lf 129207314784459) (lf 1080963973643829302) (lf 129207314784459) (lf 129207314784459)) (node (lf 16443662547) (lf 1004421476508172344) (lf 16443662547) (lf 16443662547)) (node (lf 3408241) (lf 9002983966861419020308) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 286725) (lf 3178869) (lf 91263491948580) (lf 286725)) (node (lf 1564823) (lf 100060390408216) (lf 1564823) (lf 1564823)) (node (lf 8634058123378647646346) (lf 117659958689846) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846315699) (lf 107764957872188) (lf 16846315699) (lf 16846315699))) (node (node (lf 79174032212100) (lf 927831143905607708) (lf 828753594928267302) (lf 79174032212100)) (node (lf 12550758539) (lf 1135006072613863452) (lf 12550758539) (lf 12550758539)) (node (lf 48934106505241) (lf 1008926169741606984) (lf 48934106505241) (lf 48934106505241)) (node (lf 114852675792889672658419804) (lf 630578718649188360) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10035389073414974177288) (lf 123158389325896) (lf 1098979471933276216) (lf 10035389073414974177288)) (node (lf 30239992635415) (lf 1008908577555300392) (lf 30239992635415) (lf 30239992635415)) (node (lf 1153045214564909216) (lf 1062954524547579912) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3211529) (lf 909801896486076424) (lf 3211529) (lf 3211529))) (node (node (lf 84628054252196339615170568) (lf 864770298124697616) (lf 990902974870585418) (lf 84628054252196339615170568)) (node (lf 70922862567481) (lf 837769598329110582) (lf 70922862567481) (lf 70922862567481)) (node (lf 16846250155) (lf 134153237332004) (lf 16846250155) (lf 16846250155)) (node (lf 3375425) (lf 8707691942095406694412) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 3473791) (lf 101159096746020) (lf 1335435)) (node (lf 10805813393) (lf 1135012667535654936) (lf 10805813393) (lf 10805813393)) (node (lf 1062970472097415308) (lf 123157785346106) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1135041812513980596) (lf 990899682979577924) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13624270987) (lf 131952334995496) (lf 9002893904764476096550) (lf 13624270987)) (node (lf 11745452199) (lf 981870486714122268) (lf 11745452199) (lf 11745452199)) (node (lf 138003407790235) (lf 1135030265090900064) (lf 138003407790235) (lf 138003407790235)) (node (lf 1139548161054703836) (lf 7969660047360073564168) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 5570453523) (lf 16107724912) (lf 945857082321141816) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 131948912115752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892515) (lf 909832137485139980) (lf 1892515) (lf 1892515)) (node (lf 3195157) (lf 909801896888844296) (lf 3195157) (lf 3195157))) (node (node (lf 14698111115) (lf 1008918476381487120) (lf 14698111115) (lf 14698111115)) (node (lf 1613893) (lf 927847088434823232) (lf 1613893) (lf 1613893)) (node (lf 16980517101) (lf 1004421475300212774) (lf 16980517101) (lf 16980517101)) (node (lf 3424585) (lf 81367887282196) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221568645) (lf 837759150552727568) (lf 972885277557686308) (lf 13221568645)) (node (lf 1315106069458231330) (lf 15033171992) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 62127843434513) (lf 113262583201856) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023609) (lf 972888583004946506) (lf 2023609) (lf 2023609))) (node (node (lf 13758472331) (lf 107214598111286) (lf 93463857561642) (lf 13758472331)) (node (lf 32439284424723) (lf 8265105201110486532124) (lf 32439284424723) (lf 32439284424723)) (node (lf 139103053766813) (lf 131956428636256) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056383) (lf 1062924286098178056) (lf 2056383) (lf 2056383))) (node (node (lf 1243006692703223812) (lf 1080943082922508304) (lf 990899676335603772) (lf 1243006692703223812)) (node (lf 32439015923739) (lf 1080987063388209192) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876165) (lf 1004410478975811604) (lf 1876165) (lf 1876165)) (node (lf 3522847) (lf 666609713080860684) (lf 3522847) (lf 3522847))) (node (node (lf 85837127663781805736230924) (lf 837755296490422296) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127008023109831) (lf 138552156782716) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194343) (lf 1098983323848310826) (lf 16175194343) (lf 16175194343)) (node (lf 3359067) (lf 7453313349478921994260) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355901063) (lf 113262784528408) (lf 6789167522324991524902) (lf 13355901063)) (node (lf 31338833174565) (lf 810743600907665436) (lf 31338833174565) (lf 31338833174565)) (node (lf 1761367) (lf 113263388508232) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 1062972121699680338) (lf 16980599003) (lf 16980599003))) (node (node (lf 3154239499) (lf 1080966176089964602) (lf 1062947375842558002) (lf 3154239499)) (node (lf 8929061901273685835922) (lf 13691682856) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827035) (lf 1004400582565707784) (lf 1827035) (lf 1827035)) (node (lf 17249050849) (lf 7231925392399170682888) (lf 17249050849) (lf 17249050849))) (node (node (lf 5838921751) (lf 1008885487810969616) (lf 909834882237677636) (lf 5838921751)) (node (lf 68723839311931) (lf 8855301942174068244526) (lf 68723839311931) (lf 68723839311931)) (node (lf 1974503) (lf 14965768228) (lf 1974503) (lf 1974503)) (node (lf 3440943) (lf 6789149493632830849036) (lf 3440943) (lf 3440943))) (node (node (lf 270351) (lf 131948911853592) (lf 270351) (lf 270351)) (node (lf 48933703852041) (lf 9297996782744185028662) (lf 48933703852041) (lf 48933703852041)) (node (lf 1974511) (lf 105015708975160) (lf 1974511) (lf 1974511)) (node (lf 3162467) (lf 7969876226739257507860) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 155659) (lf 3342709) (lf 972868784883023908) (lf 155659)) (node (lf 8191210140627507527822) (lf 1135007169977434136) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 112713566560397) (lf 138550679928886) (lf 112713566560397) (lf 112713566560397)) (node (lf 1675407238955417700) (lf 118760074313788) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 9664798852) (lf 1080953531236483100) (lf 8707691956389057855526) (lf 9664798852)) (node (lf 1400973) (lf 102265050841116) (lf 1400973) (lf 1400973)) (node (lf 1794139) (lf 13826097230) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 630578719991365640) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 9731956877) (lf 1671331) (lf 7969876246530466807864) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 112163071459368) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 876647) (lf 860268902083624972) (lf 876647) (lf 876647)) (node (lf 3178765) (lf 1062924286098374664) (lf 3178765) (lf 3178765))) (node (node (lf 3959660571) (lf 8043645186436697161744) (lf 990907372917112912) (lf 3959660571)) (node (lf 11806492703664705601568) (lf 12215287862) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 68727060930667) (lf 1004400584578973734) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506497) (lf 1098955282677465100) (lf 3506497) (lf 3506497)))) (node (node (node (lf 872488965) (lf 89620667195420) (lf 101160438923300) (lf 872488965)) (node (lf 15100813457) (lf 117653516124184) (lf 15100813457) (lf 15100813457)) (node (lf 100949364644900102929432590) (lf 9298239979323086733370) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986667575) (lf 1098986074036666436) (lf 7986667575) (lf 7986667575))) (node (node (lf 7453250302387237781643) (lf 11678277678) (lf 990883183661285414) (lf 7453250302387237781643)) (node (lf 16040452263) (lf 13691486236) (lf 16040452263) (lf 16040452263)) (node (lf 9224371956382669815962) (lf 138552290541646) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 747672307484622856) (lf 1056879) (lf 1056879))) (node (node (lf 14161191059) (lf 1135024764781297750) (lf 1098979471933440056) (lf 14161191059)) (node (lf 35737953558553) (lf 123158993305640) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990851) (lf 972882532268441612) (lf 1990851) (lf 1990851)) (node (lf 3375385) (lf 945830694042075144) (lf 3375385) (lf 3375385))) (node (node (lf 15944730714125) (lf 8265069165716397735952) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940559313576148996) (lf 1135012671294242880) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676941) (lf 1098983323579875366) (lf 15906676941) (lf 15906676941)) (node (lf 3244363) (lf 6789149498030877360148) (lf 3244363) (lf 3244363)))) (node (node (node (lf 882786900221427845) (lf 10939924496) (lf 972886377069330468) (lf 882786900221427845)) (node (lf 30239724216359) (lf 1080987063388209176) (lf 30239724216359) (lf 30239724216359)) (node (lf 62128917192721) (lf 117660629778496) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443449529) (lf 1099000918181838922) (lf 16443449529) (lf 16443449529))) (node (node (lf 112710479126669) (lf 1008906383028650038) (lf 882798990822244394) (lf 112710479126669)) (node (lf 11289920813158002606098) (lf 9298239962830412316700) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 139103053652125) (lf 9298240000213807661152) (lf 139103053652125) (lf 139103053652125)) (node (lf 1958111) (lf 747672308961034248) (lf 1958111) (lf 1958111))) (node (node (lf 99516339626117) (lf 7084252365015470014480) (lf 972886377069330492) (lf 99516339626117)) (node (lf 94905178124558541550600218) (lf 98967724032046) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892455) (lf 972882532805312532) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 7231790286609372577804) (lf 3260709) (lf 3260709))) (node (node (lf 88521223348365) (lf 963856087935844376) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035941177349128326) (lf 1135020367875637326) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943791) (lf 122607492366386) (lf 16040943791) (lf 16040943791)) (node (lf 3490139) (lf 8707691946493453205524) (lf 3490139) (lf 3490139)))) (node (node (node (lf 22541129293831) (lf 119857706909720) (lf 765703201487142950) (lf 22541129293831)) (node (lf 1333096278779019300) (lf 95667980976156) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 119311441748167) (lf 138552156323912) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846250203) (lf 1062968272133914712) (lf 16846250203) (lf 16846250203))) (node (node (lf 9731956871) (lf 927847087293972544) (lf 9002902918560800620594) (lf 9731956871)) (node (lf 134702591025301) (lf 131953475846184) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332555800657) (lf 882810539452432392) (lf 53332555800657) (lf 53332555800657)) (node (lf 2105537) (lf 828737102253850632) (lf 2105537) (lf 2105537))) (node (node (lf 14429642887) (lf 783705504831881232) (lf 990899676335702084) (lf 14429642887)) (node (lf 1423205656265465914) (lf 1135002771931070510) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7315742795) (lf 122608834625572) (lf 7315742795) (lf 7315742795)) (node (lf 3162419) (lf 747674509326467084) (lf 3162419) (lf 3162419))) (node (node (lf 516119) (lf 102266661453848) (lf 516119) (lf 516119)) (node (lf 12175328519692063694914) (lf 8265006136212335362102) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7852679251) (lf 1004411580903374904) (lf 7852679251) (lf 7852679251)) (node (lf 3178861) (lf 9002920916466635718676) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 828755793682972708) (lf 1204357)) (node (lf 4362346525) (lf 1135009369000722456) (lf 4362346525) (lf 4362346525)) (node (lf 130306960629957) (lf 7600923351756606799930) (lf 130306960629957) (lf 130306960629957)) (node (lf 204517485224036) (lf 909834889686761540) (lf 204517485224036) (lf 204517485224036))) (node (node (lf 5033271307) (lf 105564055535656) (lf 91264834306086) (lf 5033271307)) (node (lf 1433647) (lf 7600923335263932383260) (lf 1433647) (lf 1433647)) (node (lf 121510733439179) (lf 14631403610) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719085) (lf 9002641686692668473352) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10805715081) (lf 131955086876784) (lf 891813886658396216) (lf 10805715081)) (node (lf 135802102669491) (lf 1080969471201902632) (lf 135802102669491) (lf 135802102669491)) (node (lf 1892581) (lf 860280996711710732) (lf 1892581) (lf 1892581)) (node (lf 3293453) (lf 882780299124572168) (lf 3293453) (lf 3293453))) (node (node (lf 85232590957988797898440714) (lf 112159850299408) (lf 1062970465587003472) (lf 85232590957988797898440714)) (node (lf 565315) (lf 864793395116638266) (lf 565315) (lf 565315)) (node (lf 1639371844329750628) (lf 1004410480183771174) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3195205) (lf 945832893065330700) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409392645) (lf 123156241842243) (lf 1098979471933243428) (lf 1409392645)) (node (lf 303139) (lf 138546787188760) (lf 303139) (lf 303139)) (node (lf 1071978770998050958) (lf 981890277923422272) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2023607) (lf 108864469598278) (lf 2023607) (lf 2023607))) (node (node (lf 9887580933094851559428) (lf 13691682979) (lf 801734196187250730) (lf 9887580933094851559428)) (node (lf 1974447) (lf 113260167282716) (lf 1974447) (lf 1974447)) (node (lf 68725718605853) (lf 9298239990318203011150) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105595) (lf 74770817515528) (lf 2105595) (lf 2105595))) (node (node (lf 14161240211) (lf 1135039058432458864) (lf 8707836081472738623544) (lf 14161240211)) (node (lf 1405154423445192728) (lf 1008919572671741992) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 7852630117) (lf 1098983321835044876) (lf 7852630117) (lf 7852630117)) (node (lf 3277083) (lf 1098953083654373384) (lf 3277083) (lf 3277083))) (node (node (lf 51129237020685) (lf 123154966773776) (lf 51129237020685) (lf 51129237020685)) (node (lf 125357547602052) (lf 123157382692936) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584211051) (lf 105014769451050) (lf 7584211051) (lf 7584211051)) (node (lf 3490127) (lf 6789167512429386874900) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4765048839) (lf 89620666875928) (lf 115454224498724) (lf 4765048839)) (node (lf 56628540203047) (lf 819740897712603164) (lf 56628540203047) (lf 56628540203047)) (node (lf 12470512451469747699730) (lf 138551351017536) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1153056760913395896) (lf 120959097602128) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 13758472325) (lf 864793393975787578) (lf 7969903260431649685546) (lf 13758472325)) (node (lf 133602945179827) (lf 927837185984806952) (lf 133602945179827) (lf 133602945179827)) (node (lf 9298167940976811278492) (lf 1004379691844468744) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8658067569) (lf 8707610875103090622472) (lf 8658067569) (lf 8658067569))) (node (node (lf 98966046916740) (lf 8855139796094808195088) (lf 120952453726268) (lf 98966046916740)) (node (lf 138001260109979) (lf 1008905284255219758) (lf 138001260109979) (lf 138001260109979)) (node (lf 2023655) (lf 105014500835364) (lf 2023655) (lf 2023655)) (node (lf 3211559) (lf 747674506507878412) (lf 3211559) (lf 3211559))) (node (node (lf 720662262378037388) (lf 12079923224) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 48933166964805) (lf 16107602032) (lf 48933166964805) (lf 48933166964805)) (node (lf 8855513644349823500462) (lf 1004413779524010034) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3318163) (lf 909808493555843092) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133852274697) (lf 138549404860440) (lf 9002776811174164250662) (lf 40133852274697)) (node (lf 58827831894059) (lf 864790094971142172) (lf 58827831894059) (lf 58827831894059)) (node (lf 9076798002144061571270) (lf 1080977167783411784) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 1062972122370768988) (lf 2072701) (lf 2072701))) (node (node (lf 13892706443) (lf 981890282822516800) (lf 9002983983354093436978) (lf 13892706443)) (node (lf 1098979476296319124) (lf 112162400288808) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 106390194929471084095471648) (lf 1004413776705437704) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3187075) (lf 828737103596027912) (lf 3187075) (lf 3187075))) (node (node (lf 31337759285257) (lf 112162266808336) (lf 8707836088069808390212) (lf 31337759285257)) (node (lf 516155) (lf 1080976072432812078) (lf 516155) (lf 516155)) (node (lf 7181262891) (lf 115461539381284) (lf 7181262891) (lf 7181262891)) (node (lf 3326259) (lf 7453250294686092181516) (lf 3326259) (lf 3326259))) (node (node (lf 1319055) (lf 113261777895448) (lf 1319055) (lf 1319055)) (node (lf 120410416455883) (lf 927841584031531062) (lf 120410416455883) (lf 120410416455883)) (node (lf 7718199347) (lf 122607895183416) (lf 7718199347) (lf 7718199347)) (node (lf 3342701) (lf 1098959680724140052) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 972870983906312228) (lf 1204359)) (node (lf 6509830169) (lf 12885426200) (lf 6509830169) (lf 6509830169)) (node (lf 1062970472097464516) (lf 9298023806540972556346) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16980549861) (lf 945863686705791044) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403029131) (lf 1597480) (lf 882796791798988838) (lf 10403029131)) (node (lf 11142112669538808283150) (lf 8855301932278463594524) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 138003542139035) (lf 1008923977966157910) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445872513900345131228) (lf 7231790284410349322248) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5570207763) (lf 14631067738) (lf 9002902921859335503928) (lf 5570207763)) (node (lf 135801968418983) (lf 589864) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876131) (lf 105012756185100) (lf 1876131) (lf 1876131)) (node (lf 3457297) (lf 891787498379329544) (lf 3457297) (lf 3457297))) (node (node (lf 14698127515) (lf 1080943082922901520) (lf 14698127515) (lf 14698127515)) (node (lf 1614019) (lf 1008908583192756282) (lf 1614019) (lf 1614019)) (node (lf 139104127639757) (lf 105014501179430) (lf 139104127639757) (lf 139104127639757)) (node (lf 3342661) (lf 1098955282677628940) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630683653) (lf 89619861667856) (lf 120952453562404) (lf 4630683653)) (node (lf 1368227) (lf 1008919572671741976) (lf 1368227) (lf 1368227)) (node (lf 62127843434569) (lf 927853686309896256) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577781943) (lf 1004423676470984774) (lf 16577781943) (lf 16577781943))) (node (node (lf 1206980094170578948) (lf 138550546030716) (lf 7231952432688632627242) (lf 1206980094170578948)) (node (lf 1974417) (lf 119857237147676) (lf 1974417) (lf 1974417)) (node (lf 139103322218715) (lf 138552827412566) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105535) (lf 74772159692808) (lf 2105535) (lf 2105535))) (node (node (lf 15944596496403) (lf 79169669234704) (lf 9003074058645175894072) (lf 15944596496403)) (node (lf 12953526453) (lf 15033172008) (lf 12953526453) (lf 12953526453)) (node (lf 7852564517) (lf 860278798225293332) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 8117540244724680163336) (lf 3522845) (lf 3522845))) (node (node (lf 85837127537679366701088780) (lf 9298167898639304491024) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 56630687883271) (lf 1671348) (lf 56630687883271) (lf 56630687883271)) (node (lf 7449960495) (lf 1004418177033715754) (lf 7449960495) (lf 7449960495)) (node (lf 3277139) (lf 9002812830075578630164) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355786375) (lf 100066497314840) (lf 134148203872292) (lf 13355786375)) (node (lf 819750800901554310) (lf 10469310492) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 981902380672499858) (lf 9298140903429819285568) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255332411) (lf 134155384815696) (lf 8255332411) (lf 8255332411))) (node (node (lf 1140973579) (lf 927843788759089210) (lf 8117540263416377835562) (lf 1140973579)) (node (lf 6863008549520194945170) (lf 100067638165544) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 778331) (lf 122604673597448) (lf 778331) (lf 778331)) (node (lf 8657969217) (lf 7231889363602151653384) (lf 8657969217) (lf 8657969217))) (node (node (lf 3691192343) (lf 79169669365776) (lf 1062970465587003452) (lf 3691192343)) (node (lf 1126004372998078618) (lf 102266258800686) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040911015) (lf 105015306240036) (lf 16040911015) (lf 16040911015)) (node (lf 3244331) (lf 76971182948364) (lf 3244331) (lf 3244331))) (node (node (lf 990878240020267148) (lf 13690535960) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933166964745) (lf 1080987067951743072) (lf 48933166964745) (lf 48933166964745)) (node (lf 13577380161132323242064) (lf 1004423675128807474) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3473761) (lf 1062930883168141332) (lf 3473761) (lf 3473761)))) (node (node (node (lf 79791760533807327459983364) (lf 837759151358033948) (lf 801731998506172454) (lf 79791760533807327459983364)) (node (lf 10994736881380117200906) (lf 12080873500) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 9076798001593970114710) (lf 15033172040) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 5460866824533992112136) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1187857) (lf 13691543624) (lf 101160438956088) (lf 1187857)) (node (lf 31339772796967) (lf 1008906378532012072) (lf 31339772796967) (lf 31339772796967)) (node (lf 1153045214564942040) (lf 1004418174752014344) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3285391) (lf 8707691939896383438856) (lf 3285391) (lf 3285391))) (node (node (lf 48932092846089) (lf 1080962876280012816) (lf 990900775847329862) (lf 48932092846089)) (node (lf 1564859) (lf 119858445107246) (lf 1564859) (lf 1564859)) (node (lf 15906726059) (lf 120959097602084) (lf 15906726059) (lf 15906726059)) (node (lf 3391803) (lf 7231952416195958210572) (lf 3391803) (lf 3391803))) (node (node (lf 1269903) (lf 123157382692888) (lf 1269903) (lf 1269903)) (node (lf 120410282221707) (lf 927853685638807606) (lf 120410282221707) (lf 120410282221707)) (node (lf 16443662515) (lf 1062954527768805432) (lf 16443662515) (lf 16443662515)) (node (lf 3457393) (lf 9003074038853966594068) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 548869) (lf 3228021) (lf 882796790993436708) (lf 548869)) (node (lf 1826967) (lf 12214255640) (lf 1826967) (lf 1826967)) (node (lf 8634058124478159274122) (lf 119858981978166) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16309182643) (lf 122608700391484) (lf 16309182643) (lf 16309182643))) (node (node (lf 79174032212100) (lf 10940022812) (lf 7231952430489609371686) (lf 79174032212100)) (node (lf 15772115115) (lf 6863008536317934354460) (lf 15772115115) (lf 15772115115)) (node (lf 53332287234073) (lf 1080987063388209224) (lf 53332287234073) (lf 53332287234073)) (node (lf 114852675792889672658419772) (lf 7231754255613330292744) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10035389081661512728588) (lf 131954482479176) (lf 7305793459875714990136) (lf 10035389081661512728588)) (node (lf 65424633258023) (lf 1080966172666970152) (lf 65424633258023) (lf 65424633258023)) (node (lf 876645) (lf 1062972116733624328) (lf 876645) (lf 876645)) (node (lf 3227913) (lf 74772159889416) (lf 3227913) (lf 3227913))) (node (node (lf 84628054252200188107210760) (lf 918839886764048400) (lf 1062960569982255178) (lf 84628054252200188107210760)) (node (lf 11806208975238779568160) (lf 864791196093382710) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15772246187) (lf 134155384815652) (lf 15772246187) (lf 15772246187)) (node (lf 3408193) (lf 76971183144972) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 3506559) (lf 882806686598234148) (lf 1335443)) (node (lf 12953329821) (lf 13690798104) (lf 12953329821) (lf 12953329821)) (node (lf 1695823) (lf 131953878499386) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 1004423676336767044) (lf 2023543) (lf 2023543))) (node (node (lf 11476885643) (lf 138549404860456) (lf 891803991053746214) (lf 11476885643)) (node (lf 11745452175) (lf 1008892084880998428) (lf 11745452175) (lf 11745452175)) (node (lf 8191345281055680184474) (lf 117661569302606) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609204256988) (lf 8117233999950018412552) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10134659219) (lf 16912769148) (lf 972878680488017976) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 138546787188776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990891) (lf 105012756348940) (lf 1990891) (lf 1990891)) (node (lf 3277077) (lf 7969903241739952013320) (lf 3277077) (lf 3277077))) (node (node (lf 14698373275) (lf 1080976070419546128) (lf 14698373275) (lf 14698373275)) (node (lf 1459221259681833026) (lf 12886376512) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16175177933) (lf 990896932522786854) (lf 16175177933) (lf 16175177933)) (node (lf 3539273) (lf 882786895388770324) (lf 3539273) (lf 3539273)))) (node (node (node (lf 10000375941) (lf 864780748316999696) (lf 1062957271447273508) (lf 10000375941)) (node (lf 10773348921001831055364) (lf 16107044888) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 62128917192777) (lf 8265069192104676802624) (lf 62128917192777) (lf 62128917192777)) (node (lf 2105589) (lf 1004421477716131914) (lf 2105589) (lf 2105589))) (node (node (lf 86321394720901) (lf 112162401181750) (lf 1062942977796046890) (lf 86321394720901)) (node (lf 63225878470707) (lf 8855401011470265925660) (lf 63225878470707) (lf 63225878470707)) (node (lf 139103322218701) (lf 138553498501216) (lf 139103322218701) (lf 139103322218701)) (node (lf 2023663) (lf 1098953083654012936) (lf 2023663) (lf 2023663))) (node (node (lf 1243008891726479364) (lf 702640709391581200) (lf 1062957271447273532) (lf 1243008891726479364)) (node (lf 67623924949035) (lf 1135030259721961512) (lf 67623924949035) (lf 67623924949035)) (node (lf 16443613413) (lf 105013293219860) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 6124985642184786214924) (lf 3178789) (lf 3178789))) (node (node (lf 86322065875085) (lf 864776894657298456) (lf 86322065875085) (lf 86322065875085)) (node (lf 118211393151111) (lf 13825900622) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194319) (lf 1099000916034355242) (lf 16175194319) (lf 16175194319)) (node (lf 3391835) (lf 828743700665794580) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13356032135) (lf 1597464) (lf 765703200144965670) (lf 13356032135)) (node (lf 22542605918217) (lf 6862972507520915324956) (lf 22542605918217) (lf 22542605918217)) (node (lf 48934106587207) (lf 1671240) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980598971) (lf 1098993770618060882) (lf 16980598971) (lf 16980598971))) (node (node (lf 3154239495) (lf 1135009371618508858) (lf 1098976173398392882) (lf 3154239495)) (node (lf 101716973740181) (lf 113261777895464) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827031) (lf 860288693024784392) (lf 1827031) (lf 1827031)) (node (lf 17249050817) (lf 801715505831755784) (lf 17249050817) (lf 17249050817))) (node (node (lf 12282159251) (lf 1080943082922639376) (lf 7969903274725300846660) (lf 12282159251)) (node (lf 68723570860061) (lf 112161863565358) (lf 68723570860061) (lf 68723570860061)) (node (lf 1974501) (lf 107764957872164) (lf 1974501) (lf 1974501)) (node (lf 3457327) (lf 747674507984289804) (lf 3457327) (lf 3457327))) (node (node (lf 221207) (lf 138546786926616) (lf 221207) (lf 221207)) (node (lf 12101460473106039095304) (lf 864791188845625398) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1974509) (lf 882810542673657912) (lf 1974509) (lf 1974509)) (node (lf 3228003) (lf 9002893894868871446548) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 990883183660941348) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 864793387331960856) (lf 1318945) (lf 1318945)) (node (lf 130306960629963) (lf 8855446061760190873654) (lf 130306960629963) (lf 130306960629963)) (node (lf 204517485224050) (lf 129755190755388) (lf 204517485224050) (lf 204517485224050))) (node (node (lf 1138699) (lf 1134996726765027356) (lf 9002839861568947552294) (lf 1138699)) (node (lf 1941675) (lf 8264979100320919928860) (lf 1941675) (lf 1941675)) (node (lf 51133398278219) (lf 1008919579919646798) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245805) (lf 7748263089678137262088) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 9731956873) (lf 1671235) (lf 8117450199120411656248) (lf 9731956873)) (node (lf 93696104730989123407757334) (lf 927847081589604392) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942183) (lf 105012755988492) (lf 942183) (lf 942183)) (node (lf 3195149) (lf 1098953083654209544) (lf 3195149) (lf 3195149))) (node (node (lf 6107144219) (lf 8265006115321614434320) (lf 990910671452045392) (lf 6107144219)) (node (lf 11806492703664705568800) (lf 1008906384169500726) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68727060930661) (lf 860288695038050342) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522881) (lf 882782498147827724) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409359877) (lf 10939293736) (lf 945857082320945188) (lf 1409359877)) (node (lf 15101075617) (lf 119852807815192) (lf 15101075617) (lf 15101075617)) (node (lf 131405532717255) (lf 112163071524928) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023667) (lf 1099000917779185732) (lf 2023667) (lf 2023667))) (node (node (lf 1155085) (lf 100067639058486) (lf 1062940778772955174) (lf 1155085)) (node (lf 8781505959233624260750) (lf 981896879422521372) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810525) (lf 9298122896727891165262) (lf 1810525) (lf 1810525)) (node (lf 1007727) (lf 765686706262540296) (lf 1007727) (lf 1007727))) (node (node (lf 12013723795) (lf 1135026963804553306) (lf 8707809059874974351416) (lf 12013723795)) (node (lf 31339772715033) (lf 131955086458920) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990819) (lf 1004421473555382284) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 972852292208951304) (lf 3424537) (lf 3424537))) (node (node (lf 33537319477269) (lf 8855364976076177129488) (lf 33537319477269) (lf 33537319477269)) (node (lf 1459221259480481796) (lf 113261777895496) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16980484301) (lf 1099000915765919782) (lf 16980484301) (lf 16980484301)) (node (lf 3293515) (lf 747678906030800916) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1105927) (lf 1008895936393117712) (lf 111056043720740) (lf 1105927)) (node (lf 25841275035655) (lf 1135030259721961496) (lf 25841275035655) (lf 25841275035655)) (node (lf 12396716465226540187664) (lf 119859653066816) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2105561) (lf 122609640030288) (lf 2105561) (lf 2105561))) (node (node (lf 13758505101) (lf 1080963977066709046) (lf 7969876238833885413418) (lf 13758505101)) (node (lf 11289920815357025861650) (lf 98967723819048) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1135030266232520908) (lf 105014501302310) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1958079) (lf 7305658325498614562824) (lf 1958079) (lf 1958079))) (node (node (lf 810733704834072708) (lf 702640711539064848) (lf 111056043720764) (lf 810733704834072708)) (node (lf 94905178124557991190806554) (lf 112162267054126) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6912794663) (lf 1004423673115541524) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 666609716033650700) (lf 3309861) (lf 3309861))) (node (node (lf 121506840682645) (lf 1008892084880637976) (lf 121506840682645) (lf 121506840682645)) (node (lf 1035945575395639430) (lf 14362771542) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911055) (lf 882810542271004722) (lf 16040911055) (lf 16040911055)) (node (lf 3539291) (lf 9002839851673342902292) (lf 3539291) (lf 3539291)))) (node (node (node (lf 40133315338247) (lf 123156241842200) (lf 7748398214159633039398) (lf 40133315338247)) (node (lf 1333096278779019272) (lf 7895990175650529263644) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 135804250415315) (lf 13825065032) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846250171) (lf 1062972122102333528) (lf 16846250171) (lf 16846250171))) (node (node (lf 11745239183) (lf 12885426211) (lf 9002920932959310135346) (lf 11745239183)) (node (lf 101167217918100) (lf 138550545711144) (lf 101167217918100) (lf 101167217918100)) (node (lf 106390194929471084095537232) (lf 1004410478170505224) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 17248952545) (lf 7231952413996934955016) (lf 17248952545) (lf 17248952545))) (node (node (lf 14429905047) (lf 95667175669776) (lf 1062957271447371844) (lf 14429905047)) (node (lf 1423205656064114716) (lf 927853685101936686) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7315742763) (lf 111063492804644) (lf 7315742763) (lf 7315742763)) (node (lf 3227955) (lf 8117315066942334484492) (lf 3227955) (lf 3227955))) (node (node (lf 86441664369572614215221262) (lf 105565196386328) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175256455500754599946) (lf 8855301946572114755638) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7852679219) (lf 909832140437930040) (lf 7852679219) (lf 7852679219)) (node (lf 3244397) (lf 972858889278717972) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 93462515236900) (lf 1335429)) (node (lf 6509830173) (lf 105557948629016) (lf 6509830173) (lf 6509830173)) (node (lf 121509793800333) (lf 105565599039546) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980549875) (lf 1004413780731969604) (lf 16980549875) (lf 16980549875))) (node (node (lf 2885902347) (lf 13086818344) (lf 972868784883204134) (lf 2885902347)) (node (lf 25841409253391) (lf 105563585773596) (lf 25841409253391) (lf 25841409253391)) (node (lf 138003542139091) (lf 15034056800) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719069) (lf 666607514057605128) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 720655664502898824) (lf 138552156643452) (lf 7969885253729721565240) (lf 720655664502898824)) (node (lf 101717107859607) (lf 1135012667535654952) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925349) (lf 860285394758287372) (lf 1925349) (lf 1925349)) (node (lf 3326221) (lf 7969876220142187741192) (lf 3326221) (lf 3326221))) (node (node (lf 10537361555) (lf 927820693310603280) (lf 1098999263142838352) (lf 10537361555)) (node (lf 581699) (lf 102266661568570) (lf 581699) (lf 581699)) (node (lf 1639378441600868458) (lf 891817740720455718) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3227973) (lf 972854491232206860) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483134469) (lf 107212047581200) (lf 111055640952868) (lf 2483134469)) (node (lf 319523) (lf 1671192) (lf 319523) (lf 319523)) (node (lf 1071978770998018190) (lf 1008911876090298432) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880279) (lf 122608834707526) (lf 16577880279) (lf 16577880279))) (node (node (lf 9887580933094851559428) (lf 1474723) (lf 7453286339975785627690) (lf 9887580933094851559428)) (node (lf 16174669969) (lf 8265069172313467502620) (lf 16174669969) (lf 16174669969)) (node (lf 68725987057693) (lf 119861129461846) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105591) (lf 882780298319003656) (lf 2105591) (lf 2105591))) (node (node (lf 14161436819) (lf 702640708586242064) (lf 9002983986652628320312) (lf 14161436819)) (node (lf 106115288719541) (lf 1080977167783411752) (lf 106115288719541) (lf 106115288719541)) (node (lf 7315693637) (lf 1099000914021089292) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 7969939270536971042824) (lf 3375389) (lf 3375389))) (node (node (lf 51131384569877) (lf 131951059927056) (lf 51131384569877) (lf 51131384569877)) (node (lf 1026932878448541828) (lf 131953475846216) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584211047) (lf 882810541734133802) (lf 7584211047) (lf 7584211047)) (node (lf 3211601) (lf 765693304540315668) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9597689991) (lf 10939072536) (lf 118753162035236) (lf 9597689991)) (node (lf 88859811084653856798556166) (lf 837755296490520604) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12470512453668770955282) (lf 8265105220901695832128) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2056315) (lf 122610311200848) (lf 2056315) (lf 2056315))) (node (node (lf 13758603405) (lf 878307492936286266) (lf 9002920928561263624234) (lf 13758603405)) (node (lf 102816485367955) (lf 11677319208) (lf 102816485367955) (lf 102816485367955)) (node (lf 1135028616763637916) (lf 860268901815189512) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8658067553) (lf 9002758780282980319240) (lf 8658067553) (lf 8658067553))) (node (node (lf 810733704834072708) (lf 98965710503952) (lf 129749620490300) (lf 810733704834072708)) (node (lf 138001260044443) (lf 1135006073821823022) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892551) (lf 122606686879780) (lf 1892551) (lf 1892551)) (node (lf 3424553) (lf 828739301008506892) (lf 3424553) (lf 3424553))) (node (node (lf 8117288054694580748428) (lf 102258474024984) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 40136939708425) (lf 16912908412) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974385) (lf 122607492530226) (lf 1974385) (lf 1974385)) (node (lf 3375457) (lf 81369229656084) (lf 3375457) (lf 3375457)))) (node (node (node (lf 40134926016521) (lf 89620666974236) (lf 801731997163995174) (lf 40134926016521)) (node (lf 10994520702000933650442) (lf 98966516072476) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8191327264458147414166) (lf 1135020364117164104) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727732019261) (lf 1099000919389798492) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 11745222791) (lf 1008911880586788928) (lf 9003001997752602951730) (lf 11745222791)) (node (lf 134152566751380) (lf 927841584031383592) (lf 134152566751380) (lf 134152566751380)) (node (lf 106390194929471083827036192) (lf 105012487913480) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3219847) (lf 7748461248061741924360) (lf 3219847) (lf 3219847))) (node (node (lf 48929945329673) (lf 927840488949137424) (lf 9003074065242245660740) (lf 48929945329673)) (node (lf 516151) (lf 113261375242286) (lf 516151) (lf 516151)) (node (lf 16040960235) (lf 122609640030244) (lf 16040960235) (lf 16040960235)) (node (lf 3424567) (lf 801717704855011340) (lf 3424567) (lf 3424567))) (node (node (lf 1564833) (lf 1474584) (lf 1564833) (lf 1564833)) (node (lf 129206509478091) (lf 12214403126) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577896691) (lf 1004418177973239864) (lf 16577896691) (lf 16577896691)) (node (lf 3285391) (lf 9002956945263654748180) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 828760191729549348) (lf 1335431)) (node (lf 4362346513) (lf 963875879145439256) (lf 4362346513) (lf 4362346513)) (node (lf 990904631520952460) (lf 1135009369000837178) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16980549813) (lf 1004418178778546244) (lf 16980549813) (lf 16980549813))) (node (node (lf 11476770955) (lf 117660831105064) (lf 7969876236634862157862) (lf 11476770955)) (node (lf 11142328850567594852390) (lf 112160655605788) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 138003407855819) (lf 1008926176989413466) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606975724) (lf 7305577260705321746440) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 3422740499) (lf 15033172003) (lf 909828285167910968) (lf 3422740499)) (node (lf 7010591510958326464662) (lf 117653516124200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925351) (lf 882810539720867852) (lf 1925351) (lf 1925351)) (node (lf 3490065) (lf 7748524298456525225992) (lf 3490065) (lf 3490065))) (node (node (lf 12550627475) (lf 1134986279256653840) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 1135009372759359546) (lf 1630403) (lf 1630403)) (node (lf 16980484331) (lf 122606687223846) (lf 16980484331) (lf 16980484331)) (node (lf 3162439) (lf 8117540246923703418892) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630814725) (lf 107212047712272) (lf 129749620326436) (lf 4630814725)) (node (lf 1400995) (lf 1080977167783411736) (lf 1400995) (lf 1400995)) (node (lf 44535523123217) (lf 13691781184) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577650871) (lf 1099000917913403462) (lf 16577650871) (lf 16577650871))) (node (node (lf 1206980094371930116) (lf 138550545711171) (lf 7453313361573549899818) (lf 1206980094371930116)) (node (lf 16174817425) (lf 123155772080156) (lf 16174817425) (lf 16174817425)) (node (lf 123709890977949) (lf 123159932829786) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056439) (lf 945830694041714696) (lf 2056439) (lf 2056439))) (node (node (lf 15944596496389) (lf 112159849906192) (lf 891820483057057852) (lf 15944596496389)) (node (lf 105565532897460) (lf 16107044904) (lf 105565532897460) (lf 105565532897460)) (node (lf 6778560549) (lf 860288693830090772) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 8707836055084459556872) (lf 3359007) (lf 3359007))) (node (node (lf 85837127663781805736280084) (lf 85764591550488) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821735768226848834) (lf 119860459110490) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449927727) (lf 972882534281707562) (lf 7449927727) (lf 7449927727)) (node (lf 3293523) (lf 828743699323617300) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11208351879) (lf 107214597963800) (lf 990910671452045348) (lf 11208351879)) (node (lf 1035927981531652258) (lf 1008892084880736284) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1089988771729391762) (lf 8855446067257749012544) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8255135803) (lf 972892981051457618) (lf 8255135803) (lf 8255135803))) (node (node (lf 1140973575) (lf 12483584058) (lf 7231952437086679138354) (lf 1140973575)) (node (lf 8929061901273753084066) (lf 102266661453864) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 778327) (lf 860278797419986952) (lf 778327) (lf 778327)) (node (lf 8657838145) (lf 7453250292487068925960) (lf 8657838145) (lf 8657838145))) (node (node (lf 5838675991) (lf 112159850037264) (lf 891820483728162884) (lf 5838675991)) (node (lf 1126004372998013082) (lf 864786790799114286) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16577781959) (lf 105015708942372) (lf 16577781959) (lf 16577781959)) (node (lf 3260715) (lf 945832893064970252) (lf 3260715) (lf 3260715))) (node (node (lf 990879889489035404) (lf 113254932480024) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 48933703852101) (lf 1135030263480287328) (lf 48933703852101) (lf 48933703852101)) (node (lf 1657395039200723024) (lf 1062972119552196658) (lf 1657395039200723024) (lf 1657395039200723024)) (node (lf 3490145) (lf 1098959680723976212) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760605864921497911300) (lf 864780749122306076) (lf 8117369124431514189862) (lf 79791760605864921497911300)) (node (lf 12550791339) (lf 981883685282988060) (lf 12550791339) (lf 12550791339)) (node (lf 1777753) (lf 16107044936) (lf 1777753) (lf 1777753)) (node (lf 68727329366077) (lf 630578717038575624) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 44531361898505) (lf 113262784528456) (lf 972878680487854136) (lf 44531361898505)) (node (lf 65424767508531) (lf 1135007169977434152) (lf 65424767508531) (lf 65424767508531)) (node (lf 1013431976714764448) (lf 972882532000006152) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293443) (lf 9002839845076273135624) (lf 3293443) (lf 3293443))) (node (node (lf 84626873552489231146975240) (lf 1135006071808557072) (lf 1062958370958999622) (lf 84626873552489231146975240)) (node (lf 1564855) (lf 123156980039726) (lf 1564855) (lf 1564855)) (node (lf 16040943819) (lf 122610311200804) (lf 16040943819) (lf 16040943819)) (node (lf 3506491) (lf 828739302619283468) (lf 3506491) (lf 3506491))) (node (node (lf 1564827) (lf 131953475846168) (lf 1564827) (lf 1564827)) (node (lf 8634058124478226456770) (lf 13691699254) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880275) (lf 1062972119954849848) (lf 16577880275) (lf 16577880275)) (node (lf 3482023) (lf 765703198936973348) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p32431 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x472602591c8a5cb060c971c7db0e5f204439752e18ab2098a942d28507591d5e40887568eef20443bb52df84fe0d6296ec19b03a94b6e30892d9875a4b5e3cd880aa5ab1ca440547af8a921eba1e8c0670ac60f42969c2410cce198417240f381ee03cc01443ad872a0eb2967c52300420982579c4db0dbe13ca502d2cf140a276c1968af2940b0cc450249c386620cac4e152d18cca131435052cf942e2f9c1978b0a88bf0e8c22f52cd842a0d8c0c681be8e7b1e4439e52bb84464aea965c66706b513de26d84f6876b01141da52c98b8a170c29852c781960772962d2c5258e06dc0dc8e7ca58f3a9c0d98e92a58b3a6c74281b51e154b0e0218082a5830e5401e8145250a0eb222fc60708bd4afe0cc80c303a94af637185a50d3d117e09b845ea577136c36f84f324560e3295cc3a10b0e14c28f9c04923e50d761be835c876f10241db52b7825a118295ac0190042020a959c01d01054ac602d8262a55f1394273845aa55b15842ae86d0859b08ec16652ab8cce0d7290fc6e3243d0e4e3738392a5530e8c22f4a05940a0cac50b470b8faa1c2a953c04301114a96192816b01114a8e11e855904bd4a8607083770b761b6c226923323b3177c3b1d1d90ec54a7e07082a286bf0df41af529d86fa199c1af529b8336076a94cd293252d17362e885cd0a614a5e11c809304f914163778504a52b15bc11c809324ce09f4949c75b0e194a4636a8688a3a30e642ba91d125194a3e01c928aa51b08e404c827ca51714dc1d7479b8faa1e6a944c11d007647b48f381448e531f5439452878bd2179436852858f3a1cae3c1872aa507147c2908672a36b158c8da52818a821564920527f86f61bc41178392a4fb1bc4281527b8dce1a8a93cc44d0db649de2dd92758fba49ce3ff87fd0bbd49c62dd837901c20a823fdc81910361fea937c6d9071549b626d86db089a13d2353c0d70196030c353805f00510eae1ca8537075549ae29a9269806247e2933c0930fdd499629a867f0b31498e3ad8746a4c3490437086d0a4b71bc492d525f8c8a1944368525d813209ea3b6c8130ed9496e271822f0a0945de0788116a10f421c1358269200d421e8438267204d411e823853d0a7245da823d0470a6a412292cd25922de14ec8cc52598a6a14dc8b852578a62185c2d85255826e118a3cac7050f29494e2418a36a44f0dcc913525180660eaa927c311236949362418a48a497028420052498f0a491e4118762a48b07dc1048116a4871f6439cc81b0e71490633186610a6148fe2bf85d484c308f413044038142100a8dac23d236948f6133905aa4770dec1c952398cca13143515237831e124a91ac5bb0bbd48ce2dd824d054510d627480fb086948c60508404a45f1314352522d89b6088c91384f524571e343efc7e10fbd48a61bb832b244f088c1c7522586ee09342dd82a303d60c3a911c65f03260d2a910c37d0cde487e2e186d0a43b13941be86710da1077e303813705c107760ee81f103bd4836289920d0b312fa6198832f17d10f0e2a780550785486e1339219848e01fc90bc7490e0b205438247018a661514818910d046a00fc124874f0e021e6c2a2910d072a40c401f8533075d485633386d0a42747fc3a552118cfa16623f7c02d020202e237dc6fb0fde1652907c6f50f2548363f688130fc9482e33e8612848b08d41225209846a00dc12452078ada1652902c56f0b29480e33f8596a4031e5c8ffc80f0fdd47f633f86128dfb1bf44048612a3f718fc0b78322a3f308d412447a98f52204c3c951f78f52204c3a351f58a7600f41d751f3882e0eda8f8c6050ce20b8a8f7c11d028d47b629e8248a3d718fc0b78478a3d3051c8f3c74d0e4f1fdc39341598f52204c38641538c82191c368408d82b200540a9408b811a004404551e589c614128f0c6430c9e1b422cdc3a123c10c5e2ac831700c6098a2cbc59b0a0e165a0a7c129029d478e2b68598a3c3161c0558402825304a4093820c886b174c21a51a389d2174c21c43b3873a0eca353c1c7039a030c106812723451a9635286b50d4d468e11e80d90052071c0e691a2a35f090417591aea3bf13a421a51dd8b2a476e2eb8568a3b3208c3fc51d790261ea23cfc39d076d1bd637a879ea3a704ac0aa4005800a000c8ec51c9873a47223adc8130eb51bde37b87aaa38b0014000856f04f51ef637e87bc8f5f10541db40ff81c203fc0718031238e474c8eb839d238e00c4003800500021514148905b0ade09ec3b087010f5e46748e251d381fe474a8ecc3430bde0b3a3b8c6fd0ee11e8601680331f1d1bde37b87a0a3af0a3480d51d5873a0ed28e9c0330062410a8e8c3f12387470c3b051cf8b3247363d488130fd9472e36a85de8eab20543aa51c98a960eda8e3c031005a3d728e2c3f1209d470e38087ae8ea7204c3a951c18ede1d76407875ca37f042c8dec7dd0e3b1ffc38e51bb82d205b401451b982d6059c01451b781c204228dac06704c50e361b9838ca367028c153828aa3630b9c09582e0a35f04ac2fe82e0a35b07cc0fd81daa35706640ce8404a35307d40fe81da848f08d412351a798d211344ca51a5888e10f464751a380c608328cec04923394686023815687530e541d4519fa33e468401680311e8946868cf8e97006e39f28cfc02f006a00ec73f519d881a0eda8cdc2230715) (ReplayFast.packedGroup 6 0x5740c347a7833a076a390c7210f4d4e1e106831b055d4bce03b92f2a70b066c94e52e389ee4b8c0c453838aae14c29c0c6b70d7e1a8a9bfc7170fe94df606b85af2536076c351819926f7198c9bcc28b05254dde31b86d0a6eb170421553738cd60d74300c6010da14dc62e082a0a6df1e343ef84f6a6db00e405e536b8b0a0a2a9b4c66f06bd4d9e3a391f8a4df03842dd926ea64f0da4993536581c2041a9b1c4b70dae13d299fc369267d4d8632d834ca6bf1bbc281535d8db24d6e1c693598d161fac3c3535780ea04229aac19d26354d4e97f85dca6a3088403a8487269f13dc9718186a5db1b6c976926c876701241d9534d8dca131c981534b8ea21e729a4d1bd09ed4d1e9238718a68b1ccc0c35343a3720c929a0c0e908594cfe10a84b726114cf633884ac818303240608028a613113498453078b724c1a99dc0e1266d4ce602380d8a66f0e3497e8106a66b1cf440f53338326124a998c559265f016c130532d8ab20982995c54907614ca697e838ca64f1b641c653258aae10c2991c07702114c862b183cea63f07f408b531d831e12d432c8492a6370fd425553198a724c5e9049315a4261662921c21724854c4e1fa8434a62308a426485028bc3069c33884aa8bb7178435685daa61f0854986c6dd07194bf638f878c8997132c97e530b8dbe0e32921d26d24860702984c6df071a48ac27a530781c610aa982c6db0b724bfc2ef48038f1e200a981c22d0a054c061988386a5ff4be427b52fd8452140a399c7330f194bee9408086a5f31f7c40052f78572022a97ac5c105454ac62ac92b0a5e70424978d25d0bbd4bbe27992ed8d164b863f587d8a5bf49b4952d1bd02114a7e06681d6a51708a48f25289884a10841fa84d2a503015c02c820ca37f11348df926ca4fb07bc3f2526f820e177492ec7211005495e2e38436a4a314ec96d47ff8cb21ffa91bc0e3021148b636b84b709e548a609b860705c5487e008801d02ad486e34485350d151a9e02386a68a8f151c92b5211847a4b82905c37f254947b6018921aa3a314d490551b78a7a47f28cdc535242120a61b9922c904f0df496f48258cc6487a411c09923a10ede1d083b690430de494f481b89c649f240cc23d250120561b9926e902708d49444811872a4a2a407c39524a120262ba925c8fff137491b47fd807647b23f0c53d23f10b2636f9228847708ec1644243846a090a1c7c373071d0a861bc82a084f308e413c427d847209f213dc23904f51f5610f91b689eb136c27a43bf872e0efa187c377061d096611b825884af08dc12b42a386f20a8a14ec37905390fc61cc83f0861b0ddc186430b86ee0c2a14fc379053d09de11c8276859f08ec16742cb84760b2a3e6c37323350e2e1b9838a87130dcc1c4438786e60e1a3c8c03d07510e9e1ca83a6875f0e541d74455873611521e0c3970781124e26e849288571384215473f8f221cfa3c7c7910f1d1dae3c8876a8e431e4439041ef8fc207ba39dc7e10e751ed63f087b48f071f843e6471f8fc21c7a399c7e10e651d463c187508e2f1e0c38b47758f061dd2007c7d5001d1c563ea87148f7f1f543df47f78ffe1ff23d9c7ff0f651d9e3ff87668eb31ffc3ac47a590221e923f5c81b10311f1e40d87c68efb206c3be474590461d1237fc8230dfd1f1641187c48f87208c3e147b190461ec23bdc8230ef506563fb81948fd31fdc40447818fee1e023bcc7f70ef11f4640787d08f5b203c3d64711901e1c423dbc8150f6d1d0e40987428de7204c37947b990261ee2359c8250d651f9e41486b28fcb209c359474590421aca2a8c7eb0aa1144e3f385128e871f9428947418fd2144a0f7c74303dd1cfe3a281ee8e6b1d040f746ff8e7e07ba0cac7350329003e37f800e8df31be400746f38de6003a124c2350a6a0922975c04b0f3d0d3e1ba834e86970dd41a5434d86ea0d32248c4dd092111ae26f846a885b138421643ef87320fba1f9c39907e50fb61cc83ec88af0e6c22b44f389b613ca277c4db09dd13c626d84f08f5f0e743d74af384462bca965c37d25950ed61ce83b48a0b138c282439386f60e4a958c23d256147ce1ce91f2a57308fc95c52ab86fa4aaa95bc3a3256d493e2b1924ea4db088493652e98dbe489a946c5752519492e1d0924aa4ab181c92a5231874248c28fac39523e9482629c9208a3e309048f8522386ea488a201c3a108050f0e1cb83c2a5cf15148ea42af87020aba21cc4e9087146761d0919c87630e741d844078742101a200c3a108010ffe1d083fea36309048d8443389d210ca218c4e9086110de274843686430dfc190432586fe0c92193c37f064d116e1d1845a86c30df41b0435b86fa0d6a1acc37d06b1098e11e826284bf08f412f51b3847e46ca16ec24105b90b8612082e088c70e8c231445d8746117212ec23d04b90f3e1cf83ce88fb139c23e447b89ce11ea23cc4e708f10c7e1bf831e86470dfc19142e584820b9216fc24105bd0b8e12082e2851708fc14543cd873e0f321e4c39f07910f2e1cf83ca880b0e8420244618746118223ac4e708e911de27384768a03138c28044ad89ca12b2254c4e50951129e27284a68957139425551ab874246aa27fc4e309fd13f627184fc8a07138c28143d1873e0f42957c3a3255d47ae27391ea83bf09040ef51fb86fe47ea18bc23d062d)) (q (ReplayFast.packedGroup 6 0x355401d94471b2614fca26874f23f151366aa853f0076512e3cd83aea88f152c1da544586fa0e042be87af00260a2a409c54b23e50a7e14f8d5502760dec40985330a7e364ca229447152e07dc0ff81d8a88f07dc0ff837b23e6075454b54459aaa204c29c8dab0a7e364c14f837b1b16369c20a8c3e9b1706dc6c848139b1636b4a22881306f6187c62a54459aaa0a7c01d91f90e9e1ca4a21814706fa0dec60b83671b21362e17f8d55053e00eca0f42ff8bde0bfc6c55443823a046c6d08d891b1550ee2a283b09b130df41bf8ccf826e181c1724c138af616c25adc0450f3d0bfe1be837f0bd617b417281371b410a7e69e8d5510260df41bf829f1b160bac0958dad05ca14f42f582ff283e35540158037007e344ca248d928dfb012c97342ff853e362c1be837f02560b942f58d5510260bac6d6853d05ce36446d5867f05fe100e37e874c85ff35546d6853d2886091214fcd911aaa204c667837d06e20dfc1c0837b080636ac29c8c131a2600dc90487470e961d6c8ff93830b3250e42ca92650cee19ec6c485d71b5a0b0417680fd1b1e51145f18b5b05fe0a7a9c1c56f28763622609cd910806204c1be837f06f60a346c4834317c62c0460982ed1b1e0cbc5074c139b563644362837d0d7a0dec6d6869f0cfe307246bd1ff0b25100e14784028df71f9c12144039b22150437d80431aaa0df4104837b1b120d0c46a88d7288e304ca248d930a7e00fc8fc87470e9a1d6c3b68781251a09f41b68d99001a19d4209857b08060b3c2d885eb2706495aa24c54108321e7a8e0c001000609f48e082ce98270d0c1be837b0aea36642098c12a88f36246aa838106f6344c01b80930bce0b0407e9447252e141c8fc87e78fce1d3aa23c0931aaa00dc3b087e78e2a02e237dcd5519be00c46c886fb051a0a446c48dab068614e42b791f90e8e1d343ad876d0f024a3413e836b06da366400681ab0cea1a0c1678da70bea10446d0849509ad1bee66f8d911aaa204c667837d06e20dfc1c0837b1a261bec5f18b5b288e36ac1499209287609c43a6874b0fce1e048ff836d24ca19dc33d8dad053e0bb417f8d8ea88f0e041be837b16b6344c66f858b0bce306c2dd92451302040441087630bb51bee6aa80311b220d0c6c486fb01fa51141478daaa88b355429c920928761d3c3a5871523fe02fc1b385988fcf3554904874b23fe14e42ca46fb9b220d0c6c48d5507020dec1478dab0a7250ec90482c10e96175c37d429f8b760a7c3b587e6a84717bc08d9423065e051496a8610a88736446c78dad0d8a1af41bf837b1b561a7c33f8bf1065e2892a20c5fd05bd50fe1b18b9ea87b024c05e543b86fa0e042b5856d051602ac6cc5439868615bc94b54378e221d2a8d0c1d3234150d60ea81b3286729d45398365150950c62a4942f882a0ec28f3c03b028a479c123542d88da50ae2ab83cea84b17d40928454a83304b40aa540f971227c41968ba090270df41bf837b28323554a128d8b05be077c9e185fd1b4234f45c38add1b5a204c198940ea8531844a13c7e90e995096a0c8d9106fe0dec5c3837d170a1b1435e834306ca0d8c6c48b9314e20a3c35184cd1715508e166876d100a1842a0cc37f06f60cfca0c54218bde1842a0fc611283b2034a0dc75123f150661bd94131b1d505e2a283b4a82b17ec95b5413a8260cac19789eea82727541968ae0a8230dfc1bd833ea81f0cfc6c7540d8b7617721bac3750cb61d1299bcba106ca2e5a63ac6dd043e4cda4cec99d18ea31cc222899a98eb11342208996933b267463a8443190d502e01f83a72696091a300c6050c01502632d868aa80f00ec121540580e62c029bac0e926e910ae11080e3085613daa01c0cd044a076aa00d217048d4ffe0d3867109514b8636b92e0a7fb1bac32a52e3843a01d422492e2a7f703ac0768028a7df1bac9f753a18dca4e829fcd2fd071d4fde0c693f58cb60d2a40dc22f10354fce2d786a2a7e31b5c25884f4a7df08a428053ed845a47929c8c22108864e420b2c62d02ca0c3a9f5c4b703814fa625b8b40a7cf14fc1d653e5a37200a41698322a7c712d466353e1888e10ec55c53df88822aa27a8c1b703723d429eec16f08f94d3e10e934ea7b708740c353d9832e075209ac135026208329ebc37d033608329eac19b06bd4f4e0ce83fb09554f4603a9388a79f174c07d84368c1714ec1d692d70c151df61a6877d0f0d4f3692482a0a617088c98553cb8cbe4cca8ded1bd020d4e360cd938ca79309fc1af41738442136c08487190e3a1bfc3ee817309ed1cd639a872f02fd4f1e03a8186a78b196434553bda77a06fa215c42b0f671ecc3ee53c382560b729e0c16f08f54b8627992e10d114efe1fa86b50d7212ac0fe91dea66b4cd40e053bd8e761dfa9ddc7170f394ee60078760a6bf08a49af529b81ae4a6a9dbc05d254d4ed60218154a76719bc143835ea6e70df49b953b180864a0401453af80864bea9d6cf0b2132099c81e53ab87ea107a9d4c72f0f120e3a98dc66526354e9e10491dea07f426c133903ea74b04a40aa53a3834e0d729d0c4c70a054e7e3e387d8a73b08a4264935ea7374bf4974539984324e5e0398108a72b0e340e093938e761e329c8c0e3020d132e37284caa71f0fac21a538d84fe4a729b0c18d26c14e2e0cb819900514d861b39360a713) (ReplayFast.packedGroup 6 0x47fc0a3859906d236ce1b38c169a970ba46878d3f05d236246ba850b1a1e359c6a593b71a7233ec8fe8d629b231bcc3914d4b9a7e149c04f8d590ade36246ba85ed1ac6201e33f8613100e34d68ff92649a5336241be837f05ba4f0c16f81190bfa36146ba8d671a72358c69a8d291a7f0a446c04d358d8a1af4148869e9a5300f41be837b0cfe47f45cf8bad10160d8c6c84cfb9a96202a66bc75304ad142e174850b0a76359a285c2e91b120df41bf8d671b0a17f417282df05d604646ba8d39007a14dc284850b053e08dc1be837f0bfa520c172801d1a1e36046af857d1ab2335c39187b908aa115c232848d082635bc04c86f300aa50ac6b54cd7828a05e43248d7885d30b0c14f8cd70a7e14f46d08e2d05d20bac6f38d4304ca00ec73394070e9e1ca40a281790c92388266bcd89053e0df41bf8dc91c4a00fc66b8cfb1a52343408e8d3f1a6a17f4a4182e51a32005400e8265048e1d3c394814502ea02146694d3f9c4a372466b8cfb1a1a3624694829f046e521a67dccfb053e08dc69f91f50f3a1d443fe4d3f807e0e041bd83af0f3a1e5c3a891ff1a7e520c14882c1051a39e42eb92051b8934fe01f8d3f048d352e3cd91f49a8f0104a2d4d3f807e0a7c1c0837b04ca0a441608dfd051a175c6d9856f075e48042ca4cff86d22c0267dcd891a9633ec69f94831aa617b43298d4d007e351c1ef92da99f70a7c1328cde99af38946e48cfb1a1a03f414f811119ae01448f683e11a8d33ee14f948104ca03f4712803f048e1d3c3a6870b0fd251f4a458cfb1cce0a7c01f80fd04ca091c3a7870b28fa1ca467f81449ccf04647334cff822205e4684864919fd33ee6c48111291233eaa45c29f007e0994123874f0e9a1fa43948d891a5204740a281791a5a192469a94898bda1842a40ce251b92520466fc03f19bd2ce659c8b3d09062782a40c29f04ce5204686811119ad520614f8d89046e52046948d19290634d4a43d4850ff9520e1be837f290d520614f826729020444a4154878bfa0ba416f548399ce192c6845481853e099c01f8d8923f20444a428cfa9c4b37246c4829f1a3e38746a1803b1c4a520ca42824704ce5202a42c5ed2851520e07e82c300760a7c6d08e2d05d2379c13282470e9e1c2ca3e9481822233b2a3ec05102ea01ea712c2911c52381401d8d891c3a0df41bf91f90e8e1d3c3a6874b0eb61ca43f491ff23fa38b42fe82e5002a008c8f781ab036e036471284111c2a51f4a3fc28d1b6d51f62b7859906ce4a328fec5ed23f9372614f837d06fe46bc9db93c30bd60b9c6e48d1f1bce0994122874d0fd238147168291236e38a2a3dc3650c1951e612a82750e85512e15e85689b9300fca0e8dc8813f0df41c0809e9b9300fc14f8dc904ca337a6e4c37f06fa4f0c17393b70bd60b0c3088dc899bf091ca25874e8827104c66f457d86fa0e042be809ea8ef0e041bd82c0a87b123c1f947bd8f7a50f2a3ac24528e7484c2ca547182f20512a37c0cf058151b604a83f0a3b3024c3a3874f0e961d6c38a91ff04f602e43f785950b3216ec36a91d9104151ae1a191c08def1bdc1f8546980224752a33c38106f64914160545f8d06517a6e4c37f1c0246bc6e454658a4e0a2a733c11d06fa0dfc6c482e50bfa399aa31c11b023a51866ae8d891ae9517604980951b6e365c70a479580660eb43ca807ea883147c2d8541385f24edc178540d8ea209129dbc37d06fe4e0e09582e48ec750343b18820a39f504c56e4dab80a602026d3c011003a05526d0c37d06fe38b4a208dce813f027c1454d99812602e26cbc37d0702364e2c380ab05150a7e689829e9b231ca40a34d558aea0fc23dece55036a351a3d1c7bd0f4534f6007874e9357119c21489aa9a270dfc1c092a299bf15ec918429f853e34f49db8d9319be012c3cf93b70a8a364a66fd3b71b263554a2e80371a2610646d58539270636448e793b71b263554a2e80371a2610646d5938303fe365c362840d095636640188cdf0002369c14f8d3d07e6123c6d092b70a320ed2a2ed3b71b2651746d58419276e364c2a4838106f6179c16083b5248951769db8d931aaa5174689840d1b323644a2fc53923f2484c8f14d919b2e36446d3545da706355429c8d971b4e48243a591ff0b3236463418d90a8b70214a2cc01b01b151561d78d9da8361e726cbc29f1a7a35546ce94551b2e364aa2bc05d0111515614f8d3d289e367414f8d3d1aaa4edc6c9804b0f5e102420b8dab1b32344c29c9383006e482404a94538e8e1d3c3a591d70e2a47fc1f880b9088a16529dbcd9d053e34f46aa8d978a7e00fc8fc874f0f360eb41e983e11b2e4edc66f545182fa0202a27c54525d5513604a94438e9e1c5405e542f892a48c26d6c05d079d363e04c857507e5362e04a87ee85ff025405e429fa886362c6d38d8f0e9a1fa46aa803b0e9e1ca40a3942f05fe36b4a268dab27061d2c8ff829f1b220da42cc42ff853e0bfc30983691b2151366aa803b2886362c6d38d8f0e9e1ca40a3829f06fa1a6c6c8944786c60da4614542f9aaa362c6d385330a7e14e46c9942f1b55363e6aa803b046a47e43fe85330a7e14e46d68d931b56363c20a8b5a9b17355411a94471b5a1ff46aa94430076362aa23d4431aaa00eca238d8f1b171d3c3948d8b028d363e66f8d55280e09ac3258d8ea88f))) (q (q (ReplayFast.packedGroup 6 0x533625a94cb896e32faa64c35f295547b602891eca98f1e7438b8d98a98b02bc14954c388525292a60c3af27774eec05e54bf8eda0b2aa5ec4671bd94ace02192b302a952ee6ab83d11ad952e611186df071e48ac57954b789c6139c24554b58886038c1109349021152ce6ca83d11c2552c602d8088a95f36a41e88e3ca95b4be42ee54ab8bfa04ac17582e2a953103c9ef44d589c6139420d869b09a94f8640984e303f2080427291c927c12be6588832d15f1529e208924aa94b01542a783c0a5ab17b496a91eea8930124a2444cf80921ebc26754a38df21eb468a54a182be087424186d725ca13ca267c6c30d76138c27284170d3e133aa4fc4e709d24e52a4ec4192391526e20a854925d552662938462a92f138c2728ac3198612cc663549589ca13a4a49c0ab0b0e101aa48c5fd05c5523e204948d89ca13a420083ff0026145c3cf548b94761104523548789ce139492a54818d861aec30f86a0a5ab4b54309547f8bfa18929b8c0e926e151e610b93cda4ea13d2913c6df244e03a42e093cca8b71c4438354558dba16e410f844528a749cc1c7543d8db6113493a926ca85f4eec6a5542981721c4437c43898dba0e22939d2730f15117627384e508b94abe2fd92aea7c30754268445d825a117292ac3a324a94f7e27284e927bb15ec1ff539580ba0f2a346c6d70d194d6e5618abd89622af2990c671034e0d7a98fc36906ce283a96dc6d90cb24d6a90ac067264147769f093df1541470637192149d5307c498f4e218dd64c0a12bc05504ad36d62ac8be49a1b0254a1e47d18a22115a3ddc0950ada514a289c55707990fbe02283ef0a26047401587bb1e56025478781b3017a051c39387128f8310a44d447bb808a0fbc7638513023a50ec015840b1e8614e47108f0e87df144ca1d8045005617b4686840b082a36d408e8ebd1d763b0c04a81b5091e115c3e087bb0e2e1eb43e880b707de110c25c4d0d8a2601146868ec51b6b08d429e94869a1b00ac28980451b6a14d46864513a8761514022804b00220e6c74b8eab046a14f42f691c1082a10247518ea91d4215b428991dd1a2a109c21483cd1d3d47768eb87ed23b9144e2b6854d0aae144c74f87ad085234528e0c04b008a3aaca1d80491d4e4704754867d0d4a4b148f4c1dd15854706022804b1d2e0124015840b1d420254962853d288647e2733c1b323dd38962478c949c4306cc8f491f89b9718cc23a4dc9846a1ff26e2c587080936d629e85ed285248226bac2a504c1357608080be9a97025405c41238736048c04886f29a3b345c37486d09a2f18cc2454d15812a33fa686cc171d6933fe2b683f098530a2c80d4c17a3fa06cc405872923dd2f961888262970b199c34f4b498d7e1adc311869e900f02a4055835e8f7f18fc9ee475d806e00c47434755850a068c1ac45f1824a0b3c2f891f88cef1d5428482450e8e1d6c3b686768eab0b2c8e087710e9a090a3a4c03b0686046c13e875f0eb61dc43a382cf0a1247e23a0c53f007e091a33dc24704b21d543a44677859608ec288800d04f917ce29f803f23f117c63b687468afb4c9c37f8784835f08549ca4097813e0ba404b8e051a3a00fc29f91f90e9e1e6c0d788111c1d104e2a18624835f00fc29f8dcb23f21d1c1ca857d1b6a104c14f823706fa0dfc1c08b8d17362d4c1639478812f027c17481f703fe025c68f8d171a1a075401f853f23f21d1c3a881af08270bbc32582f6832b0a7c11b837d070206520d7c11b072a142c53e8413068606bc68a4413853e0df43ae41af853e08dc1be838106f60b1c1b18b4b032b095412987410de615ac047828a812f027c1748773012e0ba46e7829f06fa0dfc1c0828d082636da0a0c2fd0669025e6a1803b1b9e334417782911c5214e48fc87470e9e1d343a5875b0eda1ca48ff947f0f020ca408d829f06e20d0c2b781af059e08ec13c827d0cf619dc2f88305049a0a6414b80970fca05040f78211032906be08d829f06e20d0c2b7827904fa0b3c1b6836f0476164c14c8297012e17c42f986dd035e0c1493e4775801a0b3a0cac3430f020dac10d86d9071e1e343c281ef0e8a048404b8659032905061be837b19fe05023b9c53f007e51523b7c56f0b31104e1a18b4908262e1204fc37d1ac60ba46ae8d671a1e2f9404f828d1ab20d0c1bf8b85053e1d761c08b490827093456f409f9ac6357c6ae87751a720bb46c2853b0bde104c6ac857d013e36042b588068827357c1768d850a76011c6b186c506fa1af41a1841302321d740a881d30d4230a23aec37d06f61a046be81d3151a0da460b4413868617bc16787730ede1db43df875d100a184c33f86811b0235f49468d6f0826123424a84571ae91dd63ba8d5c9a7f1044a174a87950e093452b477582361dd428885091a7e37146b147759ac6046c6e48d59068600f416787751a9537262be809f1b0215ac29b8dc49a971e744088d3e97cb343c6e48d5d053e0bf4194837d06fe358c6a582ef051a35641a18be514e2074c6be82910d0636026e4cd5d0652358c6948d4b853e0bf41be837f170a0d0c1468d589a53187c1784a7186fa0dfc1bd8be317ca0da4543450b86fa0dfc1bd8b85170e0d8c53842e985d2142c6b38d0f1a52352c6c282eb1a72399c1488d391ac60a346ac8d810ade371601e837d06f60ebc3ce87970e56) (ReplayFast.packedGroup 6 0x1b3636786cd0b020a2c63080a3041957264bb843b12e5571e2218c3084b3015412c4981929625341b3898092970d941b4894aab8b086c108894c953312c454c55c382a20bbaae0c22309ed56fe2d7927aab7b16ac29855bb826e11828c0d17123020f5c79a55b9934a2652ac9c2d12b260d72adbc44d188556d60208084ab6725fc1b48948ab630f1c03455af8d821ae434f49b1887626c2a82d505131d56b676083db209956ae00b802501b151660089458ab373cbcacd9126ab533be489383db222d28f60a581d4945328f45148a30947b111c21e8a3cab430a140564c61814e568260cca9b18320d9c63055a7825a0542185c15d06152a2e1b28a8aab4b03c421940ed81da01a290cc0312431568e1118217043a271a5d9cbb9176a12c45d955a18b020a2aacfccb11e5e45ac1eb917aab3b12cc63d559b82ea3fbaaccc55b07911e5628a87949837318c54e8367183555deabe9576a31728841088a9a9c4b460c8c58e25231d1e5628b85d4813b14dc3ca409b813a026c106496192ca10ec4b05597a5f2558aacac2d12556564e0fd8322ab2305bcabd8326ab1f008c0a8558d82ba2faa5dfc4b1177d562e02c81709453110451455898aa615a2ac3c5210a4e1752ac2c1f308f14e8e16c93a2ab070c8c190816b04c153ce11e824106414ef69fb8367031a4ef27f4c5cf29e53f9616c835c9d4b3f947f483d71d4956060238150aaff11e423a816d079955f61d1839f08e955ee12083a30c0e14c2abcc2d5064555de8dd847aaad311ecab48474aaeb4aa42565573833a130c255557185a247eaab7c16f064d55b611793a095f705740af8afa8f9b12dc1b487ccaad7110410e9352aad305a4230556783f60c9aab2c6db09ed558e36d84eeaac31ddc187555f887654d2aaec48319754f169e28f32988f10f462353538db64d4aa9fc6df2a7d556e36d84472a7d44ee341867f227555662a185451e35555e0d3819f08c155560b7832499af335c3a3555392fa10fc5e548d791ae1d2a8e2c7ed0fea1d6c3a891c5048d4f168b783d722fd095e2a78256a66b442c77a83d72229205610a836910291f1e3e38786a3ef00dc0f08d9883c700dc05d81e1a86e091a0e2c18f266a4f120e1d1f707e506260e181e1038906160c481e3030955460318262aa9f48a4193554d89821a72aa5d54b2a9a0f941ef8eb6aa9b410c1f18ebcaa973b0482b83e1208955260338260aa8f312421d8c5eaa773af4a9d904288e3019423883ceaa8b1c0c03f55438026006c044554180b60164193553f890e4d3aa9ed201102154d61119534aa770f5c8255539805e3ada972d2e509ed54de3168af3877611aa3e6caf324561f32a9ac6df26de1f3205fc47f09ed02ee05f8001017554ce02e8512a85f00e4a17928e9b2336440a35531844a0752a97c03d0bde4942a96c05d079954ae0a3800d0179538608d94e097cb146428a831117ca007417246a7847a1a9aa00c031280153d622594f4a8eb14e4a3a45f18bea17c2a7fc21f29fd533e04994cea8fb09a4a3e4c178a6a305a6aec02d1ab94b8e24392e28857110c21547638b761d8a9f5c21727d54f4610c93d0a677087c99d535188924d42a84c5532a1121ae10b886aa37b08848de54e589665392a94c037048d549e01d8246a3830df48e04e67806a399aa92c039075d548e29b91e2a7c712cc9f15365843e4d92984c22126114c0610c9300a4670de4919551f8a7e547a3aec03f0eb94fde1b393f6a7a7130c9e95327842a4c9a9b1c21726c54c6e260931aa6ab130c9aa528f872a4a3a404c23910111f3636f87ccaa4303c492b551f807e0eb2a8ed51d2a3e239c1b1888eaa3f0d941b4887caa3b235447d836710fd546e049856f04f5546629d83e30759545e24a840487f30fe407a8432a78318fc9e055158aa61554368414184ca05026bac5591ae92d6e2a28b5aa5db12dc976551384fe4c82a88c4bf26bd26764d6899caa1f067425449af8cd226baa86c065079532c665883e107b64582658cf2107a63c5a4ddc1fb03e6075a4d7c19d08b2130c25449ad935e26b421f844b196126b64d789ad087a26eaa85c57f080d54262bb85410a6126be2248447087626ba647c06104192696a8489a5087e323aa84c44908762682a83d5070892111c4d35507934a112c6515505988e10fc61b55039332121c4a05501998e32042438a48a9ff0e1c9248820a9fb0894076820ca3b315bc8ec540184ce500403d54fb8ee6347aa7cc60105c553de27480f10419060e10d818290d712cc279486990d221ac2984937842a087c10d8936a9eb16e493954f38b9614c29dfc4bb07ea4efc28181f103ea12ac36091dea37b038422691bd24d920a636f8828a9e3038c22285b9085953be35c86c10d3953b611280cd22ed53ae113923aa9d316e4a1e54e5831e5392a73c217037d539610b81c0a9c71f8c3c792e8a5ab00ec96a4dc79c9a52546e354e18bde0b32a6fc467284953769ad8abe9a1b32ac6628443136d1f4624787d11a19133e40984ce8ffb08d43fe926310115236205948ca977139c27494baa967139c27494b2a8e30474a3854db836e1a0496a5427a84e091a0a2c03b0289536646b879699c3139c2748cf107a233828e9c2e723a5535e173812b008e0552a6ac1110105534e02491d4a9a31bd41e151bf844246faa67c1b90179)) (q (ReplayFast.packedGroup 6 0xcf491d56dd9346112c64c46698cd219b429856db8b8e477ab6cc53d0d021832b6bc0f1086d5b562ab83c8ada7005c0138150ab1f004cac756d18aaa18dc29856cf85665522b66c67d0b2d021607e8084ad971bac27e47b7806e1f823d5c7b70f555b2600e8150ad8f1fb48f156c58ade09e2b61c11101155b0602d8d74ad7f591c0a856bd80964752b5dc6eb26215ae637784fca803099c01882470e9e1c2c028808108965002b5bc5f505995ad6266965aad6715b41f956b1805a01fab57c6db09e95ab633f85350b2552fe13282fd048619dc3a38511297d56e6adc8c6908863192b55c37f0c6a1b42b54c6dd2cfd37160558dc48ac7019c2b156a78ace159429856a58dde171c28181f5086d5a8e4ab807513a95a864f8807312e5158e2b183cc927301e403b8938ad3f18ec23d569d8c020b7aa0fc53d283d5a6e52d807313915a6630185ff0da1289e513899500e62c622fcc5f90bee1b42991c21f087e4c8a97ac14b029a03ca6fdc0e925e937e66fd8df904195a5e0df87390f0e0e1a9b7c6dd0446111c9b756958c6218bc2985693843e0cb49d493d0a5ff0cc497f55bd8b3e56f2b48c6ed067a53aa9edc21f27b55a3e31a848902de555423c8327067248a2b46cd4b02b234529fcc21f00e64f6e9fc8108a5ff01cc9ed873325d148d697f9234a78f08649e3568b8e66577ab44c6ab071d556e03c955a89ef1b6c110844d09ed5a1e2cb937f01755a160128404ad0718cc23d568186d206bab3fc5bb01c24bcab3ed59f2cf7012497356758a3e149cb3a5679829a034c0ee56778a2a1464abf95692ceb118400e83ccace715ec20356718abe1b42b37c423083e59b62a491d4aaa7005c00f808692ef554cb368973087a25dab36c44b088a2ebaaa9d553176d59ae26493eeacd301841e55667843e0e32b32c21f0dba53d41c65663a7f2041a994c21f2652040ab30d65d08610176043805700ba10dab2fc44518e925fe03b897eacbb0f3c03091deacb716bc352565983ea07f40659531147a05349fd467b865a19eaaa7c16f278247acaa4954eacaf187c35256558ace15949205375a6e24dd43da876882931bac8f241438292000c0a1565397aa2e9c4bc9455178d59462ab8568ac9f15e492f4d3d846a099c0288d3d048551e636d947894af0d9452b4c4b8a9210542d84a0986620cac5044c15952a30541b38c4a9833296458b836716012b361b28acc951f2a3c60c564d8db61b5c63152d58a7a4b52a3ec02f28f947f629a91fc982f00d460b518b8b16462aae2c2192b8955e631c9578a74719c49d153418b824d02a8cc0332a31592e29c9528aaab18fcaaa55498ac655229e9c66d27a54bce22592f2a70f0e049c3537d899a4df2b13c6c10d725814b1355ebabd65592b02c5e32c09592690083a6a98f531c1d65647802a007404456458aa615142b4564384de56463ab8788a34b56448f54ca39946469421d8c90ac83005c00f8088ac7f154c2ea555daaba3312b1ec21b1471328e8d28ca2ac7715241da552d830e1ccc1c3442f8ab610bca96563980b65832a68d4d10f2558de5ae8b6106c629b2b1ac33905c902de0da8147001a02dab19c03d007e3ea296cc53b007a4b6430a563187be0f94777562f845a45da2aec55d04bd5886b1095deaabb55745234bed97da0cbc5104be9ac5a2fa25f7cbef065e288a5f4cbe9143158b6198832b140d425e84b8f0904ce40eab15d0851dda099c8124bfb97f6577ab14c2d1259552b636d94ad09e9589e30f869eac4b15b42b790beac1f2c2c4148b22a11b01e45114af593ba2c341968af49dab3b54819960f1d893b56846960f04ca3b52846cefd04ce4232b07c26b04d2404291ec1772c1d42be857923d1e65588e93392932a35588640195d881df03bc08b530d97f64c32b0fc079030d587621e961b888e2cd2b0cca2914652fee4018bfa9aab02646aa5601802e5802847c26b04ce423ab0bc2692025585664c8c970882323290bd21704854d2e2f9934b2a3d584e17c95dd05e1584617c831105ed583e018807d242e47e2b06c55d04c1582e2ae82ad04c1582626081a89dd317b42f78ee8ac0f31fc637844118f958162a996038a8215a2b00c0270482054417b55ff9df240c4133908aab470d8cad155fd9626297c1b18b04a79b1b6c9e655fb9052321aafbcf2f20ae099c85555f5abea57daafccc2f0662289aafad5f92bea3af2afcc26904d6402aafbd089205a099c77a55f584ca3b42af9cb2f087a2ca2af8c56d262d57be01e92508c1b17b430655bb8c0e56ea37dc0930df557b601d8e9ca31714dc82350a780a601448534acb9596462aaf5c6db24e957a66218c41088e30ba939c6dd24e64c3a3d9c7b326e9579e2598c94ab4706340d7518bab46462aaf2c53923d9578e111821b1461551e111886f843621ba623c18f0966539a618cc47186e30c461c4c47aa8e111c62355e1885223faaefc6dd071d558e29f940a97f71b742ee4bf597f611045fa52f9aac64be42ed4c0f981e0cb4526536fa6de4ba2aeec12b02a130c62208c30abb7088c36f84f724564c2aaecc6dd0bb1575e0bb8fbeabab187c32a55d38dba1764ae8c8032619573e0f98203022d2b2ead1821b042a273a547cacb06ca0da45474acb98560d8c56555cd819e10829eac27f27a9572e32c818f096a1242630c2e505ed) (q (ReplayFast.packedGroup 6 0x347ea1c875b0e8e48221f9c0950ada482498b87470e9e475c38a83f3017a12341b394150be2397a538c2fd14e133b6273937699a318041724b078a3216c2085c2ab04c1041608281e502151cfe1bb815d0e7d2b760fd835c940f1b640c784b5035d1f96071965e8efb13d49cf84928cf30d8c987818d0ef919de3f28679148a2c1c33b89cb0572250410982b113d249fc19d89e1140e0e1403b8a2a8cf30ae44a0844d0cee272c1098add2d5e1b6c33c4add8dda19dc4e584b715ba2922583c2b91282112c5154add895e12cc5218a370cca4fca4acc66b1fc91f9615d8a468e6b145429086248cf349dc15889e88cef5a444fb45738dda53aa2b8c6ed2ded0e6e26686a4870b093407085bb10424d1c08443718b761b6c27b844d24e90db624b845a84a714e4129436b8a3e149c1719582866756ec3df4185830a086c9d44125824a5ada181c6c72c720c92180d4fb1a1d0b4e11f82928597107cb39842484ef56eca0a82f0816b00dc8fc94370169094e01b96e0847714ac28e85b0836308a40a44161a7825524aaa41238c6a0c8a090c2d3063d02169c581d4801f381456e8d67053e0df41c0800f1b6e364c147828d1c2a38a468f856d0a724824a2e8037262e1d3c33a867f0e2a38b471380bd1a8606ac1b382ed05d629c46e18de6801f359c14f837d06fe003c1a18dcf199e0ba470e945d006e0e6c0908e2d290652ac2fe8de71a860b9413281b3023a005400e82431a7a1d3c6768715010a02d2090c00f0686373c1748d67006e0dfc1be8ccf1c3a2b7414f853d0fc217b43a7874d0e521fa43bc8e671a860b9c6f38265024251ec19941219ace003c1a18dcf05d20dfc1be8ccf1c3a00dc3f0874f0e52399c6a18add05ce379c14f82650e9a1fa43a3875b0bda14f41cd945d046e51ec090874304aa09ea090c38106f609d4568400f95ba359c1be837f0242373c66782e91c3a00dc00782e70476350c3a787291ccd003e1bf837d0242373c6678e1d0736359c174803728ba0a7c11b8cd106e2379c13282430e8e1d3c3a6875b0e2a1e0413b827d05320a5c2b9816104a60c0c180800f0246046417285fd1c5a0b2c0d881ef0fca0e1433c836c85970dbc05a836b0cf2087c93e41619ace0a7c6f3826506fa0dfc57841219ace0a7c09081611bce099417e82450a0e19da0b0c12115ba359c1c0837b02c21fb411d80370062347c04b8ced052204441768e29058238b42b785d72d5908ee6b387e10c9638b20b0cd670eda0584283851123f2000c16741219ace0a7c3a3875b0eda08ec6f381610242144416782cb001a093413b423b85fa52fc001823a82431d1c0b08507024105863b6875b15ba4a5c13e8097001a0bb46ee82ce82430ca43a3876d0eb6334414f837d06e20dec28885710ae615bc16782cb001a058408d8121060e09dc14b8b0112b2275c10d873492b30dec1be8b011c520a4468f8d6719a20a7c1b88da1160e0af44ac81011c31368636e86b30fca1fdc0f785dd0436500256ecda11ace0a7c1bf94111bce099417e8adc9b43359c1be837f1b9e368417482df1c7b00dc2f5941e950f0a7c1be837f150d389e01a81b301790b761be837f05ce0b726eec5ef1c59370e17e8dce9b53086c10f89429aff56f434f4d4f955a326c25b8c96846b08d46bf4d318472024c3794d0389ce13a4b6a47c188522c6a11ac2350f8259ec7134235846a389c3e0d525269508d627482351a0634c401b95331c7a2d6c3e08e571a62392404a84290846353c05c870d23ae35541478dc29a9f138c27480fd18e3179c4ce47c19a6200dca4a948d1b8639d472b85392412024c27184e90e9e1d2c38a91ff01724814200c0fd0bae26721e8c42907b2119c63842359a6208d473b853d07a2392420094951b865c248fb4401a92a370c29e803704ce36a43e08e270802102c73a91d9241110062ac94951b86139427493df080239d400d8261052a588c72b47c1a92a370c049853d006e5c1a1e8c2351cee14f469884e709d2353c1338da907a238f40358d31041607e427497091cae045c3e04d4f812a00dc123874f0e2a5c2a11ac23509ce13a40288053295d08d669886c30402532472494951b86024c9578e63073608d4b8281251bba353aa64cd310d8608041cc80952e1a389c9578e63046a5c140928d4f2e1e3776a648ddc846b00dc11a86f90e225c2ab87c3eb1a9e47241478422ae1b00dc29f9707ae0e203c3ce87172e1702e4b84c1011cad5c1e27384e907ae5b5471e552589d2395c1e983e11c7a54cc68152d7aa4a4b5c30654278a7a509c3065705823a046c6ee94871cc5115e08e85ed08ad5c0e2a48c12ae03103402480d8a81714fc1f1940a99af335c123522b89ee48acaef45d18702174436856ff844a032c0ed41a1834a0682b7ed1d52df70044289481fa3aa012c0ee4687903e1a1a27fc22d09fd5b8eb718436adef0ceca75533d834e4cf422f96f6adf3069cb7bc67106b9207e40f878f071936b62ab8dacadeb152c8ea80170a610f162e783c5086d5bce20796848bef17e42fd85f7040a11e20d0c1a100515bc60fd96ecaddf18ccabf5585844a45da9acc1490c6656121c5d35907154e4e9c9838aad0b5a1429856ed8c6611e2b75c6eb27d95ba606b84d2adcf171cac456e5886210cc36396e3840611f2b70c7bb24114cf60d3933cadbf) (ReplayFast.packedGroup 6 0x107aa00d4e32b814b9610e92e49cd7110473553f38876111c48c53ef8b7651e29efc15f03054a9611092a4a787035c0ee53b786d2281a9d4c6d927b5399e138829292371b742ef48679236219c2428900923711fc733891aa73f01cc1c253898c6a19529bbc215031e06fa9b8c6590db21a229a3c0950aea09f298bc2010da14c3e19492fd8c6a0c8296bc445240d1ea61e984291ace1ea468a52d583360d6266fc53f19bd385615d88f29c1b3854706489f806214e4a3982469137227c1dd889a9e430e741cf959f1e412b761688321063e1afc56e4f21a5aa0e84793839f1e42146c29185692346578479752d5912e146c291944b109201cc43152858962528293ac6bf0d6a195291ac6e12ba9481610d83312bbd09662a78258a3e71afc34f51d9873e0e84ad251a58442041a8d1c39f0742394268bc48b1a2e11f28d0c31904c53f96241934e9cef07c491d4e75844e0e4a738c2b111e539b619e927e9cd716e49a94e678c6655f2731c633091255f272fc5d3073e0e8407d84389caf0e7c1d085c7087139462e384309c934e449a393709c8b03ec8d14e2d85a2048a714c53b25ad387631a83210ab2560a70cc60308b538561b494329c1b50fca194e058da2127c3124de78d321a4c36841a3834656826eec4411635376e1b294089b9f10ec5ee4dc38aee15e43684dbf8c7e4692616c5ad0b4214c260dcac118a633143e68cc8959b12542694a9198362b34548836918592b361b18acc9b6f074c9f7413796ae04dc8f54b91972227fc1968baa9b5705a4b764d898c2e18742984d7982d211e25c2c6e71709359e01c83ac9a9b18d41934d438dca131c27e4d3d8186563a50ec67714391dd61a1877504f9304e2078c129a5b00e404980b90e1a1c5c3ad879d04f6141c1d64d1f84fe0aba615c217096613d260ed03904d63c1a342c4472aca1f6c3d28684973f1bac24493ec8ff71b6c223848724691a1622383e68bb31a143fd85d897274a140a14b578c7e55ba53fc17d1b5529ce028826928a1299614a951a917f160c24c84049017159cb4a4625ad321182270c49508c106b607184e10f121e34397871f03de05fc0d681028a174bf408244a986c64c3a167c32d17f5071625a81c4832b0cb49c441579c1a34f400781f703fe055c6a6819507e60b3c0d981b71a5a204c73543f383b2204c0ea42cf859e142c14f838114ca0934529419582ae3534167837d06fe0e047388d79007614f425491f90e8e1d343a887e907e639b433f91fd173e22fc5c98b571cbe36246ed811b0bde0d0c0ca43f38952350c1f944a99a7a003c36286bd0d421a7c2a491f30d8a1af434f86a10cea35e40ab8d4d1ce20b3c69e800f06fa07dc0ff8d2d03aa06cc53992d51cbe36246ed9445068636fa1f9c1571a9a0b3c1be81f703fe0deca1a8d2c82af055c6bc43b781ae076a0abc37d059e0dfc9e18ddb1a7a003c02581570a9612a4735949b10260edc7368d2d1c8a14e401b83f2895334f400781572392152c16786c503ee07fc257880b0c4a2f5c2fd86831cbe12a4736949d081634b40ed8e450372123c53f480b9a7a003c0ab91c90d8a1af49f94157859e34f4007804b0d8a1af40fb81ff1ce2202c72f812d02ae307473586a103b61a0406b8bc4983b34f4007880b1cbe04b4738853d06fa0b3c1bf93c31bb617bc36286bd0702526c8d08e6d0d3e34b433f8b9f006e1f8468f88bf17262d5c16287470ea206560ca8dbe901739c4167837f1a7a003c14f86c50d7a0e044058e6b293639b434f8a718cfe2f5a405c53d095e1a04b6c86a117262d5c406824d28190b3e14f8205041207dc0ff82cf1bb6362472f8a711cd638344058d4d05ce0bac6bc8df91ce20994b6c853d281a2032405cd79059e376c6c48e5f14e239ac70681b7023a0a7c102820903ee07fc01d81470e4e1ca43a6880b2db239c4a418df904ca501a538ce0d183a39c41678ddb1b12397c69e800f1856359c736867f1b6e35345388d789b6f4edc28c8da094e317b45384d679856350e69e9449001d30ae60e8e71059e376c6c48e5f1a7a003c6968c2b1cda526c6a680351cce1c9c3a687e11af130ae60e8e71059e376c6c48e5f1a7a003c33f8535182e353402593b71af214641db95f11c8930761678ddb1a7a003c1be837f1026152c2fe8d2d05ca35e400a87af076e39b46a18e4494e314f401d8403a83a184a167cd791c1a0b0c69e800f1ace36fc2018a711a9a0bdc01d88131a5a024c16785070e9129c669e800f29360a4c533c54523e5100e533840314e200dc6964a679cd607dc7068d671b7e0d0c1be81ff070235340ec81b714cd29c67068d671b7e0d0c69e800f053e081436282090d7a07dc0ff8c1d293a0bb48e486a31bf2035c5384c1d880600c409d8e6b03ee1af42808e0d1ace36fc1a182c30d8a0df41bd8e7105e21a843408329183a30ac50a86df0309100e73581f71c1a359c6df8343053e081410481ff297e37e41768e710bde1f8429e86810805359e6b38037051a34b26d0c41725d5359e1c0837d1b2639141478e6d0ada383429c945f23f239ac3a7874b0e2a47fc6b392651ce1359e29c8d3d001e204c69680951c4e0fcc6a64d4384a63942543c0fd0581299e5438a66859f47e43a3876d0eb6024c1a1827d0be24a342888e5f1c8a0b3c2fd84950232118269ec7731af1))))) (q (q (q (ReplayFast.packedGroup 6 0x7f40f888ad052a17cc85085e7282e045c16045f5852212461b083410482147411e823f2022420483990b3092242a42ba8099251a1d243ad8fb10e8e36842f990a2837b0d841c2836911ea12d44298241047e0d640cd8dfb0b1619fc14985f1037a148c06788ea8be30d841a0852f0482009c11e823f1ffe418c83890750a72204c834803f0be2118483741bd870a08fc2c5829306c20d0411e81bd201e404c40990070a6e1244804928d11d6208c3ad95cd0fda402c96b884689230064297851d0a56149424841bd803215bc11f858b052602bc1b083410a5e090428e852b047a149429c81bd20fe420c40990790be61d1c3ad928d20f612462089684837b0d841c288f509ba090411f835903160d6c32b8341115a17d424887cf0e7a06f43a480e50e7e21822fac5f528d617c26fdc8c306d221ea43ac89506d221da436c385115a21d4436824d1bf521d6120823f06b2066c1ad865710a60d8446188cb10ea21ea6fdc241047e0d640cd835b0cae0d8444a88a110ee21d610a84b5140e39dc9ae486d848208fc1ac819b110e08f4802823f20ce09041ad865706820e14436909b10ea426448e88eb081e10548499091251a498c2f9491d842a4d7243ac36110e921b61b0886d10eb12d448e486d870a0d84120823f06b2162c14980af031621b447a86d92d0121b611e9099070a0d84120823f06b2066c2c5829310da02bc0c581c10a46033c26b486d815e281c11f824106b207f41ad86c1115a1cdc92387c51bf61ffc47683eb23bd0e1615c838490a7090411e823f06b60d6435f9566870b22b4120823d1cbe22e415d8e7110da214c49a8221089a1b6c93b84f710ea01cc2418385125a2d5c469486d857621b4790cd29117521b672f88b91ce221b44264ee981ae1e9a436c8ad0b761b5c0708221089a49dc936936327e212bc43680af25e2041a436c8ad01c216ec11f82930b161774400871f273221b442a87a7844e1e9a738c2bb1cbe22e4456823f107a229445382210b76113473888931dd221dc1138f11237a39dca564f11895e12c44508899033a0eda774c65b047e0d9c25b818d25da490c73bc58b298939c622688ad048208fc96a927926c621da731c23d047e419c13390169cbf49fc329925a9caf1ed49a048b99a5222e270ac269201934a6b488241067a5b4c1774c858672090411e92fc86ef0ca41208d28860f0ddc120823d047e438c8629095068a0c161a38305060e49f2484c9131212110448a4af381c64f6a498c88b06c6238a495c847108a0d8c41c4389abb2200c1c449259242221c259891c9233086c198839e920f087caef4905899246a2456c8ad056a240e28e85250ad1240625d840691ff3d947ab82671d0523ce375850291b3080c15748d186ca599a464c33127f10b4e2f382d2918b035c2d382d2915312d49b8489d8b5e035c169431f8676090411e8321063e1adca22489b843201cc0bf4361834e0d8244bc241047e4b2a439c0192caa4a1a3bfc21127ee12dc3bf93bd0fbe05e4a1b442d8d7e1adc73b835c87770eec3d887c3085a1ac457948699d5201ac13748678a7e0f848f6486589064f7a431c1d301424ce242fcc89154e12d4642485997a611344bc4837ab3e1efe41b87bf07be0f5478e466f803219ac33796a690a3224c422884980ee236241fcee91dd617d479d48378f7e3c441ec8f148f7f0f741f283e322bd14b61b38bac8a533e1c8aa81b51fad0d86120823f0ce20d82291c2150426211a28dc4b70d150e865eb836914f90e7e36e9452873b15042d840198a36148c8ed80188307086cb458182857f40a4815842920590ade226926e804309347654019906e1efc44e852907420afc15b80210032022429642b790be0e7c46288492a420adc47f88a901d2170412682a30eca491c3bb878502ca0b244818e6312090afe479839d057e21221cec8f30042219c00c82bf010e0e7241bc9070f7e21441d088d10a52217c433887302ba20dc47991a3043624c40c38e6323b21cb449589190f8654da41bc7bf057221423dfc9010a52006401080fd010e14b6433839d9e42217c1ce839f0ca614b2294c529057a5142294c52910b220dc43143a18742006443380210112194c79045298a52212403988968a5301e403a883e87471b7ca0043a1924a385415e852928724b3c72f92b5073e0e8c3df889b0742219403c883780ee20da432c85f073a0e7c296ceef11923bc21d0c8631206057c1d04529a56a0e7c1d187bf10be14b428d85290a46056c1018e5711360e84434883710ca218c03b8e708743086c1d0807900e621221d0c85f10ce0e741cf83a11dde3bc477981870e621c7446488ff085248dc424489ba56a217c1cf8859107e225c44d80751de1468e42f839f07424fcca9f4e7187763bc270ace7111e523261e98ef490bf14a429188c90a3614b41cf83a31c2a2164195885f0f7e21a4a1f801900420224a2e945123460af44328837077610fc78e54518a365142a2ec8c90a46146c42c943f00ee512c41b53f3ab4a4fca70ac51b1c2a51462918568a87f2324431422b8dda08ac91d48c986522324a1f88f306622272a1fc3831ce31bb4738943ea88b07cc91d48c9913a0cbc464457d86e6063c2be543fa47607cc96794398c6a0c92a1bc6d709e550d633392bca83b462433f914ea82b086caef540d8522) (ReplayFast.packedGroup 6 0x8cc0d7818d0bb24fdc9b084b7037602646c7884f02361eb4070810300e201b437c424f870a547444a88a7112621dc0d785d9096e228a0dec005070a22b414a824f037a124c43f85b105821cfe46288ea8927124c1c2951d0b6222b414a873f058116c6114801f0a3a14ac11f80cb057a0a4c2d884c9120a4b1c95381168927124c1c288ad052a223c3a482c1118a245a249c4930e930af448144938db20e1445682950582124c43b883901c2087cb33878d05a61c7c057868b820601cc42a44938032554c297851d0a5608f429288c52a225a1484990371e0a099c44c41bd800a124c34581bd12660d9447141bd8d160e14a8e88ad052a06f4257874905825bfc0ce875706ca249a3abc8e7096223823a4c3852a3a1cfe4628757122d06f634583852a3a08fc39f88c50e920a4c0de875786ca236a3a4c91706ca146a39fc68b0e920e14456829505820e14a8e851d0a5608fc06582930b6217d446f8365125e1cfc45e4749914e0d94449473f86ca197c99987cf0f1e0b2464288d28d170e1447845f5833a130cb7f4493849e00141c2849311f621fc46a88f70d1622b414a84af096223d4475819d118a17d2345c38511f61b5c32d88ad052a08fc34582930b16502440e8783266623d40ce873f2dfe1d7a39fc385098623aa345c0d711d5124e127868b111e24cc39f8223115a08fc249473f81ae245a345c24f0d161d24443468d847a40fa345c24f110e0e1412786d90d1a1e1c3f5868b0e7e12bc3c48757048208f48d687612dfe35340ce88ad0ee21ebc12688688f5f233425888ca8ee30cc4195885c8ec308fc1498385115a0a543afc5e705811cfe456829510ee228c7888899044a2314160468d871a4c2c437468b8db2093c002823f0d1a1a2c2c582930e7e222c06b89128e7f08fc2c5829304464c2c3c6871f0ebe1cfc06788828e7f21dc05788ad047a20e4ad580e102061cfc208909304ce40da3afc23f0b160a4c3a4c0d712191cfe00f823d002e426481e8267010e3c2a346c385115a0a5432c865b11c221f40ce88db118a130c2fad4030581146e06b88da849f00141c288ad0356547449385f5049e07a40c688d51126238c99384b70f1a1e143c3873b248e1fac28d86af054609342f8c8c1190a22c228dc6d9048208fc48e86890b16182414980af031204ec3a4424f870a00140d5951d124e17d411f824f0f1a2074993889511aa23dc32d86d7096e146c2c58293116622b411e8c85118609348499099082223aa127c385000a06aca8e89270bea1cec127877b0f0a205c993823f11aa23dc32d86d727d639dc28d424f8f061cec3ef8385000a06aca8e89270bea22b414a851d0a5608cc11e823f0d1a20c444a88d511ee4fdc9b084b726c64fac13994e70ffe02bc2f88035023623d414982c10b6223e407e84411b3223b438683f50de6093c849468d8e76090411f93270f0e1fac39f88e3096e4faca7380af02760a4c2c5868d0c121d2617b88b08e7f06bc25b89208beb249c00285f512051cf64568295047e51bc14945f5870a06aca8e88df070a176447845f1870a08fc05782930b4e23aa2ecc6ef035606bc25784fd0c92580445b45058bce0a4a0d7d3270f0e1fac36c818d047e376c73b81ae89270a4c2c581bd126a0d862dd95d2837b169c48b4005870a22b4120823f06c20d6c1ac88530cae1ad40c581f1033606f447d88a711a624bc447832b042a093400285050e7e124a282c7c90f9e1ddc3c7816525d2577c4968933126a12462448504800b22b40de88a710a6234c1268241047e0d640cd888f06c224bc0f8835b0d6a0d0428e823d07d60014149873d117a1cfc24885d9201e17d43ad87ed2a46401c6d0881305ed17662488241047e0d0428e823d0bb241c42f8860905ee36843b990688e7f12bc259850312651cf611e823f20ce401484d85d9a51a14e43ad96c6800b0d040de88a710a6234c11f83eb115a09341c2823d0522001483390051ece4a34949873e800b06f4453885311a6090411f83590336223c14883eb115a09341c2823d000a3ffc7b081b90e7e41c438a85d90e9e17cc8344005837a0e1447d8241047e0d640cd888f117a0d04453885311a60a441f588ad049a0cac11e928d0aea02643b08715000a1cf439f8f631eca3dc43a482ed1e8d1cfe01b8e71122d1cf611e8f552006404c0d982ed1f4100161a0928d0eb61d1c3af87710ec21c540de8385048208fc1ac819b111e229c42988d305220fac456824d06c208f439f90011eaa00140dc8e7109ae1cf239fc241047a1f8400280371ec506f6120823f06b2066c0de88868beb08f411f8fff251a40222ecc0170f5d06f64568385048208fc1ac819b10da21d44298dfb049a0d6c32b8361068208f41b488f5096a06f42fa82930e7e1f2c2ec8fff20123d5494688eb0ec2105438a9007007239c22ecc241047a08fc2ec8f631ec23dac79d857501321d6c3a487471e8e17cca4d8f688bb30da4456803711d6169c73888f90e2a16ec36a874f0fc2176279dc23d047e3d849468f6a9ce322b414a823d047e169c16080fd1b3202e404a906a8f970064297851d0a561494b79473f847e0da4149836111ea12d4456824106b2066c43a88531bf609341a0823d20e2403c7b78093006e1cf43a3874f0eb61c549a392970ffe16f43e58767104202e239ec23d201e)) (q (ReplayFast.packedGroup 6 0x230c14988b306720904013958105dd070604381c1053907964568295150d070618f849281cf113444180cf125503962d788da810f021c43d8c8510f1021e11f8005000e090496583630be1001e120823f000a4b2c04381c1000e230443d80e511861b7c07386e30b4a0a4c05795a3095e12cc35186651195039e002838d118d0396002887b0b2622b415c82bb1086233c22686db24ee13d461584af1196231c33295be800f07042c9805d048208fc00292cb115a001c43e81e501ca235415c82bb108a2394950889281cb090411f8005259622b4072824d11250396120823f000a4b2c456930b052e1e3446d81e901c2039c072873b0dfd0796120823f000a4b2c43e81c100ba22b411e86ad0b76170414c88e511ba0aec2d282bd11aa0a4c12780af2b561e3439d882329ca424c1fa88e0800f07042c984db00ba001433a88ad06f20904119823d04ea095483b9005068a0b1c15185bb0b7e0a6c0f2930b0f1a07bc0ae88710b4a426c29c8599241a1fd4003941a83cb079411e9005000a19d411982bb0b4a20c4313909a8547090411e825520ee01741a38345115a09d40e0859309b60de4162830505461da418481ef0aa2057415d886086131da43b381ef06121aca182c005115a038418285af060f23ac15c884a860b08f4456805d01d240140028675004a08fc149909b0a7216643f687f523ae1d446aa85f323f2424c84880312e02044476642c5848208f412a9077058a0b1c02e8347068a22b413982750382136c1bc86df26160a5c3c6878501c2039c39d87450c560c1484d823d200a14e40e0859300ba001433a8233241a20b437f8832860b08f48028005046616bc1488f67006e20cca144297a6164924151425580ba22b413a81c10b26136c002867506f209041198299052e09541829021060e0e1436f930b0f0a16c42ee818d069216bc416874521ca18a4313c539241916c698587850ef622b412a824d000a0d2c32e85b10b5e22622d8c2412042001433a823321ca14e4417920c860f22b4126859309b60ae415d88a5107a1b6c2268306860b22b412682970532136c1bc8345060a1b7c2a882bb1129164e1118221042e21fc15c88388aa31b7c36d81e59e4223e20e0c087119a01744568241047e001496588e304e607040f28275106a19d400f823d002e0a44451824d20ee401484d82c7058a1544a6a8ecc8aa314e4456824d046600c48fc87470e961bcc3a191ff01ce014c2df862b0b2648cc3b5855083cb22b411e8f67049a228a0e0c005047e02bc14985af1225021e18f81e511ee222c4898241047a2d5c49484df042a08fc00292cb11c6063445685af052602bc067884f01c2021c3c6930f070d021e00288ad06f2090411e873b03de07040ad808683cb0c7c120823f000a4b2c0f2818b0b6217742d78293015e033c985878d0e3e189c43e883903264e44444931b1109189e0c58241047e0014965818d031e21144709391263623722eec241047e001496588db031a220a2d8c8d5031a21fa0f2c31f115a177407081e5108e0af414e41e5915a1774070831f03ca20e415e85b083cb22b402e85dd26161e3439d87850dbe0a5c07280e701c2079426d86ff047a01744568297048241dc14d823f000a4b2c1bc82950a4a236c1a387450c4e560c19c88b48dff08f4802824120ee001433a8233047e16bc149909b015e033c2b78539037620ac2cc811b00761be68ff86f88d17199449245dd89b60c7c120823d000a22b41bc85dd0b5e23ac111930b0f1a07bc0ad8d4c8bbb136c18f8005115a0de4120823d047e0a4c05792fd0c6a06bc32583270d4a056c25786ff0e6e1e140e0930b10fd021e19384af2701017602e82bb00ba0014456808710ee228c45282b90b761b6c41e844d24e21da492387df0ff249b461585dd095e22842c5866524f5021e02e82b9003e005c04188ad047a08fc0438ec91d5e09341328ed90676124e69488ae810f34a4420807310b5017604388f700ba0a7624988ea80bb225400288ad047e005c15e85a5108e0a4c0578e4911da171c02e88e900ee11247704087853a090411f80052596021c1b1888b10ee088c36f868b057a16944958293015e1cf422488808e7b22b4070823d047e041c80d906d0e3a09943c5838e8d170a7404383630b63124c4414087847e405c12090b5047a419c4568295010e0b0424988991cc6099476d90bb0222192c7b990c9006e148e2f7941e89270e340024087847e405c00286750bae0af42d290c70a72165c3fa8751048a08fc00f80171cc6021c76d429d848208fc00292cb11c6090411f80052596124c46a88ad052a0b04120823f000a4b2c44988ad108a038443e82170b4a0a4c0578523053a093446085b10bb31e3438f8849020516c6120823d261e4ba2291c8ad108a03843b4871f10a2040a249c241047e001496582bd11b60e362d7873c870b22b41268894849f4c2cb33884e800b1d2400241afaa8e23dc10e8860800b24340028385115a0a5411f82c1118a169ca8e8293015e093c0d7887f111e20e436c80e1043e0e343c6871f0d1506f68e68596835f249c1c288f1070a148c00288ad052a0b0448688c5049e08fc2d38293015e54740de9327140e1e3438f81af108a03840818e630aea02646c791c304f906be99387850ef61e3438f873b140e0e142918399115a) (ReplayFast.packedGroup 6 0x214e6ab8d831ada35a46888d771af64a3c23394d090a300dca0f484f89ce13946ea92551c85213627384e51bbe495473246138c261444932483190622aaa425c483090e320a423c17702f233a21dbc4291c8d0a5e14b84af0d861aec1db86a2908b37546eb84291ba50ede42285af052f0edca4b83b709c6139414b8abd157d0a5e27184e5299903a607485c1052d0ede42284af03f208041db4845977a211c27184e5108a325a424d2531925211e25794809087210c6528c9f096a2ac2421c843156612c45574845993612c464a4843896612dc65047ff8ffe2f12420d5e7155920f62f685ef1c3e521c6e8483988c217ec33086a0897b12f498145cb8d8e1ae42e785cb106b188432a48338dae4d42418ca8b152520be98f89c506ca271a216c337085a564c19186b5288920b63769445024520ae2d796569047120c2208ca68083010497d46218c421864231481daa924f0240cc5530a8a51a41e648178bde14d433f856f0c2620143ad876d0ee9202e08e84548e7b4c8417241698e7a05a423b47ff977e2f023fdd21b1a2a473490347f98cca55323e7c6330ca91f2e1fa84228f931b6c2ef47af81c21cfa3d6c6eb23be10c40fa91e509120f3a378c6f126211ea62dd839e8ed7130c0ce876a8ee30194647476b844a4a7a185c77706151da607c80288ecf07ac0c340c7818e54c23b0c68d050e2d24231475f81a2030c2494757aa9210d42b14749831e085c3be473f889a088496f473d88ea4f0431b82e08e6f0ad46c946ff9e7e45d41f091908a4b14942ac855700d200a237dc5670cde19740d446f98cca1a7a359c53b19f618422adc55b2ce1006600c8d888d4f0064616468d803256f2345c019101519a600c96f48cbf00646bf465d803219a2315c0192da1068600c81a0810b0064042462980324e2a313c0192cb117de00c96548be30064b4a45dd80324bd22ecc0192685173600c96a68b7f00647f445b1803254222c9c01927f5164600c93e48aa300642e6454780324ec2060c019018114c600c92c88a5f0064353452b8032206228ec01924c1146e00c854689eb006492044db803246e2249c019237500a600c802888c70064298438d881e4f721c2c15f0dbe3f921bcc603092e118a1bbc6130a22466a013c027002e05521b6c3310693086ca96406d80da10821a3c1ff262d0d16120823d1a990c7e10f838e861b1b64468430986d222a2183c6d91bb50c162dd891a85bb14dc3d442d387063832164c21d0ff50b1627385f6856f088c91542a3934a56e214ec21f2d510a6e071932285330ce471642758dbe5702139c60306d908ce37696de83df088c6d4412182ce04820f2c48926b106be2059702832f1b7cb26411f82560b72079c019052a22b407940b7806a02da073c0370df503962dc956a810f14e48e24071832e28f2036c4250986101a012d06d04ce3b82003c5370b210016073808701ca0094073800512061b8c00385a524720af415d823f052602bc488865f0326136c2eb8675115a0de4119884b11d620cc44c80e104424c2c3c687850e3e07bc3bd810324460d34038806d0d1a047c13986f90b2d039e003889d0009039611f8241000a4b2c003851b048208fc00292cb01ca0a4a012c1e5035e001c01280cb000a08fc14985af0b160af407e88ad060e24542dd8bfb01ce22d20f2c02503ca001411f800701960a4c2d782bd099622d4b138909049f03c48ef41e58032001411f800701960a4c2d7852f0a3a14ac29291ab2d0a070626296fe835f001c01280050572132c0d740e786ee0012012c007004a039c462889881cf039c01280070e7e090411e81c106524bf43b841c1838222b412792e90f1a1c7c0f29365015e0b4c01241e58382112447e81e50049095610f87190e3a491c3c588210d5a0e3a127c025010e07964628006810f021c48941c1804a001c462884a81cf0aec012405d80e6040a012c05d004a22b4120823f000a4b2c00382270dce0a549be88da804b017469488ad1082038445d8005000e017473a832911220c7c01288ae810f001c2658004800f1d2442680071cbe03f40f28005000e1b9411f85a5052656ac26386a50c9213f202ec8ad052a0b02012d2330eca1ddc4568891049a03f400f80170106216c012834306150096456823d047e09340398ec8800f017445c805d05720094003844d01cd009602e80251e41001e02e82b9047e22b40038293015e021c8de80e79a522102043c05d057208fc14995ab000a12bc34595be800f1b6c45685bb0b2601741c18007000a162c2d794ad060e220c0dc82b680bb23c40038241047e0014965805d052616bc441836311b50176120823f000a4b2c0038931004a22b4057805d06c62394458808712560a448de84af2cad021e120823f000a4b2c06788da80bb090411f80052596001c4988025010e017443e888d01ce0d0c4568241047a21dc126907c804b021c003805d048208fc00292cb115a0aec2d282bd052624ac05780251262070443e88770686093419582c90f121e143bb9247061a1ac441041c1843e22b40708363112617641644025857a08fc00285a5052656ac15d85d7010e001c02e8241259619d44568025047a23dc43f88d5112a0d0c12690812002165c3f687f523ae1d442f990792e02105c83d907f0966363a043c23f000a021c0e082bb0b4a))) (q (q (ReplayFast.packedGroup 6 0x4ac235dc3c3255e390a359c6c30d66081c29d8201007a0eb43c991d70dea13a4105953303f20a5c11a84e5108a1c944268dd3071a213c41e94c30d765b046c64845a3ae1bd4274820b2a6608040fc8297046a139c27282c324aa213471c838d109e20f4a6186bb2d82368a41ec1f909ce13944278d55108a10a44384725840e0804a9746c987e200241e046c3840e080444546b3840e080496c86b30cfe17bc2f6889c8d7722146de44cf8ee6081a1e1c297046a13942748e7b071a393211cce73255e3982100c20703f2082c27384e509d20f4c1ef93951c76192471f853b23ea21ec3cc8dd30fd24954a448e3883f307e4a5b8e5283f321bc0fc84671c9e21bc10383d5255e1174a438e5d1bae54bc6a441f98472081c1ea847f04161aec27184e70d9222646498a41197208740fc865506724ac41e141f989ce138c65c8297046a1b0c0fc820109ca182430f84d3197a5a449f886d70cb231343ec87eb0d120d9461180d725ba0bac1ae43c3840e39746cf853b0786483c1d3423989ce139465b4207899e082c3928e23293e384c27184e91c36081c70b8429047220f443a86530a8235a46f485690ab23654132961b166d21d611c883d04161c94711949f1c26386c1038e17085213a432985411bd235a458d856904ca15646ca483d8bce08e610596c30472386c10384e309d210841cac2bd054508e6105949f1c26386c1038e170852138c274899d022210846518c64840f52546dc8297046a52a4715856f040e38bc11c87ed10e908e6a4a8db9052e08d4a548e2b0ade081c71785350472211c690820b293e384c1ca883d0eb61d0ca8d854d0a9e0a549978d948fcf482401b87e691070af44b9487d8a4214642b4472797f209345b547259c3613a410595331c260e541038e2f107a0a5c11a87250852385ca4a94a91b7238ac11c856f0a6a1c9c44c83390c224ac44028d9510c3153c3a14727840e11fc446472589c6139c2748ca71952120c51d4207899e19243928d45099e388c9578e1f09d2082ca998e1308ce192c6f4864b0d7607e491d820709ce1b245e78c4d14820bac196832318091c9626786491c464abc70f820b09ce13a4a998e1308ce192c6f481791481133ea0b820b852e08d4393820b19de21f4441881319a9082ea5b820b06521aec36486550e4a00fc393820b099e099467094b71a0221849578cfd27ce1e4c3ce87b90e56537ca388ce519b20bac44c44cf8e4e218439284cf19aa220cab18cee91071c9c3928297046a21f49f084151a0e33e4129840919e9133e3938297046a220c2678cee91072184ab1872490c352dc39388611a0121d69328e068e4f52dc364820b06521aec32a87270e4a0a5c11a88751106204c9f08415081219247378e471a5e094c729487589c6139c24588749107082c392826b2ac61c9c3248e228e4f220c23f88910e4a082c0be832903f20a5c11a92af04d600c427182010d9213944fb923509a6558c1f98e1f110e3514384872728e1220e4488725041605f42a1826b0062558c4419217110f29cc53f94b29107082c194847f13ee0a5c11a84e509c61b2491a84d3029a4752392c20b06521b0c10086c919ba52dc6bd817d0e4a34ec43e89f71aca48d4175835d110328745248365142521f6a5b820b06522232392ccdd005e52dc6bd8891041605f419484e7111e35dca3887250e0a29cc43e8a40908f0a5c11a84e509d2529a1dbc79323ae35541468d5a8417082c32988468417211c4408d7b052e08d427184e91ca6220c3a7820b054617cc7118a67082a34bc9048e6e8417220c3a78e531af6340443a8d031c760a5c11a820b03f2045c3258e73076e106c9358e6e876f1394274924b076e3192441ce531af6340443a8031052e08d410581f90f36192c739853d1106045c533951f1c45220e14b823509c613a44ce82a30bce0eb47378e2314ce102469782531c8d21d668188751c75220642388951102192c685488199ba220466c803b110e17bc2f68882910f507c66e488199ba14f4304845d19fa17b4308880d0ea222946778881110d229666e8297046a133ca4d8cd52412341a443ccdd19de00fc44348619a0621846784881874a0f5444048a3854a0a4a450cd7708ba34ea44ece0b290e373244cc4e309ce2f4c5e7848313ed225644884e309ce224e63e8c79090628aa448c3dd07ca21be6818e36908f082c10381f9040233a442394b71bf20f746818dec908f07e4103886f0416139c10094b71bf2223442392af145a37dc68194bc911f1aec36492af0ca921be6b08ce90416081c0fc82011a8221bc6fc8d4108ba37dc01886491a061bf47018ded1bd217b41eb925090df358435d86c908fe19544478de910de4d2a447c297046a523ca4d88131be237fc68d82531be9223635d86c90ca9222e2f695ee911326144a5899e90df340c43788811c75221e67792511a152216a438db0872b0e541cb8e129107139c2728ce524aa33f2440cd0319e20f8c709405b80b636d243fd4871bc51e8e1ee87a290fb35dc23394ba8fa3475c3dc87d090f717bc359487982f24b023d1c46710aa1e8ca12487795d62b9c0728aec90df21bc68083d71c4521d64308d0107b6394a438d2551c7121be1ee83d519dd21b62ac856890d332244258a3490c30f741ec8cf890bb5264203485b807a2e4a42ac4670785) (ReplayFast.packedGroup 6 0x23d647a89291e060f4c780492987b60f8489f4927a2220f848954917800a13d44884915922e05f448a4925a1fa3bb41f090fa92433e1c8aa914f1fae1c8c8a8491b8cce24422b0c5612341245e74d81791e1124560ba8fda92273bb4aeb90fe863b092c14f84e5063a1cac23149118c3e2426370869e920b098c31484db041923f6a82843b131123ee0e881cb041923e642c8bd491ef05c410648f5a2963c1c1eb914091e317c41c648edab0e16c2475c12b0051044e089810d041923a694c8d9891cf524416f88e582ce50e2471c65d11692386249847c91a7111c46948df836e1a0c54248dd806a1ca438a952a91b704bc0b848d5a886090a469c43b1805234634186812331233e29e9526919b06d429c81e2919747fcb6647138f021c4a463d2132d99231629c853d1ff9078601b81e1118511de2498476918700dc6a541c38ada070a425c84b090a12044e78a4f06d22882425c8c3118a0da4525884b1995231650f8b6318b20b2462b48c3939a2b1453782c9158d23066cc8d310e1922f6ae4897a8df70d44149401f803a007c00d85650df522ee21e843b199922e621e8ab69143228445c843d1b9d22e64508bcb088e2f22252c4a5116922de2f29588916b160c20344a389460d1a459c6830b2d22c612686d9065622beb21838e915325742218b1a84df0cac126826e914f571c4c247d18fa232cc21f89bc8fa311244d844ab8cba12aa1abc357051519be1be866f04711c8e08e81b5006a1f443918146914b02543f341a183420ff405644a787fa129a450cbb7175e11045da489d896e12c45524899833e00a244ac961087e112459a48919e120f5c8a6488f8a82304a3d9c7b326c52236195824d04a909d622382749117121c22483a2910f164c08b4885a64256ea342c21d00f21a1243fcf0f0202456243dc3e1210d21e6039821906624d14483426f84de5644974487590ea21e44ae8b232dae377243cc447087a2594b6b8b3490eb2c945a2896708765b5c59b48738c5655da216c2d1085921c637284c70a0121be2a8885581e60aba429c06300be0832427cd75052521361a8820c908f555422f4845804605520a7c043029d1c9e1c0837f0e4e0a7a41ec0a70419209607185b925e5202e295839c8ee314f401d9421284620343a89526848b14e4122405b80b61dc2020c05b0081156e02d855a8f27016c439479180b65a72395c05b1b851c9602d8e048c4b016c31246d180b6379a364c05b27491b0e02d91e08d77016c66845d180b61742359c05b29f1026e02d809a8c03016cb4c45f980b617e22ffc05b25f5151e02d964e8a5f016cb55414f80b6053a28ec05b29f9143e02d95148a1b016c94344e980b64702273c05b1a39139602d860089c7016c9eb413580b604d226ac05b0a8d133e02d93ae88bb016c9c343f180b64dca1e6c05b25010f0e02d8824877f016c95643b780b614ba1d4c05b24bd0e3602d851c82a7016c0a9429780b64882094c05b025108e602d86d0841b016c1064235842a0d8c9c992cc841717c432a420780b6071c0a7420180b61dc41e64003801a000c05c41f98a4217fc997832680b713a41058207074a07e402d8201015e00e4a9984cf046a162c69d8d6d08ba52dc1e982dd075635c44298793292a4cc43ad8a651ab508d62678d83296e08e426784e90416016c1009533040e07e401c8297046a13941c68d6d1af622846b883a908ce025421487930dea475c1df83a78a1a0fc211cc4e9041654cc0fc820707a60f7c71d4201840207e4103820b09c6139c274953304720f4c1ef848b1c7508e611c934b040d08e602d8207047214dc29d8d3b052e08d40e98297046a360c26a8d86847307e4103820b09d254cc11c83d31ad908e6274820b2a66211c0fc82071ada35c41d38429076d08062678d1080b7081c3b983c30c92081c11c803d0402016c1d487930eb6211c14b82352952525422884e9041654cc1d28d5b10a6360c688951b052a4cc21e1c207007a080402d83a90f3a1d4442383eb0d660f0c69b92091b0d016e35984e9041654cc10081f900b6393471f842918dd016e3248207047213a41059533040200f41d487930f3a1bd43dc872b0a1e391c719947110aa537c6f88d9b00b63752287c207007a08041d4879d0ea213a410595330d76143c2f98d6c8a1f081c11c803d04020ea43c987b923ae1bd40fc84670852143c40546bb840e00f410083a90f26475c37a864909d2082ca9981f91c7610a4a618d551b4a5b046e042398d6613a410595330402081c01e81f90d7614dc1d587930dea475c36486c3255e38e47218429298615b428783f11b461c9400692b10c923764188823910f237da361c6c9040e00f410086bb07561e4c3598e4d1cd21b0c43f46c9840e00f410086bb07561e7438b86b307d6211c3648dc71a6e024c7138e108d93211ca4a8207007a080435d83ab0f3a1c5c9578dbd1a56024c7138e0a8d771acc14b82350d920f0c35d92af29523992364c6b30402081c3648e69290e378c36187930f211b0e08d81f90d6613a410595331c7e10a410086f50eda475ca61850f1b5e1b0c16646c989d2082ca99820103f24abc71c8429107a1e4c37a91d70a1e21143928dd88a1f144428786c8907b4abc10082072a3e35da392c11b09d2082ca998e39040207e437a876d29860b346d186c385f6)) (q (ReplayFast.packedGroup 6 0x376c1ce4de98dc21a826f3d1551f3206cc7f84a0d86620cac5064de39f3e06cc7fc4ddf898a07724d8c9b1162d0d461a8946505c9164631a85909bbb1a0c0dc96869bb7147c28b8568972b21245ca8a38956f2adc4b08dd9866228aa6ebca37090e325a6ead6eb1b8d315e01c8c569ba700dc01d8f4c9ba34b4c4884beb97d6364a6e7cdc52df2364a6e6cfef1f2e06cc8a94dc7925e10925f5d6f9292524ce210893308492406480842495ef277c57b832d161d2c161b28b0495f32be4b168beb065e2872503c22503ba07540ff86d1140d370e5818b1106ca2d02608cb1116820da452e48b9a3ba2a9c45c8ac897d30da46084af5a8722b0e5f48af491db58544764a8d951a2b0c1b28a9695772afc55d8483139537060fb81d49b7b45cc9a5905e9b7345ac9a590569b6316fc21b4daf8072531a696d1411f0e34b48624da9887a2c3a40ed5bb10392c1e2938b0681cf43640738f9695e71b6457948ed987e325c6498385146d1d260f981d48cdf1ba433744b389661d222bec2150af90b3e10d82ce810b00140424685890e1a122f1c5e311d9202e2bc880a83f3181c0fc4da58a721dba253c217245906960d284a6897b1b9425e482d867620b2431c41110c5328e22293068c0b18146514495892a102428b84050046146423043bf84960efa0d6c2190359368e19896968cf7099433d491d86d224722bec4dd0af90b3e2dd82ce8aef18fcaa745478aee151a2c8d4f30b2102668679167213e458404c916a9203240421046f7a03a1bdc82b4589800a16226d0d475204d2efe5df8420993f550464f4d9f97be2ea41b48a809b3727f41988aea9b2b0cc44f84323864653cc26d4d8fa05a558c88545d9a9e617626c6d10f22320f5c77d4d898c0211e26c3cba913fa0cb45c74d83865a30226bfcbf914620cb461b4d7b965a54d45864d7782660832584c331105e2c226b8d10d222e3e0489a912705ba448257ccaf913c1352e6a5937f240d20d62b286e90d1620d26a4cce122160f5488a4c19800a164a531ca5b164e0da45854a5794c6295a58bcb1714492c261988d49142926c64d889e694c730641b483631611295e5318a5714b135b616b83588717085436c838a993b331c612836518a11c9e3938b22972b121464e452d8a5a2e526b4c49308f1307e1b18c1e8b1314c42c44a19843a28626b2c48714392f9e5858b5f049a2f9a558c5f715613586053828a9ab729dc5d083691771355e249846d00d1353668295191cf104d609a86249a930d8c4e94d45a66255546d6463b8c7608e26a0c5f7075134ee84a903904ce3c1a69bc5c90ab934c642982609a5f19fc79a4d2ba0761dcc8a14a07833a281a694c14b029a00a2503c1ff068e066c5034d1b82be346a690c225019a045a68ed403019a3aa268dc18707761cb2688d5cf2871342e75a934b1e01341e683826b04d24012683ceb504ca3b32681ce9b1f5e099c7d24d01853e33ac1338d6299fb33f45b1cb6307ca0f6c8a64cfd9e0e454c1ee914a99f7454c8a583d5228133b614f8ced04d2099466d4cf984d654ec1f08cf587b64102678c5372c921652677d1110ee640ca676c29f19ce099c6af4ce9a10e3bba672c0432d7d235e46b91f899c30f7c1ec910699bb09ac1328ed299b3092c12f83bf853e0efa66ac6e90bca1914337481d903a2d5a668c65d0a19238e130801b11c53336116811699974fa452e4ca783f602b426d4ca598d230bc63687cd153d328e1aa813305c932863389574993f0dfc26d8029041a04cc1934c9585ca0bba5f8c4b715452c5e58b832f17e1323e36b92ee990b4f8c3e68cc2990731346288a1d18aa4a1462749bd9d5226f2521ca43148a12c45244afd93c62c4c1968afc98b3325c61f884929710546094815091ef0f3447b48419082325a59bcb19166e2d9a62bc03d1e8930b602294569857057c1a44c138be219ba601c4d305952aae1be820c913b001400c869e90bf217c44e959d15552fce0949580977f101c24d842496372c6c825905707ba3af204ec3e101392e4e5c983e107ca433a5c9cedd07be3b8a5b1cf0307b23c225a4ced307b23b3a37bd00d209a414c04cc575013210a437b94c2813b0144133809c966f09345f94b29abf22c6258fc58515cd2c6ead683e507b23ae2573c37f08c624b42729582959b2f04a5c8ba28f572c345968b29244e2b4a227c4291a2a1eac2274ac79e6609ac82d4ac59616576c5914abd976a4aec5d04ab79646276c2418b1e89a3134437c84d895670d4c17849d3905e274a558c6e30d3d2abe2fc84e505ed2a9630282f0945f325c4148c3e939328d450b89c9276e28ba54ccc2f074631a2545c20323bd2a1e025966c950b37cc1f08ce694ff15e43394a6f925a0c9a2c4c58908c524162ac88531209299629d853f23164182527c6c70d721952493c9271df919ae2ab969e852f0df411c82970cd5292e365820508f51bfe37f8a4b1e320f7c7994a4b87c60f948b74a3d945a3bbc1ef8ef4945b0f8c1f2910a943f12dc54c4a078e5619ca4e6c6012551271602d83ce937b08940eb49b39092325a4d8c32d15fd05a60ef8168934b15e4335c66b08c518ee676863b08c5258650e8c4d090631424a5c9b3096226e249ac21d127524ce24a9492926304d4954492f89b22b34210492d8c7a18e4231492b8b0608e2494c6050ce5) (q (ReplayFast.packedGroup 6 0x37762b285670bca0014210841d015e0a3406b80971ce20e346ee850c9d5f27ac8e74e7bacba5b5273ccc6d19d257d41ef8e529c8f3bd4885940b205926ae4d5912a9bbb197426949ab9dfa3e148979123223604044d541bd9df244d489391171c8e44cc0de919d1f0204046aacddd21fd06f68999127226a108c890828d085243fc8618683037a3552723c41708123e0472391209b43118c315860108e933c68869563206133be6778cf11b41285615d828d01ae104450a8a5721f6558c8124a15800a0df414b86bf0b1213941ad49d3905e274c5128363142939ce80a906504ce3b621e8cef91dea3bcc77883d11ded2c5e77a81771f8d283653396ca93632c5c50689b09153161433940ef845a03ba2afc5630abd18864548b22847f08fc5c38621082539c635f862f0b1139be41a86e90ace159434584130ca927162ab89c49cd319743124e658472143c2ea47a3a0063acc3d1901e9cc7155c41b4e61a0624d2c8864e5f886e03e49964e5d9daa33a4729934b0ade4052729ced519e233a2727c50f08c531b663695fe9c9b24b4192455faaaa0f24a86855f064903ee2e980fb055d39261f0912699a34da423144738bca17a4002862508e63342723c101089d390eb5e84209c7f0044b644321925a0c8271dc837140938d6a1c82e499bb560c9514b878b0216140a94615908e333a307c12f05c9142630a85090c1d119e88e8467226127ae5c389ef065627aa5c3c331065e2e1a636ccdd18d9385e84790348b7f16fc1274e1590a64cb21b5d32d003a0daa6ffd1b52aa25a0a209c6470c82104a3d1d0290f4640ba6fac44728f1104e1c685f9082527e6240848713f137460b0825d2a92097c0b6969e9b6716ec9a94c9f9df619f477e4c6d9c2a3b02616c5b92ba504ce099835e972b04bc1714b5b957e31441b18c2485bb0e845d341f98c9607e410286cf0d7a31b4045811116b60a4c6cb824f0ca6055c9f694172a66003cb418b952696027c6b98d6b1b020b746b74b5b98da022c1478b5b057a07e410286530a825944b4180fd02ae1af49f68b95185931b60fc808b022231b41498d97282e5732636c1f901160af407e828f0b5a194c0ab9651282e003c61683d507be38d2616c00f269630b429d8d84985b003c9a5809f1b5e356255ec4250842126445a4a9f98da30bc1b48a9e951b37d45468db318a9156e2ad83ce83f3192c0fc46fb98c612c462d4385987630dc2588c3483f32af419f808b056604540878653070a47ac0b7857703f2555c10643858116194cb758385157a0cfc31a86fb185a0af419489b31bfd1bee0458115021e0444b2395432c8201141da80292962327c28c83cd0df60b8a616cabd070a022c08886532dd61094257832917672ecc5d84c039b260a4a5d9cbd31c0e121c4fb4abd86720e14b238c0319ca2af4329808b2dd60af41948bb318ce375c6ff4bb38116194cb7583850672300c08895432c822ecc6e88c2d084a5734269842f09320ea26eacc7d18fe30cc71d8c6e9ba318cc6e59577008a37525d9cce501160acc08a810f0222591caa188f717660a4a601c08b0566045408882bd2c8e550cb208293180613540cd8ddb0515300e0ea8bb386a20bda55ecdd105ed0e16325808b057a0e145d98abd165d2ece2d59650965f0af46f64abd81160e1415e85ad2ca10e16b1d838491db4cdc5dc4385ac8e0e1419c93b50ca60e1419c8635051e23b49908abd0dc216ac33288b704712af604596eb0b16044415e832910fa58143288a07071523b63298385278218d404596eb057a0ca40358abd0b5e2cbc4764abd81165bac08882bd2a8621f4b028b2f0ca237b45038c028e7b2ee45d9933715790e16147808b057a591caa1964106520cfc43e86532c0a194432296eb07520e146e5957700860bdc39e95ba870b022c15e8b2f2c0a045408796472a8623dc30284a505ee010c0458115021e044415e83851c2e33940e4819d2cde375cb0a8e24870b022c15e806b18de31f463f84410709388e6198c8106d22a8a6e3c06d1b8d23760da88dc9beb511c546498189f2388c26b48519f1e45c442890428e571cac1ce46f7930226e204cc09926961bda6e8c3391ba1343664e8df51a1930160ae8c049c7711044144e39984a4f2c65f4c2b992628dc6158c3e90475574411948a94d716ec2dc8a6a9c6f2e8c53c8369178937d62208df487172e9c5cd8bd717a629f4169865b096e0e2a65eccc7249a32f2719c6db0daa331a2add2830ab538be6e284348ffb41647f8918521b61ff48cb4cb7997a12c465b474983f61d22716c737052538ae13295629aef0b8cac386b2825f04bc6bb4e238cba08e21ffc92b07fd387e57083a315d5386ea8b852709c10e1663c8a2b18fa0e146194e17894604d2709c33113ed2a664f98331174521264248a98955704cc0978aab05bd101649584048aff15fc2c183a89bf337e482b4e1189763882706cba713ee0cc45744b2f8a825814b2896d6925715fc4954a3f96322cbc2238b2c945322d4a85852e887758645148a3f08762932705c5bf2dad381e5e994b9174d3816af98b189c07089496e4dff98ce325c61f936f193136565718d95174137ee002838c90932124634461d8c3a0e326fcd56322d51b362198431279e07d410186cc9bef1cbc44d4df5889a26a26f8c5152881374e01f8dd29bdb) (ReplayFast.packedGroup 6 0x1cf4198832f17c51cf6507832b14051c9e1a988a88d171ba4002866f0d6505b60b68946837b179c0de89ab056a0aec2f381bd0c921a2c2eb8a3d1d5e1cf414f800f1be637f46738e010a6e0f84407872717ce1e5c46594b88e7b0aec51e8eaf0bce0af434586e9037a190c2f280050cde0ad42b38565071a08e432e873d0526364c21087fe8e7b1cf4492896901ae1ffe3ff8acc92d3295c48e89691b3d28f615d85e7037a19242b3856506f228f40078aa5140a26c455b83e11cb2396c33f8e08956f33ac684867f1a092a960078df319ce0f849a58d5e94b70f4c7914a3d800a179437485e7037a190c11c866f0c92283250ac649015e283417882e90d8528365528af4935755542454969889257d2003c0071021251e07c95b0923b56cc4b848e392b6251c1b4896891b733a4afa887b114f1dcc7594895914e30da310c8950c41231e1018ca6909b252c4da483591b621323d1c2131285001e90080068d17179c23f82ea8cdb0ad4aa4447385ca333c6bc43d181a2030c2ec4379800a13d495e42eb8ace15941bc91d500220f441754467a5fa3aba175c379037a159c8ea804b141a0bac2b286ef057617948f281f303ee50e475782f9047e0a4a1bcc37904960a7c17585650ace06f43778005056a0aec2f2954925464a2c41b86350a5e2b9c3c9866d0b0a0a4c0578a5b13920cc4619437985d606f437782bb23ca07cca1c8a05106e20d456142eb8aca159c17591d500220de41e8c2b504c10de617581bd0dde47940fb81f503e613f42f28a0d0ace0af400285d728721bf48ea943b233e005420484bb106a18948ef8ab708e626ac1bc93fd0d1632542b58bb11c762c6a1bcc5650ace00142eb8641047e19bcb1286bb1c761e8a175c5650ace06f437782bd000a0ad415d85e523ca13f494581f303ea07dc1758dd12a9209849518837086e007431a852f02462b9c9fe87930cde19b42c288e306f252ac1e88a27052602bc50a89c900e6222448942eb837a1bbc8f281f3056a0af4a1c846705d62cda233c1bd0dde47940f9943909fa12bc0fb81f52516179415d82b5057a00142eb8d430976368451e8ab719de20d421b84670bf217342b58b4888cf31bc63c8c7b163a2fdc5b489991546320461984670cb2170412694ff0cfe247241ac6ef09fa12ec55b91e503ee17942b28567000a3774463883508264ff255bc6ef23ca07dc0fa81f30bca159c002863303ca2adc6c4892b23be59d252dcb2114b62c2c9db8b269c8f2ab461f83631841362633584630c56362271dc53928e647e2677c60108b52d267298cee85d728f41754af585e24e0c17c48919122450a545c14b076d157e03385d8875b14dca6c83ac837b0aec15a82bd037a159c2b283b10abe0bac5458b49106e55241e7806515e92d2615e81bd0576159c1d8855f16520baa545c1611585157e15a82bb037a159c1d885650bca17a40028b492a9238ec57c837f0c6a2b9c2af832512562a2a71dc2b5037a159c1d88b492a9238ea59bca27166d38ee51e82b5057a26cc5138161166f2cdc76544739df244d4893911721163e0481883db02025792175d10d1df2449c1f08a26837b17942f482bb056a06f437e856508e6368471d8837140a365431a958305d6195271dc1570dfa00142eb9549118e19bc32a94ab0bf231b497e85cd140a15ac37f94752a9536860ab85e5000a175c8868ef9226a449c29b803307c20eac3cb91ff0b2a15ac7374473856a0aec2f481bd0dfa17940028b492a92231c239866f0caa52ac97e8af8969320dc4499683040a2ade2b285670bca17a40028b491b4111ce2f282b5037a1bf4463954908e62c74b188e46918f159400286331bba1a2a239c5d72bea33a41ef8ced0aca159c2f285e90caa08fc72e42c58a72231c12341bd8bca17a415d82b5000a0b142a2856523aa004400a8473037a39c4162854523aa004400a8473037a0ad499694d30aca17942f482bb000a2adc5a48b3902ae38ec2099389239d38ee2f48c950caa2e1c1494c958c820be25a4d683040a325255bc2bb19da31b4afa8c95156e2c6c1f282651691325629385650bd2001431996832ad238ec49581fb095511ce2b285e50bd200141e78ec10a2611cc31991df0b9a195410485f8837b32542f485e5058a0ad42a291d500224cb47648565000a175c0de8b390c665a0c32a8205082511ce2b285e51cf2144c9d38472992b0b142a291d5002a004400285d7106a32540ab84730379325600288350a4e17a42f282c5056a15148ea8011265a3b2400a8b390c6605843378c949d9315148ea801529a6159415e800519da31b4afa8ed511fe3b247598ecd082619541f78633139a3bda766c539000a175c41a856b28e64822764c3e50202540c4cd4e3b8c66372cab484970a1911ce2b285e51cf23774289847323be080cb764ddd879e5b5403083f723bd06f6ad481bc858b17942f482bb056a00142b385651bba0b1471d8e71906a2b9c7574e3b8b0639e42978e3a858b17a42f28ddd0aca159c0028e71163a20dc73c868b106a173432a8413058a2ce40ab4e7987ee0fec1e496752ddd39c67388e789d83159400283cf0a2618cc1fb8655058a173273cc5650ace17942f482b5000a175c676841324ea1954297868b04be15ac73c4e718bae0ad42f485e51bba159400288350ad6160c297825f1cf1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x77409d812b023e2f4c0d18329067e290c8f58732834747c4a87411f8522077408f812b051e068a185cbd709622f4215bc28f046a4b5414891ad02ca02d43298763154a0cfc31a8327056e2f4c5d38ae913ee2e6c5eb84b106ca2f446958bbd0bea121c4bc80731a150ade2958de8846b059405a81bd97a629f425b8bbd0b5e2f5a0d2c2af0581068e3708de9270a1b04359418599522dfc1fa8aa682cb02d43298763154a001414782910652059416182e7009a07740c28d4f0b5a168419c85f1110a06640d181a5037a2aec25b8cbc837b34ac546932117c606f20d2c1dd1a9e0014b768d69034a290cae7884c834707746288cc5148a329c55f8c09282a2a84962878904ce0c2a0cccccb1679061617381dd1081059605a86530ec60a3c2c5832905ee04ec0cc81a30296053496a8339030a08d465e89612aba2ce40b284ed10064ba20b2c6d9148a32e46048c25282a137c31687890f0a1ddc923837502ca48942d9824b10aa2dfa11ac291235a02d43298763154a18cc15b83890e5616b411a472b96563404328872a871313b414891ad235200144408dc3090e0e242d6866b0d4e251c69085eb12962144039880ba6963af2403c4b118f50e2664d8c3f06ca308215bc0050b160ca46288cc5167a327468085410a8e19446c485b3071106165528329101606140cb8d2b11022f9c399819d2dfe0b0415b93131a19061659e8185100e0acc951480b82ae0a448d68aa5051e0ca4319847b236a201c0cb8d2b11022f9c5fb86511a3a1caa403cb3d193a425a399cc83196e4ba4399886483470bdc09d8aa5051e162c1948d4f0b5a168419c81a310162aec65e84b7100d202e0028329100e332c328880b151a340445b95011b1212dc0ad89cb1582556c551480b992a5bc41ac4807959631446628b3d148a3024aef815d0f121cbcb10889b0b7630ac4da435b94562c7403989988347306c6958a8d194e4c840de936f10bd066605a88410b5e16ac17b8763154a00141478291235a46a40a5814d1bd21b0427a880b055e149416081992dfd04b635b8b48816b1d8c1948bb30ca61d8c552828f05220ca462c812d0356077417392d50346220464e80b509060d6c4b08cbd06ca308a1add1ad0a8208d63358568834704b4147829103ba0b9c96a814b235a06ac552865318b21d8c00283290b5616bc2cf81a3016a1b842f8883908f226ca0d1c5af192d04b6552865318b21d8c1478291065204b4173804d046a2a3464a8ca706b6068c650896083470014b768dcb0c6635a410181a3100e15042ab89a4994f314455f8369198d08d61738005065216ac2d7859f046a2d6c1ad8de9067217c4330847313650d6e7cf94b91ff206cc54b42358cce37a2096cacb051e0ca417b812d02762a3411a9321192a0d6c1ac86bf03f611e464194b9194332f41b48aba98b3456c785903d228a283e1f1934a825b167c2d785ab065200140968de90be213d42ab847518b108d66288cc5157e577c36e878d046a1cec6129321259632fc663836926ed27b64f68a0106ca27ba05acf3d1f3e43748b9905f297243cc049853f068602d4a028a0e960b2d1c5828b1290734b4441c412d85ee04b43708de90cca20e264ad3212b760d6c1ac86032aad32162dd8bfa908316bc42086651bd10ade15b8c9690df0b5c4374c2b85662dfa5fbc2c101f634325f3d2e5074656325f1cc8526b50ade64c8c3f056e268a0c2cc51198e26d452286d900e606125d6cb3d07462c4250fca1f18a91d8e19e8762974b412478d826721492e7678b909f04ce41125a4c6bf0d8e18ea59bcb372b751d8e15882b90b160cec5c68bd316a62ba447c8bd512f2093436d8762966f4c84914484d83ba213403992c529b9200e40185da96432e9c53e8bd717a208541d092da963f561c5574adf867a07e2566c0391eb92a065ef8a8106ce2e72555caab05c12ade9e791b501f52a9e07d91b51c892a9697b81f8910b22146674aa1a07a3e940da8f58951302ac1a9828a950b2b7c529836315c129d632e84ac947b17943374a15a6424e8c2cd81a72df20b5c6504a03954e110c55049af92be11245964969932612dc4a64947a7a626bc23147b397522eb453a8ba50f662d2a492c4f50d3d236e3aa835903fa149241ed53d0b2d028e051883c87e30fc4668482f8b2e484c122437986f233d475b437987a60f8475c42eb8bfa4bf20deca97189e12d462a40078cfa001a00fc5e711b606f417582bb003e0de41bf8ac286f31bbc49285650c92190c2f289470ace0ad4002866f12d2143200fc56505d6192415d864311b617942b381bd124a0de415a80050cde1224377939d0842109427d801f06fe0a7c0078a0513622adc13483e114ae382200fc0050bca19bc2b385650a1a24ac00f8ae7140a26c447a882f14ae0cc4197873d06ce2a2200fc565079e007c4e249258c8617944a380050cde192449249479d5e0dfc97e943902ce1a2a46dc2b505d6190c15e80050bca19bc0de848908fe0aec37788db140628542fb8946942b14bc3618b37150a003a501ce2d084125a61498b1f1419251e51b8c9b187e2cac6338c2100f20d9461548db85d619242f28643000a19bc4928bb111b62ba2492c643142a0be409083d12b011c96237872491970f4c77847ffa27644f434091388d0f1b64343479798ee267c2218c888e7b) (ReplayFast.packedGroup 6 0x4f3c23e88b086070444a0b810f086e581421282bd2b12150c43e964712061b3c35c86c7279e4cc41fc95a5022a022402c84e112ce238455283030caa0be4458c48b27424c4415c8eaf05ba2ba45c68d5716a5136e5658eaf09b627bc5aa8bdf15d62ea44588b8e93df0af46f18bab13de0b245a54a19aba20c12111c2232c7a3102111c2231431229668c8d5f1bfa365c4528dee91a70af421d8c31065a2fe44698bf497f30af421d832d181e30045fc48e18c662382073c0e720ad2de63688b789bd316ac2b485550dc208e434786548f5f255c4ea8acf15d62bb457180750f5d379e2b982c09bc73524a5c4847908e22126eec4cd03b931966358995088a31926e8cc6f088a26626e1c5a5013136ce79c83ef1d250c6618c825e9b470acc05395308ac3214c2b04c19844a076c0a5814d183136866d08f511bc536867ed8f89036a456a6cfc549013135f603281708e4f139439382389af3376c48185412c0a37b42f886d0983330642e8435785660d5a6b4c539262a592a6b3c6670dca1a7a3e6cd5b25561f326b0c3d32695355e1269084958b2e2c1958ba294c7298c56243579ac20a4a1a3c6671211029e05383470b0a0d5a0b6c16d018134ae04a96b29a37024c3f34d0d8182045a685cdb12c290cce19991fa8edf47fc3b74d0999960bc2532ca65208d33d65568c971bea3262671cae125762baa668c6a525965822665c54b2d7917562ea8dfa8f2b1e54ac44cbd8c5611f265bd1fd1e59329ea15883689430af42504ca199c634242918cda90bb485415780fb2b3112868bb9614815302a4250885c991714f490c4c01887a3002644c00512b24a749d98df108c53216362869e926b07bc49a4a2183de288410c898e8f4708443d14a2183de24d45104c83931a263c2588992835b01cc0d64169a78205a263dcba710522f4a630c21b043e250249ac221126931664c583a313692f665ec848317bd24de49b89c691330fbc79b475586b21d5444c4c2b82be4bfa5dccbb91acd2fb65048bec94eb07f49e4487794ea134a040d5f510ee2752005c70b00160202611c8c728712a9e0259612912f159c44b420783fe081a1bcc3792a752a260028aa686a3029c1a841c1833a07022c8c3390b21161e2c38a88983f032c70144a581521292475c24111d5241611e890491cf17f44734c158022355a609c4851a352fee10a8da2912f1ba4609431d84820c72103c1f1040d1d8644b87608cbf001432f489d8dc222722dbc5b50b6e1d0a185c30b17a5235604a88d497ef1fa428448d981ae5602437c2d5125a0c942a888d8815b07ec10180ac836f2f8c0dc81b71e910b6616c886e91ab00dc46a4be9a282558c81c4be78c52076a099c2e102660b7a294c5291bcd2f8e7df9101036a3dea5e8ce2f01f505e60bc817d1d452f16892912d221638a47bf4b998a4218e4ac143b784960a7c1db49a5978a2e8c1b28b98908b21145a589a517512ee601c93ba976740949a590fa964b40b49a5910a871301cc9a7411f823e02644f9841507112ad611a8a9108961bda4f9d32b01310b3e4f98b8b17462d3c1678bc2924300540258c608ffb1b741c788c90f1207ac6fb4763ac0a0aba08fc099051e0a442a4858b0762475420584150b5e012c9e1811f05820a5421a899d1765047e19482f706720b0408f8885052a26743fe852912421ccc5608ab50b721d8a4c3d5b7130d21fe43f8f8c886710d4aa48432935326dc21e89a88a532c942944bb3837a1ff25cbcd7d036a34e25cac01505c91da63b48436971340e40dc8f5c96f31b94981437580b60dd203dc03100f52d2608091f68d9b364c3664b25836e06e47a74ad59dca148c78d4493829a124c2e84aa78bba0d52042c22701092a5e2dd8b54951708a4264929a948700cc01e8e96900f201c64049a59b662eaa4b3c5d11c7d00a606180d1005120c6125829f15151f365cb8ba106c629da26dcbb917422ed43e68a76886710cc21880f92c190d560fe81f503a90c5605a815509b604ac193431386260c541aa8347041908d6418823517d20d041b3883092a316e42dd8c1514d60da45bc48019cae20024a5cc8b1912110463b452d90522b82169c2d30a5a50ca4a3c95d164a113459148db8892111c4b3488986b207ec46d488194d64d4a3b4c0f50ed1219684882671e01217e79a826721612146a8391a718d5213609786ba908b0e8c5ee8c8516a9026632580988e5716ec2dc8ad481332a94329872b01322ec2420cb4d13e22edc4b98b8915c620e610c939e90071504b28472b8a8218b673185688ba3073c0e4820c816b004c4224099867a02d455283290ca617442d6840f013215a41608557086a20dc6378c3318fe51544cc4099816a174420785a10b5a194c5528005051e0a44ae79245116e15a432896eb1b12156404c45d1816a00142e88653016a2a9400282910c5a491439586932c4e0ea23b1cac1152e087c5fd4733931626e41b489508133155c41b8893013117461608ded0b56167c34986e10be217442b4472badd61362316c2250a57189c08b40ad815a124a201c53d0805137e0808cda86ab08341aa8b948797136c19340b5816a0e2632996ca86eb12241e542b7966659944b14235983e30ea0d1c9d314ae01e4039888882cb40f49a59144823f2a9c16040b5851e0a443b18653016a059415b8b37046a)) (q (ReplayFast.packedGroup 6 0x1c41598d4480e3045408782bd00e202a40738149000a053c9e0817110fa26cc89387011a1505c619d81f882d3449c6a48b24829f4ac40388005022a02a40a4814f01ce505c087811102d22b7c1158171057a0acc14982710b361eac6b88d49164a06840d382bf200609345fe41a7a6963df48888253221106865ba8b7308822dba0b8c5cb086d05a608a80a9029201c40358bc115ca2e2c15c8ba304de0acc5a7414f851e039c05494170222053c15e80fd0132449c7c0910d222e430c81880390a7e0f4ca63414f829e0454054814900e2505c00286e10a820af404c859f0be2195434780191366292c287414f80e22cba073c071057a039c6f682b900e202a40a786351585053e1949235018d039e03880e70c6a053a073c2b326620ca405480e700e219543768ac3018e50e402c92a705f1039e15980a902d2055c99880710652039c088829282d30454054814900e20ae41948ac302c226ca073cb872a860a2c11580e6829f0ae4561413192563992054c11505664cc415e86490ca6376caa196472c8201c4054828b177a0df417882f915ba0d4426a40e795862b7406340a982220af46ed807101520e7414940c795322b92054c2bd0c9e190c324954300e2043c05480c7086e56942d986cf29de101425784bd098a33d463340c781520af46ed954302220accb1f80c70d86199c9bc40c78152193c3248c8481530af4324865310fa59040389417021e150415c8db101520dfc0079413069102a615e81110566150443696050572162c32186490ca61b0c3688b790cce585405480432416283416740a983ba0be42948a7880e3031c03886490c9e02a42d79417022210843fc8168815301c415e86431bb6550c0639417022202a455e89011b8e122c23e82050d860acc3ca40a980e20af432786430c92194c43e95432c8e590423f80a9018e505c08a811100d6162cb028a0705720acc17c80e7083e140c16583eb1596228490e87b3108a0b4caed8d9a81cf0af432986491bb60be415c864f0c8621f4b028a070a8221b42c5847f095e039c190837f095e1b0c8f88b2081cf136c7088b2080e3001408a8149282e04440b884210a8204c40738071029e0af46ed96050be21b4426941718262031c0b4c2bd034104c615c81f9037a075407384c1097612bc038814f0152031c13b840f02624f042c580052d06372c0fd84590b62054c17c8eaf02d20d741c541318b162b2c0fc8115021e0af44b0955d026208340d38a8d2ba61abc2dc935d196649346574131822a043c0fd8059095a04c4498845f02e20acc5cc4277857207e40de81d501ce130425d8071029e02a4063941702220af4210892f07f6372c4b08b39056658fc0a982f905ba384c45090fc837b0ae40a78115021e039ca0b8111018e02a403884bb0982075413b842109360f341fd83fd125e0af407e81f906024c84b7c8d75037a372c41a8add11410c0608882b326f109de002941702220af407e809905664cc42f181bd02a609da0eac0e7098212ec2578071029e02a40639417022a043c088806b057a1afc32b8499092e1274338842108ea08342c5815b05720264159828f266207541808c3115960db452b8a8f161252e21b6d35d06d90c065658961151a4d74a8041d595960af407e81bd12c255745468a1919f634b20ded16b224e3e5c85590571b9a14fc13281e281cf01c40a780a9018e505c08882bd01fa107c21284ff03aa0ae40fc8301000a0acc14785e3266206f40a986bf093e11d41fc85291576449c855905704ca039a1fcc2bd01fa21d4b038c31087622e41988ce11b4106f617c82dd037a22848aa4301a82e04442d7842483ab031c0ea427785f222820ead4170222550c1654071857206c405480c7022207e403881d505664cc20eac1dd0e9212bc15e94391d5e228463d407183f202a40a780c70222045496e82bd056601c4998874905f2191c1778b1f1c69053e054811502220dec0ff81f904ee07540a7427786f607e4a0b800f06fe0d220a7c37d0d960dec91a8a8d06fe0dec57c8de48153031ca0b8111029e02a41bd837f06fa07e413b8a4b19ca1af49f68157001e0dfc1bd82bd01fa06ac4b08b39060202ec38a874f0be6357c6b98823141109de15e887d0c922bd2054c2b9022a043c094814f0086031c15e81f905664cc405496412a861e5432486430d861354905860505e10686aa18ddb080d02a608a8111056607e40878129029e010c0639417057a068413b88f72b16550c43e8ddb01121e545df80a912ce107a054d673094a02a420793ff02a62bd213bc2b3266207e4021863524150686002811103f2053c02180c7282e043c1fc82930a821684439862b0036068413b847487f30a3c4998421015611da0a7c0c7282e04540878111000a02d40a7837b06fe504400783499d5e357c6f98d611bd5053e094814f09aa06740e482ca8607374c62b40c7954a0c0c021810f086e0af4ac485430d721b1c9e7933100d6195423f83f92aaa50e40ad81fb05f222c406384e107422ba4709834913ed22c69a6848a89c30ae45d3436d96820db452443f98606010c0878437057a56242a182f9021e10dc15e95890a860c0c0088111282e581443e9647279e4cc408a8425086e1ae4363865508fe12bc1fc8171173e138415c8eae89c30ae470343f9884a569427086b90d8e) (ReplayFast.packedGroup 6 0x35c15342078ab2013c15a960321f201f47759023006214e46ce411386da013a03ec04f0566022a027c04f00fa3de4996801d05ee20c4ac0404fa04601f47bc829121f214e4aa490ed265a017c031804f00224cc4775855904be08f46f081230ca60cec87a83dd21ce044c16085e51a8233544764113a046378407e8113040e48f47de407da6623bac03e932d00c6156412f838b8672048a03ed02306ba43e429c838b265a552403e804f21da438413590f102020f6c90c438b86ba43e41b6c295054a42e4b1190f081531c543f7407d86ba02bc149954921da4cb400e801100fa0d7487c823d06da0b042eb80a921e22fac08083db089e43ba1b6c5590676097a054c5e50ed101f6057823d00d60acc15c932d2a92194c87690f507ba01f404a809321de42e46e790e717d653b475487cc80fb0074027801101fa02bc811803101721c3c38280a900fa08940bb921f1f790d762ac85e72c050d5e20583b086ab0404933945b2d610d26015808a8627169c04c42d382ee0f8c42d42a794a60da45704283a4522d5a100c78106dd07be15e8c988393142c48341c18c6a0f448d69438820f041c8d28a20810b07bc1c740698b5e4caa00cc06905220064189806901960214a3b854301ae001426581c10c96185c0e485511bcd072600286410c96187c2a1838d0ab2155c428808b106e57d457141c18c9202120d2c28d034905a635b91f2810b01a435281cb03a2032c00c94770082074c257922f2b5e030c06880d70626132c6ed88510dc2242491886bf02d214540e082c1086a080404282ab1209070603486a50032132c06580d710a2072c0e89477008212bc73a82b12d2215c43298e150f5e21046eb95f682d301a426580190196035c4288ddb24621b8406180d1062621b42b485570862021473a82b12d2215c432988371081021604282f90caa1764afa847f1d5e387a042c3290ca60d22034c0690a82145c28a889d0cce05a404283572a61021604581690e9201a42a08543245e5ad414983130032132c02681c100360a0404282c08383150c42885410526145c28a889d0cce46cc6e295af23be1afc002867505160ac415281c10a265b54b3b8c150ca60c945618bc483831a94257838b05f20ca4517416980d2150414985170a2a227433391b30d8a150c91796b51b8a1a94ad78313003200140e781c9050604a40b482c123be0a0410084d5054d05a603485410526145c28a889d0cce46cc2a186a5039e045e015811680d301a41898019000a1b840b4859f1b8617c40e0856910fa5624a3b850f1bd219941aa41c1803200aca33800502d2167c2f883131b861b8400c85af044a0b4c32a802b0566070403483550a4245dc2ea4355800a132c34685b1256e155c368848b235a11f2169c6e1000a1a6c347851b03b607fc28741698dc201a4002829306aa0a0c0b480fd044a0acc169861f0c2e369c05a8d7506ba0df414386671c9d0d7632594ab0516119c4528b8685a7242433386632366045a141ce7505625a4432580b512122e14331828a82d30064a3b83550dc248e414980690626001426582c1271a0a0c15282a90be20e342908557256e0a9c30f864b0c92239c16992fd1b9610940b442a785260a0415386e12472006400284cb2d6a1a946e28851095e0e2c24989b3091620dc6dc4355803200aca3b8069008600ac1aa86a5039e07242ff435580d200ac30f92b282d337144288e2502d22b1459c40698032132c6ee81dd1bbe0d543a48351095e0d74034802b2ca235e41498dc50716192c1b6438bab5e10e45e18bc1177653a44ba406986a207746ee80191af20c4c02686e106a21d241aa8005052601a41129531183e4afc9ec83570a4a2e1c492406986ba0c4c00c80691bbe37741498dc506ba0d443a4835506d901a602686e103ba12bc3a483551bba001426583290c9624942ac855710a201a40428c7a86db00640028e7505820a0c15282a911e239342ab8eaf0872594a1aec3130032187c17c8dc32b5e0a4c19487491bba132c370969115be245c32986451b46155c428866b106e21221a8c1ff1b810d2641b8dd486271514167943b2d7a3772180c2f915d10b4e34b86910bf2393a167c0d701a21e7a165c2b52659040e10f8102834f268c2248c96803316943718005057e00640d342bf8b4a00145584019899a50ec2d2864b0031069e2fb86a2803300140d395af0b86171400c4277857a07440e58d310082007a0d3c2bd000a17dc2b2808b1212007c32081a684eb01d44af426f8a8a21b2115c037289a54a2102ca2b18fe060c61941ed829a01320eac313155506f62438274834f092c14f823d0c3904d624b813482e71b5c41992e303d6079c0f6817283430cc41c7417182be12149e34021a5460cbc010414f82be1214b0f41158912496a087c33b02c1039e071923707761c62054c02b110d029ea0c8dab02a901c655e8421247e08e2015caa5057a01c46d682b300562e7c6338c97146e32641648b708113375c633402b815201c4a998dad078e0224021802b057a59442a1853310fa505c08a810f01ce029c3e786ed05f23abc555814f075e1e643f48773206a508480f414fa04e444c29190de814f0acc05340e786f6003c17c8eaf0ee6357a053c2bd00e2193c2ab84711006505c0888421085e54cc6d68633022a53dc05382928153))) (q (q (ReplayFast.packedGroup 6 0x386a292c53923f1002e01d88cf23ce002c3a741c38a72070a291c537240d146e36585608a171514b7e45078b5e319a085c05f02150c0e1d28302833f067c6b64501944213d62758934842f085c3d144e780563482272c5a31b3d104e4c084d884830904437436b8a86104a18ac36b25450b6612082d8804f009c18a44e18e4a27321f8c00507e1136e1c18b0889ab00145f344cd8aae39ea262c005124908fe2a1823e897b130c77444ad898e596a1fdc46307f61622252c33902c1127e5da8baf1142110c44142118422084c10a893a893b341cb15449b959e294c4ea8aed15d616ec1089352854f0a9c57741b7836e2f8c7c181b31f95124e2d484f50c7511f64a588bb196a111c65943aba89202621d3c10924ba1f221aac4af0846210a18cc03100763a8a17ec5cf264909e619e82c084d328c449e844d1465041e1109349020d096661b844d1871095e37b8a8f089208d2092c8db128d013e7fa8fab06923aac0278fe70926558c133826b1f6604947e74131891a5aca027c3491d56151413c8ff5009e3fec1f28fab075615a4b2289db0aae05f47e78651026225740808256826303f49f68874809f3fd42a282790c9e190c02796511fd5013e3298fcf02620d24755854500a60f6c0278fed0632095ea698f5282630d24755854504f209a41d3404f86923aaca1d840d1ea604041ed805304f2354cb5883550e063eec37a8753009e09bc7d9404fa94a096412b842705fa0a54027858702610eae1a48eab0a8a09e413383a790da3eca0e1c0952c96070c2b6822b096a35a218cc095005a04041d3954484f309e42f38ffd06923aac15e85d706323d4c0168fab118a091c3a7874b0e2a47fc7fa8d5d020206ac2cb86750576238c7ef431988fa179c7fe856f04f20d2475585d7113e3eaa13cc3491d5609e47e7826b1f5509e61a48eab024a3ecc1338faa824b049415a849e824b156412f8311009e04947fe85e7051e09e424e8fba824b126c2ac825f0622013c17d932d003a55247f58319047a0d247558d530bca17a42868ff507b63eac018853923f21d1c3a7876d0f3604941d58ff71fce1514734449f9aa60ab41528fbb04f20d0424f849d009d09e613c849b8ab2097caa4831710da0d247558feb0a8a3f9c1eb86532d060cec7fd82c12dd6224a13cc2a51f760a5413c8f53054a3eec2ac83491d560ad4b01849b1ff909e61a48eab1f5600c41488ffd118a15bc8fc926304f1127e1888db5003a194435d449d86863f7a24dd2951fe9124e1f083491d5511f61468fba88ef04041f2921888eb1224b41445f8b8e139a227d5b51a8e015c02c88fa8883092c14f945900be018c47d442f8cb212c464743c1917a10fc2248bc8874f475c37a805308520e9c1e042e9a42a03ecb34885c813b1ba432a407d815e110404f8441001e10bc03e82e903a6113c04e42e986f60e0421782c108be01f422080af05d21af49f6808d0ca60bc222fc07d085e117c0e986bd07020dec148946f09a1117e22780af0882003c217807d013e027614f86c506fa1af41bd947701fa044406582910d3a295c7048e0f013a33aa227c42f06fa0deca3b81110196033c22744418882116606783b2889f391c6804441a8ee10be37e86bd052201f421781570d9602bc00782e9013e299432a803f1b3a0dec0fc8d4d0882396c1ef83aa88835464650442f853e092c1a486fd06ff194c00f407d8c9610bc01580fd0c92055c14f80af19da032c06791c9001e027c01f87410e9e1c2c1bf807d19cd0dfe29f83e323d901f614f837d06fe0dec757807d0c3e295c675442f87020dec325834905820a7c1258ccb003d107e15e808a880b1ffc88291010cfa440a1fec03929810fe63218a3c81cb0af407289d883ab13940ea43cd806e3662072cb151626039458742d585aa2e621dfc6bf0d6e0efc18c43c78dda0cec9c443bb800a187c55841a180f2086c36e964303410db60578e66859b141c8fc412d825a11d20a0c5210a3e21c428084bb0ce5044e80c814120d6044c86582bd04dd044e0a0906b21a20b340158edf022642fc1359562859b0f840158ede828300ac76f826700a2092c86882cd02820db432590d686db03f46454141a1a2092c1b690d70a8642fc018805101fa099c166807f0e121de415e86492dd643540be885713ca05044f190b7088217f42df89de859b0f9486a86490ca60db486b41138ab2192c86b802b1dbe0acc13092a30022007417d8311216e406408987470eda53840928fb921a60b341db95a6859b192c86b82b325460bec18890b700563b7c80c8f750bde03f408987470e9e1db438a800305990db685f80fd040e1d3c385906b28fa3ee437e90cb10ce4342103c53d006209ac12341138a7a49a2027c04f21060d24775902304ce43c4103811321d5081e37e8fbd06da0d24775820721d6151487783bb29a63de21ddc04f2106408c13390f10202021a1c6c5e710050db61b683491dd50db61b68fbd21e2013c841902304ce081c8758545233a102c2048f7921f243dc08088cc86db0d247758207287643aa103c04f2106408c13390f102270f84ab1408791861c543a7940680fb0f8c539404fa046013c14a82a52172156415a82b12c0643e403e8eeb02263de4103826f21d6021c32990f507c6547a043d0e70ade408c29c90e105e209ac043859915ca) (ReplayFast.packedGroup 6 0x6544b789e9043250541c792e917021b645bf8b83037a199c2d2891116a5027643e862f013918c6318960289970aec5c0405b80b6144a0decb6116ba58dc1b284cb170504765b08b81273a4efc5368b7d276e12d408e419585662d4c15981bd16fe1c3c38282bd0e1227a41988b81282a1e24397821b16d201e40d08187032a092c0ad853f16b11c3e23f96ea837b1c1415e82b30e1227a41988b81282a1e343ef81bd16d11c36199848a8e130acc56b446b8436057c0a784850e5a1cbc3e187892d1211aa383cd8314891c1615c82b316c11c0e6a1864909591bd6009937a8dc706341a541c3838626a236bc973175e2e84a2a8bb6856f2cfc58882b71639124e4bc8bd5174e1f945e3400f801e124a307c00f0c1d117e007845e82a3003c0a8444f801e113a13bc00f04ed028e00780a2826b003c09a4375801e0dd2038c00f00e104b6007812c8da3003c60c41d5801e0752367c00f17e51b2e0078d788d93003c39346c7801e259a2e8c00f0ba11b16007884c89c3003c27046c3801e362235ec00f19dd156e007855a86d7003c1b546bb801e273235cc00f1389104e0078412847f003c11f412f801e04ba2bfc00f0afd1ade0078d768d67003c49543ff801e0ffa351c00f1a811a760078aae8d37003c4784697801e214a02dc00f00b517fe00785fe8083003c020468d801e1e4a345c00f0f21189600786248ce3003c368466b801e1b22332c00f0d8518ee00786ba8c47003c359409b801e026a300c00f0c0117e600785f88a8f003c2a3461b801e53da28ec00f0a39143e007850e8a1b003c28644cf801e133a1e1c00f07850ea600783a882a7003c0a94129801e04a211cc00f04710836007820c8bd7224c5228485197117064cc8c7d186628ac63c889318562c722d1c5a311fa22522d1c895089254122bec00f038e34a40e6805a89bb33046648c53276e2b0224ad4dd27c6532c661447782760bda234c00f01460a2a232c21926ad04964a3812512ca112c5a24195843606520bcc1792b350ec62d185a707610e561ca961487a750c404c4381801e1794345437d8c120bda1bdc61b0c46118a1a8c5b918790b36225843d13410a7e00a82db06450a1e1fa843884231c3438a875b0e9e0b3494b4209912208241ee83d51e01082689f83e31e0501fe2e393cf1cbd000e1048fd10a8a534c1048fd11e96000ca0b8e9a80073e9403f8fdd24121d3c38a807f1fba3f5c9338fb71f4a1fbc0048539006e1eec7ea810100061d1c3dc82091fa21514108847724323f6c1ed8fd30aae4ae42f59469285650b423284551fb1084603582091fa215147d2800504d6340c7df826f0c8a22dc3378736841308241a48e9a84133e9410483e11fad0826104956304d63efa104c653141e3f6a0ffc5452ca101fe7eb807f1fa2179c2a080991f7e3e94b288fd310da0f4c7158fae80ff3f5c2f394171d3615244368faf00a2340ca248f4b03fe3e94018810100fe1c1c38883cd051e3eda0ffd4171d360e347e983db1fad076e19882a682c728041b489c0823b4c9c3c387eb0f1a1e0c39d87850db208541b984dd25b619649bb931d2b960c2490d80350732025490385ed023a352c3f691d70f72345422a80e30afa11a40b187450de6170445541c3838632ac2258c6e838711140e141d78b8e133472841c3887e31fa04bc2192d164f1a043c27f050e58fa007c211092a491424a8211001e025c0e181db03ae021c6698d0506a210241298cf2810f076c00781f7010e084400785450d9e08248ef81ff2dfa348a0ffc2090d9e070c8ef80870422349404b829f04ce0f6c3e04087812e021c29c829f04ce01440ed8495042207fc8cf81c3001e151436782090202592c1a892190f7610241ed91d523be5bec718408783ae0844699829f012e099c0ed81ff0386003c0808351082a10246a880871c950d46a1d800e83b7003ca1d947707020df410885e71806108a0e1c09707020dec0ed82c10bae07fc14f849519ee099c1088d272c961d2c8ff80310a72003c0e1943b001e10249038e408387349cb25874f0e2a39540e18e4106fa0e046c987bd1b7507fe37e800e83ef1024a1d41db9cb2075e2f39476812f075c24a8211001e0df40fb81ff06f6343c6c080971ac601a437b83512936076a0ebc4950422003c2a2829f046e1b3c1048d730dfa47540eb8d39233e343c66d801123be35bca3180510a26137c2148d6a89bf0e6404a94a2892b505c00741d787020df46c98211001e151414f81f703fe5af4a1d8d0f012e336c6ac8d39233e1024028946303ae2e5c41d88c0842359ec00741578422571449b407d88121252007c00f00fa0a7c125809f09be519a04fc2bd0116007a007c00f013e00e431d94110ca6192c56f81571b0a336c1f192510bda17bca30409f813e18ee3b9800e89bf0e041bd802b0581025e26f8d7280fb02bc03e80968c3b344c70a46138ab23372302c23d0a6217245cc8d368be3289c03b8079127d178e78584091e0917562b6809524ca4dfc71345cb80e628c22e1c15f180916fe10c821d12a516a633f85350c25166e29b83fc810700ac041419f833e22222ccd69b129d162634081b9299e1c4c1b743978eb61db42f7877486330e5c430402f86323ea40178ebc8b0f20dc4494561aac21d9229fc339287114ce3f491b6892b12543cf8013002a)) (q (ReplayFast.packedGroup 6 0xf8438082bd19e21e464368c6c8d9f1c0415e80fd10da07fcac48c6d2dd621d2201c67f2632144420141218b16399a060c53f02d6048406095ce871325045238a1d28aa28ea131c0630596018c0ad826313ee2f545d8838902de2f3c242932d052a0ac40ca8ba7012e25e21c4c0632421098e13186cf00c60c5c17a831b24210dae5e78bd311f227dc5ea8ae912f21b6c241838884c71b3c03183170ab2582c131836b06360bba367c55900c64cb46ba8127040607cc11e82b52c060a4c01486ce8eff4cd46c7436b8ab208f41b5403d807e290a01dc03d007654e213aca270be209d44ee40a9815246023b2cbb512f62d545ef8bdd13fa03848e5925d08c91b364b88bab16960dc45d446b1a506143a34ac9392d45044615e81fe80830444020468ba2aa463482c91970bda46dc406875124d63724753462fa79e1b322d8d1570cfa45522c1d6e70861128e9e08dfe874f08841d340519f8e128c7e0854500a2534c7a4405180a23a6425194171f8101460288fcd1f46160c7e284a31f82040405792090e9e1c5405d81f7036d160e0288fcd1f46040401684a31f8214e46a5968d0bae10a40ff8fc280a3128c7e085450202179c7d1858310da01a47d681af00a2099c7e296b128b6230a2c1c4a31f823e8c2f3854507ca21b47e48fad04ce1924027853d16920a3c7da44a38ee63e8a1e8c69504710c762239564861f093441086b1061d0a1e2ab850f050e4a0a01cc039006600fc73f42cf87a6206a054c4a307c2296a004c1010a7254a490c874f001202a2151d1950cfe465a144c5590a820c7213bc5e50bd2001419485650ace1d943378277056a0a2418a85e5000a19bc2f4868b11ca0e02144c32905760ad4ac18eae84ef179400287650cde17a411c85670aca0ca416782b504ee2b9c144936a84ef159419480190bce17a42f285670eca001411c865d059e0f4415a866d04c201fc008801b0bca17a411c85650ace0af400282b515ce160c32e808b0bce0a4c8ea83331c32035c13b85b126be192415188370c5d0f4697e86c907a20a4a167c76506520b3a3bacbed15f90b3e15e808b0ace15942f285e70eea08fc15a825f003e0b3c14947758bca001433785e9141a08e23b2c2bd011617a419486bf0c6a190415d82b51d5e336400f86fd05f11b8e16186e281cf057c10c807501cd03e68ef80f90f591d4e2fb866481cf10fc073437795c252e457540598cfa0dda02bc05700b21b1a3a2c9d7065a2bc2089d5970f9102e607e811301711cb6af595db1885157e00d855e8bf7372c2fd9568862b097c18a8ae68e4f224c6de44f1822a13c2392c66d003d0f761ee8e8d07b23a221eec3e507ba3e42389c5c710311c468b58cdf20ad1c3eabf847904065b6a0d4cea503520f8c1ee8fe08d7719f4341914889c300c4af644a3a2e2458c1ed8f1a88af00ec22b446f89c21aec31284ab08de128a22bc8cf0e9e1ca43a387b9284e115c25a91ee83533a741ea8e9e8147028c0d4449f808e04ac1db95dc87830f0424f47098a760eba16dc02305b60a2a382ca03129d1a162a1850f0ad114c600285308aa30a5445685508c5f224c712432391d60c8a2fcc69704c516c617c88310bb1069e0d38c668ac331f45f88c808a97150c2fc8462847708ec2a584df800a16c211dc23b1be2137a2a5c68f02a5137e2d8854309be118a1abc54b06ad14ae0ac82fe89bf15e40a944cb8a7a5212248c4890dd61f3a240c5611041117e1528d9288a71d24a1c423380560894065800504660ae429589ea846708cc15980cb044a10b6754861c8227024c04a811284670ca40658d10845f121c2408a40837b0af45f782bd06620cac505417f974e2e6c1b28bd682e3087cb31411d8b5e27ca059c9e90166047405989e9115a05c40bf8ad7065e2d6431a868c82ff2e040b88b53046608bc5bf86db03e2187c0598329032a25bc4f4821915ae2da419788250d0a2d645bb83b9078e2dc498d870c82e31bb4059832929d62e0c19489e914da2b5c1978b5316b210b45ae927f16fe1dfc161882c823b2d841988ad6816706544b780b316fe04742248b68823b02cc5bf819512de27a45b48075090e022c797819516d202cc5bf896f13d201d40b98b83023a2d84243811509ee2e040458219115a05c45ac93d10e621c7491b8b770bee117a0b8c33b1de9045603a82190fb61f74397871d030e07ac23240b3823a2d84059817113d206544b7821901c62da403a8c13022a2dea0b8c19512de10fc5b440b3823a2d8411786ed13d206544b78b7716d22dc4ab693bf170647949888b7d091229b45bd81710e5a1cc43e2871d0fee572c98e84530166112c26540b393d206544b780751156119408280df01660aec26f85db170104760ca896f13d208641c1817f070e1e243c6872f0e3e1e0c0de8b6900ea05c45bd8489023a48dc5bb8b71091259ac6a193bf14da07945c18b7d08a2572a08ec19512de112c21f8b7116ee350c08e8b82837b27a40ca870912dd05fe5a9862f0f1a1c7c3c4872f070606544b789e9043212445c0870516fe06f45b48075089604240e481eb015e05fc09d81b314da08a496e4705832a25bc38289e8892327a40ca896f09221c265bf870591162da2248c62f0f121cbc1c1819512de27a40de870517060da4536822916d205c42488b7a8e0b187ca1a462f8706) (q (ReplayFast.packedGroup 6 0x2cc07889a3025e2ffc160843f191a171c19880890dde18fc11c816f05aa1224b768497103904be198815d2d26093435586ad090103c62ae80b30a6230fc5958a370662022410d8c6700f2243415e822d193248140d0843d0f12092c1268c8d0e5e2ffc078814f030e324c0ad955516ae186c0fc812f02da3aa22aecc67056a0accb6e4089992e022431e83a28a6328dc15c89a3056202cc0708c67057632642258b2b00ee16ec1d38c971072164c5ff4445888a48da1adc35b0a6201e403b89408a63258c03a89e085ab1224b65425da5461ba416a85310a5d017e12e805f0ab9160e40185828b8b1bb410545c3aa96203a27ed43109f917069028a368b634d2c7d44593867649fa2c8c0d1018616422c3c33d0061089e373822705624df21b6c13f2436352a150d24706da0a8212dc0110036096c2ec405780ae4b0a2bed54900fd147628e84490896293228ec945088e250a1e5c3cb265513a648a8912899f21b4afa43cb85220f2cb1d84cf0816569414883cb2c76105468e95cf0b5e16842a4828f0b160acc15c96bd0a52388423f8005057a2b2c2458cbd192a13a428e8a9d155229845648a9115720cc4aaf451d910229ac54d8a8f261913a615e89d11102273a267c4151a3a1524b5e849b0a52272a1e5c549076a152414882b9057a03f4ae7886d1bb65624034943918965b5c1ce8d1d1c420f0e45c88d310ea30c423e83692c550dae51f962f1c090b7e57a82de83b338fc17c40538d3e014c350419d844e06743d3802703b1081699387c72639055615e8b3f024f111c58e410d8786199c27485c5113902d64fe89c1096e2802053c073167901062d89158804f073402380272d2219ac0868653283205546d591d3105a029c6db83290cee170c1b540278ca6001405a81cd038e010405386531b6e011c09d8329004e056c10181270cd60ce4b3d8d7d106e224c10240278c8a011c0e681c70082029c3298db7000a083404d83cb004e07340e3820d000a011c0a585dd0b260b021e5c64523a614542ac86fd0c5a0f2c19f85c10a3a34a205ac75f000a0734023968301365bb42be9418804f0cfc0858026814f194c02380b5014e194c05a8005008e18cc69e857d2aed02d602391d3000a0734267866b016a0aec19f86350796159408544cf857a071c0e684cf0ca61eac6db81c7039a1ebc1d986b90b0d1ebe6db80050f5e34f42be47af857a59f415d85c08f57052c46c472180ea119439083e88d6b0cc43d5459dad760232073c48501cd0c6611b8318826b1ad409a41a1866206822afc0110abd138601f84e0853f008c14f439b873633421fdc00507f5003e2ce800e82e711240b947ad808a36ca3d5c21b0ff9050635a8140826b1b0409a44678652119a368c6d12a611d5600287548f47038c6554761935e2c6231ec63d057a319c2238c988c7b319c22489a28c735654b14863d0c721d8234ac6952d422b8a08bc22501e2032c08b47998ca65baa3c9c19b05a2209a037c06f01be4f6a3c8c3952dae21423aec53d0a7246623a2cc390892317a39ed27924d91c9610a821f12911c4e47c8ba1176e28645a645818b0216141d447018e7a1d14580454b8bca152a34dc69b007e00dc7c7469b959a410a01cc0390eba3adc0168f5a86070c0c34d9417233d1b3e10f83870f1a1c7c91b87d516a11a6e6e98f5b006a3e9a32fcb2d14720cc46204555a46a1b8430f86bf0aaa197a166cc65059a324421f89a68d33046c6c84693802a18922aed5490aba10da347c2f911f118be31782928c075214467408380ae020a236c03f10210f262ab846d285a0f2400e92a90a32180cb7386648ce3155c238449bab3605e458b4031872607d40189605100610da018d27f133a1504436839303e650e41a48e750dce162c33880312c06143c3248667056257d4506849a8ce311fc018c6e70a8200142d7859f0062082a1e8c68f07a101661358d0700b2128e3b98f0080b350ecb3d8e8500b2105420486711e19016602c85450ab2332c324886d03ba4b1478496b90cda128c55d40599e1e0164b3d8e8480b3156400280591e1a38f435340598a7a48243a6874b0fd247fc02c8f0b081219c678282531e0d185e5ea885912f220e45c6457b8ac2266463e8c33261231fa0a8c1f3040646b40a8433386661d5caaa4357a8723aba029c0530a0d08ee5e882a5156d014eb0294310d321a4c2878541000a19c4332869b0c6600242bd84cd1a91002600483491df100c611d8617160d0026035800900d61c4c7304009a24e3be4818803100120a3414890ff218644d402991370fc219fc3a591ff1b49014e8188009052244d429c828d218643fc77c8031102644cc3418da528361fd2004c7250e023e04367805306ae002489a435783fe0d5ca1885832d9631c2004cef920621c4c38087910011014e77c8f81020240c439281ff222e014c3898701226e1e4464547258e4a1e647c04725a24e179c89a872522423be401685d70202352c29c90308e4b449c2f39135057a175c3898ef9020226542048d5522651c4e77c8725000a1e8c7c0802d224e0f6c080911703fe175c38985e7226a0ad4aa4903118da14e48fb889f1a96430c2b59121112e364a392cef9221a0f5c3c98725222d1e8e77c87991c9244323ccc70129a51b3e36791268f271c041eb9651222d1b3e77c86cf221a) (ReplayFast.packedGroup 6 0xac41b880b2817f014c05f8bd2821f03842dd844d00e60e9a05fc2b10166061c007844d0db6014c1c18a1d023e03c4574861724ee02fc087418780ba014c4da8383143a003c164899882e70cf4155411f823e5a444bc411f87062874007811f056202cc0b981871682089c037418780de12f459d84b10e7905ce07085730ae2113436d821900e620e493b873f095e00640ce8c0d27e2301a08fd69117a6014e736800f070628740298bd70daa25e410c8ae9176259fc02e400f801e2f5202ec2b10165014eab6806e801f2cfc02e89b700a62b04109800f198a061c629833d023e332430f8a47032a161c63f8c0b0d4a1124243832f095e13c208fc00f198a01744db811f089231fa08fc18718a6003c6628b3f00ba26dc0298ac104264d8c3ee82b10e3a02cc10e8a46801f2cfc02e8a47001e39b46294053948e014c08f407589160022029cc7f00ea3314523805300ba26dc93f82b1167e0ca405980e108ca1c6c38c8777248e15c40df8c0a80eb291c3768019199231fc02e89b700ea05cc19494ea843b03849cb405380ba08740298c52843b01744db8c7f08923314378806e837f0574187411f98a6017408f418f858611da0c3c05d00a5047e0078b3e80bb01bc15c8a4718a6086c02e8cc1023e33249a68cc50dbe061c00c8ac110d61f8c3c7821d071d047e6298a47167e0cc408f418788fe291c63f84872dd6331208fcc5301fa291c02e8cc10db2086c1c7878d0e761e0c3c387eb023e2b040c38bd4823f196436c821b031e0da425a8205276e047c1b681be830f001431384e680bb314c12685f5053601740c3429b97aa1304415405d88fe017425d84fe830f384460d405d998a291c2438c7e80a72cfc523800f80de26dc198818706620e0cb5d8ac1001e014c189871d0f162052029c331136e087c1c1806f06261b641b488150f1a1e1c3c187eb053632ac9df8cc1040a12d432c87fb023d003e19889b7043e0d3c007871d0f164c9c1c3838f19920d8c3698c2717aa187c3338d670132014a007c9b7069e01cc19881ab043e0e0c002805d020602cc06d80e319564f3c21a8bd50ba60ee463f846b00de32ec16783f7078a1b94263837b001e1a921a7c331030d0c4e4db8c53066201bc6648703030d0a6e14d8c7e859f314c26e8103277e1e8a02ec0e100b906560ca82cf0626314a167c383003218e45608c2706c60b3c3c2877b18a60d8cb1386e10a5e387432b86e286270654155c39303e61b9c93f82b90c3e161ca1c83c70df255243864195852a065415542cf948e086c10e83868557187c04b424d967e0cc4523421d86622cfa10bc21d090e57aa0f7c6a90d5e177a0c3ccc5111631fa0a7c099099d047e10295cb091e4b6a072ce7d1d1e3a5422b8e7e816b51242a49431103d02662f38099016a0394a18864d2d9503962f380b501ca0b3c08f412f925a1b24537411d872208c205ac5e7013202d420a86ca816b0394325811f067a0264a0b83ab025e02d41a0828f0d2a3a347988f071d7a3cd477080370b1102d6072864b023e0cf419d86510132505c40186532c06151c097811d073a1ac425e82b110821a5467e8f2f1e622a0424380b4825f04bc27280e50626169c2058583133904be07285e710a103960c382b9025e053c0fc82bd013210541d58ea928062b2c15995cf0b5e102c27283290b16194c401826f28965a7cad281ef167e1cac59c962101c907be69d95f71576212c4b0836910d1061e15c812f029e07e415e8099082a0eac7549403159616bc20580fd0b16194c401964504de569443a816d186222e423e93ad19fa12dc6438c2d18e505b661888b906d211f20adc369168d04be0978e20829f0af44f9412f857a0f4a086c761057a28fa07ac5e90a9503c610b85be812f006401895af12121a9433386e10df2025c263927508fe12bc43e82b101ea0be4086808b01e1043615882a505560a4c057841123be29f45d38b9b06c6124a07ac4af24ea0ac40028057256e03d4152829310c60354062875711c2122a07ac47f01e226ac50640f191f257d45428ce2812f0434a1d82b1012e4f3c1a480f101e9025e04b96d4821b124426840f59c8e0b3459490fc81e3391c47a403180321b8440196030a1e199c1a480310b5e01a472388f50a0d025e90a8bd0811309fc07d406f98ce2cac4868531187e28dc1988089012e11fc24286eb192601bc2ae91e52dd607cc0fa89a3058211d421f866d191a171cb6d943b013e15fc2b386c280df14c461f8b2b146e0cc410d8c6700f2242c48780f10166065415a89a319321b7490286b5104a06840e4839f119201bc3c28c8d049600d435781e901ba1dec07d827104fe308433c8699069d03c66338097146e121464986330a6230fc59583310112086c03c87a919320af44d180e10faa4ea4446825519362ffc12585a5021a5a3a04bc0f501e214c461f8b2b146e0cc463382b5056632644d186dd012e07ac46440f581e214c461f8b2b146e0cc410d8c6700f202cc07a814f192614c461f8b2b146e0cc40448b9f01e214c461f8b2b146e0cc40448c6700f2022c2448f2e81eb1cc4397871d0f121f542e081ef134503c62988c3f165628dc198808918ce157405980f113460b0421f86ef191a171c0978bff02b6324c23583b90a5e5a9492b843101ea22fa0adcb2b18ce14c461f8a370aba))))) (q (q (q (ReplayFast.packedGroup 6 0x4a60948153857200820a0c6b3084104a609482c10056050495186410c8e192c324854302a601bcb7588b70ad21a1443e85572dae05e41e583d114fe17d40c2816d02b906161048a052c562c720bcc54302520504160815300de15a443e86470d0a033c0bc81870c964b9c5ca8184830f1bd4973418599960bbc39a417982520b042a1815300de15a43238685019e108421284990d221ac20a9c6470a8615a434286670e6a191c34285430ad2155c45b81290582192c0a9828f051a0a141a982ef199601bcb6b8abc82a7150c2b48129058200ac0a9819f06b2032475441538a8615a42ab86490c8e190445b921d0bf61a143338129058200ac0a0864b235e307c0a9829307965bac26984950c5a1c9a0a9c5430ad2155c45b802b0c9619249f6967b019e1e4431684cf16390506325864129e604a43238543069221b419281f30282054a0aec9d3046a2a444a88217151d054e325854310da15a497e86470d0a239c3338734828348ec06082c082531904323864b0c92150c304812902f2054c32b834910da15a415992fd064a555415881f304060abc0d2828104fe176447394ab0c3e01343a4943b02ae0a1c0a0899d099e126c59c89e714ae06640ae41798aa20ab4175415da5c2278a094c3490562150c159886d116e04a413f82af03fa07d409f864b0c92209c8d7808904fe191c2a18a050c5a50ecb3d83f30526105427e8c71029e14a40bc89be825319241a482b10a860acc43e812905ca0054973813f0c5a281209fc64b027d04a632583490562150c159886d025204fe1ad80c48253150c3258649140a119c1778ccb0c590486325801f056a184a087c1f30406059c68641078a72235a07ac21f042a255201dc03b1f4d03660718443020d031603786490012031477d8ef509da0364b658c7c818b031440980a281b3031477a854301b2028c07a84230b4e160c40183cb021d03d606280d901463bec77a85430c92002427683d91de2155ca2586470c825b2c00286b301ea014a087c0d513590366b3d80c481ab1924b6540c59dde3bd4062934b1d6503161ef86490011028e77a8e83287610542048efd1de6094c7594067818a019c08780a2818b019c06c85410a8a048406280d50032584a062c29308be1082051c0670ab2042c2a086a50242006418b8be505ee036409f84c1095a08c4106812901460a4c062839a80cf15040338bb0821f0ac419b92a281b3043c17882f7003203642a086a50242145c09f815d02e70a94ac0829282bb4cb400d844126f104fe18b813e821f04845f2854102d2146400c80d905c60eec0879234827f156408582b30d8e4cb206cc541002a008c00e932d1aea0acc06c82928243150428b85590cce2272033c0a704de0d240538121242a46d4aa480670eae05bc6ed86a5012e194cb768d3f109d048605386e11bb6156411e88370ca6190c087813f00220074ad7889d02421da433386b70c2504fe9968121814e20dc08fc653012d043e329801905f238fc99680978566025a07fd32d0afa006c55e40f184ee098a06fc0050ea502fe23982f6814f179415f808b800a17dc0a9405d800a1a8a029c0530032022a029c08b0356014c612800f0042314436e89b5043e331c64e865b061a1e343c3871f0f6a1fac52280df03d2079c0c98191197e029c03784c3017e017430486870d12162c25c80f10fa631d40848717005a02f205fc09901e202fa02ec05d2ae64d541f58ca31951017602e9274814f1b7405780a72651037e04580df01ae01ba06fc053184a331c0108c9d18a226d418687850ef64fd41618bd30f121cbc045800f01fe04ec0878a45235a0e2c604870702ba037a087cc250cb60c343c2877b069a4fd43c387eb248e1e343c186dd123e248c25794092522486c037858d0bde184426188051c721d6c2db8743167a2024128882081ff31444da830d0f0a1dec9fa82c30f0e1fac32d800f03ba12bc1be929081e31f2c20040df91362cf205fd399167902ce26193c281172f4c0108c51001e014c61289b5157e12a43c2877b0f1a1c7c39d818d16b6087c48f89230116331c32d936127ee0b0c05981bb0276046c17b86090d0e163405f844b0af502ce55f8053184a0084628800f136a12a43c2877b0116331c9fb82c30cb61e1c3f58b5b043e037c1838687095e182405982f081bf02bc55f8053184a0084628800f09521e143bd808b198e04849b040bf8dba31d499d810501ba037c13d80ff277102ce55f84a90f0a1dec663936104e201bc9fb87870fd6063410f833915be02cc59e8c09148a32fc24a8bfb00e60b1c184813f283e3b0a059c785248e1e3438f87890eee0ca419c8b3d181229140ae8073061e11140c2408b804231440078053184a2afc25487850ef61e3439d8b5b00de187c0c685af2cb624442578657259a063c1a5405d88fe21e459e405398fa003c0108c510dba26d410f8b3d053a20940598ca90112092c0d08a4480430174029811f021e061c1c18a1d01e2003c0108e33032a2cf2010c29500a6043c05f817318120a5419e8383143a2cf4045835b00410656b3f8c7c821f02fc19e8187023e014c1c18a1d001e043c02e8633089a16ec070837108fe48d4a1e83a700e60662087c18700a6003c15880b3070628740878b3906e102fe0298187017e2f4c0078383143a06542418bce832b) (ReplayFast.packedGroup 6 0xacc395944b0a9a0e9409789bd214e0874027807b1eba02dc7d4404f9f3a013c05bc1b514b226fc10d8175073d01ee07e80c900aa0ae404582bd167e02ec13783a5025e07fc85396452dae1514a25854d05661cac10e91c70a7a091c3a787290e161c5403d81e3044602dc7b641e381fa032405d83a5025e3d3c29481e284472cfc0ba817703c23e5c3298f7e843b3e6482c9197215a07847f840bb80aa03243d08001011603f410e8f5d20b24174384879d0e2e2e2405d421d99be0002064c2b30446552410e82b9019e032c064805500d60ecc0458557044e552c2388653205a584c1ab4227819e0ae415981a48447087415c82b3019e015403583b306f2069210ec055043a088cb6782b9056600bc1d2826b019e01ac0d288370ca64cd2111c26704d600bc03590890ca6283cafb421d819e032c15e8aad05660ae41488ad3167e2c342dd821d1c8e0da4598891b15c9087606780cb24e62ab202ac21d0002116410e802f057a00ac59f8e8d025e3a8c15982b9000203f4137808b03fe1514a2596451da23cd478e854d2dae01543958ebd03c300d429e8cd703c247dc0f19375036649cc587421d8056085e3b98ebc842b3ccc79a803f04921d3c3cd846c842740e482d901b20ba19fc2b783ac841b0e940459258818f031c633410d8c7a31a2063ca37057a03f41a480c70ca61bfcb7580392a96043451f839500f2109c10683df1e4e094c748420d9d0e5a34789410d865228dc07e8001021a3a34a178f24821b0f8c03c8d7a818f022c1a48a37021a49640638ef500f20832063c10d018e0d24ae78223146e0af432f8ac3090e1cb4a1c95db08660d4462140c786923aa411680ef2c5e016c99a8213018d04361a48ea9021a08b4b17805b11e9084e1a48ea9000a2b0c30e80c0821b0af41a480fd072a109cad28039021a249cb678a3f10f623fcb468ef2821b0af4af48a3706620432106c0fd205a3dfc0f0911e841305fc96e82dc840f26c41b2870083cf2b6c58995fd1431077e15e908d187106fe0458a64837718d404593fc834b0af451b8b1916ce30bc63585bb123103ce079862904190686b09808c82a30544b76419fab1e0a2a0cec8d10545065619f95cf064d053e5ec8a00805f00bc097c6fd0001039670e92a2813f3ccc6978f06805f0004a0b809f000200bc15a8545099d00be000802f01ca4154045905d0132416c7d4967b1eba40e40d985d50cfe413c03e86a523d10396045809920b6114482e819f207100be04c809f0002022c3ae80e5215e00bc69d91f90e9a1d2c3f491ff025e099c2d490b0825f16a479a40e58a8a0ad4436409f8002039404f812f00264b9a097c005029e06542a288b70116160432880210c8a0ea4973828b0cce01241a9921d19aa0bdc160833f2b9e04ba0cac545116e35d41df826f003614342c0889726d5053eafa8d752546022c00e806305f209bc09186350701027e0728001013e022cafa932d2546018c0a7819d032a307487e419d958e44aa0a7c5450bce053a0cac19105f200bc29a81951dc23af42b787e1033a1d3477387e9166e32da0cac19105f200bc0ca819f166e048a0cfcfa90a6a00bc82a94db182e1a2c5338f5c832b19fc29a91f904d61d2c3b790c08323417479a826b2259027e0008099013d0396a0b8001811645c48218001219a0a3c146914122de3e3c34d84028127175c9014001a282024c045800122de19d48b880992216410c1a48f15040e2fdc3a64093800245bc04982911f1d024e821808b22e21edc3a3875b01264a348b281910e9e1c5401b800122de223c0724093a086022c8b887b70e9a1fa43a78715012600dc05e83670a11064600085e722dd0396a67916c8003410c0c89141032a15bc29c80e50eb609f400091f91a6a1d2a0cec5ef28d60e5c9b34195811645c20c9c2fb05f2077a0c8d0430a720d040c9808b032a06440ce916905f248a20ced04322e23f8ca428dc8832306447c78047032a442c821819d04d6099478a94b121390676821808b22e209143a591ff0ade49948a04195832606447c794d71fc6022c8b88193068206548b492290672333a0cad0431b921d343f491fd2281064e8748343228106461388e7681cb1fb4932405785223df4813828f217a43ec072874f0e2a015a072c7b70116444a02bc03701260f34a678e2701fa443c0288057221604047774017a6561054205841901ca2a1c8cf8017032214f4123874f0a7a064c962822a83273ca446e8ea083234cac20a840b1e82013c79581b511a9005e9958419150e467c04c80e5082a102c2a48ebb1d2e3b0c04a81b50e463afc9738011002a005ca168eb903221564327960b08dd064675d83991d5a08dc02a8d9102363ac4add85e10c29039637e966d2656106474a8e7f0a7a0264741919f048e1d343f4874723ae105474980e51cfa102c7458e8d002250b474484290a7a1dc43088e810a2256ec24683ec831f2f7454b8764831b58fc332418789c247e20bcc77315a904feb0b8e16825355643b98ec680430ae415d802082430a0442a408b811604a42f28565047e179c04fd67b0525022e320812906920af400285430c8e17942b282970242192c32482bb0a1a197411f808b0bce027c3368837052604fc0578277139208d42744121999652ac0904171a81e111c6c3415d81c20c7c0b882a10f09)) (q (ReplayFast.packedGroup 6 0x24a034c5e700f601a400c905d20b629c481c407d8002020c017407b800200bc0418277000e074c013912880d3022c17c8653000200bcb1983a50bce49640d585d700fa01ec8a99057232201a48c9407d857601f40fc8ebc80fb0aec000802f0bce07e410a407b800200bc020c2d307c616c2000c0410bce000403d85e50bd201f4b3d869d0526041e00285810b9901f615d82b500f60ca4000808b0bce505c00382bd0bae2b944ab8acf15c220a457584ad273a2bbc153809f0db240e48ab815d0b7a227a03dc00100f611fc04583a500820af415a82f912ae2b8c56780e10e42275203dc08b282e010424d82f913a900060008cdf0bce416c04580010082175c82e90390cfe041a020c04100f601f2020c13100f6179c08d864924b20d2400080410fe61fd43f8879b0ea21fa43a0903920ba3af433f880f0c1a0de41e490548083179c15e85d70a46165c0208863283904c62f3807b0002337c82d411b80f6000402385e70236416c8c895630dfe0f54a2b917e823701ec00085370236074c15e8863008e175c09885230fe61fd43cd87510e82339400085c31d7904c682791832ac6502c1ea8f2528ae45e208dc07b0002011c0039059231e558ca0583d51e62515c8be407b874a04ba003c07b000e59ec00040078ee6001a083d6331079001e03d828d0bae179c82d903911661fcc3cd901b0ade0d24003407b801a107c05e85e7095e022c02085d700f641748cc8083005e20ba05ec037005a3af203dc5e7095e022c02085d7017a01ec38b87150f3a1fd43a787092d9a00bc121905a817b00342f385d703722e248ab8083005e0b1203dc5e705260ad400682ff017a023c0838341023640e4100807a8237022c2f385d701061d748fc802f0e9a20bc3c0836f22ad041e2f385d70e6e0a2c82791870ad6041a03dc00d0bce175c3a687f10f6e480c82d40078bce416c29b83a50bae3af4019880f000e01ecaa54041833a0102089d3c52a9242ba041c3a500fb0ad420f8001057a179c03e842104ea085a03ec41f00fa4a8c00f800519aa364c282407d800a18d403e83290ca60cec19c868d19aa15dc28285e7057a1cdc21081d704ea2694089407d8c6a107c00f807d265a00741c0841f003e4cb400d856700fa0974168936b0a0901f6072801e80d30924035874d0a2214ca006cf5d0ee60032021c043010500367c780691f2e04bc7a7800d02ee056a006c1611f3604bc7a7808b1f3a00bc7ae88cf0e9e1ca40a2811b1eee00343a687e90e8e475c2658f951f1e142433e8f9900fa3e4c09895ba82c304bc7a7808b1f3a00bc7ae88cf09963e543a78729028a046c7bb860702321d343bc80991efe0cd417d82f905c101a63248f5d1f3a00bc7c7853d00d23e5437e86031e9d01a67c786fd1f3a00bc7a788cf0e8e1d343f48069282e3a343bc86531efe05d40c9833480d34b9c008942d1f221db437e8f4f0a7a3ddc03485ef29c23e6c8e882fb1f3201f47c9856d063248447b6415ba82e3a32074c99b132e03a44b640d5801603542d7885081eb147413440d58e064caa005c1af01324cac54380f5001626742d0868f0bfa0bf4334400ba8620354543800b01320be2005c549150e03d4a3f8549076a2a1ca18800a82032a1c034c06901eb0ec4a1881612892026404582f5074a077407a88f902b503d6b1d944903ba058404c808b05ea0e940ad800b903651240ee81af0132162c4bb8435001603d44be8971123a25ac392836081eb07742c5844b26562f845d58a8301ea4efc36c8369258a2f6c08081c48017077453b89731ab606dc55092c510fe000c02c853d02ea002a0b0c1af0132022c17a8549009e0584450824f0b9e512a0b0d4311c41056e294802f14a504863e88796822725d43678ba2819323e4017852d15d5017e9e7805e8177008c009812080f7192482e406b8cfe041a02ac2651dad013e05d807b009e12bc02a80c905660ae40bd8001034a01ac38883e31672583c0b08a0480d70154064806b05720acc027807b017605ec0d28001057a2cfc25795cf08fe06d48bb9585041e056cb6b824f0cca5b3c1f58657093250e40898ad114b24fbc58941138dba044c2dd8a5115b612cc56c411382261dd41cf415b857a01ec59f808b05660ae42d996052bd62b6c58981e714be28641a3815a836b1cac0898b2315b62cd458983d710020c120d2c06b2b9e3aa4116962f029218741ba943915f21dfa0bdc0bb00f6022c1d2812f060102ee02a806b01920af403d8b3f009e12bc04582b30572573c07e83290ca65bacb0780bb074a07fc13785452c8a04bc85396831636512cb6b8b390a9a1cac8c990ab1f2e07847f740bb80aa01ac02784af00f60ae419486532dd6583c0008cdf2a9501ee01783a5009e12bc02a806b01920af46ed82b30572573c75480fd016e06fc05d95f52d9e187499692a3045a006c0bd807b04d636547ae82991b5e30a20bdc02f074a01ac67c9334817700bc1d2804f095e015403582b305720ca432996eb00f60f8c41b96cf2bed01ee0bd807b0b762d7c4148b6a80f701ec05d8113186d05ee15e95fb03bd02ee03d8a17186e05ec9e6407babc60e7a027c05500d6032415982b9057a013c03d80b781321504267407b805e0e9421281a500f228da027c0fd00aa01ac06482b901160af459f80bb03fe09bc2a296452dae) (q (ReplayFast.packedGroup 6 0x59147058875087601e477f80a3193e596c23e407180ce00ac03780cf2b9e0ae4046804d057a01c4137943880cf00ac03780cf2b9e0ae4046804d057a024c0388345287221f42ac86a700cd01c605c80a080cf01bcae683eb057200ac046804d0126033cae7804f057a022c2b48071167e0284b0e84472872045c1fa8b1314be2d0c0338205168d01c603780cf00560af415c808d0ad2022c02680930566573c11980b90c6a50e403d8067265a20dc00d864f00e102e60278775088e06f2049c06f057a240c43e80b90d4e024a05cc08d00560af40278903009a03f428a85570aa602e443a843b00f2232c777409380de033c21284af05720234049847f009e013406080c310f60f841ed96cf220d030e01588a71ddd0306067801306ed024e027800907be024a05cc2bd10fa594470540ab819e004a047c63501161952046c08d019e319a03ac02500e902360098bb0810f21b40458066809b0134116802b05660164216404d809a016415e800f009e021c21e8b1c810f00acb178b32809b013402cc0cf00dd0136015804d045a50ec37e870301160ae417c82090939013601595cf2872013415c8af8809b0af401596eb045a23cc00b8ddb01de023c1398ea900b2573c002804d110e04e401c8ccd01d658bc3ca86430dd600dc67488ff0a760ebc037879d1c224d3438b88b50d9202e202cc06f0026167202ac67f093900de04580371dfe01547634037a11e04fa00bc08b0921000e75a84a31e0e151405580031e1a02642f380691dda004cae7886d00b2022ca1c801705725bac0b88b908007022c78780371e0e02ac2a292eb01163c3c0018dc9011a1d3a01bc0ab1d0a3c1c29c80370dfa000c6e4874f0f76021c2f140aba8923c34024854501163c3c3cf8539082e10347858f050cfa478c3fa87511b921bf4001408d80063a141298f05010e07dc785408791ba3a1203ec219142d01ae4038c7c8047304415b401380fa004c0118099052600ac15982b92b9e3aa436880050b02118c2a280871b2657340354087800a026414987990b02118c2a286510c8a194c325808700560accae78ea90da2013c1428347011a043401585450072026437f954b0a4a1d343a587e923fe00ac2a2954b01321bfc3258a3700f215143b981290b523c02046c2bd00e34a2403840878f320264149802b05660ae4ae78ea90da2013c15e80050c961914328858108c61514046842102aa0fac6c980ab1626297c1a38071168e0fd41028b428047147c03e80990526004c15980870516008c325802b2b9e3aa4368958f2c6a0bda043c5530aae5b5c3258099009e0a1432983a92dd60d4c1ca82f70dfa2af203ec013057200acae78ea90da20af4002807d0a2a147c04585590aae154c17c8e4d2dae04ec57a8341010e0a3c1e58c89253a0d7c01c927508fe03047108b9f081e2be402782bd01862cfc4f08afb030636a458540c3805603f473988ff11d236642ba821120550306b6b804f00560af407e83c2810f004c045807d0a2a147c002802b2b9e15647268af50aae03b417882f905260a14475804b010d028615e8b3f009e00ac502843d088e2bdcb17877480fb0af4b0182930056001403e80c100260acc15c95cf1d521b44027808b05f22bd41a38ab32766118c2a2808f010e38fc2899289011a13646a793ad153e2b0c43d8efa812700ac0048a2d1ddd021e01582b305262acc75493b3011e001406095cf0da2021a047c02b057a58bc0c696ea810f0d1c14982b900560af40478087149e4a2423f84d91a9e2b0c6c68ca4811f013c01582bd2dae19940b6818480fb00ac15995cf1d521b44130801100f90236027802b057a0daa041caa705f101f604596128027148401580131d52256429395cf0da20af430c82f92c060acc0cf82928027004c0158ea912b21464293852105660ae4ae786d101fa001404c829308d2364c145822d0956108c047891706aa391c7c5903d0fce4572009c52100560acc2938ea912b2004c04c82930516573c234822d1b2614643688005122e1864ac782f72af621da009c521057a004cb018292802700ac1598ea912b2149cae786d10516004c01195c30bfa584a03dc6350abe53cc01596cf021e50e2035ce47018d01a62f380d4807f05dc001403384424e6c91b40258bd608bc4494007872a000620f807d00020094034808c80030a3415a8001005e0e942f38033000e044c9a54007800200bc14680330be61d2c8ff83a50bae148c003803f1a764d2c33688f4800f0ad40458001000e465c0c8918910be0efc0508411117e143201fc001010600ba019c08b000200bcb1980250bce0af42eb905d20b640e475e82130cfe029c4bf40258576000401785e7011601a415e85d700f634ec03e828d004a3af40198213014e01dc399402580fa0a34000807b1a76179c857808b005e175c01f802510be15bc035407b856a4cb4034808b0ab2097c71f961080d3022c2f3807d01a2030c06b8001005e001c15e85d700d217cc3a591ff00f6465c8cc81cb03a2148c8c488bf0bfe00040c8885f0a36143203dc001005e01ec03e80690be61d3c39480d70356001c15e811b0126000c8aa8143269601e42278f068237000401785e700f601f403485f30e9e1ca406b81ab000e0af48ca8ff302864d2c03c844f1e65024e000802f00d2020e2f9874b23fe) (ReplayFast.packedGroup 6 0x179c01e407d843e01f2067c0010199031632580c4816b0d247a140ad8bce37c2052c55903690116022889880d703b41fd404984820572018c0490f59002e2f385412ca202d42a080990bce02f40a7808b05f25af400580310b420514436955506920a3c05280d3019e02b468b96e32dca00840fd86c107ea0d7c035819111e9034e00580990a82179c4369555017a02d40458021029e0be4b5e834908fe02942c595f50efe0454007856125f235fa05ac00b0062179c05a816f051e16842d6808b015a200c09640b5801600c41c6969f08f618dc07740ad910a0552052c031029e0a4405a834901a6026400585a10b5a051414785e7011621b417c8155108e0294056840f235a04ca056c03100160a3c148814f0b4216b40a280b50692034c04c808b05f205542f3886d108e029405681339006345a052c15108f2103c056400b829e002c2f381528017179c00580cc80d701ac269823502c9002e04c808b0a82002cb5e82f88017179c2a0886d017a0a3c0458133014a0d2400580310132063c20d84d301a605840aa887d05b20b7a0c7d40d006102962f3800b292659cc052854110da1d8a099d3cf242a04ca069c0d303d9002e01885af0522063c2f381bf00164eac06741bf869200c42d785ad0bce02642678b39037e02d4245862d1bf106fe59c81990916463a0c7c0310982103c20a84c3031e16b40df85e70b0506fe1a480310b5a0a3c2f38099019e133c59c80ff05620ba452b88f514c5063e018840f2679055604c82f1029f00c42f38021010216b443680cd02670a3c07d404f8896111c02740818102179c0d2817b001d040604c80b7869257d2040c081016e02642488bb113ee031c5e380e7179d02de324800881030d742f38349001211fc04c858b010100260048133020215042f3886d0692022c04c8a4f051e376c0e580cd02aa0abc101862d016e0d5c6c741338116179c04c863127f902f62d7803080130a3c00485e7013221f4045927502650026004809903750026148808b069200c42f38099051e16b42d7886d287255540fd81f304061ae45279275078e117421b835f02ea033c006818f017a00240a789f9266e070a004c5e70132002482b91931e5e42ac8bd9153037e14f4853854f0cf627b20e6cab7019d071622692a509ed00c62f381c5013200c20e2c1c5038f179c583839d09be15e433241c58bce37b404580990b3e16ac37081bc822f0964051405fa36a017a08ac6fd025e1dcc1bc410b82ea111c9b7831d038a045450e40ff80420332078c74500e100f6329803c813728d45938073014100f61a486fd003e190c01e80ff008e15640e681c701e217e404d8697064503fe71f82ca807b159c327864306921bf400f8559007a108435980d50216199415a80fe821734dc2e48605063655e46d38260807b00f437e85670c9e190c1a4801f0ab2192426285e50ab2045c08580f10ba100f637e842500dd00ee15680cc804700f4270803a8027004c0114069802601a20efc0130e0903d600980f481d3004c07440c980260322090c01312ed03ce00981208017004c0054005800a03ca06cc01301b1063e009818e83a3004c34a41cb800a1712029c01300a50476009811c838b004c62c4031802600c20e1c0130e2506fe00986cc837b001410541b980262ad20dbc013071100a60028028836b001418a41af80260f020d3c0130dad069600981c28347004c1ad41578026055a0d0c0051a51067e00985a2833b004c1664195802617c20c9c0130b3106460098256831b00141fc4185802609e2096c0050259021600980848307004c0d3417b802637420bbc01318c105d6009850082e3004c641416d802613d2056c005015905860028c2282bb0014190415b8026261a0aac01311f10516002862a824b004c092414380261cca09fc013034504e600989688263004c310411b802609d208bc0050825044e00986f68223001444b410f800a231a086c00519a903f6002866e81df001435340ed800a1972075c0050bb9035600285cc81a3004ca8140cf80262672066c0130581032e0098940818f004c4bc40c38026256a060c013130502e600989888157004c4cc40a380262612050c013133d024e0098962811b004c4dc407b8026262a038c013132101b6009894c80b3004c49d404f8026263a026c013132500ae4c6801380f6013c02c80130032033402682b900560af4328864504de591437e80ab1bb608e43b58c1f1252065202cc02b0026348407594ed019a013404c8058809f004c112804f0056032c250405980da15fc210401380b201c403d801315d601c415e8b3f009e111c0464071812600ac027808d014220dc03883e507c25b3c5ce407180e20234050802b106e5b3c027802b1726013404c86ff2a9603f405183df1a363a1a051c773173901c6050807b014601bc026807100f6026494440a3811a00ac41b804d2b9e026402796d5072a24ccb7640a18056023415e887d05720014038807b009e04442a28e0b02da2d8a038c6e100e20ae4159804d0132004c19f80a10c9656bc48486230cc60b6c14940a18056013415c8013067e18d4ae782bd010e0c9a038c04d013201c2049c653009901ee3cc804c80e3192c1a34067808e0682026c067057a07fc0388067005601bc067808d009a013c15e80fd07961514481887d0116)))) (q (q (ReplayFast.packedGroup 6 0x86c1c787890e5e1d9c9ed4087a6260052000c001010d01a600080688077000401d40ef8002045a076c0010399004e000801281d3000407a40e580020482007c001001d014e000805281c7000459f40df800203c206ac0010371034e00081b6819b00040d340c980020692062c0010339030e0008184817f00040ad40a7800221b2052c0010249028600086fa8137000443e408f8002376a042c001032d01fe0008a9080eb00045b2407180022f2a035c0011891017e000807080bb000454e4055800227fa028c001141500f60008c5a806300045f0401f8002288a00dc00118c5005600080cc8023000407f40078692074402d40018576179400a8011000e179c00f8001052615942b383a901da1ba403780070bce041ca498e430d39000600d8001002206ba00fc01b000206bc00d80010262107c2f3808f1daa00dc045809d0aaa01540794015802a004406f86430cca03f4018801b0ca6001c20f801f000204c42b396bd0aca03b432186490dd20c0c02889290ad61acc05040318ace00c415a9469265900c62b285670cca03b432180fd0ca6037c0188929056a0392018c6430dd201bc00385e70281005600386e900de179c30080d5002a00c4321814080630054374860101aa001c20f806f0bce00f4018801e807b1ba430080d500de001c2f3808f006319140a0401580621ba430080d50ace159403786650b0a4b9c00a806a806300c4374808b0f9e1ba4018808b0caa18d42b396bd0079014617981ae807b006c17c8eaf00e900c62b386e90c0200c42b286450ca60ea4076956908b500c62b3856500221ba428996d5003a18cc11c80ed0c4a158cb6a841f0aca5bbc285837e80231ba42e385650ace00f41d480ed00a2026c02f803d00a2194c32285650b8e004438784cc802301bc2b285670b8e0ea4076805d0ca6043404584090dd2006c00386fd25ce00442ad96ed034626ec24a803080bf00f408680070bce18ba028c06f0bce001c210803d021a1cdc042403d800e01bc20f85670aca171c2f3805101be19940c680ed007a108400f83f700fe017c4948671024500f637485650ace171c028866501da026c01e40518dd201bc04585670f9e06f41fb81d6807b1ba403792e7002a15942b385c70cca03b40c686430bce00f406f808b083e000400d848b2dc619c4028812306660fdc49440518c760bcc75781d100a1006e03780070bce006c2e3856501f20fdc0888e2c81371a4c973404586d2000a00dc01b01360112050c0070bce175c01b8ed50a6a165471d87f30fe21c543f4948920a23d7c6c58ebe8137194c2f3803d0c920be2022c01b0ca60aec037834900024e7438181d1174e014400181db02c5006e00d80110346011200dc0a10692026c000801b2daa4b9c658404580de0d2404d80071d220284b5c84bb0dde006c2f2808b194e1af402292e6814301bc92d939d0e06028458e409b814a026c58e40a5813601bc23f925b273a1c0c050c01b145630cc711833118f228ac6198aa3015631bc0af930106e606b204dc06f00020f641f2847f2d7212ec1a486ef000e006cb6a87bf07ba179404592e70d7a0fbc78f401b80de1bbc8f281f32d7212ec00385e708ea079428996750022006c973890080b3030c03c8058810b1414003c41f014a194c05f8007056a5524b3d8836800f0ad415d80a5065202fc125857d0136000405780a1000e04c40cf817501ae1b64042811d03be22bc3c6861d06d21cec0c580e927d6172a050c0bf014a0a342f492a30622029c8f2928b03e20d64069409b8002029c05780f318ee02845b6925b01c6026c61d8255020502fe15d80a5021a029432285650ace031400080a70bca143405f833f019215fc077828323d503be0009661035d032607689291b7e0c9c0fd81f304061ae421b81ae817f029406285e50dd2000405380bf01aa1a74013819101f502fe052864b0672031432280010a4e15fc07783950192075c01380be81df029406286450afe59ec2b285670a1a03b405385e72dd21072069c23501f5031605286ef2516029c08680bd951a03ea052c0c50c92034c32185e5017a0be407e85670dd20ad405240c5811e02f6b3d801e811f1ba415a808f2545025e71b8a151c8d01ae0358460810f0334152808381ae0a4a034d5130199016e77a805180b6014445386fd1ddd016e4538eef018a59ec00188a71dde01a477e805b0d4a3bec09d81dd05f2237a02dc8a71dde299c7598e83114e3bbc0348efd04a607dc779403980da2a6c2248a928033022c00c82bf0042025c06640198106026405e833d15be022c48486a51236006433086630ca603540c295af010e02ec370832906721be40b4805b051a03bc01c91b30cea08ec21b84c70aae0474262860f026a068c0948179107e552c3058eb681f7068c00140ef957a0326723811b0005016e25780fb055e07f40fa805b23ca20dcab481cd2c1e0094afb4083817a022c06480190105032605e808b01320ce4484891b0cc2248497340bd811602f448486610cc6047c06a92750042021c066833f01de006408e83490d4a199cad781690dc2032409981d50c4603dc09b812c8267021c1a4832716ae05ac096cca71761032619484af074a032208fc12d0042047c066412d811602f4ad780de823f022c08f40ef811602f435284c700dd01ae2f3806a81a7) (ReplayFast.packedGroup 6 0x8400a808b0136002426980690016001c02a8af5025605cc4d540098c9e022c01080150ca60014005800703a603ac2e8848b02de006a002c653005a008400a93cf09f213ec00380490072281431a800904b60012004c0350c120124010803909f200f40168015279e563c0338009165100e602180388013003c047890102f60022024c4f9007a00d4304802d004200549e7804311ea023c024958f009612ec203804d00ce1082026c0c90011012e0168021002a4f3c2448019012e135a024c02d004200549e780430992031408a403d800e012c684944f2622577201ac02d008600d437e808b015100d60168021002a4f3c02180350073068c02d40358042005427c84fb000e281431a825b000a563c191804700962ca425d8a29084216b42d0828f014e0122002c14b029a132425f81d3034200141ff8281021d00b6244942b1c7e019403082290d8e23ca015c07700f2032a00fc27f00fd006e544829305f20154154827f039e1b1200bc00f01a211fc275800b004a0d240d180192a02005c257806f0036016c056833f2786000c17680b48037035c1948e0d15f212944519554802f1134006882926120ca47068af906ca55c4581833114250036006809f1aca30ca006c01918aa005c627807b0036027c0428059001a2b2c00b8a1f09e61f7438e8b11003e017401683eb005653a454a402d8cb21df40f49399138d00ae56584f300ba49dc21a8a68803f027c0428059001a2b2c00b8a1f09e61f5c3e2931d073201ec00d87dd0e3a1f6c3978b11001e28744778073273246fc0f58181036600d4217401b813e021402c800d1596005c50f84f30fae1f140cf80390036113402680c70055006e02c819f001a00e404f80851596005c50f84f30fae1f1400d80c700790036037801f00b2013c0d58017013e2c4400680a102e213dc03b87db0fba07143d2871d0fee03741f480630b36176a006c01f00b2013c0d58017013e021458884ef0fb61f743d2871d0fee003401e8c5d005600b403b8063038a0fa406e83fc801b027c0b68059009e007c0d5805f01ae0164027800c80c701dc082405f813e021427787dd0e3a1f6c3d28b1100c6017c00d80770cb248dc084806b01b607a4070877d00ea0fac2e9843907720f9a031c09f010a2c4403d95eb0b6a16e427787dd0fee07bc3ed87a500ee07141f481e901ba1df49b6815928d9007e02c804f0356005c04f808500162c44051807d19020e1461a865900de035c00f402d8b1e176a00fc02f001a08345dc8091012a1df200bc09f00b2005c0438014802f005400b8b1100e6027c00f808500b20364066401f802a018c0168017013e2c440368073138e289400f8a1b096e53a2036c059033e027c02f806d027202e42dc9478805b005c04f8059162200b4043c17500be01bc98980be805b06ac016848d010a01cc00f8087019b018c50d4087844216e42158e6b0a5634aa00bc09f010a0334a5a8015002e018c0354017813e021c0668015019e0214a5a822109ee07143ed81eb0e5e01bc26193131436005c0c040cf810a52d40318a94819b005402f809f00b201bc9898175017f067c98280b8810f01bc04f8087009a129c3ee87f700be016400a9313033e02e42dc87c8810f016404f80cd033e021c05f40cd813e033c042806f296a4c4c622409f80b2014a014c16702d600a43a4404f81de013c06f4059813e2c4402c80a300e6285a02ccb1100ee016204fc09f186601bc06683a501e2005416a8425051a0ba49e7807b143a31340738c4481e301bc2d6809f0dd60054147850303ea026c26f80a7055d027e619806f001e027c2078009087a112c07980b8813f022c1a48c33001e006403d8c550896027a072cd1f002903366198b11005e003c225807a818f4c741f580f2815b0ce4003407191460052031d31300dd01561788006808b0bdc003403385f2001a018ca8b0452066c41393c90f2609fc16b86c10062138c15780632aa200a40568292806303dc0148a88800f03fc5748bbd018e087c1c180330032001c19886eb00aa1b7401880f5277e4c4450089fb019e27049c782048063015406389f1104a27d2003c033000e00c49df81d1001e031c10f8383003203d436e839f019e22bc2d9809b011e0ea412580890ce500c60638383006603940668077069200c436e890729ea01144fa966b08fe03c2018c0c7003200c45798070808b031c03b80190dba241ca7a8bcd008a29ea019c0c700220ac45d3800f020203d45e98ae90032384c4fb8073006603f45e34101801e2f4c93687e30f1e0ac45d3890726120064005817f02020e82058c08b24e900d62c6858f24da1f643f587390fae1f143d88c4729ca1964ae5931d006a04f40589291291217b440291d70f721d0c3798cff08aa0ef4a78410186524f5413f8eaf0d7e0a7c12d8029052503fe0108ba681fb2ef4989830a81f30d2402d40f5818e112c5d8408184fe005200bc13b27850026045828f002e026493a80170012026417882f90256002c2a08a4f02921bac0dd850f03e20fc431d40178102005c04c800b24fe19242a080a705f2040437e8019038e5aec67281151c462fa2040c0170132002c93f8081279e033a00bc00b013219242ab8019002e1bac0a781c7079e4c440ec40b58d061a0405a40f3886a0052046c08d001e3154a2a8cac81e3)) (q (ReplayFast.packedGroup 5 0x16002954a80870aa4008403f8502004201ec005204900d60029032806700141364031800a3b1a017c0051d8900b60028ebc803b001482b4009800a002481d400f805e2adc1ca4005800a0264019400580de0014016803101ae0a3405780050652001c00c833d02ae0034b3d801d001e4d2c64095df0f1a1cec32582f7027600f41b48193006900f61a48003228e064c35d8188803b59ec1a4801d0006192c3b98035800a0d247728f191dba205c78d4031806200ce002802c80630a4c00c8007018609fc15482810036026c1d480231151007e00f81130d6a274a011d313157900760158012800b006c0024009807e000a002c0070026001419e800d06520024125800f02ee068c36e88ae801300640458005002602641a480092696320401e8ba50cfe012a004c0130136001419e800d0c8a006401883490116026453282e7030e1d3c39487470eb600240118329002200ac001801d068209fc0448293015e00cc0d8800f028603240e44033852a0d2407690af2d8a3b8200ec2e508e6046400e8a8d285606ac0a381a880630ce400240098ca600160048011000a0ac404582f9013a293c05882df27aa00d471f921080130b44009801106920014158800d01160be400c8a4f0c6a06ec12d800b00a60ac40958033001214fa002c0430026022c17c80050042026c00c82df0062281464084052696015a018c01104fe006400683490056000c02d89b106620cac1b480cb00a2270c2258031016e127c026404385a2004c00883490042003400c804300a7014c135802b027e2eca029c00309b6016a021c63504b6193c04582f9000a16440e0804305260ab4144404f801e042c029404b86923c6413390a2807b0d244324017830604ba009c021002e1bac009931100dd005601880108027297400c801700de2d0400a800d00264efc21a83eb040a2cea00bc01913c2005c029800d007a0cb40038093001a038c0cc930914ae00a40248aff267e2952024c2d1053207ec1ac403d801a086c07195df0f1a1f7c01e8092802f2cac00580190092005c58280d700520a4a00bc0171656029406b804b01020136005829280970064024800d1656035c00583a30652081c00380830c6a004412d82a505020684229404981c601240938b3c809301245d689e1163a121c029404993c201240be83490005012600695db00a500a613f8010801300a418d80090341010e15282f9000a070201ec19924d900e611484c92cf2135201ac01514ea0392019c3b7114500b604580548037022c01085450036001cb3d833901360264149801504fe24848ea401b8dfa00ca004c0bb0029001600286530032) (q (ReplayFast.packedGroup 4 0x1c07c803d06ca0da40c98015142201cc06040078006001a000c01900063204006801306920014005800701f200d401e867f06d2046c01b80010325001e0068dd90025000e0048013001a001401580f906620d240018019001e0054103863500a201340038a36801f003400983310032274c01480492c590026009800d000a00ac07c8331069203a401640058132004c01081f90136194c00d80190012004400780270526010c01f8029075222a40028023002e060c0ca880a8023194c0d8800f815a026c00491b1003200840fc800f051a011c71f80fb0eaa2a32007c0090276026400c8013004207e40068293005203ec06a801e80130264056801b01162994009802103f2194c00880090356009414680d700a6003c01680410039009600480110132022c0228653015a006432886450042026c1948293008600a436484730166319c012804e8023194c0d880098132022c0228653003200840fc8329005e02f402580d3011a068c0088008805f026400d8653002600840fc86510c8a0034194824b00e2029c01d924f006602bc5f2921d106e1d644e48e2301561e2c9804011805e19fc018400f801e004200fc01f0021008e0118010800f00e400340498092001a00ac015000d014e076801080a3096c008404d8b22001a025c0890021) (ReplayFast.packedGroup 0 0x8400c8013000a00340018c810002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32431 : (runProg 6 (evenMask 217) (s32431,get4 s32431 0) p32431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h42 h76 h82 h84 h86 h88 h94 h100 h104 h106 h116 h124
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32431 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3831,(R Z7175 u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z750 79),(R (R Z4978 u26 26) u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1919,Z5628,Z1919,Z1919⟩,⟨(R u113 Z2953 113),Z6490,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z165,(R Z4150 u100 100),Z7330,Z165⟩,⟨(R u86 Z1052 86),(R Z5111 u26 26),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2247,(R (R (R Z5773 u42 42) u100 100) u106 106),Z2247,Z2247⟩,⟨Z3196,Z6718,Z3196,Z3196⟩⟩,⟨⟨Z366,(R (R (R Z4564 u42 42) u100 100) u106 106),(R Z7639 u94 94),Z366⟩,⟨Z1349,(R Z5247 u84 84),Z1349,Z1349⟩,⟨Z2503,Z6012,Z2503,Z2503⟩,⟨Z3326,(R Z6829 u94 94),Z3326,Z3326⟩⟩,⟨⟨Z587,Z4838,(R Z7781 u104 104),Z587⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5491 u42 42) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2739 113),(R Z6226 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3602,Z6977,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3880,(R (R Z7216 u82 82) u94 94),(R u65 Z27 65)⟩,⟨(R u15 Z767 15),(R Z5008 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1973 u104 104),(R (R (R Z5673 u38 38) u42 42) u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u124 Z3006 124),Z6550,(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4234 u84 84),Z7358,(R u65 Z227 65)⟩,⟨(R Z1153 u24 24),(R Z5149 u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2339,(R Z5810 u38 38),Z2339,Z2339⟩,⟨(R Z3226 u94 94),Z6740,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4658 u42 42) u106 106),Z7662,(R u1 Z423 1)⟩,⟨Z1389,(R (R Z5272 u84 84) u100 100),Z1389,Z1389⟩,⟨(R u113 Z2531 113),Z6064,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3399,Z6851,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z657 79),(R Z4868 u38 38),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5532 u26 26) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u86 Z2789 86),Z6270,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3644,(R Z7037 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3994 u26 26),(R Z7248 u82 82),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5036 u42 42) u76 76) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2038,(R Z5721 u38 38),Z2038,Z2038⟩,⟨(R u124 (R u116 Z3099 116) 124),(R Z6602 u104 104),(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩⟩,⟨⟨(R u86 Z276 86),Z4422,(R Z7427 u104 104),(R u86 Z276 86)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5175 u42 42) u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2382,(R (R Z5844 u42 42) u106 106),Z2382,Z2382⟩,⟨(R u127 Z3254 127),(R Z6759 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z480 u26 26),(R (R (R Z4744 u42 42) u76 76) u106 106),(R (R Z7690 u94 94) u104 104),(R Z480 u26 26)⟩,⟨Z1447,(R (R (R Z5297 u42 42) u84 84) u106 106),Z1447,Z1447⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6124,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3463,Z6880,Z3463,Z3463⟩⟩,⟨⟨Z695,(R (R Z4907 u26 26) u76 76),Z695,Z695⟩,⟨Z1788,(R (R Z5555 u26 26) u38 38),Z1788,Z1788⟩,⟨(R u63 Z2826 63),Z6332,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3706,Z7108,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4078 u76 76),(R Z7292 u82 82),(R u65 Z127 65)⟩,⟨(R Z966 u84 84),(R Z5070 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2134 u106 106),Z5749,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3151 127),Z6656,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4494,Z7577,(R u15 Z308 15)⟩,⟨Z1285,(R (R Z5224 u26 26) u84 84),Z1285,Z1285⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5968,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z6786 u104 104),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4776 u84 84),Z7736,(R u15 Z524 15)⟩,⟨Z1499,(R (R Z5457 u42 42) u106 106),Z1499,Z1499⟩,⟨(R u113 Z2635 113),(R Z6188 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3524,Z6917,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R (R Z4930 u42 42) u76 76) u84 84) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1831,(R Z5585 u26 26),Z1831,Z1831⟩,⟨(R (R Z2885 u24 24) u52 52),Z6446,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩,⟨Z3763,Z7128,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3847,(R Z7180 u82 82),(R u1 Z8 1)⟩,⟨(R u79 Z754 79),(R Z4987 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1955,(R (R Z5634 u42 42) u106 106),Z1955,Z1955⟩,⟨Z2965,(R (R Z6506 u94 94) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4170,(R Z7336 u104 104),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u86 Z1059 86),Z5116,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u124 Z2274 124),(R Z5785 u100 100),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3200,Z6722,Z3200,Z3200⟩⟩,⟨⟨(R Z378 u24 24),(R Z4590 u38 38),Z7644,(R Z378 u24 24)⟩,⟨Z1357,(R Z5257 u84 84),Z1357,Z1357⟩,⟨(R u49 Z2511 49),Z6026,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3355,(R Z6834 u94 94),Z3355,Z3355⟩⟩,⟨⟨Z591,Z4851,(R Z7802 u104 104),Z591⟩,⟨(R Z1628 u24 24),(R (R Z5511 u26 26) u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2750,Z6234,Z2750,Z2750⟩,⟨Z3616,(R Z6987 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R Z7229 u82 82),(R u65 Z34 65)⟩,⟨(R u79 Z788 79),(R (R Z5013 u76 76) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1978,(R (R Z5692 u42 42) u106 106),Z1978,Z1978⟩,⟨(R u63 Z3031 63),Z6562,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4332 u100 100),Z7375,(R u65 Z238 65)⟩,⟨(R u88 Z1159 88),(R Z5154 u100 100),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2344,(R (R Z5819 u42 42) u106 106),Z2344,Z2344⟩,⟨(R u63 Z3232 63),Z6746,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4678,(R Z7669 u104 104),(R u65 Z437 65)⟩,⟨Z1394,(R (R Z5277 u38 38) u84 84),Z1394,Z1394⟩,⟨(R u113 Z2535 113),Z6078,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3418,Z6859,Z3418,Z3418⟩⟩,⟨⟨Z669,(R (R Z4876 u42 42) u106 106),Z669,Z669⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5538 u26 26),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2796,Z6280,Z2796,Z2796⟩,⟨Z3661,(R (R Z7046 u82 82) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4012 u100 100),(R Z7256 u82 82),(R u65 Z68 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R (R Z5041 u42 42) u76 76) u106 106),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2048,Z5729,Z2048,Z2048⟩,⟨(R u124 (R u116 Z3111 116) 124),Z6616,(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4444 u42 42) u106 106),(R Z7443 u94 94),(R u86 Z285 86)⟩,⟨(R Z1256 u26 26),Z5187,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2389,(R (R Z5851 u42 42) u106 106),Z2389,Z2389⟩,⟨(R u127 Z3258 127),Z6764,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4754 u26 26),(R Z7696 u94 94),(R (R Z485 u26 26) u42 42)⟩,⟨Z1467,(R Z5419 u26 26),Z1467,Z1467⟩,⟨(R u113 Z2573 113),(R Z6144 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3489,Z6889,Z3489,Z3489⟩⟩,⟨⟨Z704,(R (R Z4911 u76 76) u100 100),Z704,Z704⟩,⟨(R Z1812 u100 100),(R Z5562 u26 26),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2841 127),Z6402,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3737,Z7113,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z139,(R Z4098 u76 76),Z7297,Z139⟩,⟨Z978,Z5091,Z978,Z978⟩,⟨Z2205,(R (R Z5757 u38 38) u100 100),Z2205,Z2205⟩,⟨(R u127 Z3162 127),Z6672,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4514 u100 100),(R Z7590 u104 104),(R u15 Z320 15)⟩,⟨Z1318,(R (R (R (R Z5228 u26 26) u42 42) u84 84) u106 106),Z1318,Z1318⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5984,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 (R u124 Z3295 124) 127),Z6812,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4783 u84 84),(R Z7748 u104 104),(R u79 Z551 79)⟩,⟨Z1516,(R (R (R Z5466 u42 42) u100 100) u106 106),Z1516,Z1516⟩,⟨(R u116 (R (R Z2696 u84 84) u100 100) 116),(R Z6196 u82 82),(R u116 (R (R Z2696 u84 84) u100 100) 116),(R u116 (R (R Z2696 u84 84) u100 100) 116)⟩,⟨Z3542,Z6922,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4959 u42 42) u76 76) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1844 u52 52),(R Z5599 u38 38),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 (R u88 Z2903 88) 116),Z6456,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩,⟨Z3774,Z7140,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R Z7186 u82 82),(R u65 Z19 65)⟩,⟨(R u15 Z759 15),(R (R Z4992 u76 76) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1959,(R Z5653 u100 100),Z1959,Z1959⟩,⟨(R (R (R Z2989 u26 26) u42 42) u60 60),(R Z6532 u94 94),(R (R (R Z2989 u26 26) u42 42) u60 60),(R (R (R Z2989 u26 26) u42 42) u60 60)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4198 u26 26) u84 84),(R Z7343 u94 94),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5135,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2318,(R Z5793 u38 38),Z2318,Z2318⟩,⟨Z3209,Z6726,Z3209,Z3209⟩⟩,⟨⟨(R u88 Z391 88),(R Z4602 u38 38),Z7650,(R u88 Z391 88)⟩,⟨Z1369,(R (R (R Z5261 u42 42) u84 84) u106 106),Z1369,Z1369⟩,⟨(R u49 Z2518 49),(R Z6036 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3375,Z6839,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z632 15),Z4856,(R Z7825 u104 104),(R u15 Z632 15)⟩,⟨(R u88 Z1649 88),(R Z5518 u26 26),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2774 u38 38),(R Z6250 u94 94),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3620,(R Z7002 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3931,(R Z7233 u82 82),(R u1 Z38 1)⟩,⟨(R Z810 u76 76),(R (R Z5017 u76 76) u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z2024 u104 104),(R Z5709 u100 100),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6570,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z249,(R Z4374 u26 26),(R Z7382 u104 104),Z249⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5161 u38 38),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2351,Z5832,Z2351,Z2351⟩,⟨(R u63 Z3241 63),(R Z6751 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4712,Z7677,(R u65 Z447 65)⟩,⟨Z1411,(R (R Z5284 u38 38) u84 84),Z1411,Z1411⟩,⟨(R u113 Z2540 113),Z6088,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3436,(R Z6865 u104 104),Z3436,Z3436⟩⟩,⟨⟨Z685,Z4882,Z685,Z685⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R (R (R Z5544 u26 26) u42 42) u100 100) u106 106),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2800,Z6300,Z2800,Z2800⟩,⟨Z3680,Z7066,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4040,(R Z7266 u82 82),(R u1 Z91 1)⟩,⟨Z924,(R Z5058 u84 84),Z924,Z924⟩,⟨Z2083,(R (R Z5734 u42 42) u106 106),Z2083,Z2083⟩,⟨(R u124 (R u116 Z3115 116) 124),(R Z6634 u104 104),(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩⟩,⟨⟨(R u86 Z290 86),Z4460,(R Z7461 u104 104),(R u86 Z290 86)⟩,⟨Z1262,(R Z5211 u84 84),Z1262,Z1262⟩,⟨(R Z2396 u106 106),Z5915,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3263 127),(R Z6772 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4761 u42 42) u106 106),(R (R Z7712 u94 94) u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨Z1490,(R Z5423 u26 26),Z1490,Z1490⟩,⟨(R Z2619 u52 52),Z6162,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3496,Z6896,Z3496,Z3496⟩⟩,⟨⟨Z712,(R Z4918 u76 76),Z712,Z712⟩,⟨Z1817,(R (R (R Z5567 u26 26) u42 42) u106 106),Z1817,Z1817⟩,⟨(R u127 Z2850 127),Z6412,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3745,(R Z7118 u94 94),Z3745,Z3745⟩⟩⟩,⟨⟨⟨Z153,(R Z4110 u76 76),Z7303,Z153⟩,⟨Z1023,(R Z5102 u26 26),Z1023,Z1023⟩,⟨Z2224,(R Z5762 u100 100),Z2224,Z2224⟩,⟨(R u127 Z3166 127),Z6686,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4526 u42 42) u106 106),(R Z7617 u104 104),(R u79 Z335 79)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5235 u84 84),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2476,Z5996,Z2476,Z2476⟩,⟨(R u127 Z3300 127),Z6820,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4815 u26 26),(R Z7753 u104 104),(R Z562 u76 76)⟩,⟨Z1553,(R (R (R Z5474 u38 38) u42 42) u106 106),Z1553,Z1553⟩,⟨(R u49 Z2713 49),(R Z6204 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3559,Z6931,Z3559,Z3559⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4969 u26 26) u76 76) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1894 u38 38),Z5607,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2927 49),Z6464,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3814,(R Z7154 u104 104),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R Z7194 u82 82),(R u65 Z23 65)⟩,⟨(R u15 Z763 15),(R (R Z5003 u38 38) u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1969,Z5659,Z1969,Z1969⟩,⟨(R u124 Z2995 124),(R Z6542 u104 104),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4218 u38 38) u84 84),(R Z7349 u94 94),(R u1 Z213 1)⟩,⟨Z1142,Z5143,Z1142,Z1142⟩,⟨Z2329,(R (R (R Z5799 u38 38) u42 42) u106 106),Z2329,Z2329⟩,⟨Z3217,Z6736,Z3217,Z3217⟩⟩,⟨⟨Z406,Z4640,Z7656,Z406⟩,⟨Z1376,(R (R (R Z5268 u38 38) u84 84) u100 100),Z1376,Z1376⟩,⟨(R u113 Z2527 113),Z6054,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3392,Z6846,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4861 u42 42) u100 100) u106 106),(R Z7832 u104 104),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5523 u26 26) u38 38),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6262,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3637,(R Z7018 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3978,(R (R (R Z7241 u82 82) u94 94) u104 104),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5025 u38 38) u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2029,(R Z5714 u100 100),Z2029,Z2029⟩,⟨(R u127 Z3057 127),Z6580,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4406 u26 26),Z7422,(R (R Z270 u22 22) u38 38)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5169,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z5839 u42 42) u106 106),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3250 127),(R Z6755 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z455,(R (R Z4737 u26 26) u76 76),Z7683,Z455⟩,⟨(R u124 Z1424 124),(R (R (R Z5292 u42 42) u84 84) u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u49 Z2548 49),(R Z6102 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3452,Z6870,Z3452,Z3452⟩⟩,⟨⟨Z691,(R (R Z4888 u42 42) u106 106),Z691,Z691⟩,⟨Z1765,(R (R Z5550 u26 26) u100 100),Z1765,Z1765⟩,⟨(R u63 Z2814 63),Z6312,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3697,Z7074,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4056 u76 76) u84 84),(R (R Z7274 u82 82) u104 104),(R u65 Z116 65)⟩,⟨Z941,(R Z5062 u84 84),Z941,Z941⟩,⟨Z2121,Z5740,Z2121,Z2121⟩,⟨(R u63 Z3127 63),(R Z6646 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z295,(R Z4474 u100 100),(R Z7469 u104 104),Z295⟩,⟨Z1268,(R Z5217 u84 84),Z1268,Z1268⟩,⟨(R Z2400 u106 106),Z5960,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3268 63),Z6781,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4772 u84 84),(R (R Z7717 u94 94) u104 104),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1494 u94 94),(R (R Z5436 u42 42) u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6174 u82 82),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3512,(R (R Z6906 u82 82) u94 94),Z3512,Z3512⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4926 u76 76) u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1823,(R Z5576 u26 26),Z1823,Z1823⟩,⟨(R (R Z2881 u24 24) u52 52),Z6428,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3759,(R Z7122 u94 94),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z161,(R Z4134 u26 26),Z7322,Z161⟩,⟨(R Z1045 u22 22),(R (R Z5106 u26 26) u38 38),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2238,(R (R (R Z5768 u42 42) u100 100) u106 106),Z2238,Z2238⟩,⟨Z3190,Z6710,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z344 79),Z4542,Z7632,(R u79 Z344 79)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R (R Z5240 u42 42) u84 84) u106 106),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2492,(R Z6004 u104 104),Z2492,Z2492⟩,⟨Z3321,Z6824,Z3321,Z3321⟩⟩,⟨⟨Z581,(R (R (R Z4819 u26 26) u42 42) u106 106),(R Z7769 u104 104),Z581⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5487,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2731 113),(R Z6214 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3585,Z6970,Z3585,Z3585⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4973 u26 26) u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1901,(R Z5613 u100 100),Z1901,Z1901⟩,⟨(R u113 Z2943 113),Z6474,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3826,Z7163,Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3832,(R Z7176 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z751 79),(R Z4979 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1920,Z5629,Z1920,Z1920⟩,⟨(R u113 Z2955 113),Z6492,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4154 u38 38),Z7331,(R (R Z188 u76 76) u84 84)⟩,⟨(R u86 Z1053 86),(R Z5112 u26 26),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2249,(R Z5778 u100 100),Z2249,Z2249⟩,⟨Z3197,Z6719,Z3197,Z3197⟩⟩,⟨⟨(R Z374 u24 24),(R Z4568 u100 100),(R Z7641 u94 94),(R Z374 u24 24)⟩,⟨Z1350,(R (R (R Z5251 u42 42) u84 84) u106 106),Z1350,Z1350⟩,⟨(R Z2504 u104 104),Z6016,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3351,(R Z6830 u94 94),Z3351,Z3351⟩⟩,⟨⟨Z588,(R Z4839 u100 100),(R Z7798 u104 104),Z588⟩,⟨Z1606,(R (R Z5493 u42 42) u106 106),Z1606,Z1606⟩,⟨(R u113 Z2743 113),(R Z6228 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3613,Z6978,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R Z7226 u82 82),(R u65 Z28 65)⟩,⟨(R u15 Z768 15),(R Z5009 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1974 u104 104),(R (R Z5687 u42 42) u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3009,Z6552,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z232 65),(R Z4238 u84 84),Z7360,(R u65 Z232 65)⟩,⟨(R Z1154 u24 24),(R (R (R Z5150 u42 42) u100 100) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2340,(R Z5811 u38 38),Z2340,Z2340⟩,⟨(R Z3227 u94 94),(R Z6741 u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4659 u42 42) u106 106),Z7665,(R u1 Z424 1)⟩,⟨Z1390,(R (R Z5273 u84 84) u100 100),Z1390,Z1390⟩,⟨(R u113 Z2532 113),Z6066,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3412,Z6855,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4869 u38 38) u42 42) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5533 u26 26) u38 38),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u86 Z2792 86),Z6272,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3647,(R Z7041 u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3998,(R (R Z7250 u82 82) u104 104),(R u65 Z63 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R (R Z5037 u42 42) u76 76) u106 106),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2039,(R Z5722 u38 38),Z2039,Z2039⟩,⟨(R u124 (R u116 Z3105 116) 124),Z6608,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨(R u86 Z281 86),Z4426,Z7429,(R u86 Z281 86)⟩,⟨Z1235,(R (R Z5177 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2383,(R (R Z5846 u42 42) u106 106),Z2383,Z2383⟩,⟨(R u127 Z3255 127),(R Z6760 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4747 u76 76),(R Z7692 u94 94),(R (R Z482 u26 26) u42 42)⟩,⟨Z1452,(R Z5303 u84 84),Z1452,Z1452⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6130,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3465,Z6883,Z3465,Z3465⟩⟩,⟨⟨Z696,(R Z4908 u76 76),Z696,Z696⟩,⟨Z1789,(R (R Z5556 u26 26) u38 38),Z1789,Z1789⟩,⟨(R u127 Z2834 127),Z6336,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3716,Z7109,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4084 u76 76) u100 100),Z7294,(R u65 Z128 65)⟩,⟨(R Z967 u84 84),(R Z5072 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2135,Z5751,Z2135,Z2135⟩,⟨(R u127 Z3152 127),Z6660,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4498,(R (R Z7581 u94 94) u104 104),(R u15 Z309 15)⟩,⟨Z1286,(R (R (R Z5225 u26 26) u84 84) u100 100),Z1286,Z1286⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5978,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3292 127),Z6788,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z530 15),(R (R (R Z4777 u42 42) u84 84) u106 106),Z7740,(R u15 Z530 15)⟩,⟨Z1503,Z5458,Z1503,Z1503⟩,⟨(R u113 Z2636 113),(R (R Z6190 u82 82) u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3536,Z6919,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4933 u76 76) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1833,Z5587,Z1833,Z1833⟩,⟨(R u116 Z2886 116),Z6448,(R u116 Z2886 116),(R u116 Z2886 116)⟩,⟨Z3764,(R Z7130 u104 104),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3848,(R (R Z7181 u82 82) u104 104),(R u1 Z9 1)⟩,⟨(R u79 Z755 79),(R Z4988 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1956,(R (R Z5635 u42 42) u106 106),Z1956,Z1956⟩,⟨(R (R Z2986 u42 42) u60 60),(R Z6512 u94 94),(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4174,Z7338,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1075,(R Z5128 u100 100),Z1075,Z1075⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z5787 u100 100),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3201,Z6723,Z3201,Z3201⟩⟩,⟨⟨(R Z379 u24 24),(R (R (R Z4593 u38 38) u42 42) u106 106),(R Z7645 u104 104),(R Z379 u24 24)⟩,⟨Z1362,(R (R Z5258 u84 84) u100 100),Z1362,Z1362⟩,⟨(R u49 Z2512 49),Z6028,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3357,(R Z6835 u94 94),Z3357,Z3357⟩⟩,⟨⟨Z618,(R (R Z4852 u42 42) u106 106),(R Z7818 u104 104),Z618⟩,⟨Z1629,(R (R Z5512 u26 26) u38 38),Z1629,Z1629⟩,⟨Z2753,Z6242,Z2753,Z2753⟩,⟨Z3617,(R Z6988 u94 94),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z35,Z3895,(R Z7230 u82 82),Z35⟩,⟨(R u79 Z792 79),(R (R (R (R Z5014 u42 42) u76 76) u100 100) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2001,Z5704,Z2001,Z2001⟩,⟨(R u63 Z3036 63),Z6564,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4341 u42 42) u106 106),(R Z7378 u104 104),(R u65 Z239 65)⟩,⟨(R u88 Z1161 88),(R Z5156 u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2345,(R (R Z5820 u42 42) u106 106),Z2345,Z2345⟩,⟨(R u63 Z3233 63),Z6747,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4684,(R Z7671 u104 104),(R u65 Z440 65)⟩,⟨Z1399,(R (R (R (R Z5278 u38 38) u42 42) u84 84) u106 106),Z1399,Z1399⟩,⟨(R u113 Z2536 113),Z6080,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3420,Z6862,Z3420,Z3420⟩⟩,⟨⟨Z671,Z4877,Z671,Z671⟩,⟨(R Z1735 u38 38),(R Z5539 u26 26),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u86 Z2797 86),Z6286,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3663,(R Z7052 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4014 u38 38),(R (R Z7258 u82 82) u104 104),(R u65 Z70 65)⟩,⟨Z917,(R Z5046 u76 76),Z917,Z917⟩,⟨Z2049,Z5731,Z2049,Z2049⟩,⟨(R u124 (R u116 Z3112 116) 124),Z6622,(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩⟩,⟨⟨(R u86 Z287 86),Z4450,Z7445,(R u86 Z287 86)⟩,⟨(R Z1257 u26 26),Z5189,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2390,Z5859,Z2390,Z2390⟩,⟨(R u127 Z3259 127),Z6767,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z491,Z4756,(R (R Z7698 u94 94) u104 104),Z491⟩,⟨Z1470,(R Z5420 u26 26),Z1470,Z1470⟩,⟨(R u113 Z2575 113),Z6146,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3491,(R Z6890 u94 94),Z3491,Z3491⟩⟩,⟨⟨Z706,(R (R (R Z4914 u42 42) u76 76) u106 106),Z706,Z706⟩,⟨(R Z1813 u100 100),(R Z5563 u26 26),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2846 127),(R Z6406 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3738,Z7114,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z141,(R Z4100 u76 76),Z7299,Z141⟩,⟨Z984,Z5094,Z984,Z984⟩,⟨Z2214,(R (R Z5758 u38 38) u100 100),Z2214,Z2214⟩,⟨(R u127 Z3163 127),Z6674,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4518 u38 38),Z7596,(R u79 Z328 79)⟩,⟨Z1324,(R (R Z5231 u26 26) u84 84),Z1324,Z1324⟩,⟨Z2454,(R Z5986 u94 94),Z2454,Z2454⟩,⟨(R u127 (R u124 Z3296 124) 127),Z6817,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4799 u26 26),(R Z7749 u104 104),(R u79 Z555 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5469 u100 100),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2700,(R Z6198 u82 82),Z2700,Z2700⟩,⟨Z3543,Z6924,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4966 u26 26) u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1871,(R (R Z5601 u42 42) u106 106),Z1871,Z1871⟩,⟨Z2912,Z6458,Z2912,Z2912⟩,⟨Z3792,Z7144,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R Z7187 u82 82),(R u65 Z20 65)⟩,⟨(R u15 Z760 15),(R (R (R Z4995 u42 42) u76 76) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1960,(R Z5654 u38 38),Z1960,Z1960⟩,⟨(R (R Z2990 u26 26) u42 42),Z6536,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4206 u84 84),(R Z7345 u94 94),(R u1 Z200 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z5138 u100 100),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2319,(R (R (R Z5796 u38 38) u42 42) u106 106),Z2319,Z2319⟩,⟨Z3211,Z6727,Z3211,Z3211⟩⟩,⟨⟨(R u88 Z393 88),(R Z4606 u38 38),Z7651,(R u88 Z393 88)⟩,⟨Z1370,(R Z5264 u84 84),Z1370,Z1370⟩,⟨(R u49 Z2524 49),Z6038,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3376,Z6840,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z634 15),Z4858,(R Z7826 u104 104),(R u15 Z634 15)⟩,⟨(R Z1655 u94 94),(R Z5520 u26 26),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2775 u22 22),Z6254,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3632,(R Z7009 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3939 u38 38),(R Z7236 u82 82),(R u1 Z39 1)⟩,⟨Z811,(R (R Z5018 u76 76) u100 100),Z811,Z811⟩,⟨(R Z2025 u104 104),(R (R (R Z5710 u42 42) u100 100) u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6572,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z258,(R Z4378 u26 26),Z7393,Z258⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5164 u38 38),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2352,Z5834,Z2352,Z2352⟩,⟨(R u63 Z3247 63),(R Z6752 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4718,Z7678,(R u65 Z449 65)⟩,⟨(R (R Z1416 u26 26) u60 60),(R (R (R Z5285 u42 42) u84 84) u106 106),(R (R Z1416 u26 26) u60 60),(R (R Z1416 u26 26) u60 60)⟩,⟨Z2541,Z6094,Z2541,Z2541⟩,⟨Z3437,(R Z6867 u104 104),Z3437,Z3437⟩⟩,⟨⟨Z688,(R (R Z4884 u42 42) u106 106),Z688,Z688⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5546 u26 26) u100 100),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2806,Z6302,Z2806,Z2806⟩,⟨Z3684,Z7067,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4046,(R Z7267 u82 82),(R u1 Z92 1)⟩,⟨Z934,(R (R Z5059 u26 26) u84 84),Z934,Z934⟩,⟨Z2096,(R (R Z5735 u42 42) u106 106),Z2096,Z2096⟩,⟨(R u124 (R u116 Z3117 116) 124),(R Z6636 u104 104),(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩⟩,⟨⟨Z291,Z4466,Z7462,Z291⟩,⟨Z1264,(R (R Z5213 u38 38) u84 84),Z1264,Z1264⟩,⟨(R Z2397 u106 106),Z5954,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3264,Z6774,Z3264,Z3264⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4764,(R (R Z7713 u94 94) u104 104),(R (R Z508 u76 76) u106 106)⟩,⟨Z1491,(R (R (R Z5424 u26 26) u42 42) u106 106),Z1491,Z1491⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6166,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3498,Z6900,Z3498,Z3498⟩⟩,⟨⟨Z715,(R Z4920 u76 76),Z715,Z715⟩,⟨Z1819,(R (R (R Z5568 u26 26) u42 42) u106 106),Z1819,Z1819⟩,⟨(R u127 Z2852 127),Z6416,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3749,(R Z7119 u94 94),Z3749,Z3749⟩⟩⟩,⟨⟨⟨Z158,(R Z4112 u76 76),Z7305,Z158⟩,⟨Z1037,(R Z5103 u26 26),Z1037,Z1037⟩,⟨Z2229,(R Z5764 u100 100),Z2229,Z2229⟩,⟨Z3175,Z6688,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4528 u42 42) u106 106),Z7623,(R u79 Z340 79)⟩,⟨(R Z1337 u94 94),(R (R Z5237 u84 84) u100 100),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2477,Z5998,Z2477,Z2477⟩,⟨Z3317,Z6821,Z3317,Z3317⟩⟩,⟨⟨Z569,(R (R Z4816 u26 26) u100 100),Z7759,Z569⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5477 u38 38),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2718 49),(R (R Z6206 u82 82) u104 104),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3560,(R Z6935 u94 94),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4970 u26 26) u38 38) u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1896 u38 38),(R (R Z5608 u38 38) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2930 49),(R Z6466 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3816,(R Z7156 u104 104),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R (R Z7195 u82 82) u104 104),(R u65 Z24 65)⟩,⟨(R u15 Z764 15),(R Z5004 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1970,Z5660,Z1970,Z1970⟩,⟨Z2998,(R Z6544 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z221 65),(R Z4224 u84 84),(R Z7351 u94 94),(R u65 Z221 65)⟩,⟨Z1145,Z5144,Z1145,Z1145⟩,⟨Z2330,(R (R (R Z5801 u38 38) u42 42) u106 106),Z2330,Z2330⟩,⟨Z3220,(R Z6737 u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4652 u42 42) u106 106),Z7658,(R u1 Z414 1)⟩,⟨Z1381,(R (R Z5269 u84 84) u100 100),Z1381,Z1381⟩,⟨(R u113 Z2528 113),Z6056,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3394,Z6847,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z647 79),(R Z4864 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5525 u26 26) u42 42) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6264,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3639,(R Z7020 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3979,(R (R Z7243 u82 82) u94 94),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5029 u42 42) u76 76) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2035,(R Z5716 u100 100),Z2035,Z2035⟩,⟨(R u127 Z3061 127),Z6584,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4410 u26 26),(R Z7423 u94 94),(R (R Z271 u22 22) u38 38)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5172 u42 42) u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2376,(R (R Z5840 u42 42) u106 106),Z2376,Z2376⟩,⟨(R u127 Z3251 127),(R Z6756 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z459,(R Z4740 u76 76),Z7684,Z459⟩,⟨(R u124 Z1427 124),(R (R (R Z5293 u42 42) u84 84) u106 106),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u49 Z2549 49),(R Z6104 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,Z6873,Z3456,Z3456⟩⟩,⟨⟨Z692,Z4898,Z692,Z692⟩,⟨Z1770,(R (R Z5551 u26 26) u38 38),Z1770,Z1770⟩,⟨(R u63 Z2815 63),(R Z6322 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3701,Z7081,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4066 u26 26) u76 76),(R (R Z7276 u82 82) u104 104),(R u65 Z117 65)⟩,⟨Z960,(R (R Z5063 u84 84) u100 100),Z960,Z960⟩,⟨(R Z2130 u106 106),Z5744,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3128 63),(R Z6650 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z300,(R Z4478 u38 38),(R Z7470 u104 104),Z300⟩,⟨Z1273,(R Z5218 u84 84),Z1273,Z1273⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5962 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3272 63),(R Z6782 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z512,(R Z4773 u84 84),(R Z7723 u94 94),Z512⟩,⟨(R Z1495 u94 94),Z5443,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2632 113),(R Z6176 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3517,(R Z6907 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R Z721 u94 94),(R (R (R Z4927 u76 76) u84 84) u100 100),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1825,(R Z5578 u26 26),Z1825,Z1825⟩,⟨(R (R Z2882 u24 24) u52 52),Z6430,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,⟨Z3760,(R Z7123 u94 94),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z162,Z4138,Z7324,Z162⟩,⟨(R Z1046 u22 22),(R Z5107 u26 26),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2240,(R (R (R Z5769 u42 42) u100 100) u106 106),Z2240,Z2240⟩,⟨Z3192,Z6712,Z3192,Z3192⟩⟩,⟨⟨(R u79 Z346 79),Z4550,(R Z7633 u94 94),(R u79 Z346 79)⟩,⟨Z1341,(R Z5241 u84 84),Z1341,Z1341⟩,⟨Z2493,Z6006,Z2493,Z2493⟩,⟨Z3322,Z6825,Z3322,Z3322⟩⟩,⟨⟨Z583,(R Z4822 u26 26),(R Z7777 u104 104),Z583⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5488 u42 42) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2732 113),(R Z6216 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3589,(R Z6971 u94 94),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4974 u26 26) u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1905,(R Z5614 u100 100),Z1905,Z1905⟩,⟨(R u113 Z2946 113),Z6476,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3827,Z7166,Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3842,(R (R Z7177 u82 82) u94 94),(R u1 Z6 1)⟩,⟨(R u79 Z752 79),(R (R Z4981 u76 76) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1922,(R (R Z5632 u42 42) u106 106),Z1922,Z1922⟩,⟨(R u113 Z2956 113),(R Z6494 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4158,(R Z7332 u94 94),(R (R Z189 u76 76) u100 100)⟩,⟨(R u86 Z1057 86),(R Z5114 u26 26),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2251,(R Z5779 u100 100),Z2251,Z2251⟩,⟨Z3198,(R Z6720 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R Z376 u24 24),(R Z4576 u100 100),(R Z7642 u94 94),(R Z376 u24 24)⟩,⟨Z1355,(R Z5254 u84 84),Z1355,Z1355⟩,⟨(R Z2505 u104 104),Z6022,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3352,(R Z6831 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z589,(R Z4849 u100 100),(R Z7799 u104 104),Z589⟩,⟨Z1619,(R Z5509 u26 26),Z1619,Z1619⟩,⟨(R u113 Z2744 113),(R Z6230 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3614,Z6980,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3884,(R (R Z7227 u82 82) u94 94),(R u65 Z29 65)⟩,⟨(R u79 Z786 79),(R Z5011 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1976 u104 104),(R (R Z5689 u42 42) u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z3016 u106 106),Z6554,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4242 u84 84),Z7361,(R u65 Z233 65)⟩,⟨(R u88 Z1156 88),(R Z5152 u100 100),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2341,(R Z5813 u38 38),Z2341,Z2341⟩,⟨(R Z3228 u94 94),Z6743,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4664 u42 42) u106 106),(R Z7667 u104 104),(R u1 Z426 1)⟩,⟨Z1392,(R (R Z5274 u84 84) u100 100),Z1392,Z1392⟩,⟨(R u113 Z2533 113),Z6070,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3413,(R Z6856 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z659 79),(R Z4872 u38 38),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1712,(R Z5534 u26 26),Z1712,Z1712⟩,⟨(R u86 Z2794 86),Z6276,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3654,(R (R Z7042 u82 82) u94 94),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4002,(R Z7252 u82 82),(R u65 Z65 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R (R Z5038 u42 42) u76 76) u106 106),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2040,(R (R Z5725 u42 42) u106 106),Z2040,Z2040⟩,⟨(R u124 (R u116 Z3106 116) 124),Z6610,(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4432 u100 100),(R (R Z7437 u94 94) u104 104),(R u86 Z283 86)⟩,⟨Z1247,Z5179,Z1247,Z1247⟩,⟨Z2384,(R (R Z5847 u42 42) u106 106),Z2384,Z2384⟩,⟨(R u127 Z3256 127),(R Z6762 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4748 u76 76),(R Z7693 u94 94),(R (R Z483 u26 26) u42 42)⟩,⟨Z1464,(R Z5307 u84 84),Z1464,Z1464⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6132,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3467,(R Z6884 u82 82),Z3467,Z3467⟩⟩,⟨⟨Z697,(R Z4909 u76 76),Z697,Z697⟩,⟨Z1808,(R (R Z5558 u26 26) u38 38),Z1808,Z1808⟩,⟨(R u127 Z2837 127),Z6346,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3733,Z7110,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4092 u76 76),Z7295,(R u65 Z129 65)⟩,⟨Z972,(R Z5088 u26 26),Z972,Z972⟩,⟨Z2189,(R (R Z5753 u38 38) u100 100),Z2189,Z2189⟩,⟨(R u127 Z3153 127),Z6668,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4502,(R Z7586 u94 94),(R u15 Z314 15)⟩,⟨Z1287,(R (R (R Z5226 u26 26) u38 38) u84 84),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5980,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3293 127),Z6808,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4780 u84 84),(R Z7741 u104 104),(R u15 Z531 15)⟩,⟨Z1504,Z5461,Z1504,Z1504⟩,⟨(R u124 (R u116 Z2678 116) 124),(R (R Z6192 u82 82) u94 94),(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩,⟨Z3539,Z6920,Z3539,Z3539⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4934 u76 76) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1836,Z5597,Z1836,Z1836⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z6450 u94 94),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,⟨Z3765,Z7132,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3849,(R Z7183 u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z757 79),(R Z4990 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1957,(R (R Z5637 u42 42) u106 106),Z1957,Z1957⟩,⟨(R (R Z2987 u26 26) u60 60),(R Z6514 u94 94),(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z4178,Z7341,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5131 u42 42) u106 106),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2295,(R (R (R Z5789 u38 38) u42 42) u106 106),Z2295,Z2295⟩,⟨Z3203,(R Z6724 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u88 Z382 88),(R (R (R Z4594 u38 38) u42 42) u106 106),Z7647,(R u88 Z382 88)⟩,⟨Z1363,(R (R Z5259 u38 38) u84 84),Z1363,Z1363⟩,⟨(R u49 Z2514 49),Z6030,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3372,(R Z6837 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z621 15),Z4854,(R Z7819 u104 104),(R u15 Z621 15)⟩,⟨(R Z1630 u24 24),(R (R (R Z5514 u26 26) u42 42) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2755,Z6244,Z2755,Z2755⟩,⟨Z3618,(R Z6991 u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3903,(R (R Z7231 u82 82) u104 104),(R u1 Z36 1)⟩,⟨(R u79 Z793 79),(R (R Z5015 u76 76) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2002,Z5706,Z2002,Z2002⟩,⟨(R u63 Z3037 63),Z6566,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z244,(R (R Z4342 u42 42) u106 106),(R Z7379 u104 104),Z244⟩,⟨(R u88 Z1162 88),(R (R (R Z5158 u38 38) u42 42) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2347,(R (R Z5822 u42 42) u106 106),Z2347,Z2347⟩,⟨(R u63 Z3234 63),(R Z6748 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4690,(R Z7672 u104 104),(R u65 Z441 65)⟩,⟨Z1400,(R (R Z5281 u38 38) u84 84),Z1400,Z1400⟩,⟨(R u113 Z2537 113),Z6082,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3432,(R Z6863 u104 104),Z3432,Z3432⟩⟩,⟨⟨Z676,Z4879,Z676,Z676⟩,⟨(R Z1736 u42 42),(R Z5541 u26 26),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u86 Z2798 86),Z6290,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3665,Z7056,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4022 u42 42) u106 106),(R Z7260 u82 82),(R Z87 u82 82)⟩,⟨Z922,(R Z5051 u76 76),Z922,Z922⟩,⟨Z2050,(R (R Z5732 u42 42) u106 106),Z2050,Z2050⟩,⟨(R u124 Z3113 124),Z6628,(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨Z288,Z4454,(R Z7446 u104 104),Z288⟩,⟨(R Z1259 u26 26),Z5191,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2394,Z5870,Z2394,Z2394⟩,⟨(R u127 Z3260 127),(R Z6768 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z502,Z4757,(R Z7700 u94 94),Z502⟩,⟨Z1471,(R (R Z5421 u26 26) u100 100),Z1471,Z1471⟩,⟨Z2594,Z6150,Z2594,Z2594⟩,⟨Z3493,Z6891,Z3493,Z3493⟩⟩,⟨⟨Z708,(R Z4915 u76 76),Z708,Z708⟩,⟨(R Z1814 u100 100),(R Z5565 u26 26),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2847 127),(R Z6408 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3739,Z7116,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z147,(R Z4102 u76 76),(R Z7300 u104 104),Z147⟩,⟨(R (R Z992 u24 24) u52 52),(R (R Z5095 u42 42) u106 106),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z2217,(R (R Z5760 u38 38) u100 100),Z2217,Z2217⟩,⟨(R u127 Z3164 127),Z6682,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4522,Z7604,(R u79 Z331 79)⟩,⟨Z1330,(R (R Z5232 u26 26) u84 84),Z1330,Z1330⟩,⟨Z2465,Z5990,Z2465,Z2465⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z6818 u94 94),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4803 u100 100),(R Z7750 u104 104),(R u79 Z556 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5472 u100 100),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2706 49),(R Z6200 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3553,(R Z6925 u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4967 u26 26) u76 76),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z1892 u38 38),Z5604,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2920 49),Z6460,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3810,Z7151,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R Z7190 u82 82),(R u65 Z21 65)⟩,⟨(R u15 Z761 15),(R Z5001 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1967,Z5655,Z1967,Z1967⟩,⟨(R (R (R Z2991 u26 26) u42 42) u60 60),Z6538,(R (R (R Z2991 u26 26) u42 42) u60 60),(R (R (R Z2991 u26 26) u42 42) u60 60)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4210 u84 84),(R (R Z7346 u94 94) u104 104),(R u1 Z201 1)⟩,⟨Z1129,Z5140,Z1129,Z1129⟩,⟨Z2326,(R (R (R Z5797 u38 38) u42 42) u106 106),Z2326,Z2326⟩,⟨Z3214,Z6730,Z3214,Z3214⟩⟩,⟨⟨(R u88 Z396 88),(R Z4610 u38 38),(R Z7653 u104 104),(R u88 Z396 88)⟩,⟨Z1371,(R Z5265 u84 84),Z1371,Z1371⟩,⟨(R u113 Z2525 113),Z6042,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3378,(R Z6841 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z643,(R (R Z4859 u38 38) u100 100),(R Z7828 u104 104),Z643⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5521 u26 26),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6256,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3633,(R Z7016 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3959,(R Z7237 u82 82),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5020 u76 76) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2027 u104 104),(R Z5712 u100 100),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6574 u104 104),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4386 u26 26) u38 38),(R Z7412 u94 94),(R Z268 u22 22)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5165 u42 42) u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2358,Z5836,Z2358,Z2358⟩,⟨(R u127 Z3248 127),(R (R Z6753 u82 82) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4726,Z7680,(R u65 Z450 65)⟩,⟨(R (R Z1418 u26 26) u60 60),(R Z5288 u84 84),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨(R u49 Z2546 49),Z6098,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3446,(R Z6868 u104 104),Z3446,Z3446⟩⟩,⟨⟨Z689,(R (R Z4885 u42 42) u106 106),Z689,Z689⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5547 u26 26) u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u63 Z2808 63),(R Z6306 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3686,Z7070,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4050 u76 76),(R (R Z7272 u82 82) u104 104),(R u1 Z104 1)⟩,⟨Z935,(R Z5060 u84 84),Z935,Z935⟩,⟨(R Z2107 u42 42),(R (R Z5737 u42 42) u106 106),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u124 Z3120 124),(R Z6638 u104 104),(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u86 Z292 86),Z4470,Z7463,(R u86 Z292 86)⟩,⟨Z1265,(R Z5214 u84 84),Z1265,Z1265⟩,⟨Z2398,Z5956,Z2398,Z2398⟩,⟨(R u63 Z3266 63),Z6777,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4765,(R (R Z7714 u94 94) u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨Z1492,(R Z5427 u26 26),Z1492,Z1492⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6170 u82 82),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3500,(R Z6901 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R Z718 u94 94),(R (R (R Z4923 u26 26) u76 76) u84 84),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1820,(R (R (R Z5569 u26 26) u42 42) u106 106),Z1820,Z1820⟩,⟨Z2855,Z6420,Z2855,Z2855⟩,⟨Z3756,(R Z7120 u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z159,(R Z4118 u76 76),Z7306,Z159⟩,⟨Z1038,(R Z5104 u26 26),Z1038,Z1038⟩,⟨Z2236,(R Z5765 u100 100),Z2236,Z2236⟩,⟨Z3177,Z6696,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z341 79),Z4534,Z7626,(R u79 Z341 79)⟩,⟨(R Z1338 u82 82),(R (R Z5238 u38 38) u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2478,Z6000,Z2478,Z2478⟩,⟨Z3318,(R Z6822 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z579,(R (R Z4817 u26 26) u38 38),Z7761,Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5478 u38 38),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2719 49),(R Z6210 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3561,Z6938,Z3561,Z3561⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4971 u26 26) u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1899,(R Z5609 u100 100),Z1899,Z1899⟩,⟨(R u49 Z2932 49),(R Z6468 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3817,(R Z7157 u104 104),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R Z7197 u82 82),(R u65 Z25 65)⟩,⟨(R u15 Z765 15),(R (R (R Z5005 u42 42) u76 76) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1971 u104 104),Z5662,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u124 Z3002 124),Z6546,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4228 u42 42) u84 84) u106 106),(R Z7355 u104 104),(R u65 Z225 65)⟩,⟨(R Z1150 u24 24),Z5145,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2331,(R Z5803 u38 38),Z2331,Z2331⟩,⟨Z3224,Z6738,Z3224,Z3224⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4654 u42 42) u106 106),Z7659,(R u1 Z415 1)⟩,⟨Z1382,(R (R (R (R Z5270 u42 42) u84 84) u100 100) u106 106),Z1382,Z1382⟩,⟨(R u113 Z2529 113),(R Z6058 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3395,(R Z6849 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z648 79),(R Z4865 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5528 u26 26),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2787,(R Z6266 u104 104),Z2787,Z2787⟩,⟨Z3641,(R Z7021 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3982 u84 84),(R (R Z7244 u82 82) u94 94),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5032 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2036,(R Z5717 u38 38),Z2036,Z2036⟩,⟨(R u127 Z3062 127),Z6588,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4418 u26 26),Z7424,(R (R Z272 u22 22) u38 38)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5173 u42 42) u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2377,(R (R Z5842 u42 42) u106 106),Z2377,Z2377⟩,⟨(R u127 Z3252 127),(R (R Z6757 u82 82) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z460,(R (R Z4741 u76 76) u100 100),Z7687,Z460⟩,⟨(R u124 Z1433 124),(R (R (R Z5294 u42 42) u84 84) u106 106),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u49 Z2550 49),Z6106,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,Z6874,Z3458,Z3458⟩⟩,⟨⟨Z693,Z4900,Z693,Z693⟩,⟨Z1785,(R (R (R (R Z5552 u26 26) u38 38) u42 42) u106 106),Z1785,Z1785⟩,⟨(R u63 Z2821 63),Z6328,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3703,Z7106,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4070 u76 76),(R (R Z7277 u82 82) u104 104),(R u65 Z118 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5066 u42 42) u84 84) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2131 u106 106),Z5746,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3137 63),(R Z6652 u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4482,Z7479,(R u15 Z302 15)⟩,⟨Z1282,(R (R Z5222 u26 26) u84 84),Z1282,Z1282⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5964 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3273 63),Z6783,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4774 u84 84) u100 100),(R Z7728 u94 94),(R u15 Z518 15)⟩,⟨(R Z1496 u94 94),(R (R Z5447 u42 42) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2633 113),(R Z6182 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3521,(R (R Z6910 u82 82) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R Z722 u94 94),(R (R (R Z4928 u38 38) u76 76) u84 84),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1827,(R Z5581 u26 26),Z1827,Z1827⟩,⟨(R Z2883 u24 24),Z6436,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3761,(R Z7126 u94 94),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z163,Z4142,(R Z7325 u104 104),Z163⟩,⟨(R Z1048 u22 22),(R (R (R Z5108 u26 26) u42 42) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2241,(R (R (R Z5770 u42 42) u100 100) u106 106),Z2241,Z2241⟩,⟨Z3194,Z6713,Z3194,Z3194⟩⟩,⟨⟨Z353,(R (R Z4554 u38 38) u100 100),(R (R Z7636 u94 94) u104 104),Z353⟩,⟨Z1343,(R Z5243 u84 84),Z1343,Z1343⟩,⟨(R Z2501 u104 104),Z6008,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3324,Z6827,Z3324,Z3324⟩⟩,⟨⟨Z585,(R Z4823 u26 26),(R Z7778 u104 104),Z585⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5489 u42 42) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2733 113),(R Z6218 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3591,Z6972,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4975 u26 26) u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1906,(R Z5617 u38 38),Z1906,Z1906⟩,⟨(R u113 Z2947 113),Z6486,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3829,Z7172,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3845,(R Z7178 u82 82),(R u1 Z7 1)⟩,⟨(R u79 Z753 79),(R (R (R Z4984 u42 42) u76 76) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1923,(R (R Z5633 u42 42) u106 106),Z1923,Z1923⟩,⟨(R u113 Z2958 113),(R Z6496 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4162 u42 42) u106 106),Z7333,(R (R Z190 u84 84) u100 100)⟩,⟨(R u86 Z1058 86),Z5115,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2260,(R Z5783 u100 100),Z2260,Z2260⟩,⟨Z3199,Z6721,Z3199,Z3199⟩⟩,⟨⟨(R Z377 u24 24),(R Z4580 u100 100),Z7643,(R Z377 u24 24)⟩,⟨Z1356,(R Z5255 u84 84),Z1356,Z1356⟩,⟨(R u49 Z2510 49),Z6024,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3353,(R (R Z6832 u94 94) u104 104),Z3353,Z3353⟩⟩,⟨⟨Z590,(R Z4850 u38 38),(R Z7801 u104 104),Z590⟩,⟨(R Z1627 u24 24),(R Z5510 u26 26),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2745 113),(R Z6232 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3615,(R (R Z6985 u94 94) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R Z7228 u82 82),(R u65 Z31 65)⟩,⟨(R u79 Z787 79),(R (R (R Z5012 u38 38) u76 76) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1977,(R (R Z5690 u42 42) u106 106),Z1977,Z1977⟩,⟨Z3018,Z6556,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z237 65),(R Z4250 u84 84),(R Z7363 u104 104),(R u65 Z237 65)⟩,⟨(R u88 Z1158 88),(R Z5153 u100 100),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2343,(R (R Z5817 u42 42) u106 106),Z2343,Z2343⟩,⟨(R Z3229 u94 94),Z6744,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4670 u42 42) u106 106),(R Z7668 u104 104),(R u65 Z434 65)⟩,⟨Z1393,(R (R Z5276 u84 84) u100 100),Z1393,Z1393⟩,⟨(R u113 Z2534 113),(R Z6074 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3417,Z6858,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z660 79),(R Z4873 u38 38),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R (R Z5535 u26 26) u42 42) u106 106),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u86 Z2795 86),Z6278,(R u86 Z2795 86),(R u86 Z2795 86)⟩,⟨Z3660,(R Z7043 u82 82),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4006,(R Z7255 u82 82),(R u65 Z66 65)⟩,⟨(R Z887 u22 22),(R (R (R Z5039 u42 42) u76 76) u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2047,Z5728,Z2047,Z2047⟩,⟨(R u124 (R u116 Z3108 116) 124),Z6612,(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩⟩,⟨⟨Z284,(R Z4434 u38 38),(R Z7442 u94 94),Z284⟩,⟨Z1248,Z5180,Z1248,Z1248⟩,⟨Z2388,(R (R Z5849 u42 42) u106 106),Z2388,Z2388⟩,⟨(R u127 Z3257 127),(R Z6763 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4751 u84 84),(R Z7695 u94 94),(R (R Z484 u26 26) u42 42)⟩,⟨Z1465,(R Z5309 u84 84),Z1465,Z1465⟩,⟨(R u113 Z2572 113),(R Z6142 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3488,Z6885,Z3488,Z3488⟩⟩,⟨⟨Z702,(R Z4910 u76 76),Z702,Z702⟩,⟨Z1809,(R (R (R Z5559 u26 26) u42 42) u106 106),Z1809,Z1809⟩,⟨(R u127 Z2840 127),Z6348,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3735,(R Z7111 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4096 u42 42) u76 76) u106 106),(R Z7296 u94 94),(R u65 Z130 65)⟩,⟨Z973,Z5090,Z973,Z973⟩,⟨Z2191,(R (R (R (R Z5754 u38 38) u42 42) u100 100) u106 106),Z2191,Z2191⟩,⟨(R u127 Z3154 127),Z6670,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4510,(R Z7587 u94 94),(R u15 Z317 15)⟩,⟨Z1317,(R (R Z5227 u26 26) u84 84),Z1317,Z1317⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5982,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3294 127),(R Z6811 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4781 u84 84),Z7743,(R u79 Z550 79)⟩,⟨Z1510,(R (R Z5464 u38 38) u100 100),Z1510,Z1510⟩,⟨(R u124 (R u116 Z2684 116) 124),(R Z6194 u82 82),(R u124 (R u116 Z2684 116) 124),(R u124 (R u116 Z2684 116) 124)⟩,⟨Z3540,(R Z6921 u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4936 u76 76) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1843 u52 52),(R Z5598 u100 100),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 (R u88 Z2898 88) 116),Z6454,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩,⟨Z3769,Z7136,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R Z7184 u82 82),(R u1 Z18 1)⟩,⟨Z758,(R Z4991 u76 76),Z758,Z758⟩,⟨Z1958,Z5647,Z1958,Z1958⟩,⟨(R (R (R Z2988 u26 26) u42 42) u60 60),(R Z6526 u94 94),(R (R (R Z2988 u26 26) u42 42) u60 60),(R (R (R Z2988 u26 26) u42 42) u60 60)⟩⟩,⟨⟨Z194,Z4186,Z7342,Z194⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5134,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2300,(R Z5792 u38 38),Z2300,Z2300⟩,⟨Z3208,Z6725,Z3208,Z3208⟩⟩,⟨⟨(R u88 Z385 88),(R (R (R Z4595 u38 38) u42 42) u106 106),Z7648,(R u88 Z385 88)⟩,⟨Z1366,(R Z5260 u84 84),Z1366,Z1366⟩,⟨(R u49 Z2515 49),(R Z6034 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3373,(R Z6838 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z622 15),Z4855,(R Z7823 u104 104),(R u15 Z622 15)⟩,⟨(R Z1631 u24 24),(R Z5517 u26 26),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2764,Z6246,Z2764,Z2764⟩,⟨Z3619,(R Z6994 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3907 u84 84),(R Z7232 u82 82),(R u1 Z37 1)⟩,⟨(R u79 Z794 79),(R (R Z5016 u76 76) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2015,(R (R Z5708 u38 38) u100 100),Z2015,Z2015⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6568,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z247,(R Z4370 u26 26),(R Z7381 u104 104),Z247⟩,⟨Z1181,(R Z5160 u38 38),Z1181,Z1181⟩,⟨Z2348,Z5827,Z2348,Z2348⟩,⟨(R u63 Z3238 63),(R Z6749 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4706,Z7676,(R u65 Z446 65)⟩,⟨Z1402,(R (R Z5282 u38 38) u84 84),Z1402,Z1402⟩,⟨(R u113 Z2538 113),Z6084,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3434,(R Z6864 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z683,Z4880,Z683,Z683⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5543 u26 26) u100 100),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u86 Z2799 86),Z6292,(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3668,(R Z7057 u94 94),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z88,Z4034,(R (R Z7265 u82 82) u104 104),Z88⟩,⟨Z923,(R Z5053 u76 76),Z923,Z923⟩,⟨(R Z2053 u38 38),(R (R Z5733 u42 42) u106 106),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u124 (R u116 Z3114 116) 124),(R Z6632 u104 104),(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩⟩,⟨⟨(R u86 Z289 86),Z4458,Z7448,(R u86 Z289 86)⟩,⟨(R Z1260 u26 26),(R (R Z5208 u26 26) u84 84),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2395 u106 106),Z5891,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3261 127),Z6770,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4758 u100 100),(R (R Z7705 u94 94) u104 104),(R Z506 u76 76)⟩,⟨Z1473,(R (R Z5422 u26 26) u38 38),Z1473,Z1473⟩,⟨(R u49 Z2610 49),Z6156,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3495,(R Z6894 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z710,(R Z4917 u76 76),Z710,Z710⟩,⟨(R Z1815 u100 100),(R (R (R Z5566 u26 26) u42 42) u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2849 127),Z6410,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3741,Z7117,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z148,(R Z4106 u76 76),Z7301,Z148⟩,⟨(R (R Z995 u24 24) u52 52),Z5096,(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z2218,(R (R (R Z5761 u42 42) u100 100) u106 106),Z2218,Z2218⟩,⟨(R u127 Z3165 127),Z6684,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4525 u42 42) u106 106),Z7611,(R u79 Z334 79)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5234 u26 26) u84 84),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2475,Z5992,Z2475,Z2475⟩,⟨(R u127 Z3298 127),Z6819,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4806 u42 42) u106 106),(R Z7752 u104 104),(R u79 Z557 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5473 u38 38),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2707 49),(R Z6202 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3557,Z6928,Z3557,Z3557⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4968 u26 26) u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1893 u38 38),Z5605,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2921 49),Z6462,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3813,(R Z7153 u104 104),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R (R Z7191 u82 82) u94 94),(R u65 Z22 65)⟩,⟨(R u15 Z762 15),(R (R Z5002 u76 76) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1968,(R (R Z5656 u42 42) u106 106),Z1968,Z1968⟩,⟨(R u124 Z2992 124),Z6540,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4216 u84 84) u100 100),(R Z7348 u94 94),(R u1 Z211 1)⟩,⟨Z1141,(R (R Z5141 u42 42) u106 106),Z1141,Z1141⟩,⟨Z2327,(R (R (R Z5798 u38 38) u42 42) u106 106),Z2327,Z2327⟩,⟨Z3215,(R Z6731 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R Z401 u104 104),(R Z4618 u38 38),Z7655,(R Z401 u104 104)⟩,⟨Z1375,(R Z5267 u84 84),Z1375,Z1375⟩,⟨(R u113 Z2526 113),Z6050,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3380,Z6843,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z645 79),(R Z4860 u100 100),(R Z7829 u104 104),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5522 u26 26) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6258,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3635,(R Z7017 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3976 u76 76),(R (R Z7240 u82 82) u94 94),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R (R Z5022 u38 38) u42 42) u76 76) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2028 u104 104),(R Z5713 u100 100),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3056 127),(R Z6576 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4394 u26 26) u42 42) u106 106),Z7415,(R Z269 u38 38)⟩,⟨(R u88 Z1218 88),Z5168,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2364,(R (R Z5838 u42 42) u106 106),Z2364,Z2364⟩,⟨(R u127 Z3249 127),(R Z6754 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4733 u76 76),Z7681,(R u65 Z452 65)⟩,⟨Z1421,(R Z5289 u84 84),Z1421,Z1421⟩,⟨(R u49 Z2547 49),Z6100,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3451,Z6869,Z3451,Z3451⟩⟩,⟨⟨Z690,(R (R Z4886 u42 42) u106 106),Z690,Z690⟩,⟨(R Z1763 u106 106),(R (R Z5548 u26 26) u100 100),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u63 Z2811 63),Z6310,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3690,(R Z7071 u94 94),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4054 u76 76) u84 84),(R (R Z7273 u82 82) u104 104),(R u65 Z115 65)⟩,⟨Z940,(R Z5061 u84 84),Z940,Z940⟩,⟨(R Z2108 u42 42),Z5739,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3124,(R Z6640 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u86 Z293 86),Z4472,Z7467,(R u86 Z293 86)⟩,⟨Z1267,(R (R (R Z5215 u42 42) u84 84) u106 106),Z1267,Z1267⟩,⟨(R Z2399 u106 106),Z5958,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3267 63),Z6778,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4770 u26 26) u84 84),(R (R Z7716 u94 94) u104 104),(R Z510 u106 106)⟩,⟨Z1493,(R Z5430 u26 26),Z1493,Z1493⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6172 u82 82),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3510,(R Z6905 u82 82),Z3510,Z3510⟩⟩,⟨⟨Z719,(R (R Z4925 u76 76) u84 84),Z719,Z719⟩,⟨Z1822,(R (R (R Z5571 u26 26) u42 42) u106 106),Z1822,Z1822⟩,⟨Z2859,(R Z6424 u104 104),Z2859,Z2859⟩,⟨Z3758,(R (R Z7121 u94 94) u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z160,(R Z4122 u84 84),(R Z7321 u94 94),Z160⟩,⟨(R Z1044 u22 22),(R (R Z5105 u26 26) u100 100),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2237,(R Z5767 u100 100),Z2237,Z2237⟩,⟨Z3186,Z6700,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z343 79),Z4538,Z7629,(R u79 Z343 79)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5239 u84 84),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2479,(R Z6002 u104 104),Z2479,Z2479⟩,⟨Z3320,Z6823,Z3320,Z3320⟩⟩,⟨⟨Z580,(R Z4818 u26 26),Z7768,Z580⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5481 u42 42) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2727 113),(R Z6212 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3575,(R Z6964 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R (R Z4972 u26 26) u42 42) u76 76) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1900,(R (R (R Z5610 u42 42) u100 100) u106 106),Z1900,Z1900⟩,⟨(R u113 Z2940 113),Z6472,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3823,Z7162,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R Z7215 u82 82),(R u65 Z26 65)⟩,⟨(R u15 Z766 15),(R Z5006 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1972 u104 104),(R Z5671 u100 100),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u124 Z3004 124),Z6548,(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4232 u84 84),Z7357,(R u65 Z226 65)⟩,⟨(R Z1151 u24 24),(R (R Z5148 u38 38) u100 100),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2338,(R Z5807 u38 38),Z2338,Z2338⟩,⟨(R Z3225 u94 94),Z6739,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4657 u42 42) u106 106),(R Z7660 u104 104),(R u1 Z420 1)⟩,⟨Z1388,(R (R Z5271 u84 84) u100 100),Z1388,Z1388⟩,⟨(R u113 Z2530 113),Z6062,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3397,Z6850,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z656 79),(R Z4867 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5531 u26 26),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u86 Z2788 86),(R Z6268 u104 104),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3642,Z7027,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3984 u84 84),(R (R Z7246 u82 82) u94 94),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5033 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2037,(R (R (R Z5718 u38 38) u42 42) u106 106),Z2037,Z2037⟩,⟨(R u127 Z3063 127),Z6600,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4419 u26 26),Z7426,(R (R Z273 u22 22) u38 38)⟩,⟨(R u88 Z1228 88),(R (R Z5174 u42 42) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2378,(R (R Z5843 u42 42) u106 106),Z2378,Z2378⟩,⟨(R u127 Z3253 127),(R Z6758 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z470,(R (R Z4742 u38 38) u76 76),(R Z7688 u94 94),Z470⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R (R Z5295 u42 42) u84 84) u106 106),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2551 49),Z6122,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,Z6876,Z3460,Z3460⟩⟩,⟨⟨Z694,(R (R Z4904 u76 76) u84 84),Z694,Z694⟩,⟨Z1786,(R (R Z5554 u26 26) u38 38),Z1786,Z1786⟩,⟨(R u63 Z2824 63),Z6330,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3704,(R Z7107 u94 94),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4072 u76 76),(R Z7283 u82 82),(R u65 Z126 65)⟩,⟨(R Z965 u84 84),(R Z5069 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2133 u106 106),Z5747,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3140 63),Z6654,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4486 u42 42) u106 106),Z7568,(R u15 Z305 15)⟩,⟨Z1283,(R (R Z5223 u26 26) u84 84),Z1283,Z1283⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5966,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3274 63),Z6785,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4775 u38 38) u84 84),(R Z7734 u104 104),(R u15 Z519 15)⟩,⟨(R Z1497 u94 94),(R Z5454 u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2634 113),(R Z6186 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3522,(R Z6911 u82 82),Z3522,Z3522⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4929 u76 76) u84 84),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1829,(R Z5583 u26 26),Z1829,Z1829⟩,⟨(R (R Z2884 u24 24) u52 52),Z6444,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,⟨Z3762,(R Z7127 u94 94),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z164,Z4146,Z7328,Z164⟩,⟨(R u86 Z1051 86),(R Z5110 u26 26),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2242,(R (R (R Z5771 u42 42) u100 100) u106 106),Z2242,Z2242⟩,⟨Z3195,(R Z6714 u82 82),Z3195,Z3195⟩⟩,⟨⟨Z360,(R Z4560 u100 100),(R Z7638 u94 94),Z360⟩,⟨Z1345,(R Z5246 u84 84),Z1345,Z1345⟩,⟨(R Z2502 u104 104),Z6010,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3325,Z6828,Z3325,Z3325⟩⟩,⟨⟨Z586,(R Z4825 u26 26),(R Z7780 u104 104),Z586⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5490 u42 42) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2738 113),(R Z6220 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3595,(R Z6975 u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4976 u26 26) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1918,(R (R (R Z5618 u38 38) u42 42) u106 106),Z1918,Z1918⟩,⟨(R u113 Z2952 113),Z6488,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3830,(R Z7173 u82 82),Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32431 ok32431)
