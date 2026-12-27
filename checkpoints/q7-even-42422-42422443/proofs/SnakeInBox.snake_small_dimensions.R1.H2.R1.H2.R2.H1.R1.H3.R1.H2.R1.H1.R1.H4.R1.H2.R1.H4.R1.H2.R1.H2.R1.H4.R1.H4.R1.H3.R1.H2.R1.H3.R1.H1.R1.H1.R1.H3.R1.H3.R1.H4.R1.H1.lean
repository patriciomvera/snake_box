import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s36839 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490079) (lf 7969822192339821985828) (lf 90117)) (node (lf 125355399856260) (lf 900805692213133336) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120453701) (lf 1080983764853276736) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798663) (lf 8707601867903835865096) (lf 7986798663) (lf 7986798663))) (node (node (lf 22541666164741) (lf 3440975) (lf 945847186716491814) (lf 22541666164741)) (node (lf 32439284441139) (lf 100066027552796) (lf 32439284441139) (lf 32439284441139)) (node (lf 130306960629963) (lf 134155384815628) (lf 130306960629963) (lf 130306960629963)) (node (lf 16175194287) (lf 945830694042075144) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013723795) (lf 10939072536) (lf 7453331383668640809016) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 1135006070465789992) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7852302357) (lf 882810541734133802) (lf 7852302357) (lf 7852302357)) (node (lf 2105589) (lf 972888576092618764) (lf 2105589) (lf 2105589))) (node (node (lf 51131384569869) (lf 1080971125167358006) (lf 8117477227315245695044) (lf 51131384569869)) (node (lf 68723839311931) (lf 138551887888456) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241755165) (lf 122609103142986) (lf 6241755165) (lf 6241755165)) (node (lf 2105591) (lf 7305757411287486660628) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597575) (lf 3244331) (lf 9002893903664964468772) (lf 1597575)) (node (lf 100617059360903) (lf 12482723864) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490512009) (lf 9298122896727891165262) (lf 13490512009) (lf 13490512009)) (node (lf 16175112393) (lf 765686708812726280) (lf 16175112393) (lf 16175112393))) (node (node (lf 109960827576454) (lf 3490139) (lf 7748461266753439596586) (lf 109960827576454)) (node (lf 133603213631667) (lf 7379508363183486566428) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092016033906830) (lf 972882532805312532) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952557) (lf 828743699054886924) (lf 17248952557) (lf 17248952557))) (node (node (lf 85771907383428) (lf 918823944650850332) (lf 7969885253729721565240) (lf 85771907383428)) (node (lf 100617327796375) (lf 1080976068271767592) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 1004418177570586674) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599027) (lf 6272631656766815633428) (lf 16980599027) (lf 16980599027))) (node (node (lf 270359) (lf 1080976071694614604) (lf 9003074065242245660740) (lf 270359)) (node (lf 1135011022429913244) (lf 7600869301964008489006) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 6241853521) (lf 1099000918718709842) (lf 6241853521) (lf 6241853521)) (node (lf 1056893) (lf 891794095449096212) (lf 1056893) (lf 1056893)))) (node (node (node (lf 4630683653) (lf 3309881) (lf 9003001990056021557284) (lf 4630683653)) (node (lf 58827831894059) (lf 100059853537304) (lf 58827831894059) (lf 58827831894059)) (node (lf 129207314784459) (lf 1004418174752014344) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846250187) (lf 7748461248061741924360) (lf 16846250187) (lf 16846250187))) (node (node (lf 9887797112474236461066) (lf 3260781) (lf 828760193340211250) (lf 9887797112474236461066)) (node (lf 64324987412517) (lf 7527172387765978988572) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965201) (lf 1004410480049553444) (lf 7583965201) (lf 7583965201)) (node (lf 16846315699) (lf 1098968476816801804) (lf 16846315699) (lf 16846315699))) (node (node (lf 31337759301641) (lf 117658683621416) (lf 8707836081472738623544) (lf 31337759301641)) (node (lf 31339638497305) (lf 112162266251316) (lf 31339638497305) (lf 31339638497305)) (node (lf 14564376776) (lf 1004421476508172344) (lf 14564376776) (lf 14564376776)) (node (lf 68727329235005) (lf 7748380189865518874644) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1564815) (lf 8043483056850111528976) (lf 972892974139195472) (lf 1564815)) (node (lf 11806492703664705568800) (lf 1080962874132135988) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990885) (lf 882780298318807048) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 9002983966861419020308) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 8707691956389057855526) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 1080973869248479256) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 42336231399437) (lf 107764957872140) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135039063399416036) (lf 882780299124572168) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 44531361882121) (lf 3219847) (lf 9002902918560800620594) (lf 44531361882121)) (node (lf 103915996995749) (lf 12214255656) (lf 103915996995749) (lf 103915996995749)) (node (lf 5973368853) (lf 882810541465698342) (lf 5973368853) (lf 5973368853)) (node (lf 7986667575) (lf 1062950674377408524) (lf 7986667575) (lf 7986667575))) (node (node (lf 3959644179) (lf 13423370312) (lf 909830484191166524) (lf 3959644179)) (node (lf 138001394393267) (lf 112162668904506) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029675210) (lf 122608700489796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664527069) (lf 801722102901522452) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 319523) (lf 7527172381168909221904) (lf 319523) (lf 319523)) (node (lf 1026930679425286276) (lf 927843783054721082) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693605) (lf 666607517010395144) (lf 7315693605) (lf 7315693605)) (node (lf 3178773) (lf 765702101975515172) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155655) (lf 3227941) (lf 7231970443788607258660) (lf 155655)) (node (lf 30239724216359) (lf 1134992876326060056) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453641) (lf 8043699260418551283784) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023655) (lf 7231871349203642138632) (lf 2023655) (lf 2023655))) (node (node (lf 40134926082057) (lf 3211601) (lf 1098969576328790054) (lf 40134926082057)) (node (lf 63225878470707) (lf 112160655638556) (lf 63225878470707) (lf 63225878470707)) (node (lf 129757137707210) (lf 860280997248581652) (lf 129757137707210) (lf 129757137707210)) (node (lf 16040911023) (lf 1098953083654373384) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161436819) (lf 10939269144) (lf 8117414170323392626744) (lf 14161436819)) (node (lf 9002857884217955877012) (lf 927841584031383592) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 972882534281707562) (lf 1761367) (lf 1761367)) (node (lf 2007225) (lf 115454224498700) (lf 2007225) (lf 2007225))) (node (node (lf 121506572230805) (lf 113260637044800) (lf 972885277557784644) (lf 121506572230805)) (node (lf 35738221977629) (lf 131955086458956) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053766861) (lf 1004423676739420234) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056439) (lf 7969840197942238478356) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335443) (lf 3408175) (lf 8707773020082839044132) (lf 1335443)) (node (lf 1035923583015338118) (lf 13825064984) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564270217) (lf 122604673400840) (lf 14564270217) (lf 14564270217)) (node (lf 1925227) (lf 6789203534629336137736) (lf 1925227) (lf 1925227))) (node (node (lf 1812045835) (lf 3440993) (lf 846770193803214890) (lf 1812045835)) (node (lf 8929043885775664726162) (lf 6863008536317934354460) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843434569) (lf 1098959680724000788) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986913395) (lf 81369229328396) (lf 7986913395) (lf 7986913395))) (node (node (lf 98966516703364) (lf 1080971123422527516) (lf 7969903268128231079992) (lf 98966516703364)) (node (lf 9076653869361651925158) (lf 1135020364117164072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 1062972119552196658) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 7231862348601457147924) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319067) (lf 1080983768276009050) (lf 1098987168514834502) (lf 1319067)) (node (lf 1564735) (lf 9297978763947629002798) (lf 1564735) (lf 1564735)) (node (lf 1585337443753263136) (lf 1062972122102333528) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 1056833) (lf 8707773011286746021908) (lf 1056833) (lf 1056833)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 7231889380094826070054) (lf 13221568645)) (node (lf 10994736881380117200906) (lf 963872580610506776) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8634058124478226456770) (lf 1062972116733624328) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1941613) (lf 9002839845076273135624) (lf 1941613) (lf 1941613))) (node (node (lf 3154255887) (lf 3375473) (lf 9002839868166017318962) (lf 3154255887)) (node (lf 64325524332597) (lf 9298059818845317169180) (lf 64325524332597) (lf 64325524332597)) (node (lf 50033618214931) (lf 122606553006116) (lf 50033618214931) (lf 50033618214931)) (node (lf 8389566579) (lf 972868784883023884) (lf 8389566579) (lf 8389566579))) (node (node (lf 48932092846101) (lf 131954482479144) (lf 9003074058645175894072) (lf 48932092846101)) (node (lf 11511056563710483300376) (lf 131953475846196) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 12765696388745191374874) (lf 1004410481660166204) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 114852675792886373586534460) (lf 9002758786880050085908) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 2214830105) (lf 918813493921382416) (lf 990910671452045392) (lf 2214830105)) (node (lf 680003) (lf 8855337974269622157364) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 990866690986311688) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 6567788577942053109796) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3227975) (lf 846767994779959334) (lf 13355786375)) (node (lf 11745419407) (lf 963883575726948376) (lf 11745419407) (lf 11745419407)) (node (lf 51132727140421) (lf 122609103093772) (lf 51132727140421) (lf 51132727140421)) (node (lf 1135039063399366860) (lf 8707745983091911983112) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 87970662170760) (lf 3383707) (lf 945853783786258482) (lf 87970662170760)) (node (lf 134702322573477) (lf 13690830888) (lf 134702322573477) (lf 134702322573477)) (node (lf 7852417093) (lf 105014501179430) (lf 7852417093) (lf 7852417093)) (node (lf 2023607) (lf 909830483788398604) (lf 2023607) (lf 2023607))) (node (node (lf 12550643867) (lf 13826023502) (lf 1062952873400860732) (lf 12550643867)) (node (lf 102816351084699) (lf 13422362688) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 1004421477313478724) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345131228) (lf 9002812830075578630164) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1368227) (lf 8855337954478412857360) (lf 1368227) (lf 1368227)) (node (lf 98530627489893313900199942) (lf 9298077849736501100602) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941733) (lf 8707529810309797806088) (lf 1941733) (lf 1941733)) (node (lf 3326229) (lf 6936777502612443775012) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 9002857874867945439268) (lf 1106053)) (node (lf 56628540153895) (lf 4295295000) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166948361) (lf 8043708267617806041160) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 7969741112153366380552) (lf 16040911015) (lf 16040911015))) (node (node (lf 79791760605869319544422404) (lf 3424597) (lf 9002983976757023670310) (lf 79791760605869319544422404)) (node (lf 92487031319405306755432466) (lf 131951865233436) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535523139655) (lf 882810540257738772) (lf 44535523139655) (lf 44535523139655)) (node (lf 70926084186193) (lf 8117540244724680163336) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 29139004497941) (lf 113262784528408) (lf 7453367412465659838520) (lf 29139004497941)) (node (lf 30239992635415) (lf 112155286831144) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104419557713788950) (lf 1099000916034355242) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17248755897) (lf 134148203872268) (lf 17248755897) (lf 17248755897))) (node (node (lf 121508719763613) (lf 131954482479168) (lf 7969939303522319876164) (lf 121508719763613)) (node (lf 11658630518499585720348) (lf 138552290541646) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 138553297944780) (lf 122610042732624) (lf 138553297944780) (lf 138553297944780)) (node (lf 2023663) (lf 7305793440084505690132) (lf 2023663) (lf 2023663)))) (node (node (node (lf 872488965) (lf 3227955) (lf 990882084149657636) (lf 872488965)) (node (lf 22542605918217) (lf 16912449560) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829174317131) (lf 860278797419986952) (lf 58829174317131) (lf 58829174317131)) (node (lf 8255266859) (lf 7969795155348894924808) (lf 8255266859) (lf 8255266859))) (node (node (lf 5033517067) (lf 3539297) (lf 972870983906623530) (lf 5033517067)) (node (lf 33538930286643) (lf 7527109337371195686940) (lf 33538930286643) (lf 33538930286643)) (node (lf 62127843434513) (lf 1004393987374891044) (lf 62127843434513) (lf 62127843434513)) (node (lf 7718199347) (lf 747687700647411724) (lf 7718199347) (lf 7718199347))) (node (node (lf 5838659603) (lf 1597480) (lf 972878680488017976) (lf 5838659603)) (node (lf 1515577) (lf 102266258800686) (lf 1515577) (lf 1515577)) (node (lf 5973401673) (lf 882810542673657912) (lf 5973401673) (lf 5973401673)) (node (lf 16846119099) (lf 7969732111551181389844) (lf 16846119099) (lf 16846119099))) (node (node (lf 1826977) (lf 702640708586242064) (lf 990902974870585418) (lf 1826977)) (node (lf 516143) (lf 6863008549512073887796) (lf 516143) (lf 516143)) (node (lf 827459) (lf 1099000919389798492) (lf 827459) (lf 827459)) (node (lf 3162371) (lf 990873288056635412) (lf 3162371) (lf 3162371)))) (node (node (node (lf 882795696851320965) (lf 3473729) (lf 6936777503711955402790) (lf 882795696851320965)) (node (lf 1053944579064422562) (lf 112155286831128) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8634058124478159274122) (lf 105014366601228) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314408012) (lf 846751502105542664) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 9731956871) (lf 3539313) (lf 9002857882564526833714) (lf 9731956871)) (node (lf 33538661720085) (lf 8855355975473992138780) (lf 33538661720085) (lf 33538661720085)) (node (lf 1089990970954113218) (lf 1004423674189283364) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443662517) (lf 1098976173398310924) (lf 16443662517) (lf 16443662517))) (node (node (lf 84628054144109948558278664) (lf 12080930868) (lf 7748515319844572790844) (lf 84628054144109948558278664)) (node (lf 33539064487979) (lf 109963377180726) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439131) (lf 972882535489667132) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067180253) (lf 7453250299084138692628) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 2214797329) (lf 109960827043856) (lf 1098999263142838352) (lf 2214797329)) (node (lf 1728707) (lf 9298077846437966217268) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 6124985639985762959368) (lf 1925315) (lf 1925315)) (node (lf 3260685) (lf 7453232293481722200100) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13355901063) (lf 3457353) (lf 7453367402570055188518) (lf 13355901063)) (node (lf 16174669969) (lf 1080983764853276696) (lf 16174669969) (lf 16174669969)) (node (lf 51132727140365) (lf 122609640030220) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211023) (lf 8117459179931387346952) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422740499) (lf 107212047712272) (lf 9002956961756329164850) (lf 3422740499)) (node (lf 134702859493557) (lf 16107044904) (lf 134702859493557) (lf 134702859493557)) (node (lf 7852499033) (lf 1004421475300212774) (lf 7852499033) (lf 7852499033)) (node (lf 16577781943) (lf 909834881834975244) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627467) (lf 16107462768) (lf 8117540273311982485564) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 14630469696) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389369947) (lf 1098986074036666436) (lf 8389369947) (lf 8389369947)) (node (lf 9335178535360133824700) (lf 7453313349478921994260) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 55528894308389) (lf 8855355968876922372112) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023060679) (lf 1080973869248479296) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443613413) (lf 6789140484234552836104) (lf 16443613413) (lf 16443613413)) (node (lf 3473689) (lf 7969795170742057713700) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1597573) (lf 3424553) (lf 7748515306650433257508) (lf 1597573)) (node (lf 56628540137479) (lf 117653515862040) (lf 56628540137479) (lf 56628540137479)) (node (lf 13490512069) (lf 9298239987019668127816) (lf 13490512069) (lf 13490512069)) (node (lf 1974503) (lf 6789167505832317108232) (lf 1974503) (lf 1974503))) (node (node (lf 79174032212100) (lf 3490135) (lf 9002812842170206535722) (lf 79174032212100)) (node (lf 133602945179827) (lf 7527055294175667142684) (lf 133602945179827) (lf 133602945179827)) (node (lf 1071978770998051014) (lf 81369229680660) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657395039200723024) (lf 9003074032256896827400) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 83417800140907063963435012) (lf 131954482479128) (lf 8117450199120411656248) (lf 83417800140907063963435012)) (node (lf 101717107957911) (lf 918844280247222312) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 1004410480989077554) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615707) (lf 1062970465587003404) (lf 8389615707) (lf 8389615707))) (node (node (lf 990895282853224602) (lf 963880284506996808) (lf 8707836088069808390212) (lf 990895282853224602)) (node (lf 139100906021021) (lf 131956025983066) (lf 139100906021021) (lf 139100906021021)) (node (lf 138553297830044) (lf 972892981051457618) (lf 138553297830044) (lf 138553297830044)) (node (lf 1958079) (lf 7969876226739257507860) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1409392645) (lf 3473719) (lf 9002956954059747770404) (lf 1409392645)) (node (lf 1333096278779019272) (lf 963869282075574296) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 99740291233317385788735498) (lf 860290892048072712) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726091) (lf 7231952413996934955016) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 3309923) (lf 9002983978956046925866) (lf 13624500363)) (node (lf 33538661834789) (lf 918820090991345692) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436448785) (lf 1004403882979688484) (lf 5436448785) (lf 5436448785)) (node (lf 16443662515) (lf 909817289648668684) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159239) (lf 10939269160) (lf 7969939296925250109496) (lf 12282159239)) (node (lf 35737953558553) (lf 100067638165556) (lf 35737953558553) (lf 35737953558553)) (node (lf 729113) (lf 105015709139000) (lf 729113) (lf 729113)) (node (lf 70926889558125) (lf 6789149498030877360148) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1826971) (lf 918813493921251344) (lf 8707836091368343273546) (lf 1826971)) (node (lf 11806208975238779568160) (lf 9297996781644673400884) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 876611) (lf 738665108095467528) (lf 876611) (lf 876611)) (node (lf 3285391) (lf 8117513229723985657876) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 7231952430489609371686) (lf 2617319431)) (node (lf 1433647) (lf 138546787123224) (lf 1433647) (lf 1433647)) (node (lf 59928820162635) (lf 105015306240012) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127639757) (lf 8707709954294892953608) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11745222791) (lf 3309941) (lf 8117450195821876772914) (lf 11745222791)) (node (lf 103916265447603) (lf 9298140883638609985564) (lf 103916265447603) (lf 103916265447603)) (node (lf 8929206034056095482002) (lf 860280998456541222) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443547829) (lf 909828284765110284) (lf 16443547829) (lf 16443547829))) (node (node (lf 84628054252200188107194376) (lf 12483584058) (lf 9002893916859104002108) (lf 84628054252200188107194376)) (node (lf 94905178124558541550665754) (lf 131953610063926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003407855819) (lf 1004411581708681284) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719037) (lf 6936777493816350752788) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 270353) (lf 7379508356586416799760) (lf 9003002015344788996178) (lf 270353)) (node (lf 112713432342661) (lf 918834384642506806) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 6936642379230459625480) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 9002758795676143108132) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13745036271623) (lf 3293515) (lf 8117450189224807006246) (lf 13745036271623)) (node (lf 16107552912) (lf 837755296490520604) (lf 16107552912) (lf 16107552912)) (node (lf 59928551661581) (lf 122610311200780) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449731119) (lf 7969903241739952013320) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 900809545336029200) (lf 9003001997752602951730) (lf 10134659219)) (node (lf 103915996881045) (lf 900818886352863272) (lf 103915996881045) (lf 103915996881045)) (node (lf 7852466197) (lf 1098983323579875366) (lf 7852466197) (lf 7852466197)) (node (lf 16577896633) (lf 1062957271447273484) (lf 16577896633) (lf 16577896633))) (node (node (lf 1286173) (lf 1080962877555081268) (lf 8707755023276515573828) (lf 1286173)) (node (lf 9224227823600260169882) (lf 113263120072776) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761933) (lf 972886383981690950) (lf 761933) (lf 761933)) (node (lf 1007727) (lf 8117396136133673811988) (lf 1007727) (lf 1007727))) (node (node (lf 88255274414891845003001860) (lf 8855364976076177129488) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486430125394151096454) (lf 1135019264605519936) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547813) (lf 738665111048454152) (lf 16443547813) (lf 16443547813)) (node (lf 3490077) (lf 7305739405685070168100) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155653) (lf 3522847) (lf 8117396144929766834212) (lf 155653)) (node (lf 1026919682161262724) (lf 918820090991050776) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933166964805) (lf 1135039055815114816) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798631) (lf 9002749773083725561864) (lf 7986798631) (lf 7986798631))) (node (node (lf 22541666230281) (lf 3457359) (lf 972868784883367974) (lf 22541666230281)) (node (lf 32439150206995) (lf 102265050841116) (lf 32439150206995) (lf 32439150206995)) (node (lf 130306960629957) (lf 1004392886789505044) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943823) (lf 972852292208951304) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161207443) (lf 13086556184) (lf 846777890384609336) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 100059853537320) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544200349672228290580) (lf 1004410480452206634) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 17248985305) (lf 990902974870536204) (lf 17248985305) (lf 17248985305))) (node (node (lf 85837127663781805736280084) (lf 102265520652346) (lf 8707773037675025088580) (lf 85837127663781805736280084)) (node (lf 33539064504349) (lf 113263388508236) (lf 33539064504349) (lf 33539064504349)) (node (lf 8389369885) (lf 1004418179181199434) (lf 8389369885) (lf 8389369885)) (node (lf 2105583) (lf 7453331363877431509012) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1204363) (lf 3260715) (lf 891802891542118436) (lf 1204363)) (node (lf 127005875364007) (lf 524312) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564270277) (lf 9298239990318203011150) (lf 14564270277) (lf 14564270277)) (node (lf 1876169) (lf 7969759126551875895304) (lf 1876169) (lf 1876169))) (node (node (lf 109960827576452) (lf 3318163) (lf 7969822195638356869162) (lf 109960827576452)) (node (lf 133602945163411) (lf 7527082315773431414812) (lf 133602945163411) (lf 133602945163411)) (node (lf 5436465229) (lf 1004421474092253204) (lf 5436465229) (lf 5436465229)) (node (lf 1974509) (lf 846758097832804364) (lf 1974509) (lf 1974509))) (node (node (lf 98966516703378) (lf 927831143905607708) (lf 8707755016679445807160) (lf 98966516703378)) (node (lf 135801968418983) (lf 963883575726948392) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191327264458147414166) (lf 972882534818578482) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599019) (lf 6567779561946705330196) (lf 16980599019) (lf 16980599019))) (node (node (lf 221207) (lf 1080976073842098252) (lf 972886377069412422) (lf 221207)) (node (lf 138551150198940) (lf 9297969756748374245422) (lf 138551150198940) (lf 138551150198940)) (node (lf 1585337443753328720) (lf 990910678095855704) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 8658067521) (lf 9002902902068126203924) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 9003074047650059616292) (lf 4630814725)) (node (lf 10994520702000933650442) (lf 900819985864507416) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 120410282221707) (lf 972882532000006152) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846250155) (lf 7969822176946659196936) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887797112474035109892) (lf 3309933) (lf 7969822200036403380274) (lf 9887797112474035109892)) (node (lf 64324987412501) (lf 7600959364060951412764) (lf 64324987412501) (lf 64324987412501)) (node (lf 101553901283135817486237712) (lf 1004411579561197604) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16309182643) (lf 828753594659684364) (lf 16309182643) (lf 16309182643))) (node (node (lf 31338296188949) (lf 117660831105064) (lf 9002983986652628320312) (lf 31338296188949)) (node (lf 35737953443865) (lf 113261777895476) (lf 35737953443865) (lf 35737953443865)) (node (lf 1794139) (lf 1062972119954849848) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 7969741118750436147220) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1826959) (lf 9664004112) (lf 990907372917112912) (lf 1826959)) (node (lf 565315) (lf 1135006070465888308) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 891787497707765768) (lf 1876163) (lf 1876163)) (node (lf 3227913) (lf 9003001981259928535060) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 9002839861568947552294) (lf 9597689991)) (node (lf 11745452199) (lf 927853678659469336) (lf 11745452199) (lf 11745452199)) (node (lf 59929625469003) (lf 122608700391436) (lf 59929625469003) (lf 59929625469003)) (node (lf 1080994218402152652) (lf 7748515291257270468616) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10035389081661512728584) (lf 3391869) (lf 909824986633027634) (lf 10035389081661512728584)) (node (lf 103915996995733) (lf 12482723880) (lf 103915996995733) (lf 103915996995733)) (node (lf 6241804357) (lf 1004410480183771174) (lf 6241804357) (lf 6241804357)) (node (lf 2023667) (lf 1098979471933243404) (lf 2023667) (lf 2023667))) (node (node (lf 6107389979) (lf 13691543628) (lf 8707773033276978577468) (lf 6107389979)) (node (lf 103916399583387) (lf 113262180548666) (lf 103916399583387) (lf 103916399583387)) (node (lf 8191345281055680184474) (lf 945863686705791044) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664527037) (lf 7748434233061047418900) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 352291) (lf 7600959357463881646096) (lf 352291) (lf 352291)) (node (lf 1026932878448541828) (lf 1080966172667019322) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852564549) (lf 7748299118475156291592) (lf 7852564549) (lf 7852564549)) (node (lf 3227925) (lf 7969759141945038684196) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548871) (lf 3260709) (lf 846766895268331556) (lf 548871)) (node (lf 25841275035655) (lf 327704) (lf 25841275035655) (lf 25841275035655)) (node (lf 48933166964745) (lf 8855355999663247949896) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892551) (lf 7305658325498614562824) (lf 1892551) (lf 1892551))) (node (node (lf 79790579942186610048679940) (lf 3244369) (lf 9002956955159259398182) (lf 79790579942186610048679940)) (node (lf 92484965266054652776169490) (lf 113260167282716) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1062970472097464516) (lf 1004400583371014164) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040714415) (lf 7969939270536971042824) (lf 16040714415) (lf 16040714415))) (node (node (lf 7748434236364146507923) (lf 13086752792) (lf 8707709980683172020280) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 1080963973643681832) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106587207) (lf 1004423674591936554) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443449529) (lf 118753162035212) (lf 16443449529) (lf 16443449529))) (node (node (lf 121508719730843) (lf 113262784528448) (lf 990899676335702084) (lf 121508719730843)) (node (lf 68723839311925) (lf 138552156323916) (lf 68723839311925) (lf 68723839311925)) (node (lf 121510733389981) (lf 1099000918181838922) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056431) (lf 8117414150532183326740) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597587) (lf 3440943) (lf 9002920925262728740900) (lf 1597587)) (node (lf 1035927981061849222) (lf 14362001432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 972888033719779464) (lf 1004384089891045384) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7315742795) (lf 6936777487219280986120) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885787659) (lf 3473761) (lf 882798990822244394) (lf 2885787659)) (node (lf 8929061900174174208146) (lf 7527091322972686172188) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 44535523123217) (lf 1098983322371915796) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852679251) (lf 972858889278226444) (lf 7852679251) (lf 7852679251))) (node (node (lf 1237015) (lf 1134996726765027356) (lf 8707773031077955321912) (lf 1237015)) (node (lf 9076653869361651925142) (lf 981902372551442472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 1098983324385181746) (lf 1777753) (lf 1777753)) (node (lf 16846315707) (lf 7305649324896429572116) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319063) (lf 1080983770423492698) (lf 8117540278809540624454) (lf 1319063)) (node (lf 532543) (lf 837765192497971246) (lf 532543) (lf 532543)) (node (lf 1585337443484827680) (lf 1098997069152944216) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 2105597) (lf 9002920916466635718676) (lf 2105597) (lf 2105597)))) (node (node (node (lf 11074183301) (lf 3375425) (lf 765703201487142950) (lf 11074183301)) (node (lf 102816082649227) (lf 1080966172666970136) (lf 102816082649227) (lf 102816082649227)) (node (lf 8043708269824413548682) (lf 1099000913752653832) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727060930637) (lf 7231970428395444469768) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5301739535) (lf 3457393) (lf 7231970451485188653106) (lf 5301739535)) (node (lf 31339638464533) (lf 7600977378459460927516) (lf 31339638464533) (lf 31339638464533)) (node (lf 102158438020456222074355730) (lf 1004418176631062564) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389566517) (lf 1098969576328445964) (lf 8389566517) (lf 8389566517))) (node (node (lf 31338296188937) (lf 138551552344104) (lf 7305793462074738245692) (lf 31338296188937)) (node (lf 12416639157) (lf 138550545711156) (lf 12416639157) (lf 12416639157)) (node (lf 12765696388745191309338) (lf 1004411581171810364) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 139105067245805) (lf 6789167512429386874900) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 2214830097) (lf 927820693310341136) (lf 1062968266563715152) (lf 2214830097)) (node (lf 1614019) (lf 7600977391653600460852) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1062924286097981448) (lf 1892547) (lf 1892547)) (node (lf 3178765) (lf 6789149506826970382372) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 7969840207837843128358) (lf 11208351879)) (node (lf 16040452263) (lf 1080977167783411736) (lf 16040452263) (lf 16040452263)) (node (lf 59928820162629) (lf 5369225228) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 9002893888271801679880) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 3408255) (lf 972875381953134642) (lf 1204243)) (node (lf 134702322573461) (lf 13825065000) (lf 134702322573461) (lf 134702322573461)) (node (lf 5570600981) (lf 945860936248999974) (lf 5570600981) (lf 5570600981)) (node (lf 16577880279) (lf 103359462211596) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698127515) (lf 14362632278) (lf 1098981670956695612) (lf 14698127515)) (node (lf 138001260109995) (lf 13690830912) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 1004423676336767044) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131196) (lf 6936804515414115024916) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1400995) (lf 9298059812248247402512) (lf 1400995) (lf 1400995)) (node (lf 98531217785703672605851654) (lf 9298239979323086733370) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007269) (lf 9002677715489687502856) (lf 2007269) (lf 2007269)) (node (lf 3375385) (lf 7231925407792333471780) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 7305793448880598712356) (lf 1138821)) (node (lf 30239724199943) (lf 109955994943512) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933703852041) (lf 8855365006862502707272) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781959) (lf 8117315064743311228936) (lf 16577781959) (lf 16577781959))) (node (node (lf 79791760605869320014209028) (lf 3359063) (lf 9003001991155533185062) (lf 79791760605869320014209028)) (node (lf 92487031319406406267060242) (lf 138548935098396) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12322920481182758551566) (lf 1004410478975811604) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1657395039200723052) (lf 8707836055084459556872) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1946361877) (lf 117658683621400) (lf 882806687403638840) (lf 1946361877)) (node (lf 65424633258023) (lf 113254932676648) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104419557713690646) (lf 1004403883919212594) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1777849) (lf 990910671452045324) (lf 1777849) (lf 1777849))) (node (node (lf 121508719730837) (lf 138549404860480) (lf 8117513256112264724548) (lf 121508719730837)) (node (lf 11658900734477227950108) (lf 119861129461846) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 121510666272924) (lf 122610311200848) (lf 121510666272924) (lf 121510666272924)) (node (lf 2023647) (lf 7453367392674450538516) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1409359877) (lf 3277107) (lf 1062939679261327396) (lf 1409359877)) (node (lf 31338833174537) (lf 98960341893144) (lf 31338833174537) (lf 31338833174537)) (node (lf 99739700883462732043010058) (lf 1004393985495842824) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7181262891) (lf 8117369107938839773192) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 3162467) (lf 990885382684540970) (lf 11476787339)) (node (lf 31339638579237) (lf 8855274910680699322396) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436448841) (lf 860280998322323492) (lf 5436448841) (lf 5436448841)) (node (lf 16577896691) (lf 828752495148040204) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838921751) (lf 107214061027368) (lf 990893079265935416) (lf 5838921751)) (node (lf 31339772813353) (lf 11677466670) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973401625) (lf 1004410481391730744) (lf 5973401625) (lf 5973401625)) (node (lf 9298289549712696230074) (lf 8117306064141126238228) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269911) (lf 79167521751056) (lf 1062960569982255178) (lf 1269911)) (node (lf 1564859) (lf 819754092523339828) (lf 1564859) (lf 1564859)) (node (lf 876647) (lf 1099008064269221996) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 1062930883168305172) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3506497) (lf 7231925408891845099558) (lf 1105927)) (node (lf 1053937981793255562) (lf 113254932676632) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1679437) (lf 122606552645644) (lf 1679437) (lf 1679437)) (node (lf 13429788191944845590604) (lf 7748479262460251439112) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11745239183) (lf 3178869) (lf 7453367409167124955186) (lf 11745239183)) (node (lf 64325524299813) (lf 9298077833243826683932) (lf 64325524299813) (lf 64325524299813)) (node (lf 981902380672499858) (lf 1062954526426628132) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104664576181) (lf 846777889042399244) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84628054252200188107210772) (lf 12080144436) (lf 7969876248729490063420) (lf 84628054252200188107210772)) (node (lf 33539064422427) (lf 112162400469046) (lf 33539064422427) (lf 33539064422427)) (node (lf 138003542139083) (lf 1004421476776607804) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067180221) (lf 765693305882492948) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 4362346521) (lf 112159850332176) (lf 1099008059235991632) (lf 4362346521)) (node (lf 1613893) (lf 8855364995867386429492) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 6272559592575707807752) (lf 1925283) (lf 1925283)) (node (lf 3293453) (lf 747687703466000420) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13356032135) (lf 3162443) (lf 882796791798988838) (lf 13356032135)) (node (lf 1425552) (lf 1135026961187029016) (lf 1425552) (lf 1425552)) (node (lf 59928820162573) (lf 118760074313740) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584210991) (lf 8707754990291166740488) (lf 7584210991) (lf 7584210991))) (node (node (lf 3422773267) (lf 10939924496) (lf 8117540267814424346674) (lf 3422773267)) (node (lf 101716973625493) (lf 16912449576) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241853461) (lf 990896932522786854) (lf 6241853461) (lf 6241853461)) (node (lf 16577650871) (lf 107757508788236) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111115) (lf 16912769148) (lf 9002983988851651575868) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 16107044928) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241869853) (lf 1099000917779185732) (lf 6241869853) (lf 6241869853)) (node (lf 9445872510601273245884) (lf 828743700665794580) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10773132748219717271556) (lf 9298077826646756917264) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 118211393151111) (lf 1135017065582231616) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906676933) (lf 6936714436824497684488) (lf 15906676933) (lf 15906676933)) (node (lf 3490073) (lf 9002812838871671652388) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138823) (lf 3457321) (lf 7969876235535350530084) (lf 1138823)) (node (lf 88859811120685952419553314) (lf 131948911853592) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 110514274869385) (lf 8855365009061525962828) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175128777) (lf 6936741458422261956616) (lf 16175128777) (lf 16175128777))) (node (node (lf 900799099506311300) (lf 3359067) (lf 6936804527508742930474) (lf 900799099506311300)) (node (lf 102816485367955) (lf 6715425576528734748700) (lf 102816485367955) (lf 102816485367955)) (node (lf 999912930287337614) (lf 105013293219860) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1657395039200706640) (lf 738671705165299724) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 99516339626131) (lf 10940022812) (lf 8707746009480191049784) (lf 99516339626131)) (node (lf 135802102669491) (lf 927851479636181032) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164807) (lf 1004411580500721714) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615675) (lf 1098999263142838284) (lf 8389615675) (lf 8389615675))) (node (node (lf 990895282651873428) (lf 1080973872671359048) (lf 9002983993249698086980) (lf 990895282651873428)) (node (lf 139100905971869) (lf 138553095848026) (lf 139100905971869) (lf 139100905971869)) (node (lf 1827035) (lf 1004421478253002834) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 8117450179329202356244) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2483134469) (lf 3506487) (lf 8117540260117842952228) (lf 2483134469)) (node (lf 1333096278779002888) (lf 981883680853491736) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 120410416455883) (lf 1004410478170505224) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726059) (lf 7305739390291907379208) (lf 15906726059) (lf 15906726059))) (node (node (lf 909820593553129611) (lf 3342691) (lf 9003001993354556440618) (lf 909820593553129611)) (node (lf 33538661834773) (lf 927827290380304412) (lf 33538661834773) (lf 33538661834773)) (node (lf 7583965257) (lf 860290893927120932) (lf 7583965257) (lf 7583965257)) (node (lf 16577880275) (lf 90165322481676) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642887) (lf 109964249595944) (lf 8117513249515194957880) (lf 14429642887)) (node (lf 31339772715033) (lf 102266661453876) (lf 31339772715033) (lf 31339772715033)) (node (lf 5973286937) (lf 122607895183416) (lf 5973286937) (lf 5973286937)) (node (lf 70926889558077) (lf 6936723450620822208532) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1237135) (lf 927820693310210064) (lf 9002983996548232970314) (lf 1237135)) (node (lf 11806492703664705601592) (lf 900818886352961588) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 106994141370981130044981282) (lf 747672307484426248) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 9002956945263654748180) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 828753596270444582) (lf 4764803079)) (node (lf 25841409253391) (lf 918844280247222296) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388921869) (lf 105015708942348) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104396091597) (lf 9002857859474782650376) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13892706439) (lf 3252619) (lf 8707746006181656166450) (lf 13892706439)) (node (lf 101716973740197) (lf 9298239962830412316700) (lf 101716973740197) (lf 101716973740197)) (node (lf 6241853523) (lf 860285396503117862) (lf 6241853523) (lf 6241853523)) (node (lf 139104664461493) (lf 101160438923276) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1269787) (lf 1335360) (lf 7453376421863937851452) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 138550679928886) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 120410684874907) (lf 909834889686761540) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224653533) (lf 7231925398996240449556) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 532513) (lf 7527082309176361648144) (lf 9003002018643323879512) (lf 532513)) (node (lf 1026932878649893058) (lf 8855401025763917086774) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876069) (lf 7231790284410349322248) (lf 1876069) (lf 1876069)) (node (lf 3490065) (lf 6789167521225479897124) (lf 3490065) (lf 3490065)))) (node (node (node (lf 22541666164743) (lf 3342667) (lf 8707745999584586399782) (lf 22541666164743)) (node (lf 16107552912) (lf 918820090991149084) (lf 16107552912) (lf 16107552912)) (node (lf 59929625468941) (lf 129755190755340) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194347) (lf 8117477194329896861704) (lf 16175194347) (lf 16175194347))) (node (node (lf 10403094675) (lf 900827137522073616) (lf 9003074055346641010738) (lf 10403094675)) (node (lf 134702859460773) (lf 927840484519739432) (lf 134702859460773) (lf 134702859460773)) (node (lf 7852499013) (lf 1099000915765919782) (lf 7852499013) (lf 7852499013)) (node (lf 2023641) (lf 1098986069003108364) (lf 2023641) (lf 2023641))) (node (node (lf 33537050976269) (lf 1080971125033140276) (lf 9002902928456405270596) (lf 33537050976269)) (node (lf 1548349) (lf 117661166649416) (lf 1548349) (lf 1548349)) (node (lf 1024093) (lf 1004421477447696454) (lf 1024093) (lf 1024093)) (node (lf 974959) (lf 8707691946493453205524) (lf 974959) (lf 974959))) (node (node (lf 10773348927598900822020) (lf 10469212184) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8486466154191170060422) (lf 981897974504865856) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369543845) (lf 7748371176069194350600) (lf 15369543845) (lf 15369543845)) (node (lf 3522845) (lf 7453313358275015016484) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 286725) (lf 3178789) (lf 8707691955289546227748) (lf 286725)) (node (lf 1026919682161262724) (lf 981870486713761816) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 40136939708425) (lf 7600977402648716738632) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 6272640657369000624136) (lf 6912794663) (lf 6912794663))) (node (node (lf 40133852274697) (lf 3490127) (lf 990883183661285414) (lf 40133852274697)) (node (lf 63225878454323) (lf 10469507100) (lf 63225878454323) (lf 63225878454323)) (node (lf 120960038027460) (lf 860278798225293332) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040943791) (lf 990866690986868744) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013756563) (lf 1335320) (lf 7748479288848530505784) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 900819985864507432) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308438262711205908) (lf 105014769614890) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 17248985273) (lf 1062960569982205964) (lf 17248985273) (lf 17248985273))) (node (node (lf 85837127663781805736280076) (lf 1135009371618508858) (lf 9002920942854914785348) (lf 85837127663781805736280076)) (node (lf 68723570860085) (lf 117661435084876) (lf 68723570860085) (lf 68723570860085)) (node (lf 6241755165) (lf 972888583004946506) (lf 6241755165) (lf 6241755165)) (node (lf 2105567) (lf 846758099175309332) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1335435) (lf 3309867) (lf 7969885242734605287460) (lf 1335435)) (node (lf 819750800901554310) (lf 13422362648) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502109321) (lf 122610311200831) (lf 119310502109321) (lf 119310502109321)) (node (lf 1974473) (lf 8117333079141820743688) (lf 1974473) (lf 1974473))) (node (node (lf 1138699) (lf 3375457) (lf 8707691958588081111082) (lf 1138699)) (node (lf 6863008549520194945170) (lf 8855247889082935050268) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535523155985) (lf 1004423673115541524) (lf 44535523155985) (lf 44535523155985)) (node (lf 2105585) (lf 882786895388639244) (lf 2105585) (lf 2105585))) (node (node (lf 98966046916740) (lf 981874339434151964) (lf 9002902921859335503928) (lf 98966046916740)) (node (lf 135801968320663) (lf 981897974504865832) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 1004421476105519154) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599003) (lf 6789140490831622602772) (lf 16980599003) (lf 16980599003))) (node (node (lf 188431) (lf 1080977171206242382) (lf 990900775847329862) (lf 188431)) (node (lf 1135011022429913244) (lf 6863008546213539004462) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1585317652275527712) (lf 1004423677678944344) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 1056881) (lf 909808493958610964) (lf 1056881) (lf 1056881)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 6789167522324991524902) (lf 10000343173)) (node (lf 10994736881380318601250) (lf 1135007169977434136) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 129206375243915) (lf 1004421473286946824) (lf 129206375243915) (lf 129206375243915)) (node (lf 15772246187) (lf 8117396129536604045320) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887797112474236461060) (lf 3342701) (lf 8117396152626348228658) (lf 9887797112474236461060)) (node (lf 33538930286629) (lf 8043681221830785957916) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728595) (lf 1004413778584485924) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 846767993437601804) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31337759285257) (lf 119859854393384) (lf 8707854095871248138296) (lf 31337759285257)) (node (lf 11511056563710617616424) (lf 117659824472116) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 51133398278219) (lf 1099000916973879352) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658288700) (lf 8117315071340380995604) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8191210140627507527822) (lf 810727101253877776) (lf 1062964968028782672) (lf 8191210140627507527822)) (node (lf 581699) (lf 7527172400960118521908) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 74772159496200) (lf 1876131) (lf 1876131)) (node (lf 3260681) (lf 9003074038853966594068) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 7231970444888118886438) (lf 10134560903)) (node (lf 11745452175) (lf 963882476215304216) (lf 11745452175) (lf 11745452175)) (node (lf 51132458688525) (lf 108864469516300) (lf 51132458688525) (lf 51132458688525)) (node (lf 1135039063399416012) (lf 7969876220142187741192) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 9731956873) (lf 3416479) (lf 7969903264829696196658) (lf 9731956873)) (node (lf 134702859460787) (lf 524328) (lf 134702859460787) (lf 134702859460787)) (node (lf 7852499027) (lf 891817740720455718) (lf 7852499027) (lf 7852499027)) (node (lf 2023655) (lf 882808885621522444) (lf 2023655) (lf 2023655))) (node (node (lf 10537361555) (lf 13690830915) (lf 972880879511273532) (lf 10537361555)) (node (lf 138001394393259) (lf 131953878499386) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029675162) (lf 1004418178778546244) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664395965) (lf 7969795161945964691476) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 417827) (lf 7896107262643771342864) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 1135009369000771642) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 7969660047360073564168) (lf 7852564517) (lf 7852564517)) (node (lf 3277077) (lf 9002776810074652622884) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 155659) (lf 3309861) (lf 7969840206738331500580) (lf 155659)) (node (lf 56628003282983) (lf 98959536488472) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933703852101) (lf 9298077857433082495048) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892519) (lf 747672310303211528) (lf 1892519) (lf 1892519))) (node (node (lf 79791760533807327459983364) (lf 3162451) (lf 8117540261217354580006) (lf 79791760533807327459983364)) (node (lf 92487031319406406334308386) (lf 117658213859356) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 129757137707204) (lf 1004403881905946644) (lf 129757137707204) (lf 129757137707204)) (node (lf 8855513644349823500462) (lf 8117513223126915891208) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1220629) (lf 109964249595928) (lf 9002857885863061717048) (lf 1220629)) (node (lf 1499191) (lf 927843783054671912) (lf 1499191) (lf 1499191)) (node (lf 12618104419557713788998) (lf 1062954526829281322) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2105561) (lf 120952453726220) (lf 2105561) (lf 2105561))) (node (node (lf 103914654638229) (lf 119857706909760) (lf 1062957271447371844) (lf 103914654638229)) (node (lf 68723839311901) (lf 119860592590926) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053766813) (lf 122609640030288) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056415) (lf 8707709960891962720276) (lf 2056415) (lf 2056415)))) (node (node (node (lf 7158066364012550996100) (lf 3457327) (lf 945846087204864036) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 14630469656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 860277697908342792) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 7231925392399170682888) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033271307) (lf 3490145) (lf 7969876238833885413418) (lf 5033271307)) (node (lf 8929061901273685835922) (lf 837755296893321244) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7583965263) (lf 1099000914557960212) (lf 7583965263) (lf 7583965263)) (node (lf 7852679219) (lf 1062930883167813644) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691192343) (lf 1335336) (lf 9002920936257845018680) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 98967723868206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729175) (lf 1099000916571226162) (lf 729175) (lf 729175)) (node (lf 16846250203) (lf 738671708118220820) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319055) (lf 1135039058432458864) (lf 8707836089169320017990) (lf 1319055)) (node (lf 516155) (lf 963865983540789294) (lf 516155) (lf 516155)) (node (lf 843877) (lf 1099000919121363032) (lf 843877) (lf 843877)) (node (lf 17249050865) (lf 945837291111841812) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221666949) (lf 3408193) (lf 7969759143044550311974) (lf 13221666949)) (node (lf 129204361715851) (lf 1135009369000722456) (lf 129204361715851) (lf 129204361715851)) (node (lf 8634004080183119200394) (lf 105013292728332) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429788193594314408036) (lf 7305757404690416893960) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301985295) (lf 3482023) (lf 846774591849726002) (lf 5301985295)) (node (lf 64325255864357) (lf 7896125283639350624284) (lf 64325255864357) (lf 64325255864357)) (node (lf 133605361377491) (lf 972882533879054372) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936101522781798452) (lf 882803388063301644) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 48932092846089) (lf 11678277678) (lf 7453367414664683094076) (lf 48932092846089)) (node (lf 12416630964) (lf 102266795671606) (lf 12416630964) (lf 12416630964)) (node (lf 121510733439179) (lf 105015977574460) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245789) (lf 6936741465019331723284) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 4362346525) (lf 1080943082922639376) (lf 1098997064119550032) (lf 4362346525)) (node (lf 1630403) (lf 7896125296833490157620) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 1098953083653816328) (lf 1892515) (lf 1892515)) (node (lf 3195149) (lf 6936723459416915230756) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355835527) (lf 3342663) (lf 8117414160427787976742) (lf 13355835527)) (node (lf 131403384971407) (lf 1080981565829988376) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388872717) (lf 14965932044) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211051) (lf 891787498379329544) (lf 7584211051) (lf 7584211051))) (node (node (lf 3422724115) (lf 3506559) (lf 990889780731052082) (lf 3422724115)) (node (lf 103916265447589) (lf 14362001448) (lf 103916265447589) (lf 103916265447589)) (node (lf 7852417045) (lf 1004418176765280294) (lf 7852417045) (lf 7852417045)) (node (lf 16577880247) (lf 972880879511109644) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627475) (lf 14362894422) (lf 7969939299124273365052) (lf 12550627475)) (node (lf 138001260109979) (lf 13825065024) (lf 138001260109979) (lf 138001260109979)) (node (lf 761947) (lf 1062957277017636932) (lf 761947) (lf 761947)) (node (lf 9445872513900345000124) (lf 7231952420594004721684) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1466531) (lf 7600977371862391160848) (lf 1466531) (lf 1466531)) (node (lf 98531217821732469624815622) (lf 918844280247222336) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876165) (lf 6272631650169745866760) (lf 1876165) (lf 1876165)) (node (lf 3408153) (lf 7305712384087305895972) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 7453367401470543560740) (lf 1204357)) (node (lf 56628540203047) (lf 112155286634520) (lf 56628540203047) (lf 56628540203047)) (node (lf 12101460473106039095304) (lf 9298086864632337252424) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16577781927) (lf 8707610875103090622472) (lf 16577781927) (lf 16577781927))) (node (node (lf 110510650499207) (lf 3408215) (lf 9003074048749571244070) (lf 110510650499207)) (node (lf 102816619602099) (lf 6641611578635998052380) (lf 102816619602099) (lf 102816619602099)) (node (lf 12322920481182758518798) (lf 1004411578487455764) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1657386792662171728) (lf 9002983960264349253640) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3556974613) (lf 117660831105048) (lf 7748515317645549535288) (lf 3556974613)) (node (lf 93696104730989123407757334) (lf 117653516058664) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 1004406082942500914) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153056760913395896) (lf 1062968266563715084) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 846764701413228692) (lf 927851485340483656) (lf 9002956971651933814852) (lf 846764701413228692)) (node (lf 103916399665309) (lf 131955757547606) (lf 103916399665309) (lf 103916399665309)) (node (lf 138553297944732) (lf 134153237332048) (lf 138553297944732) (lf 138553297944732)) (node (lf 2023615) (lf 882786896194338836) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2483101701) (lf 3309875) (lf 1098968476817162276) (lf 2483101701)) (node (lf 31338833158153) (lf 900818886352863256) (lf 31338833158153) (lf 31338833158153)) (node (lf 99740291179273090748661770) (lf 860288693024784392) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040960235) (lf 9002812823478508863496) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476885643) (lf 3195235) (lf 1062942977796210730) (lf 11476885643)) (node (lf 31339638579221) (lf 9297996768450533867548) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843418185) (lf 1004400584444756004) (lf 62127843418185) (lf 62127843418185)) (node (lf 16846332147) (lf 846766893925957644) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159251) (lf 100066497314856) (lf 1062950674377605176) (lf 12282159251)) (node (lf 31339772813337) (lf 109962840309806) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106505241) (lf 1004411580903374904) (lf 48934106505241) (lf 48934106505241)) (node (lf 2072701) (lf 9002749779680795328532) (lf 2072701) (lf 2072701))) (node (node (lf 1269903) (lf 9663873040) (lf 1098989367538090058) (lf 1269903)) (node (lf 1564855) (lf 9297978767246163886132) (lf 1564855) (lf 1564855)) (node (lf 942183) (lf 1099008066416705644) (lf 942183) (lf 942183)) (node (lf 3219847) (lf 1098959680724140052) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 9002812839971183280166) (lf 1006706695)) (node (lf 1053944578863022218) (lf 117653516058648) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535388921925) (lf 105014500835340) (lf 44535388921925) (lf 44535388921925)) (node (lf 13429788193594314358860) (lf 7969840191345168711688) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13892722831) (lf 3228021) (lf 882803388868755506) (lf 13892722831)) (node (lf 64325524299797) (lf 8043708243428550230044) (lf 64325524299797) (lf 64325524299797)) (node (lf 1089988771729391762) (lf 1098983323445657636) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980549861) (lf 882806686598234124) (lf 16980549861) (lf 16980549861))) (node (node (lf 84628054252196339615170568) (lf 12215148598) (lf 8117450201319434911804) (lf 84628054252196339615170568)) (node (lf 32439015923739) (lf 113261912113206) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733373595) (lf 1062954528037240892) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067049149) (lf 9002776801278559600660) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 270361) (lf 113259361976336) (lf 8117540285406610391122) (lf 270361)) (node (lf 5167980613) (lf 9298122882434240004148) (lf 5167980613) (lf 5167980613)) (node (lf 1990851) (lf 6567707497755597504520) (lf 1990851) (lf 1990851)) (node (lf 3326221) (lf 7969741127546529169444) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7305658333200028598407) (lf 3195211) (lf 7748515307749944885286) (lf 7305658333200028598407)) (node (lf 1966254) (lf 10469310492) (lf 1966254) (lf 1966254)) (node (lf 59929625468997) (lf 122610042732556) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449960527) (lf 9002902895471056437256) (lf 7449960527) (lf 7449960527))) (node (node (lf 5570453523) (lf 9664225296) (lf 8707836078174203740210) (lf 5570453523)) (node (lf 134702591025317) (lf 819754091852234792) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852466245) (lf 1004423674323501094) (lf 7852466245) (lf 7852466245)) (node (lf 2023669) (lf 972885277557686284) (lf 2023669) (lf 2023669))) (node (node (lf 14698373275) (lf 900827139535339566) (lf 891820483728162884) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 16912449600) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241869853) (lf 122608834707526) (lf 6241869853) (lf 6241869853)) (node (lf 1056879) (lf 7748461254658811691028) (lf 1056879) (lf 1056879))) (node (node (lf 10773348927599102173218) (lf 7896134284241535614992) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8486466157489772093634) (lf 927853678659469376) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906676901) (lf 7231862342004387381256) (lf 15906676901) (lf 15906676901)) (node (lf 3391773) (lf 6936804524210208047140) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 8117450188125295378468) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 12080021528) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270279) (lf 8855419052257054507084) (lf 14564270279) (lf 14564270279)) (node (lf 1892553) (lf 7231889363602151653384) (lf 1892553) (lf 1892553))) (node (node (lf 900799099506311300) (lf 3391835) (lf 7231952432688632627242) (lf 900799099506311300)) (node (lf 133603213615283) (lf 6862999529118679597084) (lf 133603213615283) (lf 133603213615283)) (node (lf 1071978770998050958) (lf 122605479264276) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194349) (lf 747678904554258444) (lf 16175194349) (lf 16175194349))) (node (node (lf 99516339626117) (lf 837759151358033948) (lf 9002893914660080746552) (lf 99516339626117)) (node (lf 101717107859607) (lf 1080973869248479272) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 1004413779524010034) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255332443) (lf 1099008059235991564) (lf 8255332443) (lf 8255332443))) (node (node (lf 990895282853224596) (lf 1080973874818842696) (lf 8707854102468317904964) (lf 990895282853224596)) (node (lf 103916332548252) (lf 138554572243056) (lf 103916332548252) (lf 103916332548252)) (node (lf 1827031) (lf 1004423677276291154) (lf 1827031) (lf 1827031)) (node (lf 2105473) (lf 8707745989688981749780) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630618117) (lf 3178809) (lf 8707836070477622345764) (lf 4630618117)) (node (lf 1400875) (lf 1080962874132037656) (lf 1400875) (lf 1400875)) (node (lf 129206509478091) (lf 1004413776705437704) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943819) (lf 7453313342881852227592) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887580933094851559428) (lf 3178861) (lf 6936804531906789441586) (lf 9887580933094851559428)) (node (lf 64325524299827) (lf 1080949679992602652) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436416017) (lf 1004406082002976804) (lf 5436416017) (lf 5436416017)) (node (lf 16577880243) (lf 972867685371379724) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429905047) (lf 112161125400616) (lf 9002956965054864048184) (lf 14429905047)) (node (lf 35737953542185) (lf 12080119860) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973286937) (lf 1004418177973239864) (lf 5973286937) (lf 5973286937)) (node (lf 68727329366109) (lf 7231871355800711905300) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1564823) (lf 85771570872336) (lf 8707854105766852788298) (lf 1564823)) (node (lf 96718788228421268288241696) (lf 918833285130879028) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892581) (lf 828737101985054728) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 8117540251321749930004) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617368583) (lf 3227973) (lf 7969822193439333613606) (lf 2617368583)) (node (lf 61026049810471) (lf 927851479636181016) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132458688581) (lf 122607894986764) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104127590605) (lf 7305793433487435923464) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13892968591) (lf 3449251) (lf 9002893911361545863218) (lf 13892968591)) (node (lf 101716973740181) (lf 11677319208) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973368901) (lf 860288695038050342) (lf 5973368901) (lf 5973368901)) (node (lf 1135041812513980596) (lf 972878680487821324) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3959660571) (lf 1597504) (lf 891816085681651772) (lf 3959660571)) (node (lf 103916399648939) (lf 12482773050) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003407855771) (lf 1004413780731969604) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224653501) (lf 7305712375291212873748) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10805813393) (lf 7600869285471334072336) (lf 9003074076237361938520) (lf 10805813393)) (node (lf 918844288368394372) (lf 900822184887844922) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7852630117) (lf 7305577260705321746440) (lf 7852630117) (lf 7852630117)) (node (lf 3522833) (lf 6936741473815424745508) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40133852209159) (lf 3359055) (lf 9002893904764476096550) (lf 40133852209159)) (node (lf 1966224) (lf 927827290380107804) (lf 1966224) (lf 1966224)) (node (lf 121509793849541) (lf 129757338238988) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194343) (lf 8707773004689676255240) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013707411) (lf 927831143100301328) (lf 7231970454783723536440) (lf 12013707411)) (node (lf 134702859460757) (lf 963869282075574312) (lf 134702859460757) (lf 134702859460757)) (node (lf 6241689621) (lf 1004400584847409194) (lf 6241689621) (lf 6241689621)) (node (lf 2023609) (lf 108857020432396) (lf 2023609) (lf 2023609))) (node (node (lf 51129237020685) (lf 1135006070465912884) (lf 909834882237677636) (lf 51129237020685)) (node (lf 35738222026805) (lf 119860189937736) (lf 35738222026805) (lf 35738222026805)) (node (lf 761885) (lf 1004423676470984774) (lf 761885) (lf 761885)) (node (lf 14093889000144529899582) (lf 9002839851673342902292) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 98967120789636) (lf 837755296490422296) (lf 98967120789636) (lf 98967120789636)) (node (lf 8486466157489704943750) (lf 1080977167783411776) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 7969732104954111623176) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 828752496758816804) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90119) (lf 3195173) (lf 9002839860469435924516) (lf 90119)) (node (lf 1368103) (lf 1080949679992307736) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 7896125307828606435400) (lf 48933703852103) (lf 48933703852103)) (node (lf 1958119) (lf 6936723444023752441864) (lf 1958119) (lf 1958119))) (node (node (lf 40134926016521) (lf 3539279) (lf 1062940778772955174) (lf 40134926016521)) (node (lf 32439284424723) (lf 109961632350236) (lf 32439284424723) (lf 32439284424723)) (node (lf 129756131049668) (lf 1004393986301149204) (lf 129756131049668) (lf 129756131049668)) (node (lf 16040911055) (lf 1062924286098538504) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161240211) (lf 1597464) (lf 7969840217733447778360) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 918834384642424872) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308438262711091220) (lf 1004418177033715754) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 2007257) (lf 1098989367538040844) (lf 2007257) (lf 2007257))) (node (node (lf 103914386186389) (lf 112161125400640) (lf 945863679390908484) (lf 103914386186389)) (node (lf 68723570860061) (lf 119860458373196) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389369885) (lf 1004421477716131914) (lf 8389369885) (lf 8389369885)) (node (lf 2105535) (lf 7748479269057321205780) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1597579) (lf 3359023) (lf 9002902910864219226148) (lf 1597579)) (node (lf 1035927981531652258) (lf 13690830872) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13490495625) (lf 105012487356424) (lf 13490495625) (lf 13490495625)) (node (lf 131956832239816) (lf 9002776794681489833992) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 1006739467) (lf 3408225) (lf 7231970447087142141994) (lf 1006739467)) (node (lf 8929061901273753084066) (lf 9297969746852769595420) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5436465225) (lf 1062954525352886292) (lf 5436465225) (lf 5436465225)) (node (lf 1990771) (lf 909808493555515404) (lf 1990771) (lf 1990771))) (node (node (lf 810733704834072708) (lf 1080953531236483100) (lf 909828285167910968) (lf 810733704834072708)) (node (lf 7010591510958326464662) (lf 1080977167783411752) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 1004423675128807474) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980598971) (lf 6936714443421567451156) (lf 16980598971) (lf 16980598971))) (node (node (lf 10551816850932691550222) (lf 1080981571400237142) (lf 1062958370958999622) (lf 10551816850932691550222)) (node (lf 138551150149788) (lf 819750793988456494) (lf 138551150149788) (lf 138551150149788)) (node (lf 1585337443753328672) (lf 1062968272133914712) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 8657969217) (lf 7969903248337021779988) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11074084997) (lf 3277117) (lf 6936741474914936373286) (lf 11074084997)) (node (lf 10994736874783047434250) (lf 102258876825624) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 129207314800843) (lf 1004423672310235144) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444023324234301610) (lf 8707691939896383438856) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171471) (lf 3285391) (lf 8707691962986127622194) (lf 1171471)) (node (lf 33538930286613) (lf 8855337961075482624028) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107619411) (lf 105014366961700) (lf 6107619411) (lf 6107619411)) (node (lf 2007157) (lf 91264834125836) (lf 2007157) (lf 2007157))) (node (node (lf 48929945329673) (lf 131952334995496) (lf 9003002001051137835064) (lf 48929945329673)) (node (lf 11511025036863824265240) (lf 119858847760436) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12765561280206010400794) (lf 882810542942093372) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 114852675792889672121417788) (lf 8707610881700160389140) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1318945) (lf 900799095143464976) (lf 1098993765584617552) (lf 1318945)) (node (lf 614467) (lf 7600959377255090946100) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 972852292208394248) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 6272640672762163413028) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3211591) (lf 7305757421183091310630) (lf 11208302727)) (node (lf 16040452267) (lf 1080976068271767576) (lf 16040452267) (lf 16040452267)) (node (lf 59928551710733) (lf 111063492804620) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135037413930598604) (lf 8117450172732132589576) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10805715081) (lf 3359103) (lf 9002920932959310135346) (lf 10805715081)) (node (lf 99517816152213) (lf 13422362664) (lf 99517816152213) (lf 99517816152213)) (node (lf 6241804309) (lf 909832139229970470) (lf 6241804309) (lf 6241804309)) (node (lf 2023639) (lf 891816085010481164) (lf 2023639) (lf 2023639))) (node (node (lf 10537361547) (lf 13825761358) (lf 990895278289190972) (lf 10537361547)) (node (lf 138001394393243) (lf 138550948364346) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956933029609626) (lf 972885284470063172) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104127525053) (lf 8117369114535909539860) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1351843) (lf 8043681215233716191248) (lf 1351843) (lf 1351843)) (node (lf 47834058006599) (lf 9298059835337991585850) (lf 47834058006599) (lf 47834058006599)) (node (lf 6778560549) (lf 8117233999950018412552) (lf 6778560549) (lf 6778560549)) (node (lf 3293461) (lf 6789203550022498926628) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 8707709969688055742500) (lf 77978150488493595035746308)) (node (lf 30239321546759) (lf 100059182333976) (lf 30239321546759) (lf 30239321546759)) (node (lf 44535120437257) (lf 7896134315027861192776) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 7748380183268449107976) (lf 16040911047) (lf 16040911047))) (node (node (lf 79791760605864921497911300) (lf 3391829) (lf 8707836071577133973542) (lf 79791760605864921497911300)) (node (lf 92487031301390908245950482) (lf 119857237147676) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1695823) (lf 1004406080929234964) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 9002956938666584981512) (lf 1974385) (lf 1974385))) (node (node (lf 29138736029715) (lf 113260637044760) (lf 7305793459875714990136) (lf 29138736029715)) (node (lf 31339772796967) (lf 109955995140136) (lf 31339772796967) (lf 31339772796967)) (node (lf 12617969311018801217558) (lf 1098983323848310826) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2105529) (lf 129749620490252) (lf 2105529) (lf 2105529))) (node (node (lf 121506840682645) (lf 131952334995520) (lf 1098986069003206724) (lf 121506840682645)) (node (lf 68723570810909) (lf 131955220676686) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103053652125) (lf 118760074313808) (lf 139103053652125) (lf 139103053652125)) (node (lf 2056383) (lf 9002857866071852417044) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1089541) (lf 3162419) (lf 972867685371740196) (lf 1089541)) (node (lf 31338833174565) (lf 16107044888) (lf 31338833174565) (lf 31338833174565)) (node (lf 50033081294923) (lf 1004392885984198664) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449960491) (lf 801715505831755784) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885902347) (lf 3514795) (lf 9002893906963499352106) (lf 2885902347)) (node (lf 1482805) (lf 7379535384781250838556) (lf 1482805) (lf 1482805)) (node (lf 5436465169) (lf 860278799299035172) (lf 5436465169) (lf 5436465169)) (node (lf 7986896947) (lf 1098959680723648524) (lf 7986896947) (lf 7986896947))) (node (node (lf 5838675991) (lf 548904) (lf 945857082321141816) (lf 5838675991)) (node (lf 9076653868811560468630) (lf 100067235512366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401625) (lf 1004406083345154104) (lf 5973401625) (lf 5973401625)) (node (lf 16846250171) (lf 7748371182666264117268) (lf 16846250171) (lf 16846250171))) (node (node (lf 1564833) (lf 1135039060579942512) (lf 972888576092667978) (lf 1564833)) (node (lf 516151) (lf 981880382318706734) (lf 516151) (lf 516151)) (node (lf 876645) (lf 1062972122370768988) (lf 876645) (lf 876645)) (node (lf 2105585) (lf 972858889278717972) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13221798021) (lf 3440961) (lf 9002776811174164250662) (lf 13221798021)) (node (lf 837765199679471754) (lf 109955995140120) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8634058123378647646346) (lf 122605478772748) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13429734148749317144652) (lf 7453331357280361742344) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9731956875) (lf 3506545) (lf 7969840214434912895026) (lf 9731956875)) (node (lf 64325255864341) (lf 8043699236229295472668) (lf 64325255864341) (lf 64325255864341)) (node (lf 133605092909203) (lf 1004421475165995044) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980549875) (lf 97861903990796) (lf 16980549875) (lf 16980549875))) (node (node (lf 84626873552489231146975240) (lf 11677491246) (lf 882808886426894396) (lf 84626873552489231146975240)) (node (lf 1531963) (lf 12214337590) (lf 1531963) (lf 1531963)) (node (lf 138003542139091) (lf 1004418178241675324) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245757) (lf 7231889370199221420052) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270365) (lf 98965710602256) (lf 1062970465587003472) (lf 270365)) (node (lf 1663171) (lf 8855355988668131672116) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 6051198663690790535176) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 7231871364596804927524) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3424585) (lf 8707709970787567370278) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 1135024762163740696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59929625501773) (lf 115461539381260) (lf 59929625501773) (lf 59929625501773)) (node (lf 7584211047) (lf 7969885227341442498568) (lf 7584211047) (lf 7584211047))) (node (node (lf 5570207763) (lf 107212047581200) (lf 1098976173398556722) (lf 5570207763)) (node (lf 103916265447573) (lf 14630469672) (lf 103916265447573) (lf 103916265447573)) (node (lf 6241853509) (lf 972882534013272102) (lf 6241853509) (lf 6241853509)) (node (lf 16577781975) (lf 1062952873400696844) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111123) (lf 14631067738) (lf 9002956967253887303740) (lf 14698111123)) (node (lf 138001260044443) (lf 14362001472) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241869901) (lf 1062972120760156228) (lf 6241869901) (lf 6241869901)) (node (lf 9445872513899808129212) (lf 7305739396888977145876) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1351717) (lf 8043699229632225706000) (lf 1351717) (lf 1351717)) (node (lf 118211393167559) (lf 927851479636181056) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876133) (lf 6567779555349635563528) (lf 1876133) (lf 1876133)) (node (lf 3424537) (lf 801730898994544676) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 882795692287361060) (lf 1335429)) (node (lf 56628003266567) (lf 113254932480024) (lf 56628003266567) (lf 56628003266567)) (node (lf 119310502125765) (lf 8855419050058031251528) (lf 119310502125765) (lf 119310502125765)) (node (lf 15503777959) (lf 9002758780282980319240) (lf 15503777959) (lf 15503777959))) (node (node (lf 110510650499205) (lf 3424599) (lf 7231925411090868355114) (lf 110510650499205)) (node (lf 100617462112403) (lf 6862972507520915324956) (lf 100617462112403) (lf 100617462112403)) (node (lf 131405532717255) (lf 1004413777510744084) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323242064) (lf 9003001974662858768392) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 3557007381) (lf 131952334995480) (lf 7969876246530466807864) (lf 3557007381)) (node (lf 101717107957927) (lf 131948912050216) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415315) (lf 882810542271004722) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056315) (lf 1098997064119549964) (lf 2056315) (lf 2056315))) (node (node (lf 990879889489084564) (lf 927851487487967304) (lf 8117540277710028996676) (lf 990879889489084564)) (node (lf 139100906021045) (lf 138552827412566) (lf 139100906021045) (lf 139100906021045)) (node (lf 1135028616763637916) (lf 134155384815696) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1958111) (lf 7748515297854340235284) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 8117513238520078680100) (lf 4630585349)) (node (lf 1333096278779019300) (lf 918833285130780696) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 99740291233316286277107722) (lf 1004403881100640264) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846266603) (lf 6936804508817045258248) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624369291) (lf 3228003) (lf 8117540263416377835562) (lf 13624369291)) (node (lf 64325255864371) (lf 900805692213428252) (lf 64325255864371) (lf 64325255864371)) (node (lf 7583965261) (lf 860288694903832612) (lf 7583965261) (lf 7583965261)) (node (lf 16443662547) (lf 882795691481792524) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642899) (lf 107214597963816) (lf 1098979471933440056) (lf 14429642899)) (node (lf 35737953558569) (lf 138550143057966) (lf 35737953558569) (lf 35737953558569)) (node (lf 729161) (lf 1004413779926663224) (lf 729161) (lf 729161)) (node (lf 68727732084845) (lf 6272640663966070390804) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1564827) (lf 810727101253746704) (lf 8117540281008563880010) (lf 1564827)) (node (lf 1564847) (lf 837768491032854580) (lf 1564847) (lf 1564847)) (node (lf 942187) (lf 666607512983797768) (lf 942187) (lf 942187)) (node (lf 3227907) (lf 7969939277134040809492) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 6936804525309719674918) (lf 1543577607)) (node (lf 8633913991695749628042) (lf 131948912050200) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132727140427) (lf 105014769303564) (lf 51132727140427) (lf 51132727140427)) (node (lf 139104396091627) (lf 8117414143935113560072) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745222795) (lf 3277173) (lf 7969876243231931924530) (lf 11745222795)) (node (lf 64324987297813) (lf 8855364982673246896156) (lf 64324987297813) (lf 64324987297813)) (node (lf 1089990970752647314) (lf 1099000915631702052) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980549813) (lf 891813885987192844) (lf 16980549813) (lf 16980549813))) (node (node (lf 84628054252200188107210760) (lf 12214362166) (lf 8707746011679214305340) (lf 84628054252200188107210760)) (node (lf 67623924949035) (lf 117659958689846) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003542139035) (lf 1099000917242314812) (lf 138003542139035) (lf 138003542139035)) (node (lf 141304224719085) (lf 6789203541226405904404) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 4362346513) (lf 131951059927056) (lf 9002984000946279481426) (lf 4362346513)) (node (lf 97926681079912863791333380) (lf 900819985864589366) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 6789068426640514777096) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 8707610890496253411364) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1122313) (lf 3244363) (lf 7969876236634862157862) (lf 1122313)) (node (lf 16107552912) (lf 810733698323644444) (lf 16107552912) (lf 16107552912)) (node (lf 51132458639373) (lf 120959097602060) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449927727) (lf 909801896888844296) (lf 7449927727) (lf 7449927727))) (node (node (lf 82814444134824463330082835) (lf 13087408144) (lf 9002983983354093436978) (lf 82814444134824463330082835)) (node (lf 134702591025301) (lf 98960341893160) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973254165) (lf 1062954526560845862) (lf 5973254165) (lf 5973254165)) (node (lf 16577896665) (lf 990899676335603724) (lf 16577896665) (lf 16577896665))) (node (node (lf 8043618171440365453450) (lf 819754099167117364) (lf 7969885260326791331908) (lf 8043618171440365453450)) (node (lf 9224227824150619963546) (lf 112163608428616) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605853) (lf 1004418178912763974) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007735) (lf 7969822183543728963604) (lf 1007735) (lf 1007735))) (node (node (lf 10773348921001831055364) (lf 8043708236831480463376) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7896134315035445444742) (lf 1080976068271767616) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16443547845) (lf 7305649318299359805448) (lf 16443547845) (lf 16443547845)) (node (lf 3473693) (lf 7231952429390097743908) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335431) (lf 3195179) (lf 8707745998485074772004) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 12214255640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119310502125705) (lf 9298140910026889052236) (lf 119310502125705) (lf 119310502125705)) (node (lf 1974501) (lf 7305676339897124077576) (lf 1974501) (lf 1974501))) (node (node (lf 109960357789828) (lf 3440987) (lf 828755795293700138) (lf 109960357789828)) (node (lf 102816619585683) (lf 810733699129049116) (lf 102816619585683) (lf 102816619585683)) (node (lf 1071978770998018190) (lf 1004418175557320724) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1974511) (lf 801722100888010764) (lf 1974511) (lf 1974511))) (node (node (lf 810733704834072708) (lf 89620667170844) (lf 891813886658396216) (lf 810733704834072708)) (node (lf 135802102669479) (lf 927853678659469352) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 122607492530226) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255135803) (lf 6125057704176870785044) (lf 8255135803) (lf 8255135803))) (node (node (lf 270363) (lf 927853684363739212) (lf 9003002007648207601732) (lf 270363)) (node (lf 138551150198964) (lf 7527082325669036064814) (lf 138551150198964) (lf 138551150198964)) (node (lf 1827023) (lf 1062972121699680338) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 9002893894868871446548) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2483200005) (lf 3277113) (lf 9002983975657512042532) (lf 2483200005)) (node (lf 32438747488267) (lf 1135006070465789976) (lf 32438747488267) (lf 32438747488267)) (node (lf 113813212455051) (lf 122604673957896) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943787) (lf 828737103596027912) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887797105876965343236) (lf 3244397) (lf 7231952437086679138354) (lf 9887797105876965343236)) (node (lf 29140480991253) (lf 1134992876326354972) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843385361) (lf 882810541331480612) (lf 62127843385361) (lf 62127843385361)) (node (lf 16846315731) (lf 1062939679260966924) (lf 16846315731) (lf 16846315731))) (node (node (lf 963870385950048390) (lf 113262784528424) (lf 8117540271112959230008) (lf 963870385950048390)) (node (lf 35737953542169) (lf 109963242962996) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564384969) (lf 972882535221231672) (lf 14564384969) (lf 14564384969)) (node (lf 68727329366077) (lf 747678907372978196) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1826967) (lf 7526974222785304559632) (lf 9003074068540780544074) (lf 1826967)) (node (lf 11806492703664705601568) (lf 927840484519837748) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925349) (lf 846751500762972168) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 8707836061681529323540) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617434119) (lf 3260741) (lf 8117396146029278461990) (lf 2617434119)) (node (lf 11142328850567594852366) (lf 963880277192015896) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551710789) (lf 105015977410572) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007368016167116) (lf 7453367386077380771848) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1187857) (lf 3187075) (lf 891810588123512882) (lf 1187857)) (node (lf 134702591025331) (lf 12080021544) (lf 134702591025331) (lf 134702591025331)) (node (lf 7852466259) (lf 860290894061338662) (lf 7852466259) (lf 7852466259)) (node (lf 2023543) (lf 990893079265738764) (lf 2023543) (lf 2023543))) (node (node (lf 6107144219) (lf 13423108168) (lf 7969885255928744820796) (lf 6107144219)) (node (lf 103916399648923) (lf 109963645616186) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407790235) (lf 107757508788287) (lf 138003407790235) (lf 138003407790235)) (node (lf 141304224522429) (lf 7453286327881157722132) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 303139) (lf 8855247882485865283600) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 918836583665762362) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 7453151213295266594824) (lf 7315693637) (lf 7315693637)) (node (lf 3424531) (lf 7231889378995314442276) (lf 3424531) (lf 3424531)))) (node (node (node (lf 13745036271621) (lf 3408207) (lf 891803991053746214) (lf 13745036271621)) (node (lf 1466419) (lf 98966515908636) (lf 1466419) (lf 1466419)) (node (lf 130305886871749) (lf 134153237331980) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194319) (lf 9002920909869565952008) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161191059) (lf 1080971122617221136) (lf 7305757431078695960632) (lf 14161191059)) (node (lf 134702322458773) (lf 981883680853491752) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852498965) (lf 860290894329774122) (lf 7852498965) (lf 7852498965)) (node (lf 16577667257) (lf 111056043720716) (lf 16577667257) (lf 16577667257))) (node (node (lf 51131384569877) (lf 900827140072210486) (lf 7969903274725300846660) (lf 51131384569877)) (node (lf 35738222026781) (lf 131954818023496) (lf 35738222026781) (lf 35738222026781)) (node (lf 8389369933) (lf 1099000917913403462) (lf 8389369933) (lf 8389369933)) (node (lf 2105595) (lf 7231970434992514236436) (lf 2105595) (lf 2105595))) (node (node (lf 125356406513826) (lf 85766202163224) (lf 125356406513826) (lf 125356406513826)) (node (lf 1646665) (lf 1135020364117164096) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 8117306057544056471560) (lf 7449927719) (lf 7449927719)) (node (lf 3440927) (lf 7748461263454904713252) (lf 3440927) (lf 3440927)))))))
set_option maxRecDepth 524288 in
private def p36839 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x167426853078c2a18443cd428f83ca0a3a982c4e109d63992981c3d101fe1352980c72706e94bfe97f8f2f09c63cca97fc4fd09d640da935c7ad24d54bf61e884d49487290c19b8a4ea5f717d410047c791461f1a97cc045013d23260f4860d044d209e34c88c9104d0326064826086ef0ecc1bb52f787661c9c1bb52f582d20662979c64501720952978d2e925d9090e0f180ab04854bbe34486850bb14bb60f180ab04913c0e781814d028e3a82781cedd028a3aaa22ecf0308ba3bdc22f8f1888bb3c0c976845d1df14bb62318f039e0a3c0c23a8ef0a5d718b40f180ab259a0924974c8670f954b9e1d986b50d720de2972c46508c24672971c1e301620922430c8a310c1080e2fd804f04051f9e45187e6a5c31a9434f879a8fd321243f452df809e0802746ce8d1d2e13a473351dfa3be13fc2738e8ea3bf3a342768e96915b16fc2e087328feb1ea41bf81cd02c60eb445288a7115a23a447288af10861fd4429926f0306477c13f810d06620c128fcc61723f14b7608b8182a5b717a43069294a5b31e3c3c5878904460cbc0dd826ea5af22ac96ac8cd11961a62969c7a307794b463d284c10b514aee0f382ff25754b3e1e1846b0bbe0f5a966c0ab24a14b2e2ee873f0ca54b262f0862d03c602ac9258247258f219c40252c5a52a1eac3cd52c3879a167c2ce83fca57f1bf4387879a90f318cc05885e5007621e492388a3101921e61e387d310f24afa960c0b1048d4afe21a84b1017d20be46f882ea57b079c17992bb8096080a95cc0d501d14ade95b823504663f3a95bd05904623fda95ad2b50bca17848d052b5a03e177481052b38bba177c8c752b182121362957c03707ae023442dc7c110b549c61d59270a55b00dc1eb422983d201cc1358228a5570c5c8fc52a9a31211d48e452a7a31211e478552a582d6059c22552a38b3a19a4016816503894a86425929f91d2209a94ec1af038203a294dc8a7253323943fa52978f4a19c424a8699119221f294ac7230e421762949c1e9045147e60f491f8a5234a448c6928522f94a46948846108be3c3a948d1b308f23bfa947c641089a112401287290bb14a361189032a5173984743845f1ced4a26392858d0edd4a1e0af854aa50b119c22f8ef2893b167c06e849ca507398474384791b894a06940918d08ee3c3a940c47508f63bca93fcf0d239e11e48c5527d8bd218e4331527b83b649c493cc5a924ef214c93ac8af115949ce1d7833724e3076c1e0526f8e3e058c1ac526d87661cbc935c67b0f3549a62cd83b30e621e6a933c04d07bd067636181090551066e0cd81a9033949362dd924d0ca52f661a1833b17b14996302806107d9498e05a85cd0b96171c12b816d00594986118925f83ee4976047925b900e1f0647087c08f6717b488b85ef0bd617a48a087b31db9496612c80df04ed495e393879aa4ab22fc40452538e7a11ec3295251806211cc07080bea49f219442c524d917a237c459524b83be00ec0fd52498c56193a923c1df248b0b4c0fd52438c5a193a920c3d70ca648fe42e88bf91b622fa91cc68f04ed44fe0bc8120903b48e440e487388d644c23d9d0010076450c0ef85db0b8a170423c8873247e48d40fd90c31eee0abc16980fd0556441c1a7835d214602ac3168249103a1ecc45e86cb0ca521ce23c83c30b86170440287b310e6140427d84e91eee44fc89c80ff09ae150c2a69129015a18ac21b523f83ca176c2f785eb2002450c16081faa47b1bcc09e832aa47721cc91cc8df10b148de013801307c11a86350869d0f3548d62f282d703f548ce379813d0a491f9646387e4a46321cc46f87caa45f1bd4380879a825310a405041238bde07fa051c129002a048a050c0a300220282916c6fb0e1a1e6a914c3cf24511956306831d00de08aa328c6550b5e1942915c0f9023d48a632280b90899489e9138f8f05ea3daa913c2fb05da3df23b9c3cb08460f82002c0050006489a07cc0fb01f2071224ec68b09390f761e583dc8ee31dc43bf8772a3e707b417591f2a44f1ab414752258b3e1272435c8a310d5488e327868f0c4d484e909881ca4431df434c88e7119323a4464521f91be21ca90ec3cb07c521963d98864a4370f2c2fd83e2a41f0f2c907486791be20723dac7b510e920ce24183e28f731ee441947b58f6a219a0fec1e705e607f290cc3cb07c1485e329921590e6484e46f88bca4231e7c34c481391c2204a907c5f707c5483601a80311d75482e07e8126903f204c470881e8403079c100481191be2042904c1e70bde0802903ce9b1d6a0bbc75948319062208646d8820840b079c102520583ce17bc102520391561f6646687d8a40307740cb4669826e04ec01646658cd216fc33251ff827204d401651fd8e4a05ac2b251fb8192038a8fcc073045547de2cd843b09390efe1d583bea3eb0b7407e82a8a3e703f435c82a8a3e306ac0d98198a3df059c0b5844ea25747bc8958479222147be2338461223547b623c914ca3d706b40da8198a3d313ec271913c83ef077c0fb50bda3ce42f48f49011056643428f3d1e705920ac41628ff2a3d30adc1668fe8a17b42f48f3d1e7057a0b4c7f351e7a00e0ae486450bd9fea42f4160910ca3cb13044f051e3897227a28f0d1e123c600c401a8e9aa3c747846e7803b1b6d47860198039007e36e28efc1db0779) (ReplayFast.packedGroup 6 0x4d9e24e8276a6cb1ea493c83bea6c703549ab53618f4a19c49afd3290d314d3642a88d0a66f1ec442c5329a61a16aa3f9c7f310a54c8e7248e390a02375a98dc6710d314c3693a88cea5cb19e413052db8c1a4c2a3eec0e30fba1a62969c8bb114d4b0690180e2a55f012c90252ad891a121c21d8594a52f14e494d406380c601940e2528f834e22da3eec7dd11a14a1633f849ea5030fbc293527f8196038a93dc1090d860aaa939c011003a049a935c1e926351fd62b987f4a4830f0c920526183d24d32929c1e92619491e1e192aea46b00d493051fb960a4c8a476c5dd24a50eae1d5927a91d74a0493f48e9895a4a5a473c59b266d239623392e491c71c8c93548e183d24ca21f1c3cf07c503261d880c891bf07a496d48dd87564b4a46dc3c32559235e31992c0919b00fc91a48cb8bca491a457c7a924e5228e22c928491430f3c947428b83ca0a2a0f9c1df03e50f061d583c084bf0ec412f424583c60912124c1e30491091e0f1824688730f1c21c485783ae47ea1f6c3c507d90c561d78314843f078410f421b83c2086a10ec1e1043909861d88260886b0f1c21a41f983be07e20fac1df03e907ee0ef81fa85270794149429183ca0a42146c1e505190ef61d583bc87770eac1dd43b987560ee21ebc3c307ad0fa61e283e887d70f141f544cb8792132a3fec8570ff9215642b88548fbb215c3ee41a7915e069a3fcc8af0ff122164578884909322bc45047db915e1f6a3f9c8af0fe5003e424800e901f212440747d590921f523e4c8490f911eee45187ba8fa7228c3e948c7919a232a441c8cd110521c64668870905b2334416481b919a206a07bc8dd01ed224646e8890912f237444b486f91ba21ba45dc8e511c52276472889c911f2394447484591ca211245ac8e911691ef647487bc913723a444d489391d2224a43ec8e910f9210e47488429173231c46b4847918e211a41fc8c7107d222e46d888a90ef236c43b47cf91b61f3a444c8e11111200e46f88028f63237c3d8488d91be22323bec8eb0ef922de476877c916b239c3be45bb916e16ea459c8b50b75200e45985ba900322ec2dd47ff917216ea0d3c801034d1ff640181a68fbf1ffc0d347bd8ffa069a07bc7df01ed003e3de800e8f771eec00747b78f6e003a3d8c7b1001d4d76246844ea48b077c2ee9244a6b7013490e4359875a0d621adc3ad06b510ce1e38432886f0f1c21b534983d64d22419c3cb10654a6e0ed929aa6630ecc99843e187960f82985c1e926154c4e1e59312a62f07ac98b530187664c02988c3d126214aae30b92aaa5a3076496852718f5249c2971c63325c54a961e792a4a5631b0c958524b8bc2492a937c3ad24dd048e0f38122a4cb0f1493252678796499a9acc5ed0ee547f62c691fc83fb012c0fe426f876e09ba0ffc1e703fd12862cf84a0849f07ac127425383d6094a128c1eb04a10f7e1e583de8ac3166c2b043db87960f6a228c3cf08a1112e1e7844a88930f3c22451f583da47d224dc59f093512662cf8498893f167c24f4329876a0ca2196c3b506590cbe1da832e89a30f44268437987660de21b9c3b306e50dc61d98370845707a4115422783d2089a116c1e9045909560f58254854b07b415242a983da0aa226cc3d109b1134e1e884d2844b07a411243fb879a0fea294c59d0a51149e2ce85268a4b16742924327876a0c9a195c3b506550ab60f682ac854f07b415342ab83da0aaa12bc1eb04ad0ff61e683fc87f30f341fc43f5879a0fd21fbc3cd07ed11361e7844c889f0f3c22744d787a2135a290c59d0a41148e2ce8522a6af19fc8fb45698b3615a22b2c59b0ac9158e2cd85628acf166c2b351ef879e47ba9a3c3cd268d4c261e89308a5e707ac97952bb8bf24aea101c1e7040548ce2ce9232833b07b40ce523d876a48f232ac1e90ca9483e026920ea6ab064c051535382a64d4645487ef91ba1fba9a7cff70a02401a9a6c60d045508a630b8228a69741d47a4909109ee41f240cc8dd103122664578898906f237441b508b90c223627a0cf4121154d2613280b304a520ce2f98832a68f01cc30b83fca68b07b439387210559036606c80d700594d0e00c85c304014cee2e5802125254a6e3d485a6a3231ea429c857d02264cb494d933a960b2c1426f84f909ea3e5a5ebc37f267d2c1658284ed09d23e62582cfb70a024642521cbd71486284c19c8b0494870d0c52153418e4a16343b64bd7949e2f5c19d8b0e89ab0f4426a5075a0ea41dc2808f42a0eb13e427a8f3c9e834d047a0850120e94d0627684e91e794cfe2be9318a67b079c3069209002208aa99dc1cd06fe4ce60ae8182a32713b48c9533782e6033c0e247fb839e22c40c188570ff54c660ed9318a66b058c38f9333898e1522998c72706e54bfe97f90191e52139c80e43e180920f82997c67d0cf61762996c1cf0afa169a995c04501314ca61318250a64f09ac34f82749e0f117c23c8f06a5bf17ec96f5325905e2162991cf9f233613848ca53219f86467c27591d8a63f1e043c4876889ab1b0c26a508b9e92422c275907ca63b3e3c8b784eb22b1135608484d4a6371eb493593070bb14c663d485a724ee0efa98bc3cf0c8a17621bac3b306e94c56023806701310f8e23e83e2a627013c1f1531181fe135a987c01900420262986d3072617019c11553098b36)) (q (ReplayFast.packedGroup 6 0xffc200840f19ca4fb46184ceb829a024266dc5ed26b51f9e05685db901a1f4c0614093812633e427f8cf30a0233842ed880d0fa633aa049ccdb290232bc01f9453055e51740498cf309fa13cc6708cef0bee5154a54880d0fce527408c4093a96217ac3858092a8c3145466ec06907f5024e66e809328c23382a59c0b10c6610da049d4b10bb620343e987c728ba5204657803f28aa024c62a54b199b6514c157945d290232bc01f85db101a1f9c08c87d30f8e33bc27b8ce10bee31540bd8cdf05e23374a568093986208d404983db08fa120c6738cf719d252be0569250a95b109c1f054ab815a030a2edd481195e00fc0ef9453055e07ec46685db0bce178467c8ce119ee52a4241948ea95330c4a408caf28a60abca2482350e123372a53c54d0b2152961d983b70c7620cc0098256a9470e1c5ae54a19016527e45c86cca93b05f462a549b88460f6aa30c4f728c15176a2e94618e0e33baa2ec14709ee51846184ceb89f2526c677848308fa31542118cf719d2339ca2e80ad24a230c266dc0ef01da33aca4a8cdaa93713e42808cef19c2526621194978bda0f6aa4ac3b3076a524e08486c30559524631c865ea91f109c02483dea8f31a8c13a5359809a4d6266cc62d28f23362a46c8bf0c99522e0f99489a8e602faa43c54d0b2d520e128824f0b7e004c1005481a8a6520c17c8c8505f6520467c548398aa337ca418cdd035e06dc1da9485190a06540bd8a81150a0cdc53a548580964822a41d45305ea0bcc67c8c852903140496f8ce0a7670ecc1db93b2a8ff1ae4153547d86fe2ee2a3dc0ab018551e61d983b70c5218ac12b80b919cd51de1a894758c5a4bb2a39c7cf1011024e1ff809301c233a2a38c19502f62a9e54f8a9d07022a9aa37c3b3073d51b62f9848307b551ae2fb83e0a8d3145498154678a2a1074a32c60b07f5518e07f8124a8af17dca2ac42507c1514ea2a8cdb28a6515aa2ad463195e0ed4a2a9457876a515c59c5463a7ba080c6708cf9255e1404642546199c2517e213945ca8af0ed41a6945715ee3372a2ec5ed07c1516e35b931095ef2bdc19b833b14652bde506833915ed51661da834ca8af514c66d83b528ae32bca2ac2b328a9515ea298cdb076a515c67c82b728a9515ea298cdb076a4aec64282b528ab0d3466e545387660ed415382a527fe170435c8015190a081467c82d7195d51461da83b700ce08924f4c6730d2d22d61c588dc875b0eb438d88b493c727a426084ad13c527a64f484af1825513e9cf81f6899f17241fc84cea89b12f425389f4899f133c29446bd8d821af23a3c71b0e8d512e7b9913705ae3ff2a24c03f03e5511e33984bf0d3151160ee8198a88700d411a85e5059a5106048943fa4b607e2a1ec1750e621592969c7a125a550ee06780d100591f6e3ed83c0a873057438d8358a86f1b840998314a86b12b45145433a3fe00b414b832aa863231c3fb542f8976129c56b542d895a2b1aa15c17f03023aaaa14c5710b062a3aa13c13d0a514e860ea93a0a84b15c4504542383aa055a5abc12d025e2d5a8dec5c704a905960b28194a3031174472918108f246f2a10c10702060712a0fc57f0b0215bc56c541d82d20e540ca541b876605a40e254198af614e498c54178d16037424f5415831a03e2a09c13f038950460268124a81f18ec12953cf87324f3a9b4c1db26d14e3e38f938ea74b16249d2540d894612e425989e2a81705a498052dd82be15d496e5403a80605bc152540980b2087aa03c08502ad500e0ce9403054d50163218254a8071b042b24883910622aaa00c12f034d4ffe07e82a4a7fb04f429352d38b4e4b4c3a253fb87a20f3c2b153a9888605cc2b34887a75222023fec7fd110d4fe60b781c4a7ef159c0da92248fbf1fbc3ef53f582be15229f9c1b50acd4fc605f93ef8faa218a99bd33707ad4fae0cd91eb03324fac07453ed80d24be29f5c045012a4f5a9f4c0f902494f9e022806300594f968b98f890a02454a9f1d2d30b4d0f7602483dca7c31fbc42783c0a6f31c949bc53cd839e14e408993cd26594f7e0228124a7bb17e40ff53db912e22a29ecc89d114d06161df81850ff2214a9ebc16502ce00b29eac12d02ad4f4e35b9302a7a30714190826e90ff227443f47dd810e1f729e7c16925ed4f369a88158a797030c9e4c653278f1f54462442f885e19e424946bd8d7a1e6a12fc67904bd4f1645588c70d294f0e0258204a7831ab440153bf90a649d42d553bd807a030a9ddc7b1100a07ea9c2c38d27094ee64378414a76f1e4413753b58b061e842d453b38c7609429d8c5f724314ebe3d193ad877e1d1c9d5c8bb109921c643888aa910b221445b53a9912e144a9d3c08501c54e96392816b26f14d960ed9364a747076c1bd9364a6534ca434b53a18b564d440ab539f901e218a901d2030b554e7638f842f0a954e6e1de93998fe6055a9cbd1ff06594e560668494a7271b840998512a7234d3434b538f82c6152a9c6c60d2717019c94953898c1a4a4a9c3c5f307b54e163d183bea70717d40ff538182d6159a9bfc61707f54df60da80e8a6f7057c2bb87190a954de621d8566a6ef17849bad24b26e749543295371887612729b7c1750e62159a3bac3ef09351a6e1f7849f0f22149a34ac69b0eea1a529b6c1cd26d71e9c1df47db8fb6214a9b4c7a9077d) (q (ReplayFast.packedGroup 6 0x12b4533552394c612dc53555218b3a166c958551f81fa0492539c76f05e21da2502ca050ae6160c539551d945a15c4518425f819a097aa26c41f29fd29a62ce859f14d212b45364c0f839e4b5c2d449e58b3e1674a2689e5095e303aa8dc7cf0f854b5696a83c0aa331e9c1dd52d5a5aa214245ac1db0f521c642b8838b116a4eae9d58744aa2f1374a868c70aa2b0c5c1a6550d8b3a166ca86551389d231c2a88c6b72611543e0ca8592aa1b03fc26952b187a24ac2a85c76703261652a84c04725f5541e16b81f8a78717d49e155058bea0be49e155038b36167ca80c639089153fe03483f68e931e843a4542f8e6205d41bb4a47871a0e1c52353ad8f461c649d6537f80e64dfaa16c39726015096a17942d15852816a128a04a4af1eb492b537d83524df2a7cc34f04a952f6030821ca42f183490b477d815a1194a5e43598efa21141ac4877852220c4a3a45bb8092013c01784c529f2114c2dd88771c0613848ef8e95090611f47448e991cfe17849f6924b05961c4c72453ed815a18ac9f652238c160fe243bc4ed0b7753e41ec84530bda0124027804d00220f246e78deb03be179435594ff090611f46f08de91bbe18ac2dd887718f6123c24883f91bb921de90f88bd244516ee31585fd0c1616ec6ee8877092231eaa7fc04d009237ac2728de6a9f3012402694f91bd6012402685ed07b6137c2118de48ac31c942b054fd8c76198aa7dc6ef0bb153e62f683db0092108c27684e11d2953de322844ea9eb098c949407980f202f2a79c47301c20312a77c0ad08ce02faa72c59102d61662a5dc6e70a81509e1608f6098f702b43158c7a8b2f05e42cb5217862e08aa63dc467086931de23c83d698df1b6c3b54c658de6509a62fc04303f5316e056862b08ce485c21a4c59807600d46e0443981ea0ae4148843903f5313662c8c4d055e0acca2c8c5a989b313462f8c5718ee179c021809309c631bc35b84ef18e61c2ca348c5b18ca0c3c117860500c207e410f8c679026201a62bc2fd0766064ca774c4d8e12010c2f381fb100a219c4178c4d18ae33840f594bb243e2044049878f036e316c187822f18ce0a3c2db85b50d4e1ac410f8c6f000e0f4498885430ace10dc229845f18f617c431d87610bb2186432f4c6783d6024c006800901ea087c63785b30bfa0f4435b93110a8617ac21b85d908be18ec63d4c4d81260d449718c67189a0c3c62d870b18e613bc26e8c7718de1adc63fc54d26213136146828b0b6e0034124421b84363182613c5e50d5a07e41478439905e201211fc093045e1c4c698421b98a252fc04980430bce316462682bf01da086c62b94e518b60c3c11781f9100a2044417828f0b6a1a9c358821f18de014c02c8061184e319411f84f718e508fe1d983b7083e14541fd92fd0b8e008c12b421b81da0afc2f3804309d613f427b850118de31dc6398c7f0d6e086c3858c5a8437024c187822f03f22014408882f243e0a3c14585b70b6a086c10f823f00a601640308c2718ca107c28a83f709a2123c2a1854d0872319a0c2c1cd030953c6351927ca9df1d941d054ed8bd61b72a75c5f10db953a622f862b0ca5539e04981e107660edc10a821310021ec431480a504ad539628084f718fe1c2c63954e38766538659d8b3d06fe29faa6fc30f068d53760a38090a9b7003414854d98c72199aa6bc38116792aa604981e10f1e1e1c1da83b70d8e1cfc3b58ba3249a08545da4a799552082453c54d5969a2cc6598820915c5534e1c68b66a9a305e41ce54cf85fa0e825d9c0ff02412ec61d983a295370ecc1da8bb117660dfc54d54cd8b6a0a3aa65c3b3076a1ae417482a6a993204410e54c787660ed417393fea98b10841fd54bfa97e3134630949509d631baa61c059028a022aa5fd4bf18c1530610a824110051936316864ca97f0ed48f9949518de13a463f48ed8c5a23b2a5ec545086d49560fa8827a4aa193a064c0ab100a203440488670fa622fc12380bf24a2193c32986730f3e209c06454bb98ae338463354b98f96487c21a47b58f6a10d2a5bc011243152d6a3b88250fa651ea3b9c5eb0ee552c60a69442a95b07e49cf83d6a95302ac0568d0119c2356aa4ec193074552060c98120a8ff03d43d8545d8b7a171c331545587660ed4a29c0fd05592bde2a684d095eb2bdc57a4cf780b60242679c76328dd33be008801d024933a615382a50b9200741164ce787660ed46b8947f1a2d339605580be99c30ecc1db827b8c8a02e412b409384f6024a66fc01107bd33663198434995f179416081f8990b496c0fb4c31819a069a3ddc7bb101909ee1da83b71191024e0498c8519ca338413d804d243a33942f68ce084f730c467b8ce519c217cc1db86a304f652b494e4c5588360f82618c45318aa3364a408caf0bc230c46798093190a514c157924b101222fc32988ed0e86337a672cc3119e633942348ce89863024c6429481195e514c1578ce919ce33842f3804303f620344308cef186133e6034809e99bf337c17e8cf899df339c6708ce908da3152673cce70126336c6424ce799d2024c6429481195e514c157845319de3384026883308fa33dc6738c550bc2336401d924b015a4fb6402880d1012487c3e988bf086a02fc258864e99df114c672cce901263214a408caf28a60abc2f3804303f620344308c3187ae) (ReplayFast.packedGroup 6 0x277a4e5c9cd095a272a585c06f0455286e50d8b1706722c2a7f6c1d327353cae8138f2b05863fb280fd27b065d3afe80f8ebf08c240a2b1bc539143558d6afa901f08da3afab19c5890ed12ff65fe9633082610346fa5633a02e10446fc4bfd9bfa40bc207901a97ef2fdc2518bfcac6305d41bc562f80e64a4ab16c4a717f95876037961cac570164afd56199bf2586480b4bdb825e04b45ed43a582ea05ac1d2451980e214641fd56298f7e023aabbc6052aee023ab13c0130036027ab12d035056e3fbab11c33f15c93fe67fb8ff91be1588622f88da903f14f49d0421d903e0872b0fc81710d64992b0ec31d0455586e0ed9606a773213c41b943691034ee44405619880a408a7fcc4051ff15846575961115cd585eaef9615a5d23392438c8710b55584e1b18254ac230f9c576560f8c962dd2b06c3e70a25582e08a8152ac1303f4154529ba53649dc94256078f524efc9425605865a2b8226cd42109b103163e994ee8183282c2998aec8003031400080c0ac0703bc3d855fb806e57eab00c42100d2488aaffc4af171d57f629e8a22abf7023c42dc85b11b557e62568b6c96cf57e41c5837d16cd57e65ae838516e957de5728af307022b8a774cee908be3b9275cceb9202a119c75b4eb988f2117c75c55f588d611cc75b4eef88c23bbaaf9cb8b16c257c61c08b6aa37f46848df84611e3957be0ee8194abdb01a41fc55eb8d5a03b414855e981da5682af3caf314ea0e3457255e5a526578e00d8252aba753e442c55b9806a56e292ac5e124a910e63588438a7db11649f6487988b621e2920c5df248155be29e95d2989b52fc62654f3815655baa61c2332985309e1608c26a8a300c4a795253a8a2494aae6c6072b9924560e78914abc300ec0fb557f8be255fa92bc3b324ad516617b9458a9d3177ca744c31876230c2217c0cd085d4e760b1939c9307179c4c14c5980863162a1cc38728714e160e69384a76b073c9da53798b124de246bc1e311ad23360ef88cca50b1ea41dd51fd808e48224c9c0d5250926162cd91fc9307010c1eb492b92ce128c4b1491d930624744c2837f125524761c0838d1239260e4c18993070e247a7e7c39f074e05a41bc4f1f9fb23c7c2808fceabbf02ac3168246abbb15342274079878e02b403c87b0abb7012c0c982f9024d4a5e2b69296a7d707749f555d980d2107c97c53fd8de64ff2aebc6070c121e6aa6fc22f0566537aa7ac60d29e9523e2f6948e93ef27dc4f384af1821278e4fc89e28acb05ac2b249f7897a129c4fb55d585960b3c70155d381120ceca1145bb9b7a392472085bb09d238e28bbc07107ed39be737840f081245da737ce6f08023992ae8c1b30356065a267c01d026e133aae7c63d08a1573631a85e90bb127e625e84bb094e27e2ae5c58b09ad572630783f8ab8f01b40e255c5896612f425389ec93e312f425d84b313e1570e0928196ab83077406881c4ab7f0d2c11340c98c5a0322adece211b8a3a1c9648df8a84f509c15f82d721dd509ea138fb4ab7756ec16082bf1f4556ee7ae82d721c156e61188c85011531366268c60ab6f1af415555b58b3e03540e255b383a6054a48ac5730b4d244e48989150bb156c629c857d1f792a7e54f8117022628ca54fc9ff022a2a7a600cc010ae62af42568aba98032fec2568c00ab5f1a0c2ec43ab8f520eaaad6c0b70aaa113aad5c7830f161da29fcc59b27f156a60ee92b8ab33138427c84f72b3235caad3c1cf0305544ea898c62ab4b22c442a9270a62717ec98955a39b1654bc68855a18d5a0a3aacfc2d7058632d2aced5031b5e11cc6c9559b895a2de2accd5111ac9565e2fc82fb03fd56562f8863b2afd564eac98cb505a23452ac9c2bf057632f2ac8c59d0b364c2426985c1002a4862ac7c1df119a4b1c46b558d84c60ddaac5c5f92af9562623f9524ab0f13cc2738d9aab0b06542ca55838ed61652aa9c59d2aa555462ce859f2aa1552e2ce859f2a95560620b87fcaaff1d8c330557d808e0802a7cc82f03ca200c148862929f155ee17a8202aaf30b74a8f5577843a20443df4d139a260acc1628d149a2734bc15c8d12a8830164a2043bd867e054c3f983bcaaeb0bb4902557380960802ab8c02300260482ab7c181018555b62fd92bca46b016491a556b90c61f546725569855e028aab3c4912a694fbe9f780c2aacb142c69a55638326558617780a2aa4f05e4a93555f85fe0be43b555298326166ca94555d80960be4902555b85de0e9aa85c59b2a15556631d8254aaaf166c3b08590aaab012c97d555387fe1502aa8ccb1268e330aaa7c1db0f520f0493b929aaa9b4fbc1eb550f8b36543c3b28590910b221424a47fd8b3a1502249c7fd092551362ce859f2899480e25780cb03b2480c071554b99c64d1c6ac5549aa1a3592aa3c59d0b3e33c49a38d7aaa8b0114aa1c067013d55062ce859f19f64d1c6bf553f99ea4d1c6be553d8c761982986d30d0d2d081617d8204aa770d4497155398d7203f417582aa98bf179c62f55378902540aa87c1b10372166c907950eaa6b018430283eaa58716742cd84d3261200742e492c2aa6704bc0ea85330f424d4c2d35531890617cc9ad552f8b36167ca96c0b90c8a1142a95c47d2a4954a63b28594aa4f1cd42ca49bb81c212444dd55258b36167c2258449002616fc90e4a678946)))) (q (q (ReplayFast.packedGroup 6 0x11acb6d576da47610d2bb5d0191e5213b4810574d84625d32b7bc7132dee1502bb4c17528595d9e30397658bd2189abb1c02903da5d860908308ab730164adc575f9c864004118905c93234c644c8575d8d1609d2bacce83205e08c48415757aeae5d62badd31915c95d5ebad97571bf15d6e11982351fa55d6682d8ffd046238fababc22f1c19304e2518c12aeab18d4ba9c5e90cc55d461358274ae9f016492e574d80b25d22ba5c7830f225c32ba4c5e124b95d1e79881452001497601a925d03f15d163159374ae8700f4b9b56f78a524c44b7b9738ae83178cafd573f8d561b32b9ec6c32ded522e055948aae7717840fc555f8f161e0caaf573986021d9418357378c5a02ac9e480beae6b177c95a573380b6016483f46d38f225a5cb99852082b31e2c3c1876b02b21b4ab99c4cd25dd5cc6b988b68ada31e2c3c196d094e71e2c3c18a72ae632a1c1bf8b5eae5f06cc2a085930aa214a2b96c39706ed5cae29c8a02ae530dfc5b057278f321e5cb92d42109a55c8e2f09234ae0f5c1c54857219f7213a47cd562d93222fbe5f78bf0932312ecb16498ba8421b12485c98b121659844c8571f8f161e0c17682f50ed95c763d383c0ae37179ca275719895a30129e2c7a70d2d168e9e285a2a77f4efc938571781fa04825f7c4ad17dd5c562c79713a6fa5112ad8c1132b615c460ed87a90b5649dc9b4570f8f4e1a4ab86c6d70e295c2e21d849aae131e9c349934d26d55c1e1bf8b64ae0b06ac0dd80e8ae070dfc5105701879a0f2c2154be98f1605b45f48378a3032fa415646d38da64bba472c461224d117622e918111ca11ec23b9182adff018410f4abf8da60c221c2c383070a2afab7ec2d11f695bee31a865eadf3076c2d556f78212135ab7ace49080a4472b79d18f2352101474456f1a81a57144f0407587e601d2642cc8501215bbe6fe840920495a16741968522615bb63e980bead9312ecb6447478b061d1a5f4c7990f2e0404b28487190e21052558cbe915a60e045584be9acc60dfc5f456eba1de0ae481a50cda0164334160916a955f0e0455756e988c23e72b73c0d5093503460688074adcb016c92fc03524bd5b8e01a925d03e55b860ed81cf03aa27fab6fc17d2c795b767378e83231210148d15685828a3eba601c02305552f8e30783f4957b300c55e838717c52fdeb4b9684956b0df41c4838b15692fd65fb84ad096e2fd2b6dc5df2bf55b6631e844cadaf01b41fc56d58c7e094ab69c0b503895b463b482fb0edd4f8e9f18bf5094e2fb2b67c13d2d2a0cbab66c4a30a721692b65c63f04a10196032813ead9312b452e48a78afa229ab63c38925b95b1629c853714495b0e4b0895f0bb15b069e78ae29107129c1f388830b555afe548919116c95af630386269107220c9ca56bb897a5a02443c0cd094e221ab5cc1d9095e16aab3fc57b2cfd5ade2e485cf0d195ad65a184a3168125b61e883cd18ca25b2b59c65b2b555ac6b588a7f06fe2cea935c7990f161e5c3c8932f24d607ac0f696aaad630e241be8a82ad5f0cac194813925251f7e09787dead5b1e2c3c882a12d570cbc0d98378ad5318d433056a782d20e549cdc29506e94a660f481ed0651229e0e485a71152229c3f792992736054ab52c78b0f060e6c3b556a385c21daaad7c6350cc54d4634395aea2c70a741ba515795220e345ce41518afa044c2d2935102a13bbe8b18eef22ad5a863cc879701f20482b4fc38f150921ce8a08873222d5a7617a876aad370bbc3b556998a4a148409d83f8ad2f0f441e68520ad2b07b41e886c30bb15a4e48289070bb15a464b389690bb15a3e14c832aad1b0b5481f568b85863fc29a9c53903aa044c9a9932cad1301c41975687acda287408b89faad0b19a4293568382d6135ab40c9d5094e2742b2fc5272cbe14829cec0b304a510be9ce887f085d55be096956e910f04cc4434a6394c6128c2598a5c94c7296c2538a62a7c7128c2598bee8e8f4f8c3a3488787ce1b84443567f87164a6ab3ec53d2cf71e849d05677acee59e625984a7170559de5bc84a316ed59d62c69380ace70d741285671852a48f2b37c13d065d4ed6088838f276a160c45488a70fde4a640a881a32b4d1d269f187488a2304cc2884aa582260454552566d8226045453f47fb8ff616a2b35c4c1095a2752a13d427206a3cb41618feeac3f587ca5e481f825a207ab34c7a10af6169a443c8870929599e2638510accb0774ada56638b060e3494d5661895a075499444b5895212d45c1565f826e135ab2ec02302ce570ab2dc12d2741596614a942ca50b06cc19752798f5249e494256578fe656caaddc7a50b55168e3d285a29e5756ec7954315906e0c52a1fd43f01155956253961aaca703e409f53298f4a4ca23efc7df02a5594608281c4903f1e9425d881ea25744ac7708ed508be3b62b01d6031009593e29e964d8f523fb2b25c17502da135ab24c13d0659591e02181f8ac8b5324402409b803a026ab21c3990edd513e021944ea91b523440454bd8c0a52f2b20d1131c7e101488f45478a8e227442646c98d92200aa27d44f130558fe01d963b19c958f601d80012c7751cc0fb4b2189462c82b1cc4ad162531be088814e874b0e942b341a186ba0c1a0acc78b0f0631ba0aac159034205529cdc1a3030540a6b1780730d165722813cbd3095e) (ReplayFast.packedGroup 6 0x5cda760c5e12592492c9ba8e2710163af62db949e9d3b0abc74e8ebd1d823d0c79684f920693af611892c91e6e13e48274e9d9d7a08c476584f91d393b0679084f91fc93af690384f91d81388ebac8ebd1b8e37f49648e229d7b3af42398f1b0bba5cdc826974d1fc53af6764974d1d793f7e3c587830ed60e5c1bd96a50cd640ac7ef503ba10e4a34743502badc24054b8496bf145d405629c8a229fbf3a4c847823120793ee6345878b0f061dac1bd96a52dc229cc2b583312c0e3ee47e4c3ab15c92c865908b269f731a2c77896369e8b373427c8db69de312b457548a3914611cc2358ef0963f12b458f4f0188e611647804f43a59a4ba4aef4f3da5362fd2799c0592dc53a3e9a6970e8b47168c9b5405580aa5d9a6ffd6c914c12c36b8c8c0a8b474d349e240558dae168c3c187910e2a1e2c3c180552eee1db413a82670c6a17cc331847f04b2114c96f97510b460ffc15780df05de478458697171bfe37ac2798e969bff13e42788de699b302c466c4b0d9bfe3c6c5868f491e6a3d547478eae961b2c34279904121263a3c85d4f1ba12240fc78b90b91d1f08c4a454dff9d1e13e42788f331bfe3d12747ce8f09fe3cc46ff8f429d1f40ec8468dff8bca02326fdc4e109e64762586cf1b09e63aba03dc4f909e2137c7dc4055aea2168cb80937d07fe18d439a82af01be1e2c21586070bd2198c36b974b08a609d412c80d304ce03a4b9681c703ba01540f392fb05da4af416d971f25de00bc24086a700f623464688abf957e37ac27b8e94957f140427a8de491a33994735869389f2376a03dc07b0d2641d44688abf19ca1f2c43388d704860d448734abfa17213dc7aa48d19e2e13dc75746938d263bec86e8f9f11a242ba349c693157e13e47a78b0d1f252afe7cc90ad21ae23460bd887986a22a0a349cef509f23a9203dc07b20ea3e3c27b917280f7454c8ac84f91efd015612c86350cc6114c157878b0f061a4c02a876d090201ec97788d110f2380c6fa84f51bf921e655f8b2520a639ac72f8dc11c3a21e47304b25ae0e2dca55fce551c9613d472d48d18d4e1cd415788d1157e00dc83a902b1fca3b04586d61511ad2afe80a8eb71fbe02b401896ed104923461578c590462234416e8abf0bce179483e4abf83f62014406886710c20f5c82448d1957e5a547a0407b802e5d8a02ac68b0c921cd4157837b0ece0b64177805523c24bbc353807b1bfe23442f385e51cd523460fd880d10c20f5cbba46938d160cc4324866b0d260decbbc46938f161e0c335876d0ad62f5cb1b87a50d26233c468927510aa16a4b8e96388b7713ec2718e8e8b471b5cba8937d2e0a14ac1ff86350f161e44389832d04ea16ec344868b01a6099c0f392fb26864b7c2fa804b01d25cb42ec8663038e0774353853f0b462c343b38589060a4ac4bb84b0daeea2c3427d84fd1bd52c366f385011d2d283e2808e388b4718d42fa866308a64b7c3248735055e283c2b587670b120c149588dfb0b461fd61198f408b47286c3d285a3095a169c5868b13164a1fd453e4dfb9bf641d489e8f7c9bf744f47b64a0f8e6a0abc3c587830cd61db41bd82e11bf6283cbbe82331e7a41d427e8f489e7b41f427f8f3c941f3f2483a8fc32126283c87c4fc9a0f23e6c86c8a0f846605141878a0e9bf70abc6fd8fc920ea13f49134fc99eda383e27f911c9bf7446483a91468b771e44ba897050e260cb49be852b07fe18d439a82af0f1609d4069826701d25cb40e381dd1f921d9cbbb830b060603f409082ad0d4e1704361866308a64bfc5eb85bb1c0637d42748dfa8b7716ec1178e171c1213a470752ff97ae4adc83a978320c708d411890629f931e2c3c1876d06f60ffc39a853f08463f24bc08dff25fe08bc70b8e0909f6384a97fce451c9213ec71c4dff9bfe380c27d8df49f9318d42f4866308a60decbc092b71f9208c411a906309f6417a7e4d2b7055e4bfc171977b04663f647e486ad20e95dee8038fe70d5a5dea97fc30709aa4bfabc1d77b04663f62bc0c6492eff19acbbc577d94365c24508966116255dee80390751fed5de6572970915e15dde24185f32b5d581e5728af115d612b4b035691ad225dce2568970a4b7496c0f94fdf9fbe235c80a57179bfa388c74a8e792b1e3792a9dc9010a6625029cfc7990f161e5c3c892e0a0e33db47be84e91ee9414e62f939f13054126824906520a654ec838528b86165c5c181508b86160c5c184498b8f321e2c3cb8791005a262c9774bd795ca29d45eb8ae29cfb4a2c22a846b1cf9251e3089292921f1844135929291d35dcc6ff407b91d241d484585e7011a01ea474c8e91e52408427f901c91d323a48cd919f09e63e7a474c5e5011a41dc27c8f3c80ab0f94335894700aa5dd4474908b09f637fa474c9830bce217c45c88e91d2a13bc74b48e98d9a13ec27a86ad21e5015602a88e9121e422c2f19075248e1ab47f881471e45422e81f84ef208141d62f186cd2116236a487d021203a13c480d48e984625ddc83a807ba12213bc849405580aa01ec48788e9122d251e4a3970912715dde83b907909e63cf2bbace671bb613fc73557739b9e13fc701513daee61404275913caee744742769114aee35dc46ed8de309d237aabb8d7710a0213ac74757719cd613b4731574f89d640e2046c2312e9d0026004808caedf)) (q (ReplayFast.packedGroup 6 0x11a476d45a1802a007404f4547a73e5d7436b85a10a8e24ae30385ed0c4d168613a85a100aa151c07380d30d1229cc19887130c4e0d2c2e0878b0f061dacb529627072e292c2b587990f2e3a7404f801d1256018a74ec78b0f061dac1cb96a50ad61e643cb8011002a3a7409f81c5125705dc2c4855512553a762b587910a42597c2c4854d125759dc94883ab16d5151ebae85468d2314b429c8a2a8aa31764b49853312d5151e02a84271e5e015404b809507fe1684539856b1d3a3b2c19880770e1210841a5862301ca039c13a8f370a8e262c1d590148a8f09643c587830ed60e5c1bd96a50ad61cd42a386910aa215ac34897352dc20abc3cc87970f225a5c2908527284224ac2a6859309ae114c3538ef1202a0ee442788190476414c7ef803f03f6202ca4f8efb259242ba7efcf4f25923a92495c1b3090e02ec49586688d23553c3488b728a8f15ac3358fd71fbe151c2a8c5511211151e3c885270a8e2fdc0d9842d01753f5e8ee91990a023efa7a3cb83095a2e2279ec2391e0b20644274c1b8c7a1122600cb6b2e522a22590cb2108b611b48c14b219df2115478245518f321e5ca1097270aa2504a348c691095a28a49e68a8a94e35b3c9194a57897612cc2538c1a8b431684bb34a53802e007c04f499b895a266a525c0692b91168602a95090b41242e303868c8da70fbc9fe45a18c6a181c02a84210b4217a433184812dce1a3406987610ece025c2c797631e7a5ddc2b5864906621e2c369890b01ce3cdc7a38a4b06e5242e32483310f1619ac79b8373053a5734aa7890a8da75b9c34680d300aa1b4c0738f470612292eb4a8909a3f62c1427b84dd1f751b4e34680d304b20154b70866b01ce3cdc7a383092d2a2c84aa78b252bf237b22d0c7830f16168436b876c8b43015404b80951e7a18d4324833100ee0dec1cb839b0ec60b6417786070bd21084213866301ca039c13a8485079e10b436989090b4213c4277918e93173ebc8c48501239924264848faf09fe4732484c3cf0d1618d433196e10c9224245258a531316175cb484a538f321e2c3cb93a9016e30040e283b902564e62525c57d140d242634596e10f1619ac7118c012752262c484966113111b4e3c5866b0f223f5c7ef898b25de4ea436297270a8e47447d885012315151e3c88521098a1a2cb70866b1fbe1b4c529853914ae281c5258a71077205742a34a53adc2388c29c84ad14a53f7eb708fdf2e1214e448b4fdf8a7224227ebd1971f7a14048ed4fc9a5e612127dccb5104122cd27a3c0452d413d1630784972bd93cf6bb38f2f88520152790c5e7008652b2778cef115e12c8698e8b21263a5dac853914d2b1e3dfa78dcec12e9e3cd2760c4e90a023cba590c4e90a023e1a58fcb21096e2c7a74ec78b0f060bdcb4d40558d3e0152747c611044d388e747971c94db14b45364e05a0ae38dc1188ff49bdb1e9498685a882b31184a27405580aa05645ebc607132317bc313405597ae056402a878b0f0637b436b974b0ed61da4295837b0ad65d4413a868b13225d5a6ddc7830f161b5c3b487911b7537b65eb80550f161e0c36b974b0ed61da4295837b0ad65d6a6ddc5892ded2f5e02a81591b761e2c3c186d70ed60bbc1bd8bd714e615ac1988735055e5d4413a8f3704b21a2434587130c4e17b46f68bfd1c0a5d6474e95bc9c0b0abcb3b899108a63a747608f449bdb056402a8a730ad609d4345833117b22fbeacd8b7e9323264498c8bee9b770154539856b066209d43458af11de23f225ecc3ab16d12f5e02a975104ea034c07481c70dae2f5c3898fde97af1e2c3c186d70ed60decbbf4b1196d60cdc5a941599bda36ec02a934303ce388c13a815905f60e6c1cb837b0d163ee43c8975106525b442b592df0f165d2c29f8623241214ac97780150d8a134c2a6858917ae4c645118bf525222f62583ca1516220ce45834ded9b7601549a181e71c4609d40ac82fb06f61a2c79b96d10ad63ee496f8f1b0e6a037c3c587910bde48249778015005e5d2c29f86c50a56134c2a6858922563cf476d909f25665cda6ddcf1b1c46015439a82af01be1e2c9be975104ea3cdcb96825901a603a40ee8f210dae5d2c29584232e6a2f5cbab8f471b7657d46f68db92e8637d26ddc22f1c0a4b246dd4f47846608d47e38f431d613c861ff82af1e8e5d5c7908df11b7a4b2470c4f219e425d348228f431d853d1e5728a0b14ea46445714f219fb63d0c7594f1b9e6e3c8402a81e72686388caaf8fb904ea056417d975125be0ffc78d8fd71e8e08cc7f1ce691bd2140474c4f47a0f63d1c28090949faf3b8489a8e47214a418488d8f7b218e452401881e3015601641e1846d01da178c99b4f1b9e4201540f393431c4609d40ac82fb01a61a2cba892df07fe037c78d8ee1226a391c830911b2292016423697409f731e2c3c182e92d453cde13382749e43388c02a975104ea1a2c0698f371c2b38548028f211c0138567dc8f21045e38527dcce470462418279bc0551e362bc477891349e3703a40e38f1a9e4308d41198fd69e371e44b82832d00aa1e2c3c1866b0dae5d2c3b5852b06f65df2765c78b0f060bb4b4e4ec988f25cda711c33107fe015439a82af01be1e2c3c197510e261b5c3b5827506f60bb4177825904ce47847dc8fdf1c463a74ade8f4508e63b047018ded0bba) (q (ReplayFast.packedGroup 6 0x5cb24fac42d00ee31e40e1859d0362167c2f6971f2a7e108c6c980e91b4a124429689f4aa7f070c0d8859f0c4e1a8c6c980e909125bc20acc0ad078e349c01d81df03ee0564402880d1ad61ec43e387d32c8a32942f6971f011e02fc1ff845324cd0e66693839882b3179cb8c81589a4f16742cf805900b654fa1cccc790732349c6c4845b1b25349e229959c873331e43c681b91a4e3624a978d0b01565cbc6b585f72a2236741e487b701d6591407a83991949349e63c83c7015a5cbc6b587b72c8a5cd21cccd27009a54e435c82eb024e0ddc1cc86dc8f6f00ec0ef87b70f9e5ca2b9ac5f700ee31e40e181b10b3e329402692190832364c0748d7d01c212444ea572f8076179cb8c972d91b6218c3ea9729817e5c7e0708d92ae330ffc2ce859f080a566c6be571785fa028ab83c4552eda260ab7bd50d1b395bd631d96ed8bd21a8c330564581de03b4b2256e38d5a1aacb22cd272a4236723a4c7a10e9152462f99490a89f179c208944e843b02acb2285af0b5a0874123564583ee4fd440285b310ce091a9fad64503ed49de0ec92772e3922762ba93f4912b227444a4173876e1a243cd416f82e605bab68d2192d9f004491156bf809a0482b3ad675093d5a960ba873106e9536624094d887b717dc1ed46b3a5021adc35996a3837a1492b50c6e70f355a7620c83da82df05bc016569b8dce1482b48c6e72d31257e4af85d8ad1f1b9c2925675837614a2b24c7250ad158e633f96bca7e7126424d878b27e558de9f6924aac5f1ca439685d8ac2b19fc912560788464e1aafac0d5093d57260269218ab37182c1fa54fb8c163372445c2631d3921a64458868a8c3107ca3042e785ce547a67cc6eb29f522260238cf890eb222443a556b803a0482aafc19305c6028aa7bc4810cc953c635682c10519539603394f4a9af168409054c3803a4bf2a56c049084e0272a24c047013d504e23e8cdaa81717b490e5407809a17cc23f921c815f219c057824902c21ec2a02c6b1051d4f6e3158436a7a300c404753c588fe49f29dfc6710afa12b45ff4513ab764f6c28945a98f4a16a293cc1db24f13016b78940d095e30129d4c6cf0daa4d429cfc3b50dd21e6a9ccc0b929ed4e460399390a687187c30c85d8941b4d0c16b82c11eb527164e2808514194e5651a808313b14e4630b83f8a58f4b1c0fd49b78112021c4db46ef8dde149a9b5c36528094d0e79482c31fd54cde35e82a6a61b120ca4d46bb8d7e1aec3cd501989ca406281bc4e9206d043e045810f28912c66176812293c3296c4f0808316314b96445885ca5031ad4359879aa4631c9c1bc514d86ea042c398872b09a1350606692e49a7f350469f81c49d931e9c0ed84bb277d1b9637286e30bb11fce1a187f28d2f19c425886969b6715ac1d54d0f8dce0fbc94081bb093d3436a77923118f51f6e0eb80830fb6038a3f9c08328461fcc9384d058d16453424e4ca783a2501a644c7f32e39315630e8c5483b31e940ec4c558c464a52628c7ab0ed107660ec84c10b5531368fe80e88a3f264cad4851f0b1e196c24685ed18a9238e0ee95ef0c9b1d9c0cb451f83ba03544c995a900d24c341e6867f244a167c3d6868f01be1a8c3058cdd0c9a4be428f85eb0dce48bc47192c50e4a257e012844e8a3f0774626851f032e257c3b44c4dabde1dac4afc72323dd147e3aa818b0f36147c0e2464da3fa523c39a81790f1e3384626895f0ed21dac0c9839b043619346828d0f1912343423982d71681193610d803b015602f43ea87d3118a203462890750c99314665388cd1b65257e67081bd036e1e5439a85eb0e0e1b3c2928c510b1a111c0cb895f0bb131462d084d6989b32cc6288cc7197e334c23985df2e85257e6268ec90a6e257a764c03b1b4e359c68485e11d914c760ee80e8a61b03544c981dd084203a297fd0c322860b04800451d8a3a01c41fd52e98dce149a95ec5ed24314ace2e385cf09ae00741fc52918c721142946c6130f35481eb7a9124a3b317ec90c518385e20e7a8c0c1e904dd4536979826ea1b34edc19743f780da0fda86bc8611305431e35b84d0a177257c4b0802ca14f16f42e38660a14b0fd41fd806d2449424e59d94d716954246034809ca03f190422448458c6e1982414c13d27fa48cc74e901e86b7187c30c9294833f20a494f884510960d6c0cf936aa11f1e9c9c883baa10f11fca78507b8c16108431350798c6e4afa607c1df046201643ddc7bb03e52ffe3d28c0e97c35394af7859895772aec5f0838717fd2b6e1c08adaa0ef00cca6150758c925cd2827c6ed2d1d413633c9394899f1bac26750498bc2578281ec7252ce940a637996489d3b185cb174aa98732502a3eec5dd155101e60188078897f12fc3ee4547876e4f4202ac54700aa5d2a6ddd5cf0f2f1a2c33f82748db70d0c5b5405580aa039c072903d1d3a151c3cc87972c4e294c2d0860723fa1a7c31382750b82170c3458a4b1b7606cc9f386db027a15026ddc78b0f061b5c3b496a50f321e5c3c881c51b765cba308c611205140f674e8fe4a0570c043b183069fcb1a74bb346db8b821b6c1858307072e460274ec0550a8e3a72590d077045e406a451d29111462c8279bcf371fbf3f7c23584731da93f7e76d847922253cde89a911b08da3b82797d56b07ad3b2e0b594449d3b10a4ba54a7388ee) (ReplayFast.packedGroup 6 0x35ac3ee8ccd00860834684827b1b0a31cc315845f015a0e449259375100a203439b8739243e200c3e98c7b0c0a180c2ff80bf01962212106c7dd199a010c2808ca109f6368c2748d9901fe52546918d6b0d5a177c1e1809303c218b40fd880510ce20bc4018a452b420034123820d076a2b82522c093042a577c63947dd98e6140465084fb1b4613a46cc80ff2bb6354439f94951a46177c23c87dd1b0a33846848399242651da3eec501194213ec6d184e91b3203fcaed8d51007a11e439f878f0c921e1c363876b292a348c6b586ad0bbe0f0c04981e1037a07040d781b7076a18ac05694e918b61f7492692411186123c17985fd0c0a0ffc3e98d3f1af257b405f830f188602145224d6b85820af46b58ccc9ae320bc0f086ad01da200c3d882192b4135b62e784d69ad7576c6a84d6785ae0b0465093ff1a45358e27484fb1b3215346d14d5b8d7a0ab26a3c26925251a6e06a97050d3508162f882049a6318ac22c865294cf299ca914d2783660dd20c2c7a302be15dc0c24d178e56458a685c5bd0b921b72059c24f01665b4a680c6ad06a20a3267ac53d0b5507660ec84c125ad339e2a784d0872317841c84cd1a27a41c265fc5c70b9e0aacb574b3196623c7477d846b1e213296b9e8c649923055463cc1d327c13186238846f1df1311e07a9404984f03d46134b31966211b423c91d296634684239918e965f1e5cafa4a79aca60712472c8e51daa3b6c22a8ed891cb2394889845b2221239623688e492af1214948848c916f11ac2a5489fae7a516c18147bb83de283486e82bf1f3d1cee2368479206502f601d81fb28e602f238cd117227213ac7bb4677a54e11cc2358ef4872300ecb1b4345868a3c048d784671e150d168e58f1508b646e2144d30b04dd0a060f59180847f4ff474e9028843f0ed409a965104271ba419541a7a7ae0652078c04f0bf60f7a005c03b03e6201443395df04b618b42f08809117e20bc408880f03c258fc92181cb0f3e03c410f800b00be29e440040f18b6a180c14788b701e2069a107c7a30689067e1c980bd07221cec0eb928e81df227c65f83b51662067c63094a9007608fc648820f1a2e339c16b80ef1671083e04983b5057e083c1098b38847f227c65f8c61007652a40cf8b3101260ecc1da93ff1a2e083c1098b3905820acc6b894591a61084e0f082870502082410989530f75083e1da83b7165a0a04597419f98c20abc44f8cbf076e067c92594791ad9067ea5483b5041e2d3c1db8b2f047e345c1578b31113e32fc1d988051012487c45f828901da32444ab8d0125e64ecc1288d5b1ada18a433b85e118f64dd49ed864f04be0e0438c819e92af0ed4107823f1a2e2cc444f8cbf01260d446a382ef1a62253e1178ae08513201444f8cbf007652a41da820f12ae0edc597809303c21ec41058ae0841f08fc68b82af1662227c65f8093076e0a1c1878d310512351c17782f11922086c6b8803f29522334402820f129e3096104892e841f024c0f083b70f62084c1078adc85132cc41448287113e32fc1d983b706a2340497993b304a2356c6b68c610c520f1c33b85e1249600ec9ba8805101e0e04a738b32847f0abc598889f197e024c0f083b3076a0edca4994bf1ac600ec1e4823f19220b74171945505d634c46a386a70b9e35c411782510bca07cc6808805101622e46238c2529822cca623c2af076a2d3c612c3810d9908fe1da82af01de2b841da83b32926358c44f823f197d03be1da83b32926358c44f8cbf01de08fe11f84e11acd03be1da83b32926358c1e4889f197e024ca5f803b295203bc0f083b703e620143d8821315b92cc6612809307660edc5984c2587660ed45a64a798d5e4a3a4fbc09307660ed453c49e5857605ec54e489f838206bc1db8c4d04e51ede01c817b01850316062880c8cef0ecc9798d5b08ce3182300c3b3076a0b74152454b87a623ac23684691e31132607c93de873318b432940c9a78e51ea057c0af19a217bc1cc8d6b019207fa1ccc0af25be33421acd50901d105660f180ab0f6103260578cd1019236c417f9511194a13ac6ce4131809e476207bc59d0b3e1064acd40af815e05646b540af8b3e02bc62396011afa109ca4780f71b2636242cf849109121a8c5bc84bb171d03de0578c4718f200eca478453084e01242cf96011afa0f140ef859b085a54bcac48d0b1b5e364c05585e10c5a0d6492583990d1e490c45e88c310ce1f4c12480bf0186037c0ae89e5013a27dc029871f0f62152cb2282830262132407b889e873302bc62385ed084e167c2cd86270b8e589c22843598156167c40688090fa622fc05f924301be1a3c4f14159819236c4a888d9d09ba1c1c6d240c98a0213a4b7b8ca4815f31e41cc8db10bca05646c480af007607dc40687d32a5e342c06495031b5e4b346c940c9aa5e342c229971f2c7d02bea978d0b01565b8c2f28d270076077c612859d0b3e08c467a93471afa0f149f88d6b2e3e54fc229847f0f6e02fc6d78d930f9618b4b9b80c925d63d0c05788030e7e1ce439b924b050619dc3008358aa7f1834a978d0b0b36167ca81844b1b5e006c94982591e86364a9f8d52f1a1602ac2f2803b2e325c7c4fa845308f2540c6d749f5a7e2236a0acc3991b62179463c803b0b3a167c0568159046233d49a3860d1afa27d46b5971908c2))))) (q (q (q (ReplayFast.packedGroup 6 0x348c15c837b035e06dc0cc94e280bb0ecc00783b527fe348c15c837b0f1e1e1c6d5805d1b461db43a08b4a80bb002c0778dab0bca0ecc00783b527fe348c35682b906f61e3c3c383b72a62369c3b58c730e7e2ee401d88cb02c625f45da8ba3050e201440794e71a11003e0078d23292a366402e8da3033e328417580f2833f01746d1800f1a4652542738d9881e713946d5405d801e348c3c3879500ba03cc6a882d90e2903ce02e8dab001e348ca4a8d99001603bc63980f31b4e54c42768ca081e701746d5800f1a4652546cc82af001603bc39f85dd09da328402694c728aa33342e0935b07c6114cba28d8480bb003c69182af001603bc1d983b50bee1ae4a658c73055a333400a883307c6369c02e8d84801f003c666805f80164b7c077400f855e0ecc1db800f1a124ecc13d8da71b0a31cc02ec3911b1d003e0078d5101260ecc1da83b706a25352007c00f199a024c0d781b7037a070402f82ef00b9017e00580ef18e603cc6d385f300be0f1c6c2847f0c72199c4b287671b1e11c46d1405f98e6003c66680f31b4e4ecc68480ab001603bc2f98ca101da00fc157809303c2303c621804900be0bc46d588cd0bca20143d88d7100c218cc6bc8d85083611fc1ef40f398e6003c6668ca1007e0abc04983b3076e492c2f0880501e6342413d8251049e361431480a5078e017c6b882f11b5503ce0078ccd055e31cc9258805105e178465080ed007e024c05592c90c5a017c1788dab1ae23094ad0405f999a024c0de81c1035e06dc02ec3b51a7e0c3c4a7400f8f0e1e5417d82ed0e29002e007805d194203cc00582fb0a0236aa005c05f1a4601746508c730016369c9d98d09076606bc0db83b71aa206540bd835113ee2a5a079c05d001e0f4c0798d23299652545828daa81e7002c6d3805d033e35449d98d0906a203ca0cfc3b3035e06dc1ce864d073d03ce02e8ca118e60ecc0d781b71aa206544f2405d8016369c00793c30016369c00793b31a1254146a894c71a460d4404981bd076607040d781b7076a0bcc69f830f1699003e639800b1b4e067c0798763001e0abca37400f8016369c0cf93b31a12333407987630086179c0fd880d0fa601746d1847709fa51ec6508179001d0176666800b1b4e067c9d98d090bce010c0fd880d10c21f4c402921f10ce02ac079805f1a460f0c04981e118ae328407687b100c20174106863308c24b8c46b8cd909d610dc67283d728f60d5c12e84ab092a21fc44e420d8ec617c4a6c8d84833f03cc666805f1a46010c2f3800b1b4e3544639820d033e0ae40fd8805105e219c0558351049210e497185b71b32361414886b70a9a03ac26b420d9b46333402f8d23057203cc02185e70f1e06dc23b81fb09c613f44068d9919421f4ca2d94f30ace338468440f3999a017c69180430bce36ac16086ad18e608346a888cb101622e407987350d9903ce0058da701e6067e9d98d0881e7010c465880d09f6368c40588470fa62014417886700be348c35682c10016369c04983a901560d4468092ed04864b8c1488311062618bc318825b1b0a03cc0cf84811ac6165a106cdab0016369c1d984fb1b461d9c280949d1941082e3b3946e80bf52546cc805f09d236aa02fd4951b320ecca9c805e80170ecc1068dab0016348ca4a95391b32017e2758ca0801f0ecca67400b801e342431685df0786024c6398479007a02ac02f8ccd001605e4a3d87cb0fa6219c40694752bbe083c0fd400b801e3424639805f199a058c6a880ab007a11e4316820d1b56177c1e18093037a0ecc0e083a9035e06dc105886728ea577c1aa835704b60974107924b26ea203440487350fa6218445f83a1018602fc1eb864f05e2072c3cf84bf1a7e0c3c005420f83c20a141418803042e1ec2105c3b3100a22f40fd8399055e1cd41d04163a8ee0ae443388052495017e639803d08f2003c684820d1b56177c02f817902c635440bd92bb1941058e1d982fb0739017e1d9947b296a1f546a888c505f60e6439a839e801f003c01e8c72801f003c6a883b7076609ec6c2845f041a36ac2ef805f18e6050c95d8ccc828702b431582b924964dd4402880d243e1f4c21b80c30a860e1ca2d84391b31017e0078d51076e0ecc13d8d85194203b415d845f0bbe0f0c04981e118e602b40bd80c30f961f543e987b110c62034029805907ae07ec62183ff28923332007c3b7076609ec1068dab0bfe32840078bb10eca13f46d1400f841a36ac1db83b304f636140498c730bfe3284007837b037a07041d481af036e05e40cb8765043234fc18787dd056a0c3c07680ad007a117c31585df0786078406187cb0fa21f54417921f10061ec43f2883f118a0a2c21b8c7b0e3a1abc02f805d04160464a7481630cf2050c107928e84331d941d99182801f0edc1d9827b0bfe32840768c7306f6361422f820d1b5619241e980930c0a35e42458765001e086410b87dc801f0edc1d9827b1b0a02b401e845f0c56177c1e1809303c2003c431887b09d60f5c21b8c7b1b320ffc2a1848f256609423eec56b07660ed41db8ba517522e9c38d81db25a5122e6508c73012606bc0db83b5076e122c0cb8da302fa2a6410a8aaa8bff08346d5878f036e315c2b38da328b6138c6cc420d8bbe0f0c04981e107660ea41db84e90a0213ec6cc8ca11b46525407f8d230d5a) (ReplayFast.packedGroup 6 0x36aa1e7c1d3079e022404188fa879f36745cf83cb079a0f3c71c8e3b1c7a055c3f887d91b4e265c248927f11f524c69878d9d079a240c478893b19c236ba483c3cd132636740108019120e25b449889690c4a027c4b080891b553ae66ce83cb079a443c207911e9b6336741e683cf1c7638f42488e3e9b5f021471d4dab87ce38ea6d3c4011c7d369637085109b3b36742ea85c30ba2172cb494bb987fe189a4cecbb9127d215e47d81d7173e26743d485ab1b4a22ac4cb87d90942215c4ba4da5819612bc96096b89b471e2c3b64d9d92ba0d0c4984d998dd20cb24cec4bd1339364e3d085a6812300dc0484d8f8f121db26c4d1bf1e0e46142338efa9b0b074cb8e4d7d9de635e66bc8f08906320c41474511898e14425f2c4a317c935e62748f109ae35694b7c4ba3895a2e8a4cec8fb095e13044cb8bb91339220e33c88829ad70e1c99c4d67871a06125cfc52d0a562e7c2ea85c30ba2172c29c89129ac706e43cd4d518ece5bb2693c5e72c8d348e374832881eb03d41a8829110624b8a684c4010922193491d8c7a9a03077c01d80ad27752a9e16982d11f812a965538aa499e7430c1609142843b00ec10e4ceb8c0a4fd2670c94307ce24fa666c62b08be193a639c3cb079a5b746394ca1852a0ca419387891a4d31ceb80896090b7177cb10409190b6024262bc7890efe1c52621c7ab2e19309630296fe981f3f0427591d697d71e243b54be58ade10ba5d2cba5004e0f2c2c78956974b16245d24bc1879a0f3cb734bbf879e0f44b2449098a5624225dcc3cd079e2b6a5dac67101e712b46f640bd81e602f25d8c31f04552ea629993a0974f170c2e58626974b0f3c1e88560974719c49944ba18a7e2e7e373969689431a2c1e683cf01ba12825a6c3cd079e19fc2504b0382d64fea56dc67f09312af614a8212956b0b4c7f84ab3825e1fbc44b95b309ce143a0d0c1a106152ab675c8ebe954f0e340cf4aa5833e2ad4a3e4a9da26e40d4162916a95370d2cb384177802a004c0c5817695332a6416980bc95332a6479a82bd1e452a6615d82d51fe52a5e50e853d167d2a563cd8559042929de3ad87510f3529c62409224948b4b9426148819102413251ec4ad163528367da84eb238d281e30986e719b90c465068310866b0cfc19a8b0293ef18d431b879a93cb1bcc53849d79f823cc41608f64936b2a945038117147925f62a6859492cb2af44b28ab3071a2faa4b2c37f15b5254eaff89d6929f12bc59348d7821248ca44ec6b709ad221636786d50bb121fe25c89de90f74f9443d8f7f09ea3e3a43dc4f709f24562437c3b701ae02dc0e247dd871e2f923ddcf9f09e23e6a38ec71d1f7e13d47e2471d89ee14048ee46af8c261b9c1fe464d88da00f41eb46318dd20cba317c0ad017d17fe06a80cf0899165e1a894db049112fe01e80ab017e1f2c3ea886710c6091c2d783d689170354b0a443984e22f0421c8271178228cc29c87a503aa16ac45588c70842505c98d8bbe887312b45df8421282d105625d95bb115221bc25d841487530ea421c89c3011226d221cc087010a282a1d4cae713a2020c51243138de659ba188c7bb20410ba62a6973c85170fbcafa428785ea0ba491e4285829a33da121c059048509462aa8176848708cc675420d88f211cc10690d4848319042a9844e8433187c37242178172191412942158d76135a107c553203d0836106847308a6336c7b0420d88a6083400a940a841b083c233847b042a085c2298473041a17dc87784ed21d1085e229949921ca050c8794215841e11cc233847b09c20854876814321c5085623990e8841f114c239846708f6173c2e0921d0026083c27090ed21c65774874420f88e6114c106d49b21d5082e35b81438a9a135a079c2c105a60b5c7ac40bd817a0afc16890d0817b3e3c15c8f6880bf0dfc9b6405d8b7e173c36e400f86724f52005cc730016369c0078d090156017c66682170076017440687d3018611cc6c7405d80be33340058da7012606f40e081af036e083c8248dab045e1c2469f400f8016369c02f8ccd00761784106821700ba354400783b3076e09ec6c2839f015a119c39a93ca8017003c00580ef01e601746a8800f19e64ecc6848217001e002c077879903820edc6d585e50286082c10a8b9f08fe31cc9128d8f015602f42578ba0842b36ac0a1820b0bca01746a893b31a12003c04983b5076e51bc5a08b390cb6082413c8c7301be58fa105c05d1aa2003c10a820b1b4508566d581430bca4ecc684800f012607841d983b50ad6086459d8953167215bc120821504122d1c0fa9403100a4f046914219801e0edc596421780ba354400783b329a1083e0a1924a841b0ecc1db862d0c56342413d8d848287003c1d983b51acd01760d781b706f601746508195028605ec6394143801e050c54d8093076e2a541048a768287050c02e8ca105a20aec66694cb1a45067e5538ab5070a2ab20a1c05d194236ac16a81430f1e0dec3c3876b0eda01746508dab05aa003c00580ef076606bc0db8c73032a05ec54e84ed1b32525469194a506a234220a1c05d19420dec00783b3035e06dca388c7280bb003c00580ef00ba03ce1018ccc80bb0ecc00783b527fe348c00580ef009a01742fb920f08a603cc6d1953107c6369c6398d850bc200ec0a140f38ad60ecc00783b527fe)) (q (ReplayFast.packedGroup 6 0xc244a8425b818e0ec40f681e90412096c4aa831312d6500448248b3818e1c5e12c8274830b25cc0f681eb06e205a40c2891a877700f4a3d4185830a0e344ad4185818e0eec0c2820912590eee4598954830b07a40f38fcd03da41440f5904706e205a41b9871702b60d3c4ad892d12de246c19b8577039a06141dd93ad00760b042f292c728e922ce0f681e903d60dcc1b88789250922be0f381e903d6411c1188fdc910f096491c47bd84663f5237bc34b08c707b40f48d22818f031c49640f381be09f2063c6f708c62534079895b03d207ac340826f0f52031c3dc85d70b8a174c2e696928def2534079827111e5118e4a680f304e21bdc23188fd094e189447c4463929a1bdc23180f28b4748c41ce4463897a12bc312899481e7253407988870f7a22bc1bd85d30dee0094226827d01a60a04335897112b64d940ed85a308c611ec77f48af81e6258a443c94d0dee221c4cf84ad1341221e4a686f7096e128c4d247bd81e6174c4a686f7004a113413e88b30662034c140878b0f06171433187090ed622bc47787bd133e221c4d047bd8f7a25c2477c1e703d240ea457c5d30b8a198c45748b38ba6171433181e703d25d5c457d48f1146258a443c5d5130d205e7f78ffd056a3cb2079c27d129a17142e980f3110e198440b88af131e26b4a0c8916915f253440b86f7115e259c4ad891b12e612b42c19364915f253406988ae902f0dec40b858b1d9522be0ee858b01d2224ea2f848c910f03cc4a680d3050201542c48887091a1924449895b129a034c140879103da07a44b888af06620cf419b832912ed22be4a6881701a60a0433586f7211e12b44b348938b122534069828100aa224a44ad70f269a5462443c0f30b122534069828100aa056c3c58783110e1dbc1ce889383ba05ac457488781e616244a680d3050201540ad878b0f0611fc2b3938126fa0e74213946b0ed903ce4ad894d01a6224c44a81dd01d2009437b85c5002e03cc2b5888712ad22be01480172b8503ce4a680d3050219ac4498971129a1bdc4b381db01e522564a680d3050219ac40b88af112a22cc0e688ef13524da49d68853135a1fe402a92dd12f123be0e6894d01a60a0433597089167253437b8923124e12b49b248af929a1bdc4c4898f123e26342568573039e37b244ac57d0ada2492449c649004a174c4a686f708a2121c24480d30502079c0f4889301d2077442b859500aa0d34bab977312cd224e2e28017110f109c90c481786f6205c43ec95b10d7246c1bf895890af07b40f481eb035606b486c481583da07ac0d481ad102a0de240bc1ed03d60dc41b981b5102b1e2c14048138b8a173431347f3802e171490c47eb9d863acc1188dbc8fb706ec13747bd8c9625ca3dcc3430fb51bde06e868b050119d644a9334894b0e8c0adc17502b51256342826e8927075429c85aa886300641ad92e087cf0f9c43e8893092a1decb06429f82260454551428d853e0de20b0c5e7081e02320a5c6ad080a18142f18037078601640f082b7061e309440b8815102621ac3e388610f7222cca9a8cf7011e0f5cad0828d0cea10c425280cb029605040b084928cbf14549bf45d583b612b42e8c6710139172e13182748a231bdc381879a879f2c148fd8909181d0eee3d193ab07750f36b6e83cf079a10342018e6c89430e2c56943d180321cac3979342879f0f3472e84071cc10f362058413082245d21e5c38717850ebe775916702fa3e120adc1ed03d61cc41bc409d8f4e4b52015c5e90cbd00869be8194803336745cf895d0032076c93b88f7178200844b4402783a63224ad94021895a00aa00cc3cb0c4a0f2c04e815b004e0f3c4ae83cd0042006404f83ae879b0f344bf88fb132609c44cb8975019a19e41048261253e212c45743cb974e0f3c4c0815b004e36745cf8ba1134e246409994230fde213c457895c813b027431283cb013a2e7c5d0815b134e246409987f312b90f2e04e83cf0c4a260204ec027013a257406f8856813b009c00c802101be02741d7cb9f18e636741e583cd0e26172a0adc027079e252449b815b11e2128449d83af095626721d7c93b120636745cf812d194e07443f887d901c649fc0638b4d127d056e1d78d9d173e0f344c98271127e24cc06683d11742250c481812f0dc2508c0ea87eb0fde224c3de88a90a22056cb348945177e252a1e8c3cd132624fc5cf80210032027c63987131b61054e33c8886805736745cf85c2804f2e7c03b8d9d004e12842e886250056268c2bc954f12b900ae3128919173e31cc0ea8ba1079e2f6c5e08d9d00560f2c00c83d10e0e1c4c89e8cd102a604843f78ba5115259a44d745d18c4a246404188fe894318944a440278942009c75c8d9d079610142049112804f00840158027003242ea250cb9f00ee17421e7c3cf00322e7c01084a1013e17463898c728943189425045c38f5235c2250c3cf12ba0d2c1e683d118ca24644d3897b025e36745cf81152cae49c21e7c3cd07a231946ce8b9f12ba0f3c48c89a7025e1ea4aa793530ad615b44948b0313550f3e4ae89070b86366499d84a1261e0f341e88c650c4a24c41e785d10112021c47745d19b3a0f2c1e685cb9c72369c71d43cf921a266409783ce8b874c3c1e683d118ca36742ea85c30ba2172c09581bb169a189449883cf122623bc488890d010e) (q (ReplayFast.packedGroup 6 0x26041bd859b0b3e2e340ae961b2caa12b45be8625173105762cd833d15dd0336066867902b926162bd856d173526060dc856b0362066222bc59b08ae15b45c3497f8a5a14e4532497b8ada30724bcc97915a615c456749798ae6160c60f49779b420b5c665447788ee32b464182c1191511deacf8d2d057e335a232c57d0ada2b3a22bc47712ee119422b8c6c88ef540c23b49779b0211c463449758d561ab46b295211a3111dea9284771ade11ec631447788ea11dc63e49738f221e0c343868312e3259c38a496f955e2ada4b6ca4713fa0e044ff496b8b36015436b87ab0e4a1da43cd89698cb2197437249678db21b442e6496393ca3a749fe496181fa0bac092495f855a0aa416c942e8dd71bac09b852292bb0b5c7ab495b8e4a58ca4acc6e70e291a663d28698927b04cc49e495587324854a594951826624b24a6c1b7035e065a4a5c58b02d648024a4c5e90cc101c603895c6928b188c30e85cc928724740cb471ba7a626145958b150dae2bf42b68a19067e1c6a4a0d01105863fa249fc57d2a9d24ee2cd8589245e4c7c3cd49378a720cfc94d49359d3a12749c846eb8a424ff437582a892673a4c8cc840f239524c6392876a92530b140fa4927809a518a442c03329b9183e307928c8ceb19d46d240198032221210cc0190431249600c895e92470064b17491f803233e20b7c01902dd069e00c81a6923b00649eb4919803231521adc01906b51b9600c86e4922f00649cb491380324ea2488c0192685243600c9350920f00649f549038032573247ec0192875237e00c943290930064977483780324f9a3fcc019265d1c7e00c88de8def0064962466980324a8a328c0192529176600c91fe8baf0064334402d803200b22e6c0190bb115de29c960a88c71204a804315825e1ea45d4425b8e7a194200bc029002e0492099c0c704b209cc37b85d70b8a174c2e6813306765a4a0adc41d0c4d04ce231831501be056c4ac86f70126007c1bd80c704b209d44ad81331206246c3d68055039a0ee44278853109620dc424929f286e35044b589670b3a122c12d87252d41096e216896f0e3e096a0adc01f06f6031c1ca839702b6246c4b9896f12b607349c285771ace4eb40af885310961fe4424929f03064dec6a080391a190c5637b801f06f6031c12c8951066609d4139895b02660e7448d815b039a25bc1dc831510a51bde0f681e912aa1bdc47e8d228def1bdc4aa4903803e04cc1d148ff9336265218ac7f90629118e063820912aa23fc47e846291ff07a40f680c70412255469180c704120d2c4aa48fd818e096413980c704b223f4099827491fb00640638259003e09d42eb81ed0b8a07a41a6839d074e1ba4935832f037e495a12ec25d090d23ee0db8d628c6307b40f486308e8f073c3a341518a72054247cc5df1a1123de06a8a7091e70dec54c48f183aa33d2359c59d0d6523be0ed92769177571460248b38a7e343a0a9c53102a50ec60ea83b0851b05b414648af86962af2441c6bf19cd21f601d88ca90d717b4b4e484d88fe5242419c5f32619180607e860081b3006412c80c701b11fee0e787fa8e8f1e843a34151839205423d1c1cf27691d161e98e7c8dc300eca4546df87fe5aea2a8c53111050ec62bc96cc875b19c4b30438589f237ea1bec37d07090c560e696c684bb12342c5845082af412c1188e208267007c1bd813302ae4da44ad4157818e07b40f4831312aa08242eb85c50ba61734427884b0fde4a7c6a089670cfe0a2c12e413382ae007c1bd80c712d6255410481330dc2256c9b48337062a213a0abc95b02ae007c1bd936910a649d41d681db2cd225ca0abc01f06f6031c2eb81ed005200942e981e9030a147c4ad896703b64da43d48679019a214c0ae92750412255418983ad263216ac2b584a302ae258a1d6c01903da07a418985d70b8a174c2e6855082af196c24483b108a1007e0ab88b3003e0eb428f8184875b055c00f85d30dbe0094226903d075a031c4b1896717ca25ba36fc18502ae22cc3d6801f0cb64a242c780250ba6147c228848887634bf44c243ad83da07ac0ab933112b10d5e1068ecc84c3035491241f183da07a4096812f126a0c4c4a0415da6d24a84130401f803e07b40f58157266221f200fc91b039e07b40f58157266225640ae801f03d206140f8905106ae246c06381e9002e256c9b488531096212494f8d4112ce0354459848b085a41a412d896f26ae258c762858108e611b4836906f1066419212dc573250d07c64ad892d26d2096c429401f83da07ac0ab9331018e09640f4895b125a09cc13a886b208e4da445782091096386c4aa929f0626097c00f899312cd0616063825904e5055e1d88185018e09642eb81ed0b8a174c0f485cd12b625cc496891b12b21e8c1c081db26d2213c429884b0fde4a7c459827302ae35044b3899303e20c4c1f7895504bb5b0cab7969283e356a400fc01f0b9a53120abc0df253e031c0f6801f03d217340f5820912aa0c4c0ab88af04be386c4b394c51325055e00c81ed03d2031c10489550626175c0f385c50ba6173412e83ad0dbe0cbc194812b0662096c1a589050aa20d544a881571fd207c404492348e3714e4aa743b1830a05e448e897303da079c4ad89590f464e1438d815d0b06214c425884d0ff2210c45d95a728721d1408682c30d8e) (ReplayFast.packedGroup 6 0x138465649fd85620abc16b85e5185627f4a8a8c8693fb00d4436880f135708c40fb499f824e284c50c8cd709be332a093c977132a0ac415d82af01ea02bc2cd8d25199e2b24651819301fa164c0938453002201344fe92171af626ac4cf4977932a0aec15780f5015e25dc5678d25194603f40c989ac959f25dc50c89ff132e137c65649ff93fe26524bbcac91432284c2708976958b28645624ac9943236b416b8cce958b365c16b8cc8955f11e4b8d4995932a286638482b0932b265415d82af01ea02bc50c8aaf19ae34b46ab82d1195a03f455b8dad19024f7c6258ac51592049c0bc84dd1ae654c466d8db508a6365c2f080e12c792b2602684dd1ae52b16557899519ae355c1688cad057634b415882af0f1a06e41188ac519f52ade38982b0955f0ac45578ab70e26354a55bc4df14312abe50c899505a62abc55b4ac5862e2324ac693fe955f0b4c16a8c83057632d407e82af282128664ca8a13199636841698d4e94271314a88950d132d1c2ea908d2c85630ac4157870b1a8a284c69782d305aa32e49578c8c94270ac43858d45132a32e416b89ff1919267601182548e170ac40e181bf0b3a06c40dc87070d2234fa15dc2b1133a0af415d82b914261c243858c8c9427284c656499d84fe0abc4ce8a190246564a50cc99d05860ac40e181bf036206e450c8d452a2234f43838a7189c234fa50cc99d1632043413f8a18933b09fc158899d13fe323458c8a198e1211da509cd4503fa335a4ffc0f5015e064cab4499d856234bc64789ff133a07f465e49ff85621c2469742b185622656157812285630ac438dc33d0682288a158c2af01ea02bc1588aaf0e36335c164935519791c6e1588aaf0e3603f44ca82af059a0b14aa08d5701ea02bc0c9859b27be164c0938c4b08a601346b984052e351c6e4ff8a131a590ac638389952a2216741588ccf199655442858aec856316742cf83310f2606fc158832d268e0cac35c82af058a53b407a80af2a220abc2ce876514e2354c6a58d4f0a161c6c05142b1932a54442ce859f05622b149a392db1592328c64f8c951856142c0a68a18959326541588ac525b60cc4a88859d0596333c665955108ae142c50c4ac5990e0b2c658499586620abc07a80af132a29c4557876515920b2c1598ac519152b26198899514e203d40578aaf0eca0abc64182b5196a2b1635c94ec955f2abc66b82cf19052abe16582cd195926561988793037e081c19681e1055e03d4057859b2a1a0ac44ff8aaf132a4d6456282cd058a36846968d7f1ae6355c1e480fd27fe18142f381932a160aa41ae85950b2636d43538d110e6a114c316924c958b0ac4a868ccb157b335c55bc4e919812abe1988793037e081c19682b10f0a1c52158c33101ea02bc8f995291a2632d41588cbc936303844d84a99905e311a538ca71153232341628c8e95330b2c1688d2e94e332e464182c71979291e1878c4693fb16742cf89fc94270b3465a49ff856e0acc66b49fd8c160ff24f2c9e506820cf452749e594260cfc5874879838606fc0d881b910f126ae4d58c45080a35a24e0c9a7188a10246c849afa56235da4d6c045023d26764ce8d57057234b24d5c40b080630ea4d4c60d0c4d269e2058407187d26962ce859f2b35268e6228c33188226862859264933f35a46788c4504625c6a4cec2c105a634524cdc0e113e926665a385711695265e2cd859d08ee4ac44bb8c9e932b16742cf841d2b35263e6ae952f1a0526362ce859b1a3a4ac46c149898b3a166c69492b11b3d25be4b78ac890f334fc622814519451c2e95d8cb88cf31c2422b8c8d029a30aa22bc147029230da0aec4230ff903d633c898d02ba15ac3c6878501ea1dbc22b84e709b61c1cb8b8ca28a8b347468f84911a35115e3c6898d0f0a15ac07a876f0cf254440ae84571aca13f42a244578cf254444c6815d08ae1e343c2856b01ea1dbc2a2d717193d115e33c815d2a22561ca2b8c411b1a31c40e181b10b3605f407080e90ada270207ac15d132a19e4a88845701ea15146b2847f1b06363424880f71aed151633c951101ea13bc3838d9a81eb115c4c686590cf21d8c0ae89950f1a06e427384db09c621e42a280150046263c95d80fd06ea09544c48d491aba35a46608d191a061c2c68986b101e9262607b87731b0e36442488d7a8a8b139c271887902ba26542a280f72d7e327464b84911929151627384e310f2263433c876302ba166c6a48d5d0a8a318c0c08a8e90f3263433c876302ba1e340dc952f2b120ddc6818d491926318ca9c818110f2346233cc98d0ad61e343c2859d0b36167c3b489892522562401184d30cf236842718d728cf3139433c498d82ba15b42cd857d0af62b624c4c15d131a26244ca8491132e15b42be859b094e2b124cac9950aea26624c4cd8b09ca26224ccc59b0b3e15f456a4997932e139426d84e31afe36b420b8d729313360ca868988932f265c27884fb131254346cd8d77082e35924cbcda1258635fa4cac59b0b3e15b456a498d931a3634a868d97131313fc4c4498d89ca365a4c4c98d1311263e27284db09c632b465187731925263665684e509f6327c64984232b2126262788ca2930f004c0118124930303a413e467989f635920aec9810b3615b433c8b47130e05745b849878b3a166c5c94679873626120aec52d0ada)))) (q (q (ReplayFast.packedGroup 6 0x34cc4f1835919822c6c313822f0c1a338a17fc6a305631e146b48d61037e35746b781e3024e070c0d8859f18c6121c1c888bb189a33020f1c429011906fe04687851ad210a46b08c6301ea02bca9b8d6f08e60bfc6b985dd2a5e340c2cf81bf01be278c347924303c622f20dfcc63037e54bc68180f5015e54dc6b7862d0f260bfc6b9812710f233040f187cb117a339496580391a920be464941e3aa5e340c07a80af2a6e35bc31682ff1ae617740f18c63011a1e146b4944d1ab20ac44ba88671006577c2fe860504b24e2c6714879a49600eca444793811a1e146b481270f2610a459f47938f0a554c6b4478d8b921704313478585fe268a3b9c605100519e6285814914710bfe07b89b0837303d405795290f1a16740dc8539132e295417586d706ea29bc1c08a48837f02b4055898e81ef517c046c08d037e30ec07b8c28837f26540df83310f0a1e4c38a808d132a3114a8884dd188103de04680f7024e03d405782ff2a1e120c6248c3f072211f461e42ff932a19e2046c08d07fe1ff43b9408d8ee60234a4c808d0ee60bfc0df80f7046a21e44dd859d0b3e15043128b1f1b2d26ee09381bf01ee08d4693880b1172179c2cd808d01ea02bc2c887350ee616742cf84e90a8218943668b1f0d4e4c246c648798b36023407a80af0b221cd417f81bf01ee08d401a81271ae625d42f2815da94207e2046c1bf01ee08d409384531e4205746b080f7037e08d409384531e42057417f8d730bca02340708c62811b049c92e808d00b6552a0aec15d0ee71e4c0df83310f0a1c5417fc1bf01ee08d409380f5015e0bfc4dd87730e0e21e46b48f2108a6555c6d48aaf18e91dce07a80af2a620134a958773024e27b24ddc2ff01ee049c07a80af138226eca87848308fa1c1c4f6cda91b0e31d41c88d90938316741ff854110f126ee07a80af037e03dc11a8127036206e42cd89b11e42114c2c885930eca06524d8c2ff0e0e35a217fc59d0d2103de0df833105fe03d405787930b3630bc4dd8ccf029a26c464189ff1382265c62186d90b2a047426e8cc101ee48643128cc31992142c53449c1937619e60df83310cf126c617f89bb199e06fc19889b109c2332a4ddc2ff185e06fc07a80af038606c42cf89c1028a27b4ac0952b1986314c0748cc5137633224f6ccc10e0e140466b49c185fe320c4ff870726b22af24d2c0e108da491a22bd29b167906fe0df8713037e070c0d8845701d227044d28d691b2221e462282ff199e00d409380f5015e166c2cf89fd18ea03844f68d872a6e11f42258da9014a02fca39924a93db03844fe812701ea02bc2cf83911b52120ca8789ed1b5a12442f2808d2a8d27f663a80f5015e166c2cf847308b636a42318d86934b364443c8c4505fe333c09383d30bce10ac1f29547134a02324e0c2ff199e049c07a80af0b3e36444e0880d13fa22ec5098d69090631d49258da89427049c62f49c19b220bfc6678c4510f200d40e181b110c21c246d685e501d2049c07a80af0b3e278c45d940d0d460f5c6d48d6908fa31d41c88d86934b038463a487987fe26944e08d7a88af06fc22b88790e12312a43cc87909f230aa43cd50d09be310222bc87908ad27fe665950d190527f60e181b101d1268eacc89a31ae632b426e950d1b41268eacc84f509be5524649445788ae16744cfc52d0a72297a22bc3ff0816104c4d28d74837f070c0df81b1037230dc22b83ff0ffa34fc20589a51a69115e0d881bf133e070c2ce81b913461ff469f867908ae544452f8d3d134a55924d1c99f038606fc0d881b9134634cc2118d3f1362138469e49b18f0a1e4ca888714934713ac69e95110a0235124cfc1c3037e06c40dc8c8d133e268c69f49a7806a08c4a2049a3991a543469e870726b235142748d32933f543469e82ff1972267c26e8d32933f049c07a80af2a5654c469b8d4318ba0e4469d43e985c2048a17fc3e905fe1e4c3c28715132b16742a088798c4a070c0d889808cf31e143c9871485ff0fa40e181bf036206e4a8888791a7a19e417f870714e2323233cc87907d2070c0df81b103721c1c69f8997257619e243cc707133e2654a8883e91b36268c95d88789347049c2ce859b1476131c51c499f932a0fa417f870710f2328c62282fb1aa606c40e181b9032a31d40748d9102f626c24cac0f5015e06c40dc859b132a053495d899705f61b5cac24997824e16742968a38932b4aeca888c4109c230aa4bbc2ed074d11de0d880f5015e06e42cd958487d3048c17682f503fa03d4057878d0f0a06c40dc859b032a0fa402792fb2b050fa609182ed036207f40dc81950e260bd407a80af0f1a1e142ce859b079e1654269876b002a4bea15dd52119f90ac61e183c51ab1049e158899516322adc50c812713fe265c15d84df19ad0aee4ff82bb142628641f480f7079d0fa650c8c9505ae35fa15dca19132a0abc07a80af05764d544cb42bb824e25dc4d38995055e03d4057935513fa049c4d08a1312ee267c26e850b14320ac423b8ac9158a0aec24883e900a6016c4d142bb856203d4057859b0b3e0aec16b8c87192e2b3c90b42bb943203d4057859b0b3e0aec6c58acf803611f42254ac9943235cc16b8c92958b2b1464e49a3a42e268a15dca1905620aec696921719f527f64ca82af01ea02bc9aa8127133e25dc50c847713fa) (q (ReplayFast.packedGroup 6 0x1024207914a8a9315247724c3da236103c89a4c3b803e19445e34be5829a2f9261bc793060930ce6de8ed5080a3b5a617c0552d5130ae8818e37081e43f2614c9890cc2015460246678cce1c842e64c1fa452228a60ec3c5078e456a607c16927352ec630a8bb0980b2e6c3304be5828a3e225edd1551efe139c8a84bc78dae2f063d5876a977f1eac3b745ad806e01642d648858f9222125d4c5db1e5916b604795fb0f7e16b4a64486990d2130a5d3c5eb0d724c5a5d2c13f03852e8688682d71ed52c3e587916a973f45747288405229d2e6e37282ba8a9310042078ee72c0236fa287c2cf2021143648e81c2834722a44528897113614342878777034615225cbd2f119c92e4e22280ba971b1eac3288768970f248c56a46df8dbe5a025adc6e5169b015415d4b37820204fa2edc2cb059e40d20f9c5db03e52cae3a1874123a51b7e36f84af16f12ca62f2803f2a0d2c9e2f085e51f892c8e01d963b0c5d2c762eb8522963718ecb39462f807618ba062c03b018a41223c3c7950f0e1c5258acce502b21f2a29ac53515cd2c3e16b8f8496070b5c8b94afd8b360aa2537ca6f094e29bc25d8bd295b31a7cb5e4ad58c8211422aec55d11f52b3e89991030e8644d2564d03320621d0c8054a19866e082450c4ac5972e2e045c88b3702a62d6a55ec9230acd2ade1b78256837f248c0df4a9587660f440e24a7d815a21e253cc16f088602ea53bc9d705ae0afc87b4a7194e20b2c1598f6094e33dcc15f90c094df2f242568bc694d305c40b6802c94bf3cac20394268a6b129c5898b29142e2c8c53e85352cc60cc419c8d991611295672a840522bd29262299678821704d40854a478a7a28f625e85c2947723f4074494183ba151220ac1d50112105205ec0bd12823c9a51cc40f256d286611c8f0524e127364e684bb138e57d451e49cd963a273425395f5164d229e29c8115067e1ea41c488a694274c5c31d848693ff0d7493d49fd9092036606c826e93f3098c10b49f7856e291a4f6c06f00d6070a4f1c1b5254a47bc341849e933700dc236899a9383039c0e149bb86d2070a4d8c2c32bd126be29281370249078e02281e29347268c4d78fbb09f63e5a4d7c4e309ca3e7a4d1d7211f85265e33f9225093a4e720e6c1cd067e31ba4cac71f0055263e2f4871f10890236046898f029a051c792498f9be205246e7408dae8e37f2038c08d00e1183e046860e886302342184511811a14424c6c08d266d21be046886e931302344fb4979811a2a5210ac08d042925d60468a76906f023453c47fd811a4fa23cdc08d245902ce04680b28f2702346ad4173811a05ca264c08d0991087e046821e8f0b0234b92470b811a56da35dc08d0d751bde04692808d7b023483c46a1811a4e7a2dac08d2b81167e04695d68b3b0234970459b811a1af22a3c08d28291516046941a8a170234a1044eb811a20da26cc08d0a8d018e046806288ef02349834463811a494a17fc08d257d0aee04686f685630234917428f811a1a82102c08d24d9078e046922a81f3023407c41c5811a1e6a0e1c08d038906fe04686bb09b106e62968a5483631b9438a4127811a01c41fc4003801a000c05f40f7a83e25e207ac60b28c1023604681bf037203d2057c5b30869023607b85e7036202bc236803d024e06e404683d710c6203c62f408d8b3e0234b0081b101ee10042068d7a837302342ce81b8815f02bc07b83d3189e5434a8b951318ea1c1c64041b98852150207ac0af01ee27fc26e8cce815f03dc275854501ee0f4c05787072b32070a057c0f501ee01040dc81b1015e4b3c42c85450562362c6d0828f0e1503d607b8041037206c405792cf10ba22fc43187d510b2219c2ef8545056210b407a95a3190202ac92195df0d1e496405f40f5aa5e03dc02081b9036202bc9678863101e1f542a282b1024e54446838c710156492c3db8ccb2b2e353a057c54501ea02bc10281e308c65444a9b8d9e840b151415881b901ee02341028da12a4234b41478859130647f466b428f81da06c42a2859f011a58046bf84910372049c432882f243e559c17f8cfb0a160a3a102c5450562167c0469601037206c4a888d771b3e1244102885910ca487c17f82bb0b36348217fc5b70b6a0bfa102c0f5015e1d84a888545056206e407b810d011a260c6658047040a11da2cdc0ed0b3e0234b008d77037206c40938865105e559c1478ced0a170c3496d42b1836203dc23584550562118e0f195111b050aee90f88650b3e0234b0081b9036203d4057859d0b3609fc95889891aee118c4c6850b2ace0aeca728cec8a8b140407b450b836216742cd898d19b2151424889ae85ff10d400383ea85770aec68342b181ee06c4236846b01ea02bca9b8c7c83c703d4057859b0b3e36d42318d8a838736b4a888d9a837f47f404641b981ee06c4046859d0b3e0ffc200840d29fe35ec38385011afd06c60d88d9103c606c43fe8d90836306e40d8850b1b1a03dca88950d1b2e140464e41b9811a167cb008d74836303dc1e980f5015e268c26e95992a22327ca9481b91a9d03de07b808d0f0a35a4a268d59038606c42cf8d61037e357424882b105fe1e4c1ff89f906b21c4c2f48cc11a66189c3068ce3045e12ec593479385620bfc04687851ad251346ac8d61037e357424881c30362167c38984290bd2) (ReplayFast.packedGroup 6 0x115a0a9cd67037a054a5ecce9d0c165a241fd41bd8f5a25445ec834d00aa0bbc17682f10c4a1a8c30f86fd0c320d6c67d8c51037a002c64d869125d2580494e4c9b8016326c34780df091e122c6b7847d01de086c38e840d007a291264dcd9509f2326a6b7c1af0916264c95c81bd19ba5a3c6b4c54d0b25359e0a9839b12a20d345ecc3b50b6b1ba4218415382a6359a2c8d54f16d1054e389815287bb2e04512941916d1054e1ee929d2e0a4df42da95a90c4a054c91192e882a70f740a9895104e216441a5894d073d164634895a906620d34177867482a7054c6b3419794460224572415383ba16441ee862506622544138861f0e261bf430c894d24ce0e7c9be9705253a56a40cb9677024e149c2b5815317b249e42988b6e8b2325446b487130b21358e5138b8b28322daa0a9c3310696586c5b78b4f16d22ccc0a98b6c8b231a8c1ee862512a24df4b82929d2b5216d434f861f0c320bfc53b88a11ac50f76a2f87130f5e0f7431285a101ca039c4a882710d46121c24682171ad2064c2c886e70d3e1c246b7800b12f20f3a6b7c90912f203bc27a84f7195535a64a683a28b23062c348800b03862e9418c834b073e0f447e743dd8b2218941ee45918b22359e1d18d6592a225363d7869f0dfa2a522c8c7130c4a168407280e700ee0cc44a887af0d461a7c30f87090dfa2a5430c839f05de16444c99677129a5a64974812b037a57444bc856b11462f64513964f16d525364a68691001525360df83ce8b231ebcb0094fb09161644b478979294e25322c8c1bd2ba207142a985909ac7228c5bb4675872a252c5d5856b253619d26b0c785079d2e165138b85025e20b26acc0b7005920b6513964d16d519d65b78b4f15ca2ccc33a882c97f74c645b542a1853a0a841a64bdba526006c5c34baf836602ec2ec4bad816e2e9244cc46519122f6a41dc3b50bb200b40e18105065d20e6184941d055920b6a1b883b107222644168da51a822fea5d5d37d2401298e096964c8ceb08245d58baf0cea2eb2038c07107f5293e05b8d59005928ce07c8120915b22b45279427146522b6531964d27c50d9e1b383a302d622b25d2c063174911962bc846480e34df40384cad995a0e8a379c6f3027a48f494c85cd209e0a841cf49eda5264df44f64d5d887e122a6adc0411d3529ce539913308da3b7a6acc91d02da0e8a066c2090199355e3728a949aa716544ab4d4f9cb6392c2808dd89a97007c00c876a9a9300d4a1f45f983ce17e44b381fe89870e8c1d3829506f1116622c84c29a8b016cba44a6994d20e8a6a1c4510aaa1232690cd21204640bc2058df89a7f103c69b4d2d881e34b2522c46b148a4b3a69ece4d080e395269dce11080e382a69bc5e7046258aa43acb291f65130e24884c310ea336269ad325188d34ce27c902090d3559c24888688f6b18cc3da4d2f874e0e8c16c8cc48f6b02c424887b52acd34b602c82312edd301e2ca935c94b7301c2998a5a94ef187c30c86250d4a1a7c1e6922307f6122c373968f038a29dc21886bf0ab234a632087329a4f1aec1e74d2583d61a843218d1e99c7338c8d684131ce5338e2038ce29a435bbc20984071bed31066209179080e4662620c40d080246b24b1cc41080e103480948298de6258c10288289a3f0ed42e686f10b365aba68ec491015a5c1a68dce87046a40ca527c5c3149e59ec5f94d159a2a3ba268cc0b5005902ce127813f0165344e1d9835d05620bfc18341fda90607f40258ca1040216f46894d1588ce47b2689c5bf2bc934461da813d0de6070c1b781c4941325b45044d0f8f5a1daa5e1c6c1060528ce2e18a332cfa2f0a5d4c5c317d9176e5d485db059a3ed263ec59b122131be63e8c6e9a132a541cf4d07816a584a667c3a7199e0e8a681c0b504a91cae397872b128933f62f48cc899f7186454a82bb074533e62f185e720ea410a640c3790e56320267acc4b1f852816b428a05239133c60a28fb299db0a541d141bf837e0712673c7910f061c5261ecc3d1c8d235e46b923c94ef0ecc0e2820514ed1e563ca81bd0a4d338e2048e92926724cc6718e69081a3a1a671c41108264632670c72b06f1335e88d8e47080a448a620d01b080240922abcc41016505de1b3855702ed333e16c837899973dcc89b8501222533264c48660998b1cc4b184cc393121cca660c13d038532f6243848d0882165265ccc9f0d4132d632e86590de117162e985c50cc104fe00d813e99631aec97e4cad92961cca653c07107f5328e3c48361065d31c63aa8c70993f1e241b0832a993b01ac1154c97874601541ce4c95a00e3f9c1618f2499271eac3504c8f88ee08aa646c31f03891bae0ce86ea991713f44d14c89934614049904a778e5617324ebc9d714ee5a2c81f4c878a023c5a0dcc5390371320ea5d8215079d03de07b929a99031cbc2e64c7d9e0636dc0a48dc698eb1534a964c738a164bf2638c75f038931be7818dbc98db5ba47d44c699d4a3ab422f8ea698c7505ca964c5d8b3225f42434c5598aa13f47074c55a23214048a34c5389f63de2627c50109fe465a625c4f709f213cc8cf46f18de21bb42e64c498c820712382c6f90e0a071209fc023027d31162cd91f486c70d8c05a955898830d8c0e147118ea61d740e246ff8dfe1c440e24c3f8d821cca5cfcb9f187e39342008e4a987f))) (q (ReplayFast.packedGroup 6 0x5864a8899309161864351861f00ca30ec15785490e26189434f80df01de0bfc49186410aae3574ad48c0681df024c65d8c391a9a0584077455792461904492844f0d7e006cb82968f07f515263898951129a186437e87090c4a187c34f86a30f5e0cc4138807701ce4e348fe96270b4215241a68829076a1a84a7d84310e16248c4c9832f15aa517c09581b3090e228c27588ad16ee297c5a0454984e225444a686252c4e093c8fe80770e26186437e87090c3e1a7c35187af00ca037c157834b0e92155c4c9945f0ae61524b3b8c4112c629242438879170e02ac67f82fe8ae745948ae8403229d155e2d094fb00d2027c02283090f26524cb514535944a2da42b98b3482a72cf45a5966314fd01c60d98b37106e0c22032c06515ca01c456f8a0b067e074c1dc884b253e14d40a987870aae04ac0968d9915c11e1e505853d0b471894573455795be0cfc0e983b9109e1fbcb05453584e214d456e44c98b1e0e721eec5a3074d01960388153024601941ee821b8126086c119822f18590f7634f87af00e225441ee86e9086234221eec0650c3201c409186250c3e1a7c0a9895104e22324bab84c907ba0d6c5cd82bb0f3619d43738a4307ea155a1eec0710246054c03286190c4a1a7c3d78951074e0e7c0ee95a902d22a5409394bb07ba1b9c2abcd21158a278c59044c98c32189430f869f0d462544264835b17360aec158931f2cee155c28f859289931864312869f0f5e25441d3839f03ba05a454a86e7194e326a032c07102a61864312861f0d3e1ebc4a882710b4201943748d1f152a32fa032c6a300ca13241d9839f073a163c44944c98c4a168407280e70c32187c34f86a30f5e25443c3835b05760ac449d945f0992320a032c1230c4a01941d98093073e0e7428f96771a7208bc66340658c4a168407280e70c32187c34f86a312a21e1c1ad8b9b05761b9c5d28065073a0ac40c5931e8f0f1ebc1d3839f02d22a543738ba48ae7074c6a092a10771152e4518b108a6b081c74e8d4113262baa294d70506590f6e20490128437024c61a8231196d070695b8e38819f2474534407182a6254413887af0d461a7c30f86250c3201c41da86a10dd2347c39696af19f61904172848b18ae14ac06796d1194a1502067c48703ba0ed405989ed2e0a3662059c0772716228c8148ae916d6289c1a18b8480e3189434f86a302a62544038839707361b5c1ad8c510ad6033c059852b0f3606bc0e08c4d2eb64a7436b945f0436094602294d6843703bc0499739292633441178ec119a902ce36b86a312a20d6c62887350c32189430f869f055e09c4621878704321b9c059921908fa004c1278646819f01c436b86a312a20d6c62886250d3e054c067879b293215ac94e852b04e201dc0778bfb07aa1d22067c6d70d4625441ad8c5107360e5c39a86190c4a187c34f87af055e310c3c382190dce086c059c62904e2232434f86a3148602cc067421ba5be0f7c93380150f265ce2067c6a30d1e0f3449983fb002248245fe907518b252340fd40b381ce0394b1385a101662e94128864680e31a7c3d7815312a201c437d8a9507460f6c3d7869f12a21bec54a87070c4a187c06792df28be48649ac8307253a152a067c45303ba1ebc34f89510df62a5438386250d4609c434780df090e123410b81930b16086cad480e9253a033c56a879a843705e415791fd0b420c1c3c9821b01de00043ea87d3118a203462f8cd3196641d492143db8f5e1a7c4a880710df62a541d187070a5609c446486190c4a187c351815307b6525c6b185730a6a34ec4c996772eae0804b82929d114600544bc85289a770774ad496772dae3134bab45358d3e1a8c8fe85a11e6e14d40c995d911d6326e4c996768a6b0c1c3c98093043603bc117873a87b701c4312854080e3054c03883db0c32189434f87af12a21b9c38a8a9505fa1b444b383a3129619d4b2f92b32d310f6e038827111921864312861f0d3e1a8c3d7815312a20f6c1d183d11aae19d41fa853496f72b94505833915c12c86890975f2c212b1669080c12eae104c2038d3b045e38ea521cae7166a2d445bd8a2514860824299905c940b1034203910e8e932da45738b3514322d4229ac3a307ba1a4465e92df28be4864690804d2e0a344c323844108fa281429a89e32ebd19d621e848a87b701c41ca81dd08a609c446486190c4a1a7c35182af02a6254434783dd0d22002c05983db0d8e565c17e8967056218a4320848b0912121c56283f50ad6517c690867513c6282c92a81d50e91278e11a822f1c210f6e30c86250c3e1a7c35187af12a21c5462b82190c8e10f41fa83db28be11f490c804d17550f6e0ee848d079a062c07285a1174901c630c86250d3e1a8c3d7815312a201c4373871512ce0f6c6b183dd13c60f5407749e3838a1904451407184e2232431286a302a601c4acb83db1ac60f7434888730ae60f54590407184e21864312861f0d3e1a8c3d7815312a21e1c38a8c5700e208622abc4470915019613880e701ca281cb1385a1132601945d2855702ea112c323454b802a1e4a038c8c9292e358c1ee869110e615cc03885990a9619dc499454baafa19dc2a58b2080e307741ca80b30c8e278c03883cc93c707740728a070b42278c5d2457395ca15e498c4477812611da0a9c71302a506f65a38a7f0ae6) (q (ReplayFast.packedGroup 6 0x2992414d38d205253ea3d1ce85028a3ec23c3c16102a51dbe1ad82fe840b2d2c1028b3c8e932d9c84947479052288a0b0c1612d3e2dd2359c3870e8d19d65118a312cc627ea059ca23105202ca2daca2716822e2c3d18a888ae741a480582311ca10b9e02582e68aa31a04747444b816e112a2a5c6210b99147e39f8e888a0b0d8416c870a891715cc511435382d6152a138c3a712820e7a049c52b27fa024a12fc3a7073e3f3c18c854483fb0d0c19b8a1e816722b44929278809302cc50580b300922bcc1a983b512a216d2024c35301662b941388add00920dec1c5838d07022b7c53a8ae303ba05a4b5382950efe1e2c398872f06e22bbc9a4823d042e3444a0e92f50a8a122c576810d03fa15ac0958aeb098e14bc12f882b0fde2244ad9850506621b1c181435381662b84505812d15ca0ce40e987a924e2214c425929f0aa20d4c9a98a7486a709c40598add0092147c575825f186208f41a996c08aa302cc5708a0b15ca0ce433a855115cd19d60598ae515e649c4429927503a614f4b34455181662b940248af3071a29d45708a0b067214e441b420986fe534a102c38d14fd02ce34f86a300920dec4a8820504122dd431280b306b6343c383800b0561082610287a1144607541388b330c4a2da405981970aa20cc4104867516d91546102862516d2065c0598a230f4207541388b330cea2db425382090aa22204b2d871316de0f949fe8b4e8ceb187c3d086a50d3e25442458993085a0f9443884b316d619d49b18d5716e22d742b8938f27b2364a102c6a50d3e1a8c024837b12a2189435987870ede0dec30c835b1a1e352c38386f50562081400597310a7a1d223c3c343067a187c30c8c3b14391dbe359851f0d4a1a8c024837b0c4a1a7c4a8835b0ede343c2c78709056259dc69c46b38c4a012435985350ae6022429e87a906863244aa785c302fe129c4cf8a9315122a2c9b194288d6701241bd89510d660d0c19e83371052287450f83d1181d1ace312893b0d4a1a7c02489510f521acc3c3499f896615fc5c046b3812614f43738b81152a1aca49dc6a50d3e01244a8882912762a544b1c6e7012515261a185c284130754253855111e22dbc45282090a911e1e1bd954f0ad65c4ca2291f1036e1e1a49dc37b1052553c0b4856b28890826103820920522d3a499c78b0edd249651384a3145120de024837b12a220da456ca310afe289a41bd54f0ad6241a414ca31070228823c3c1dd06f601dc07281c302d6553c2b5951d03360434648450d83ba039404a80970a191d26b8189fa8d670e045af457394620e344fd454b836e23ec0b48cc28a934a7c6a0453597020e34543416187160e2454940b3abfa2da2049c99f0a6214f451540498126189457387870092024c57293690f525c4442984b3094e49d45748aeb01aa56a49ab8a75122a2bba032c539141501262a4807701262b94032895104e2282c3d787870d461a7c9c6861f0c4a1864b13816106722b8437486a11a3e245c3208049090e02ca0b0d1072c9a298c37d812b2c0903366f990531c95024e04986250c3e0194138816125be033422c94b72711116629a823504663f32066c0930c32187c34f86a30f5e0334032895104e21a3c06f91031fea38dc885823120ae232474e86a11a4a264c87f8bdb2136102422c910082c3024c312869f0d461ebc066806512a209c434780df02c2048c904929d2e0a004400a804b271236642a5874914ee1c1c37d8305152a1e4a2a5cc2b1f72415a0b0c1610e922e7c74e9757147214d66f9822f1c0d05868818ff521fa38dc615910b0086291411885348127517c31285a12c4e47f4138938d0c321a7c3d780cd00ca254441488370126058437489172052348c54a804519ba1c2c2b987070615058603291fd019a1a8c3128829106e024cb138271271a186430f869f12a205844c985730f362e1c243854a8127024c1178cba8ae715cc4b1822f20d6419c201906482c3019406686a30c4a47f441488370b4201dc34f87af12a209c4b0094fb140e01a42458a95013e01140b0870706160a9485e8b3d165a286459c41618f5e1c5435989110c8210f41588b111aaa05846a64837a20643f42068401220e43fc38395d901ea44347b584ed220920a6312962723fa09c49c686190c3e1a7c35187af019a01944a8868f01be2da459a8a250686440c7fa90fd1e6e442c82b8043148a2ddc104848f090e2d445c386a08e932da41a18a248aaf376479d82311e4d058623584731dc903beb888b6a819b1ebc198806512a209c434f861f0c4a1c4c37e86190a9203341a68829076a1a84218892301de0fd40b085570b2334f4209840922bd05865c08b7d133e15c42c840ef8f5e1a7c35083b50c4a2544138848b1326190463e8bd8819b1524312806504e20d2c0b080cd01de4b7c90496cf173d03be13886250e260d2c0b080cd0c3256fc2a4861f0d46019406f80ef2da234842ab8ce31a7a178420980892b7241aa2abce5122ca102c8ae40ef855e1524389869f00ca037c0778b9f0aae0bfa066cb69166a2d440668b788aaf254430f86191246189434f87af24460fd400e82152d21058630c85490dfa1c4c312869f0f5e122c4c9816124124a74b828011002a0fec4bc852482c32544245861f00ca152438486250d3e058494e82ff0c82244436095c90611) (ReplayFast.packedGroup 6 0x1654449482d96e229da059c0e501ce2fe43b68097069602cc5a99760816703940738bf90eda025c04a80b3084a14fc6ad8121090e0c245f084d508dd02ce1a580e501ce2fe421080490eda09d4a0b8097012a350c090830901661b9c5de895f2cbd02ce1a5801f17f200b41988077174a2eb40b880b30d222d5c1a288ad1059359e2e3930b0929350e00f8bf9005a04841848a792e7a1654b4d8bad09111db6024827504b2031c6a1876c9a9b0d941cf476d8eda3534024827504b2031c2868095012e012413a8259018e247407380e51ace0d3409a831d04de1e2c12f812511c535b68c782c121a9359e072804907360d2c853930b092a5bb26a6c0491a9a18ec13a8267003e35026a6c097012a007c07380e50eda069c07c802d120e24746a680ba9abb40b427490349ab714fc5d64d4d890218e402497528edb01243b6827504b2031c6a68d438c76350a6aac78b063a09ba6a6c095009209d412c80c70d7a17a4b7689450c3a1bf46a08b4d121e325cb56834c9a87099c6a0c5e90c3a3012614c0490cc92f46751845b1f051db6a2f804916f610a4210801f012e039c07280490c46187435e870f0dfa5bb42e68c29180a24645de81e30eda1624b9383ce977b5a6c9fe8bb30d860c241a64bad803e0d2c5fc8bad00592a8e312827c871f0e3c5de8aa3071a2f4269ec04904e934ee09281a69a735aac1afc31906be070a664c0bd062b2f2c18a4cbb804604fc4738cba97f303e4080830891e723cc16982b921b923ce81082bd1fd5128636b8cc8817b23cc05e438f89422fe41c78ab889430e24250473bac6a1cea68cc319020234640e14d25a0623ec48d890b32b1e47425b3c1b316cd06460c8818b0385347e2538b8e9443126cafa86832b59286eb8d8f30942f05bc2b4483b8dd220ea4d1ca1b095a285a440c4a3171d04060808a2088df22044d184ff08dd344629c8a1c98db0d7c0c583a098d331a4636846708f23e4a687c5f113121d2c3304ba9abba173c0a14a5b967a28741a18ade9483296c5d4433d9892113a199c341067a0ccc5204d098c7a190417f473ba02e1cec75d4d019db6444c25f909e99ff17a47f2907b2be933ee00c8594985f339c6174cf597ba260a624c63d189133766b6845099ab2b54ae786a099a758b4537845112965b84a1283890772213c3f78cd314d737fcb6484a714d5334e0888154998f2434afa46ff8c7a190437f4bd38a9a134a5e7c62d172d2c3652b8b0c97972f2c2568bce93bb409c26084ad13b92eeeb118a0a948b0af41698fee9487128c5e949e5948a27945218bba9987324c1a64c8f8d42323a151c2a3005932fe15d8711003d32ee26983ce996f0ed4374898893b72f3c26089da985b30b410b4c0f8086303a659cc3b005532b63728c42993730ecba945358a6a2da2648c7ab0ed9322e8b38f0d02f63ec2644d41714d1320e14a976898fb3c4c0bd8fbc98eb01544ba4c4fadb209040e24b7b8d7a5d4a36dca270db62ba246fc6e911bd2d3e5a78b7a989b2dcc625ca2f18830d0c5784c3b8b8e16fc3134c39a34213e47ce4c35a09e2512618ca6717ea0d0c58f4c2f884257d2616d41724512d3e0fe8b4f0676288a615c30b19da0c1a3eec64326d61f7412a4a6d8a7229b260fc03d1ab5303e01d803f1d492d4e9a28bc6903f289c5c4881f16a517460e985d0980f3ebc785817b22c92f9e2938521026e082a5efcc5d09192f769279534976b553c5b94b09890e31d42464a17942e2c2419c8b1286a707740cd8195036e25d41a94b11871a2f72583cb11160d2aee5da8aba97b7454c829900c835f06bc0ca4bd98b821982359ca7515e61acc57149cba312414c817494f9396253c26089ca979b243424f4bb7a29e3bac25f90a897032b442568aca96f301543884a3786ca32b218acbbd179a0c5451b4b71968a14cc50e4b6f85a6414a5b3c1ab03292a563d78a949337103c4cd49a5881e2692142c40b050915de0ea8576834f007c0d34829884220a25afc4f9189d105629e841496a3012461749958c6e265259ac5e107312cce21094fa9643153423e85bf089e008c2e084d688ef081c23b49f5806e27d2570c3c71a012ace2978ab2877b074c1de4ad382da453235ec6350d79241e00f890691bf4a6446f47b5a16e46ac84691c90f6a46da562d1311dba116c8944ab1a47a088cb4a4a7d85a20b4c7be4a7793ae054a534c453183d19de33b91991e2a11b48e54a5f89de297a515cc5d0b321b1465e85cc8f7728ac62587ba9457465c8cd84ff1f31137626e8f6d09c24452234c46914552996a1792b094bf13d467a44dd89ba13dc7ba4a5d8bb6512a528cd43090d290e1a18a3488df139c645919488d3290c234846f2235292600d9292948b279457c4917a532245a521d135222611d4899499f94e6267c2388ed49473006438a4a2ba28a44642359132944304140e14a1f8a7a02247214a19a22e448476e9141226223e48944971a9de4f1c92442198c321ebc10c8970940b28148898403223d281e00f88fc93db38e423c8e46915b2ac4456499f94e644621e5c3cb176d1f761b5830886fb0df43ee499386fe2f9a4a0c46714f924ee0ea8a50924b0d6c68748ad97be2ae41c38bf891034c846449193134520de2bc883690e3142c10a48378af615f4569482b8a5614dc52e95b1158514c652d85310a7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9441a580710142012413a80e52c4e19a402a87ab072e1d4caac846304dd19a603880a10092199433484850c725bb23a3c26f1a5e36ea334c25100e20d2c16c82ef0cd20e8c2ca96f5198919a60508049214e4c2c13a80e701ca589ca0e95591fca09ba128c669069601c4050804901ce1684b138a53066201dc3a3830909d609440c4848d0ed91d1e334834b00e2028402485a1066201dc16e8b530e8e2f843b6c1710ebf207c5bb474780e20284b1385a101ca039c0248275069619a416e8b530e8e123424385950876580403880a1009209d41a586692c4e168407280e705ba2d4c3a3848d18ba121c2ca8555174a1b9c38985208e8f507441c95ef033617242e78be126160954528868b04dd19a603880a1009209d4334834b0142039c07285a12c4e294c02a8747061213acaa2825104de05a4aac47478f564d143c98463038a09bc3738369174919a603880a1009209d407385a12c4e294c3328669061201142758251005a05ac0c48069282e255a334c07101420124264834b214e039c2d0962705ba20e4156850d19fe57b2286c66504ea505c6a996f5285d13262e78bd8862b509c18a435f97be0f3a088ca6b022250921a9c0a10092589c3c68fe519fe1c3c65983531aa50d1612e8bde80e31c24038428d85a65bf20f8cb0f201505c647588b718c246742398ef682ab3c6cbb540718c4a01c2067c989005502ce7d791cd09da4702038c27d08420cc402480e501ce025404b876d00e20dec05980cf069a05541af84c5051a09d4a0b81f103860c7418c826f092a05c43c58c1b073e0e742c68c5082e333140b884490f1657d2146c04901ca039c04a809700e202cc067834d06620dec0aa835f0dd21db41468425091a0d1463887550b1e243c69c839c868b1db41468425091a033c02480e501ce025404b807101660d34198837b02aa0d7c1a2827504e235547e74345863231b40e1428d809203940738095012e01c405980cf069a0cc41bd815506be1db41468345084e1324246435f8172172c41d434581ca039c04b87fd012a0e842868943026a11f45e983ce851b0d7c395817186f20a346ac40cf80e20bbc059876d012e025407380e500921084198834b04ea0964a0b80c7068a14fc373969b25d22fdc0d980b91ace140c1ca89430ad61534224847d02e2033c4c545038dce01543d5891903890e561d1872b199d0d16024827504b2031ca0b834b05de025c04a80e701ca19a41a283950a1a250c2c592f3027e140a334c259018e48a40f88d67038604fc2264345809209d41a58097012a039c0728345072e01549798563a5b609ba1a2c259018e505c1a582d9149e0e8c0e18ba5027e142c1a2943d2a5a140e6b38450868b11f4311861d0dfa1cac51541f182de112a059c07106f61db421080b3069a07c41a284c58a7e4ff21a2c429066201dc1a28427090e2e120f8c52b27fa109c24388a312fd055603b81e903da04cc49c8901062607c4a9d964c816703942108097012a039c02480b304ea0964063891d02aa14fcb4d8669098a02ea0aac097016601c4177809501ce012413a837b0eda0964063894302aa140c2b5897f17f5033e5da954f2bf102ce03880970092108405981eb04ea099c067853f0dce5a6c5fb824b049a0e8c3d581bc819f02cc024807104ea099c1a582ef01ca025c04a80e7019e070c09f87dd05fd033e13a826703d6341c067872305fd02ce072807106f6025c1988077016604ac0d980bb0ac6175c0998939120214e4b264563816606cc1a5807105de0394210876d012a039c5d2850b02aa1d7c2b18503012e0ffc2378425243a1d1c2de930a8ebf01242cc875f00aa1d5413a8c8f04dd02ce21080b30f6b14fc97440b386964b6c21080e5012a025c3b6807101ce070c0aa82ef0166140c1ff893d02de00b428585930e8e109423740b381ce239c072876d00e2055417780e7016610942c9878508dd02ce03880e728be02ca3a3c46512fe1ed2059c34b05de32ea038c097012a039c072801f016601c41a686e91a321fb40e185d9017201c41a68097003e039c072809501661ba468c87ed038604d469d87468fdb06cc197826324c64e2a3a3c095016603940738097003e01c41a68d1903c602f4210849b0eda01241988077038604f40aa83150a07517c4514071812e025407380b3003e03945fc802d016a070c210834b00e214fcb4d8d3d098b099c126870f037910e65b08b8b2be2358a0dec6bb12890556a2f84868167025c04a80e701ca02cc0d380f9024a007c04a80970166247407381a705ba0dc415780e501f200b405d89070ad60434210804904ea505c12c83ff066201dc1a58bad1ab6359c284969b098a153426b84490b92114c2c7847d261605c45ed874702aa1fb43f8888f1036140c82990251faa08ecb0f4171a02a05b629c8a2f0baa28a2059c76d003e02cc085c7ab12321daa059c0b3069a039407381e300921db413a801f012e0254198816d0a56109429f810b005a06f40b8886f063202f40a941718b32007c5d780bb1146239c0b888ad0f0a22620dec48d14f216520b6c0b301ca039c0f1834d00921db413a801f012e0254210833100ee4ff4085802d112605b434883450f0e2e120b6c33110de0c6405e882c8217078c080850b026a02f408593f9087205b4b588b710379224e00f802d14f2) (ReplayFast.packedGroup 6 0x287c49c8e9d23f208a4348923d0a46235c14c973d1562248c3238143088205c436d4a1f80ca1a443f5d029169d0196311861d00ae287c3f58064943f10ac311861d12a2015c49c8e9d23f208a43748c431e6e1a44b38923d0a462ac4b9e89230c8e110421c47eb87fe0abc70a97570382177c23590531be2236c42c8863105e1f543f5899b01c24b3400180ad1fb63fec9799317069e1a9c14e82911fcd279631296c48c27128467385e903d6184a4a7c277282e253a231c4632ebd184e45a863b1a810cb681483f522ee184c19649e38d16250a4cfcc871d55257e07089c692870374137493984c6054a486d5c9090d2416008956a920353d413195e291ef366415648eb8e3a30e2473cce711bf054c13e80d304dd22dea0b8276894317ac37a8701094122d661d8cad12911f760a987dd04f922b627a84f71ef9226631f86430561224e30e92df03ce17a4449933c898b13143344893a47a207a447c04d257920ee1ec805090732c2c293482daae2048400e88df0455207e13e81530e36034c215826f00e60ff23f8c9732be91fb612c81528f7b0b4c881476d895a10ac1f78a288e8309f41dec15301a64c721a9c4c929d5086e13396d483ff44dc1608ffc80af0c5410d8a0b03aa07fc3128af10c3a188c09183ff06a6390c80080570dea0ef457246ff94ea4efc57543bd80162bc449683bd0576244c3358ef101390ef656f967f15e5015e56f914315ca0b5c2f282d30f4a23bc1de805724bd0d4e10d8064867740bc11a8e8284370d4c199835303fe187431286230246086c005975f03d2081c93088c9161619a41358269003a158c19d45d5943a020c4e7433ba002002c13e833b0f562bf46798a1d16922cf459c8b4503aa4ee4b8e433b84e20cea1a9c1ff04360c541a9446393c6118a1a9c62502465d7c1a986e925321874311800b264e0ac415d872b073e1d24883435398ae339c649815304fa172c13486ff0677450c1a99107167a2d2c3a0954e86670ccc19d8a1c8437048c0ff861d0c461db437a821b0baa344210dc21b0d9e25443de45d58eda1b1c18a8123043607fc30e86250c4614e44828a2f144628c445a85d5145a28a4491879705611f7606984948f7b1bbc15d4787835606ec4c0476d99ce07fc29c8625145e0c5451185d5145222cc348475f9c921d1e83190068e37243413046ff9f9e0c8413846ef9092054a334d1f916164ba22b1c7010dea158a286c50d0a6f034c0a9450da63a028a0ffc1ff062a2b9c505853d1c860ea40248af1097644c20ffc1ff143a2cfc18a8a1e83ff5b140ff80490752390c29b850c83ff5b1418a87b303fe26a4baf461589762ffa2dad37f0a4748cc8fc85210a461854585456385761bdca764537a7ba14dc2b181850b6a1ad41ad94ec8b6b1bd410d859c8a6f4f7402485630a6e27922b1c5b50ac6278a2dacdfd04663f542b1c5eb135108fe11f82251d3a089c09d86ee8a1b3a5416682cf1bfa4abc6f244658c16189a199c333066b0cd450544638f7a37f2224c15301a61056b82827086770cec59c438f8f5e09f21afcba11fe90d4e800910705a6450a18ec10105550c5652d871b177509d64cf8a73222509ce486849884bf47f4034c06904a30edc0a9cd3d04e502ce52f87ba81274bcc24e4069a8be1c240344071891a121c2a98ad480d301c42d0825127be0d34050804904ea0394b13833100ee0d4c059809300d2143464987210e461c9439384d70556095496c826f07f60c74389968e8127505c0a9837b04be0c54b6c88a3161a024c07743158dd2324c63887210e4a112212fc7ab12b6335424341538f561dac498878b0e421c9c66a82150556121c4518c65199102ce1a980710b4209449ef834d0142012413a80e701ca589c059850d02a61d7c12f8be1033605c41c78d6284bf123424392f30c8a097c9b8859502d257ba12fd4ff14a233020a9c3e5069a012413792ab063a09c405e8b3f16922b7c20a8a1c81674f7c024833100ee505c0598c8902a62c3412f8271027a0c6418a425f97c2066c04985b482a712342438b092a5a31942c5854106bd02ce05982711aaa097a059d417012602cc5f09677033605c42da40b380920cc424380b3092a097466981530f0e07c2059c48d090e0c7418b81c3017a29442aa8a6f0dfe3374059435384a20d3403880a1009209d4072962706a61194231450d8f2e292a232d55904ce1c9c64944639fca0bfc38f826e86a701c42d0825127be0d3405080e701ca01243328353074e09c44a5813d0f0a15041e7435380e2028402484c90cca429c2d0825127be09d41a995ed0d164dc447b844989ae11ba1a9c0710142012426486650b4209449ef834d04ea589c198941706a6354c224850d2ab11126a1782ab017a024c0a94353869a1ba42d093df0142252c1a9425184a2112403880a100aa012413a80e52c4e1d7c1a585628893118c128834b00e20284024827501ca589c334844923f2119424e868b0e8e1d7e9b582fe88cb5804224c25108c619a4177834b00e20284024827501ca589ca0b875f04b234bc6b38d530b2a11240b88465161a3492334c2ef069601c4050804904ea039c0728331283a1db48fc8d052c4e57b48de86688edb01c4050804904ea589c19894170cd21d7e9b5826705fd19a605080e50092589c03b8d6704ba1134451875e88c7)) (q (ReplayFast.packedGroup 6 0xe723f5c81d0c991f765c184af13a51dee59b89ba8edb5c4457247418a56015a399cd2306691bfe2f0882703f51ace2768e408d5f392416b8dd68d331aec268468d8d1a0b3415b8dee8d1b38d41598e028ceb42fc7fb82c12239184e18194530615144e52a915288c74ff441c433b87f6566c036843d24490cd6199833515e90cb64b68a0914b20dfc526424d9fb641141188e18847f0d0c5b4423795e22bcc3258ae88443190c3994219a7220cb20ffc1ff218105060f5889912ce158a046c22102a502060168b930b9901fe126826e80cb07142cf868c80af015c10c8141001601942508ce718ae184c2f4864912a222d46a083ff0c3a173c31c807f01be1c6c0a988df04b2081c04681ef25be521499e88930d42324c17082950f3a19942298741103e0204b7086b32d0a08dc0cbc1971899023603285e900ae08644a888b50282002c2508ce71a8218e42e7807f0e36315c046865919262d3c8988ac51e8d023603f815301a6015c10c81410016019404680e903ba184c2508ce711be17a44a888b51a8218e42e7871b01be18a430e86650676114c1ec882d251647846158c6f07462d3c1a78b972145023603f815301a6015c0a0800b0432019430984a119ce237c2f48951116a350431c85cf0e360ffc62b8649055e10ac9be80e923f24d1c0e381dd192659c4261866506761acc2298485011a2f6c2b58c4d06862aea10cc6a300c9065e1a195f88283015c03286a30bd2254445a881b02a6096402b825100ca1a8c2f48951116a01fc3098b5111be35042e786390e36037c215934723f2140c91e866508a61d04676853901031db4517407f80ca01f6351827c80cb02044a8806500ae08fc10c807d25be17b4313860d0c16118c3f8807f141501f60328951010208fc02b821912e61e3461d82af0cea44c474191cb23120ea42ef80370fe209841f2860b0c4e259c2f791cd205e08d462f8ae714162bc4404807d03aa5a140a095bb117e22ac46386990ef619bc33686730a264fd457690830a46065c63f971125524b2a33ac081043201944a8823f00ae19d43f8860b0c4e1ecc35786ff06862da425d8c4c8dff2b9c25d8af08d5f289425d8a2e8ceb09f410cc06512a2020411f848f0016015c157868f00921a9434f83a91d263a0c33a92df0bda37f410c86290b9e1bfc23186af179a505c03593888dff2b9c25992548d5f01cc6478641126919d602483a91d061a3c4a882af1cca177c23582190c52173c32788bd118a487c4078c5f1bfa4824a428dc7002a379463d84fd260a39e474881431d150a1e30583cc847f0a1c06f80490cea1abc96f85ed1256189c306860b08c62734578823f15d51abe33a828700921abc8988e832d0a5214817823515ce0f349c887eb2b351abe5f78ef11cde02249c8959b0fd6390a33ac2870092282c5128a6b22623a0c11a8233205e420c96f939107990a1e1d486df1d0508fe0ea936083fb1bfc57840818102482401785ef290a4b7c1ff895100ca015c21586770c161894143897303fa5a14637827d01be09840a98259047e2d3c48486da847f0abc7219141222e3d0c2ef83d713ea428c42c800d25e64c5c417834f053a1a9c14890c283fb02042f792df0856182c312805712a20a1c4b980650cee52140058a0b144e08fc3a084870f5609f45118675121207f2143c08125be10ac305862500ca19dc9048013002252140f783ff12a2002c02b83fd0d5e0a1c62187150f3a09f40a980df26fa5c1412c80d303865a3c0e381dd06765a147a3834516121f741038237189a57e41a18ef0867717e4511848b2e2108fe5138487087a5a4c37b8d26811b40048299116810318941ff895100ca015c157823f08322a8c06f87f10102282c5788aeb1de20eb4741902f1a8a468a040c06501020cec898408180ae18744288aa3047e10644a887f101be189403285f9011a57e425b8343200224e41578e432282428c04085e103f620343e98ce51db902362fc8057171e128c5c4874107b22a444168113011a3ddc11a8de48bf350d4517423f90a2189411f83ff12a2019402b82af085617e49a38e9d23f2127413e89090cee1b6a484d705087a30d2428c62500ca118c5788a0b07fe254402b82af10a2106403f80df0fe22bac77883ad1d062424817407f84ee270c4a782591d0640bc8e591a321065ccc03f85e119d5214603284630c4a2bc431183ff00ae0abc13e80df10a22ba425b8e83205e472c484d74d2105214657887a507fe254402b82af08a61d044e58a751de225cc130842d087a10ec6568aef15e624549ec937a8bf3400488b887320a510e6a0b8152847f019402b861d0c4617e43738c43121208fc33485232ce248f4558973d10a219dc21c490980ae1b9c62185f90c4a0abc2318a0b15e62bc41ff842b07de2bac77883ad0c96272a46bc49f01b64e22428c441090d0196b628065103717e43484787a13e4b2476d45f98c4a10643c392e880cb5b14032842a82db22b47b684f92239019602b86910dce310c30e8065290a27941f785f904fa054c069970501d25a3c0ee8c5d02e22dac36d816c850f17bc12886d1050e259c8fc889902a6212446f45f980ae1a443738c430e82123465e8c5d0bf224223b6c3ff09161db45db42379a023bc411b881b10a20f04323d5f916e50196b6280650c4618744a880570856) (q (ReplayFast.packedGroup 6 0x2f6625d8ad0822301240884bd589762a425e5cbe900592dfe25b8b7e804307740104bbb89662eea5e1d0a70be61714a9e8c80977b4a6c5b44bbb89762e225bad15716e52cf659e8a970b850e0eb58838329c117e602485f88443166c11081c48b73528c5ba45b18b7216c43294bb789f63ec25dacc3b102617a47f28cb30dca25d2503c193140e28c25b6c7830f161daa38cc91918a1137626e871890ff21fc5b64b3b9ca6137c72d4ad396760b148954ab7a9da1d3415848f38e8a23ca521d113217e44747fb82c114850a6e14d8ad291f744d476d88791ff9157e05b855f11f502d605a88fb0c862ada5d7ccd11e8208bc0aa4bad858e2db25d0cbcd0a09024e049836a9727329491e4b918afa15ec5494b8f99f24ad25c5d105221a13a487e4b85ac5a50941c68b91094e14d25b8c5f72b912db6a708a7f267e2cf22afc55f089d2d8e5b68a8b06fe2d8a2c1c1610b064c6459e4b5d875e07c453f4b5784d632325a9cac7096e2b02102c4051f4105860b0820496972a1c1c48b6894e35cc49808534902f29c440b444b8aaa112a1c1cb5d07062a125a3d37f04de278c5f14b3b9a2a3bba59cc7890efe343a521cbcb096e290a596c53701d111ee23d973691033d1c25b8880885f5ad42174b1da4d20c6cb5248f39cd2397c2338dc08dd74ff4375436d91e60db257ecebb1e220b5c75442a5854a2bf2217cb4316822cb45a3842f1675047e0c3811e8baf175c974417380321b940b9416f82de1652588d0ed22ce0ae48184b0fa2e645b42768f88953b19342368a9c865b14e41964b0b809a4a2a52bc4172da1284e30f8b0a9327173c50943db87b65862059c52b0165141652b899284af1dfc28240d78c8a095a03fc0d700fd09b631f826c961b15ac0b84b0b8f5e355a509c5c7142525ae2c4896a8a0b1e2c2824a638f56352a401c40f2edd19be19c8a628cdb19b433788029607086c1534a7d858e582485e4953acd6254a2ebc1b30376175a4f6ca4d2d5105fe376818102fe3a8214ec29d13d907ce01d81f28b072d2c2c18a7e929f086c0e243af875e322a376cf6b221205f4769450fa3d2447218ecffd20a6444a153c999038905260a4814d1bc1037634580dd0639041615482a7020a4bda136c26d27390d7e2e486ed2d5d0b564a79136858f0b5458182c70a1e3c9a163c2c9058e3cd216ac35f14fa401c16a8f24953b00f49f747bd8f7a2a7416482cd2015052e119814a8f7b2a743de8ffc96070b2c16282cd1f1d0dce1b98e8c954f392471c84e91c8129ce5398aa72d1a3cc251fca3f0a5e2f52539cf89160640324ecd22509361a1c1fd43b3876627645e44a4f89c213e48b749f193e2293a1d7ca73075d2bd6796902d09da40d2562cfbd23b613b48ea4abb81fe2c7255ac18d030e018a04dc0150135277e18d8361038925e66b690168dc33c3481886e121650ece25d84bd13bd0a961d982a482df05bc4bc4ab1a94207d2552c699079d03ee07d819a94f30384b1f4a778e560dd2539c17f03023aa2527ca4f096e478a532cea908c23e92268c4d1079d297e051887a81f7049407d819894b7135450f830894b328c44824993961a12dc609496f862e33a22ecc51509a90f2e4c381250bb203f4197431d863a23ec0e1437d92de264c588834f070e25ba0cfc3cb033e2a941be4a55983212b460a43cb954a0f2c0cf4a539d1208c48444a4f93e247946054a4d8f06368a525ca6524f5291e3c08d8e93b313044ec499d933a4332522c5e908c90a1e14386269463063c0c481c2945b405c83982311cc1175e05d85d694571794514d4a103f528261e183c9230d276e8e491cd09f646221b6d00921960b048ac431d83860db418e45bb8b76276c5044a1f8d764c0a504d0192041264e4c98bf28b77410481b901c86e716ec73184e51cd50dc6a17973d06e60dc435f964a93fb470c8e884e9231527b614d89fc931b1c9c4c649e5a04239ac118907c93b713ec2719038937700f475d499d948a5baa43fc87f133a0af455a499da1ee0ae481f487fa2e6433c160900c86d7505c8fc89e2851b0dac4ed41f1851a07c21b5c4b710fd0a36146903505aa3cb212bc0b906d6095a1c0cb9116da0e045b1481f903e193a4ccc64306d626743c94979924615a24b6c69f1529253e889894389d244ba484d4930e625cf2328c6510ed50f6e48483db1be92426200840f1bed22d607e870a91273e142358f8c90a3145c4bc4827880237723fac7f52ee11d0610b848484430dac11046138b862b9209dc9bd095e2a2a03ac13b00e9133e2008e7488af015c37d869f0f5e01240c28251038a054c22b8d231b32166c0d981ab0376244432184d888af187c02481850c321a7c3d780570df609440e2892305762a543838741099e0cd4091839f131a42f43a4899908ad133e02b8b4f0f5e1a7c3838049030a1bec54a8251038a184c0a986a30c4a3cdc267920900264dac4a18071104d133e3518f370df6187c02481850d3e186412882bb152a1ebc38381c50c260e8c0a98625104e1a7c02481850df62a5438386a30c4a1ebc246848703264bcc6248541060e250c48884cf0f25184e3099209290a005461b46139786184a06dc62d0dfd01d606d8074907331547b68c531ef920b64f68dbc904f2dac4e98b77148e289a40fd23f07ad20762578aea903703844e147f18e4e) (ReplayFast.packedGroup 6 0x1c1c38996270b42011ca2f80e500ba01fc24f96e70cd61e64ad5805517ae0cf42b593df0b1a012430a8b7f2cda29740b28f9507aa2cfa03fc05d009210a438687070e2630ecb13804728be113445191fd00fe1dac5b6872704aa237c0338b8916ee4be425a830b02c901fe023852b0852589c024870700ba517c61d844d114647f403f82510df61c4c2d08c7100aa4f7c282816594ba2d0203fc0490ee214141bd80ee80bb01242148c3b2ea6011ea2f8439008e10a4b1387070df61c3402e807f1fca09443cd89750e4a255a03fd45f090e256c0c5405d808e012421487070e2630ecb13807f0872517c02e83450a8231945a78cd080bb011c024842918762522023c16528be065c24380470ba6354400f4047a8be065c24385e9008e059402e82510092069c61d8fe50dca25d42ca41a7a8be065c243804702ca017430e859504be28e20cbc04702ca017412884390902062c0d381970c3a06e40858594837333ec37a87011891065e0cb8439008e069c0c5816500ba094407380e50c4618740dc8023088a02dc4a286e519f6070c5d285950f0a31c448c86c50632339a0dcc0e70872011c0c58095034e025c128807f28be0394ae78ad5005a0ac428583ce832f10e4023818b034e059402e8251032d069e2e9802508a1065e30e862325d25a6c081820b0dce4ff42ca8c71169a0d34673418b8092078a0bac62d0491011e0b2804702ea1534b4d4175808e05942c4945f0092121c2f496ed2a7a174c61d80970bad011e0d381650b120944a2f80e701ca012402384872dda173c2e98c3b18e6025c04a8a16808f094407380e502ca15540e18063008e47f40d3858900ba01fc12f83a7094a054c0ba85eb05621b444244175860e30ac59b4047a3fa097c02381a702ca16242b5805d04a201fc21c945f031612040ba801f25d25a6c0d984cd12060ac418586eb06ea0cb443d41758c925b8407380e5009206e45368197038605d419697090ef219c49d7852d1841065e07380e5009206cc2b484c918e5062e02381650b120174a2f8c5d2d361a42080c6bd1291011e12880e701ca0594a2f8453087201fc02e8589034e097424385550386018c220844318ba007c02480df04be065ca1796a529ea04040168047012e062c3c6969b0ef63284a7682c714dd065e12f945f0092037c8fe825503fa0a24993818b032e1372144d1fd11be4b6c1928321038a0c04380887e84bb0124a8485e9129254f4b5486bd285e0ac41858bac834f05942c4945f0092154c24385e91089062e8c491311e16420c8178c070bce08bcb1e4165a8be0124242848d0c722524a2f8485091a059412f86390e4a054c12c80c712d21eac12c80c70bd205cc38a4165887205920c4d11920a6400a0b2d45f12ae589c0128485091a18e4024825f1292187451c405d80fe252c128843928be039c072825f02ca017496d93fd1ac24e34135860d03d2059e2f5856280bb252c0248189003e06545b38ba302ce062c2f5805d1a16158cb54825c83174ba46b04189929601240a98189034e12342438765031654b41cf92e729d9069eaca84952afd06264a58049031217a4673826f06c6238ca9e4189890e54b4673826e82cb097c03f894b04a210e4a2f80e701ca0124a0e815323fa0964063816504b2031c8fe945f01ce0394024806725b653d4306826b0312183403380e700920c2c0d385eb012e189a0c4c1890316136418384a112ce0ac4320848682cb05940c4839b03160b94137849512920974011828919cd0b969798487053317a4a9e428981ce039444e82e51a462fca0b2d41d02ca2d9c18583010d7223da03fc25100fd078eb138c3b08a1047e01e954d277903e689b8a9d1dc501fe12f80e701ca03e408f804528be0124904815304b2031c5fd81e30bd22d441448095005a0a641b492db174a09bc03f891f0172148ca9e43698bd209640638369132602e4a9e86f10a4725d4242436989b21284181429982a609640638045123a04820cbc049032e17e2144c5e916a2096406380452412039c07280f90092589caa184a109d609bc18183692ab1078e5fd815304b2031c07380e501f2011421c945f090e078c144962714a213aa144c04502a60964063945f090e078c904825f023e03942148095005a02e430e894512ce0c0c67382990511148629193b70a412fee0a98259018e011407380e501f2047ca2f94810311078e0248c3b088a025401641898092121424685e916a218e44a489690e21047e022945f01ce0394024818904a203e40f1811f0326121424680630c7225240a9809f0eba1d4c12c84290b3e097c0638a38831310e4a2f80e701ca007c4c3825103112fe62009052831303e40f184eb02d606244ab493b981e307a30ac049144a28bc30a89fa83b7076c49d4a398f5625a432c8a38956317945584bf3ad362e925f4c62b25952f8e236971a894b129400f49338f0624ca5f0c0a100ad2f7e2f48b9a9777142c10547ff806a3212358c7430ca508463588c4704221ffa161c2c32bd50d66351807d27064bec009955905b617d4a9e942d036a06a41ac4ba38b1e066a5b1c31f044d281e2c7877084a72c945d18b628333190c129411d83ba066408d811d140d2dfe5dd8b7f16ed2f6e5ed942b18f92f6e7c48eed02fa45c24c6c7ab16da26345e04b3d83e22cf25eacbd5150d)))) (q (q (ReplayFast.packedGroup 6 0x9e209fc089143904ee9e383ba826f095412785c70c7e0edc15d40f980761f9caf040e78bca0b340ae40e3a8f64f1c1cc40dd83362f6c03140a58092061435285ed0832182c35d85cd1892146c1fd833b19bd02560af933280d3153c438406393f614e403180a5150a152453a406380d22a1c031804915221e9447888b110aa075404a40698a7201a40ea804915221e942d588b110aa02565428a7500ff0d0c1e0406980922a4404a8069095a2a24545807f01aa15b48fb8a8e816b3a242808de0812f032c93f83e70fad02564fd80970a72075448d806300d22a2405a8a9101ba12b44de8a8b0d0e1a0c06a80e300aa259c5498b912cd2025445496e70eea225c1f28a8d27262a041a5841d19cd038e29c80b5152203744de84ad151603543d280691512018c3c5891b14fe028c071891301ce15ac2b68c51151e4e0c21d93f30ac2159c3ba84d513ae107c9be40e794ea0d0406a853903aa169c04a88a90eea1fbc546812f0aed038e53a8a7f068259b406a8a93172254cc04a8775151902d6024867f0275025e29c80e31522012433f80b5137a2a2c54987a1012d038e33587a503aa14e49af40dd8f4a19ac0ec40b58a72075448d80490cfe19ec33e89bd02762a2c065801914ea020c07187d9115616941d8856b2d662a2204bd203010629d204ac43b151e1a2c10b843f085a27ec0ea80d50cfe2a443d2891b0a72169c452889b271e2a0c05a8097012a039c5e540b588762a3c216867f15221e944fd81d50a72169c452889b271e2a0c45888550d16085c3c5937d06ee0dec1df8a8480c72a1c5ea84bd00c501fe0348a89016a10ec547807f15221e9426089bd2bea0a2c4fd83e5151a075429985a7098e068a05ac261014b26f42608a9100ff01244de84bd0c4a2a1a034c4b709722a44031c04913790176aa78bf0808f06640e240298d7a3012005c25f00161084b008b3307e6027c022804920f617ac61d9627148a517c0238251005205c44518b312bba09047a2879b160900a602e804700522c1a02ec04700161084b008b3307e6027c022804920f617ac305945f00ba22b43d9946119a101765bf9112808f00a400584212c022ccc1f9809f008a012483d85eb28921e34305945f01ce0394128804712b21eac0a991f913c6024c0d083350f66017428e83ce80bb1514138816114fa2cf487e840d167d011e005842100922914a2f84871e8a47e4305960101ce1464023804900161084386860b0a322914a2f84871e8a580459986e701ce56d405a88de808f0edc4f180930f360dbcada402980161084b008b3307e6027c022804920f617aca2486e718761e34b1385a1148a517c07383b5105204f491e868b093a56d4014848d008e1c343cd80dd02ee0c2a023d23d24662564ae587ab185631b41638a970b0500a6373844f0abe156c386968e80170394024804700ba00a40d3893d00c64ff412f800b0f1a14c489887b31741002e12f91fd012a025c03186e900ba4ff402381a7127a039c005802928be039403b804901be087c01680a500d223ec07c8c2f0e2a2c7c3ce81db17ea0f0442788190472081c4bf807e81f3025402381a700c6037c00580290c46187402e93fd076a517c07c4069812a011c0d380630c46187402e93fd076a002c014945f01be01a407cc70112fe01fc50c938d04d6323ca0b88a080d3025402381a7127a025c03180e701ca087c016800b00520174a2f80df00d201fc50c92ff271a0c84437406980ba018c9fe8047034e25fa031c047034e05944bf825f02ca47f403482af008e069c49e80e700ba0394024879525d204dc37581b301f217ac09f8bcd00c6589c28284eb102d018e38086e700ba1e5402381a7127a251444c806281f30174974812b23fa01a415786eb0dce0594a2f802904be281402381a7127a002c03b8049171e339c0ff91e72bea2c7c53385051486076c5fa809707722fdc42780a50fde20640a781cd04760b5c07c4165a5b6069c005802900ba011ca2f80df04be01fe8a0905d22623b7488b91211432177c01e84010c9a216443188650faa54d4672848f02c901a602381a7127a0174014945f01ca01240dc806903c601fc44083ff0639078e4b9849e8373069c0238b40834f002c014945f04be3cda0b2d2292145002e02380492a1200a402e945f034e0594005927d19365d4c5bd912907fe18a48988edd222e448468e9000834f094493e8b7b11c905960b287ab008e0124128975313121b9c4bf4165808e30a2014c047005217a402494fd01ca1994ba987ab196e359c0a940298052059209fc6b72d3625fa031c05d012e251462485d680530cc402e804728be039c07281711146069c2f5813f271a1bd45f381b9093e2884303868300524a6419486b90b9900a607380e50f32070c03186830c0e0cc45d28b370052259c39941b98e021bd4024820f04a201966248064827f228c0b88331076e505c6448bbb089614840e1820f04b2031c1db85eb0dea1c041588c4f04d6212409f86b90651069ea2f88a302e20cc402e804701ce03940a983b7282e32248fe820f0896070c673826f25b60c8418a8c9306060c1c0c984c2832f0124618418ba6d6253a0b2c0470db5017602484291876011c02e802b2c4e517c0a99417089a228c36d807f80922e0c5c48a2716ee2dac25485d080bb0124214870d0df6) (ReplayFast.packedGroup 6 0x23d47cf8013055e0b6c2ef899b043e156c9678009001a16cc2db95d282b314c46f58eaf0d463f140188fb50d1e18b40ac821f1f3d0e7e96f8f9e848f14c46f5815304b2098c1238f550d463ed47e28f431d5d091e252834f0caa14c46f58cab04b2098c13582691eaa091c00483511f1e158c7e28b1904fa3cd401a8b27073e0abc9648eae873f037c655839d073e064439a8eaf08f63f0a2b1c60d03d200a2252c15304c63d54757826b0c1a096406385311bd632ac01485631f89091e18b9217003a1c3c3c941598a6237ac975847301c24b347a187cb04b2056479a804f09490566433834f015614c46f580310c5a08c443c8f49055e18344b780091d3a091c1418fa3078a0562252d575094a0d447c74563a5d63ed22b0c14d046a1ffa2afc9391ea9156e20785311bd5076e3cd82ff00ad0106020847903b5154e3168041103d14c629891fd1e6914c6a2f8f9f1f6a152400583c10a62123ca2f8f9f0bce010c7da8fa3282e10049c683d717ba3d22298d45f1f3e3ed4298854988da3aba298c25f0a61151658492288a63078c7e2945f1f3e3ed4b008fa30802010c2f383d710b2219c2988f49271a019ca7a82591eaa577c75745319efa08bc5578eae8a470acc004452187fe4f1420c8fab2ace3e8a28ec0e10826497a28dc0e12c55143e4e984bd16ed02be90f886500b6124405783ea8a1706ec1958c9c87ef4dfc4f183f7168d13ae3c585652b9d13760f2947e89b31364287914689b3136489d84e9223113668f484e5222913463c487910a21133620692ce898f179c2089234896b09f40a9868104dd1296101957b05b6002224cc7990f061e4434e8cfc88ef150cb9e44758fba12e425189d488ab30345f6838b178909b624c826d0935113e38686fb19f9112e37d896c888b099c48543ad80920eb450844439c920b0471442b98572414a220c03b19c910fe2d78b96886f012457843ad962e0eb4589442d8bde26a2123c00700a6091c12c9292883f1e243c0847716c50c6e3c0831b05490fee00f86d712490fce04481d30f4e3cf403f43e7a49620343e98805243e00ec31580ad086e4ddc06185432a4d0ee631b866681b3008c009824b01b10ed623c96da82530c34613410f82f6018a04fc5e5006a0b3411a81f8801300241da90e0812311b40708d3e8013027c82a81291c6a01640048ff3046200d404890ef0812043c86e83b9011e1efc3e08865100e559c873940721f6412476843b9825238d41dc90ee821f04a471a90ef0812027c82a80091fe6043c1dc8d36876b027c82a81291c6a01640048ff3046243bc1da90dd0bce103c08795fb0773038476843b58122083e2f6820b88325722094c20b013e41540048ff3025208bc1da41298122002c08780091fe65c6c02290ef07fe1004107410f87e643ba048cf69012238d4005945f21ba13dc09490f681233da4877809f20aa00247f9823100b20f9c229810f21ba103c048410f87ce114c04f905500b200247f982311ed243bc1dc90e71da2038408743b988a6027c82a80091fe608c4877847f07710f9e7b483e721ce0fec86e85ed292e48742118013002a43dc27984e121f22ea487843fb813e415402c80091fe608c47b490ef081e02441f9c46d1da10f9e04f905500b200247f982311ed243bc1f390dd081e1154048c5e70122045479043e7813e415402c80091fe608c47b490ef292e21ac1ff842321c2559c87b888510d90f563518a448783108405043b988fa3b4487d90f901c21784b6f410f878e00fc0ef80ad0c5e1f2c3e687d30f621f04406810e876b097c86443b1801609f21c9c4750d610dbe208824286d3016c20293d08513103c326409f8c1a054c131909904d609640f480091fe634ac04f802921f617841448e3500ce002ca56812921de437487b8ed1081a0d8e3f595de8513054c04f8d2b03d209ac306802921f60a2476840298d4617a4014409f9da243240a98263213209640048ff306d238d4033945f21ba078c87d83632bbe083404f882507fe435a1b4c15304d634ac03b80570f360a2487d86a3131d0a26144815286c700247f980451da23da416592c885cb0d2c10942398fa64942004c0090245076e1eb81db10b9002600492df21b900262f782e51da247f471a823921f6002486485df06c655cc7b44363828a2694877433b8bde1192194c0e1259a546c9e842e5a3fa38d4768823921f6016c02c90e120aa3a74144c25921de3d0c49c909884bb002c094424f80b2200a11dd2df08ad08e635185f500124324a8495551c6a015c7b4814504fa2d44505823320aa263c99e870d0d41002611c82ed21a20bcc7b480091da205ec0f1823b04930084031423b80fa002211cd3830013048c8fe8e3521f60abc17982ed1ed24344768823921ba08ec120800921ed09062118130801305ec019814721de0384a2887d10f9a1f943e08009023108ee1ff813084730bcc7b484f70e2643da10fc5df08d6103c40f420fa1224382105d45f21b907f600580a083c7002c03e40e581ca27020edc0ab10421f3c45f947501860e1c1cc41d9a8ee0d4441188470725010602081cd807a3aba0dccad3155906be3c08bea8217007c08541a7836e06ba0d1c01f12322f1a0ccd65f09a10556bb8815504623d020bbc05904621ffa042c08513910596393964282bb17b44d4414f9092)) (q (ReplayFast.packedGroup 6 0x218405f83d709563d821e1c4051ba90a26179864925be31a417a800d0b1a1cfc2ee82db055e12941e184f50ba23a9c7af8fa51f4e165c7a8828910b2218c42e87d5117e194c2d9825d2412377c00980e1000653e2144c28904ba377a2e8c4a505e60bd4006858d0e7e177415794e9293e2302252c2f305ea00342c6873f25be17747528f931f2a316c698849111863e443e994af094a376a2e3cf5b1e9e165e39f85dd0c5a0e6445e8867105e165a2d5c40f11b5165e35685968b4f2edc7ca45a5878a1dca2c6c2ed05e616342d0d2df1efd163617682f305ea0f4c2bbc71310f515a62808e6881e703cc79680331bf1159e1a58d98843f016c10f455f964248740098015175111d6440804908e908b6186822c8ab71634b9e44dd8c0231121e4c3c909b9111631f84448aa7177c666407f83a601fa04ac575012915262f68a568a63002c34d436f8af60dba18dc791063514860358d46898b0f4c49d44a780164c7212bc78f04ad1296210888884a7012412943cb86ca344a14ec1ed0539005e00b83ca8947214465844518bbe207a21fc01f14ed0ede30590a4875b007c328439f8a7e13120a0c5eb02810e4e759971b1da90dbe0ea85391b250ca625b84a315ad0a662728de2852309f4129c00b0bd24ecc14882532a7a0a645a883290c7607ac1a586e505fe1eac63a87271332340caac8359288a004c011976084a7094c02b432982a618ec9d981eb04ce17a4a9e86e50e210a6614c8253069a015a14cc39303d60a6465a970502a64ecc1338263065e1eac64987272ab2008c385425386de5bd40a98267076e0ca429580df0c7607ac32487ab072619744b496e117360714305861d0e4e57d44e682532e220eb21c9c63b2ea50dbe38996f502a60edc133826300161e6c3a9836f2ab2004c97d83290a5618ec0f586491a822914b7095f504a60e1e22c8e0486df5bd40a98267076e1c9c3cd417f82fe1bb476f817b1ef10ca60ee800b0c764d2407442918c7607acb7693b30e961d5c2cf8018842317a410886a32ea656bc31b82510f36091e1d8805684231a8c0e6c25116f5072630e8b5a834312ec68f415982b22952088c11114dd056625384bb184503ce01a803f1bc102a62f88660814f0e145624091a5be0c1a032c3070342524a006c00d1e6a029c7e080651f3e14c46f58411073e1294b8d400d839a3d242988deb014e3f0405480651f3e10440488fc50bbe3abc23c83d710c61f241b78123244e07347a485311bd6029c7e080a900ca3e7c20880911f8a177c757847907ae218c3e4836f1efa048c16d8009055e482400981c91eaa1f5442c83c301e616cc2db94f9001a49447da40f3839a3d242988deb014e3f0405480651f3e10440488fc50bbe3abc23c83d710c61f241b78f7d02460b6c00482af2412004c2f781c91eaa217445f87d510b220bc430805903c20f0c0ac924107263f0c12382111f7603cca77800300023eac1c38645042e153414884510d4e505c3059316848f104407996da839b14c4053824700ad07260488fc50c5a01947cf80a71f8214c46f584110152177c757847901560104920811f1f1e1cd40bc8976815301940e68f9e814f029c7d580911f8a01947cf8fb508d6156c2ef85311bd6236c43187d5295e3aba053c0911f8a01947cf8fb508d6156c0ac80a7083a182c19489912e363cd2053c0911f8a01947cf8fb508d6177c2ad8fa30a6237ac46d88630faa1f2442c886500b600dc2958ca91d5e03844d292cd24a251440478f55014e02a40e489f91e9208cc3ef9264873f08c411a8f49048e3df2194c5311bd6056419486270bde3cd2194c2350e263df2048ceaf073e02442988deb00ca3e7c1948fb501c24824009843f1efa11847aa8939281e3d2412c82330b5911863f684be887f02449c185311bd63ed40708329073e01947cf803706620b6c913835900123d541a880ab087e27d21cfc5311bd601947cf815907fe10145228fa2865302442fa80651f3e056422984610cc618e47d540918a6201947cf8fb50ab63cd42f38deb06523df411a839f1e420b1c15980091d5e0384048963f1e923d541318b1a894b3ed41cfc0650a923e7a194cdeb02b201947cf8fb50ab6179c65582471e922dec02c823108a603ccafd406582b214c46f5806507fe10647da8fa300b60ca41cf84a5048e3d2475780e127a21efc4328520894b0ca42988deb00ca10647d1805b07fe056496f8f35164e03cc92f447b8846015a1cfc065084614c402b43298a62019421180570a6237ac96f8f350462091c7a440658a6237ac2f681591f6a01947e0841302623cd423d86271256182c06b89c701c23aba06bc0df139901967da85ed02b21c3437d806508ca3e8a032c7131efa035ca4b84530a6237ac02d840900ca3eac10f8eae81af14c46f585ed02b208cc1cf40658a6237aca4b8eaf01c211fc7e2840900b6056465593d106521efc7aa8865102201940ae8f4880cb54d461294bd091e0c3c12c800901ae019223dc5311bd617b40ac8231073f26a47a4421f815a00c407080af2c5105660ac85311bd60124757881b1f6905662988deb02b23df411a8f35073e3ed43518fc50a6237ac0ac8f7d1d5e11cc1198f490d1e177c2ad85530abd05667da86a31f8a14c46f580490d1e091c7a482311e6a3abc01880e102b23d5496f92090246) (q (ReplayFast.packedGroup 6 0xa2496f8f2708463e24751829b001a52c47b58f850d46007c9e28b7b02023e0c5e88483149a087c014860d0aad0a6e06b842328be1c2402b40d7a8be37642f986a313524b7c2ab8ea305120f547f28f8501ae257a144d45f07fe37641ea8f8108123e12141c7130e1221ea106cb4b167d079633f83b715b507660059704837b31e4ad941b788fa157a09dc5df0276490a08fc5e7007a07dc4068aaf08f2202445f87d3100a219cb1f811f0775069e5cb82831629051e02484570c4a028208fc1cb08f2490caef947507760e642c3879f1ad650c4a2341198c5a1142078c5152b35038e0f487f90d020d7c2a840bf80ce002c99540b78dd6292a043c033040501e64f08087011226e2027c123006702dc9898079009e00cc05f820d09f21c4c8cc407981e200ca027c0bf0066013c28082af05e60bd405f80b701c6047c01984f90e263bd439f817b03b2010428084f906b20f3c8bf81b72159010623381a680671c4c05b82f500f200cc989919a806702fc02081bd00f2047c07180b7041a0bb416d82f52626051c01982af01da3bec0bd81190fc21f8c43387cf28ee42bc14491851b1252aa0dec079016e083417a9313234101e610682f505e61c7402082f500f2104420791cc80f302fc27b81bd05e60bd405f80b701c6010408f83d3006603b40f28359079e044c1a8885910c60a6c3ea90b9036e3c5c03c91ba837b0bcc17a80bf016e038c020811f07a600cc1ac83cf037a46ec0db90b9053621641a8d2cf23990a6e4339477133d06f605f80e301da0abc17982f50082047c019885b10c61fa408c817b133d047e176804f05ea0bcc2bb40f18a0202fa020c0bf016e47f417682f5008203c408f8e5b0a02392a0a1c46b1ca1047e0a180b7008203c405f80e323fa0bd408f829b1cd606f48fe82f505e60bb405f80b701c601040a1811f053603c471383512ee20dc45b0429b81e20abc28086ad01da38741a888771b81047e05b804101e202fc8fe82f5023e0a6c28084ff1ccd0a6e73584fd1d2d047e0a180b7008203c405f91fd05ea0bcc14d8e6b1b9a5dc40db8e7f08f205ec2ef80ad0f6e047c3e587d5243e231463d855309523a2214dc143016e010407891fd041a02fc17a82f30a025dc40db8e5f1b8223cc0d3414385ea08348fe8e99017e02dc02080f10ad1010610691fd008202dc17a82f326263f8a020c0b726260bd48fe82ed00820bcc6a7404181c602dc8fe820d017e0abc0a180410e7e14049898dc102f6076427f8e1d1cce06dc47981a71cbd01060a183ff017e02dc8fe82f505e601020dec46b1d1101066e6817b262639ac0208e270bbe11e427e811f1d2e02b40db8e7e82870bd48fe82f3009e5dc2071c0b723fa02fc16d82f501c64c4c00485011c59038e05b9313037a02fc019814305b60bd400480b705da432c071817b1d9906f605f82db05ea140400441b78a9a4e620a1c2db05ea002405b820d017e06dc87a81430a02436a0dbc20d05b602dc0db931321b506de27b80be81c71cfc2ee8ecd06ae038c0d390970512434a027c04f016e486a0dace5708fa393a0d3c62b015a4b2c9e387b6816f06d409880b70c1606d41a581a7009208340f3894d090e4bcc8fc8153096a0dacb6b41b58c4a069e05b860b0e2617bc8fe820d017e0bb416d82f505e6079c31381a3083209f4010937d10f610fc14d841912ca12b41e784190e1e121c94e8d09037a125c1c040b7a5be47f410682ed05b60bd417981e7016e06d43898201079a0fec31287af0d3e12340db8b67034e162c9748aa484030f441ba41b786fa21ea0dac5ef0402004c12891fd0e2609f40da820d085601c45eb82fe836b57d421596388083177c02040b7841a06d405b8486836b06d42f791fd041a06dc2e78a51093e58e4389842a836f17bc0db820d091a121c2aa81b503ce2f34ae7807105fd029e053838509fe139c8eb43c39de605ec8a743598f762d7c05984fd23b5026600580988537262c27c84f7231d02fe05f820d8d4617bc1a58359267a01f4102cb5111bd02fe17a82f3017e1c4c38e92df1f39050e2f7804f08460f7a081c103081e0812081c8271bc102fe17a82f3001a083427a81431f5e0f0c0a1820d05ea0bcc006858d084a13a427d8479017e0bb416d82af1f623eb47b085150b2e2f4c7a9810305364bca1e1c143041a109423c80bf0b1a0bd4179800d05da0b6c1578f610b2e0f0c7a9414385ea0bcc006820d084a13d423c85dd028616ac8fe87131bc9050e15782f505e600342c6873f02861774a4f885e894b0fb42848af6884b0bcc17a800d041a13d43898eaa841b0bcc10692df1d490f0e97982172d4a318a106d1fd05e6083496f8dda841b050c05f82f505e600342c6873f0bba0b6c157820d25be3e5407084730b8e02e4366847311a6236446a87d3117e000c2d886530b6653e2144d3992d4a4bca106c2f305b64b7c7ad41438b6e0bd4179800d0bba163439f82db0d5a3a7c106865311861f4c05f81431eb6013c2fd813107c63d9c7b084f103023d94a2884251ba9050e2db82f505e600342ee858d0e7e0b6c3568e9f041a194c46188610d563d8c35380bf007a13ec27a83d71ece3d941ff8af70286145400e8f5d28920f0a05fc2f505e600342c6873f0bba192416d92df18d20a242db86ad0ca63a7c7af8f5b118602b462d803d0fa6) (ReplayFast.packedGroup 6 0x2fba2dcc5eb062617322d8c417276116b601a89aa8b5703fcaed45a18632137498885170a9e07122cfc9592605167601e85df18ed02ee9be80ba8b3709ac15d458d9c8e38fc2398dbc8b173ff475984732009161e71c971b1be10066673863500325bea057c0ad08b602ba2bbc003149e2c3a2bacb930a8115a6019834c8ac707742afc00b16591566005883a8aaf17849b981f684a30bfcbb240a78ee21fc43b4407b84a2029c03d800c857f32542ab800d057e00222abc2c112b913962f085dd200d0a668ef800d0532379a128c0a7158a00342728fb6839309440e4455584a2158a268c25109a1154e12896648a8f0944519444f84a2113a28ec251156901a6128806881cb0944072418b84a2062a289c25117bd0476128811c8a2309444c6450984a22ed2110c2510441140e1288ab689fb09445ab44f784a2277a273c25116050a9e12882a689bb094450f44cb84a22962254c25114b5128e1288a3089430944251449784a21a62232c2510941033e12880ce82cf09440b3443184a232c20a0c25102810cf6128833c832309440c8442584a2140a20fc2511a1110461288b38880709445a643ed84a231221efc251197d0f561288710879b09445bc43c584a231c20dfc251037d0f061288704877709445cd412784a2049a1ccc25112d50e16128860e851f0944147438184a210c21bec2510a210dd61288988842b094410a437184a225d21b1c2510ff90d7e128879a86af09443c9435184a21c2a18cc2510d750c4e12886f68613094435e42ff84a2167a179c2510b390bb6128859a85b709442a342bb84a20bfa158c25105750a6e12882b0838b09440e241c384a2070a149c2510f5a1c942cf427b89fa0bca136d2fd04a25adc35d4265859a0032104c1d1274d080693c8ae4801f074c00741db80c6069e10485b882930524b42413984a2076a05ec04704be054c1328263069a1bf419781ab130209440a98263008e0d3437e832f0356099409c81b306261c4c12f81a703d60cc402482010d46189430c876f0c3e4bcc65389d90e922434ae488a3017a22ec52041a784a20bbc49c86fd0e1e062c0098017802e0d32023c25101fa0b7418d870f04da011c15382ff116a069c18c8ca284db099c0a941a784a21c3c16e82ff116a1c9c12882dd01fa0c6c26e88b5163a0882080c4f509ee003206bc30900660c1205ec513017a102c2018e4a817b452c2088e4c814b505c10b826c805319fca0b88d68007035c7bf8ea30006517c6ec40039f0a094403b810100523e3479380032092155c11a8f6b0caa035c7bf80bd1f02106449a821f0c224dfc38980a52d1d02f60808f2700523e340019049046a3dac03b85572496069c05e8f4c834f016c1e280e100523e3423981011e4e000c82482351ed6492c15780770aae00ec31692eb1e86069c1a7825912de3d6205ec26311920c5c38480bc800701dc0148f8d02023c9c01d80d71efe17b42f08805101a20bc3e98f8508e603849f69251259a000c7c180071e9a0b6c1ff842324be155c14d860d04c64c5c464827b0d4e0c3418b834f05263d6216dc80d0fa600a47c68f85259a3d340808f2724a2001c2f0803b27da3e0c23980e100065144402888d01ae3dfc2f682db0a3a497c7c484091f02182c98b86a7296e035c7bf946528ce14247c384cb0aea525c23e8f8a85b701dc06b8f7f0bda0404793801f046a155c7b5815d0dfa2b6454a92f28203168406bcf850202376406b840d04ba3e2206bc0291f1a3e140808dd901ae4e3412c806729ea3d3475182898bbe0d8a06bc1011bb247f479d80d71f02181403082db1e4e0bb442c886507da14247c295671f060a24080825d1bb10a267c489a11f0e00a47c68f8508d6414c14482af0d6e431ca768af70ab22efa176c04300520d447c640d78202376406b83c085b704046ec83ff03f9040617682db1e4e00a47c685df1d4611e446d88630faa3e14070899b259a001c7a688031272040479d4351a59e3e1217ac07700ad0b6e0f7803700ee00a47c685df05b63e1420792cf10ba22fc1a8868f0d3e1a9417a82350aae3dac02392431e99011e12894f504c6006c20f804685eb00a417a8f8c86a300a47c682db1f0a103c01b92cf10b2219cb8d81ef00ee035c0148f8d0aae09dc12c82631e9a577c75142f5955e3a8a179c4fb00190bb62078f8485b700a4449429b81ae3dac11a8be513650a261e9887a85071014b72421f8bda182c20c862681af00a47c680d71f0a11cc75140d79f0a00a47c6821f1e4e178406b800b1bb20ffc02480df1d465c1491a8f3b05063dfc06b842308323e249748690850700a47c68f270bc237644cd80ab0b963d3210fc0d7001637641ff80df00523e3496f8f7f0bbe236c43187d51d464b347a689391e76016408083b481af035c024800b1bb217b44d4821f1f12104c96f855715cd087e02489a91e761c4c7b58233043e3e042048ae6843f012423240d780523e347bf85df01ae002c6ec88db10c61f5402480df1d464b347a685cb1e7634b402c8f272bf60406119804f1ed5035e7bf840f00163762014cf851d4600a47bf846d03c6376420780e104a200a41418f6b1bb23dfc3518057089e035c0a982590b5a3cec4c7826b0f35035e351823504663c9c79d92fb267a263c008890f192500a6128945f1bb2035c20c8f8100b6))))) (q (q (q (ReplayFast.packedGroup 6 0x87c7b740af815e1a8c070807700ce3db49e28f7108b611ec35193c51ee24b7c79285ed13523ce402c823127a21f0c3e7862e815f019c7b692df1e4a1a8c2f683ff082610244d48f771ede3ce441982311ef21c1c2388549001a179453c8f4b04a6421c9b34067815e3dec0f18dd71d420384236840f00ce1a3c0a98259097e0a447a540af88d603d46eb840f0bbe236c43187d510b2019c324868f07a605d479292090bde17440098ea102b64b347b78f4b015e02942228f71185a01c409c41759bae0f4c1638f6b16de130c00640f580ce1a3c1d840679d4211b40338dd7081e038407a84611e9503d60338dd701c2103c23683d301ea3c9469b8983058e3ce44318f6b0c1a1f5415c8b6f0c5e3d5c0068ba71ee103d60338dd701c2103c23683d30bde24e402b92091e72115c009815b04363dbc05288691ee24bcca96873106bd019e8fe81e31ef611b41e98f2500ce05d48298401081a33447b780f51eed019e0f18f7b0bbe11b401e83d300ce3ce4144864d08a221642d9862b0c5a21947b88f4b03fa10a42108f771ede01841f589a1091e15147ba4289881a1c1c7bb406783c63dec033938d29ea1c1c12c8f4b1eee1034144438f80164b6c351938d131e09ac1c786a088ef1d5c0e242c78aea14f47a584cf03de3db401b84d31ef612bc431880f18be11dc16344d389a6133c03b8057089e1d9c41c453d89a6133c0f78f6d12723ce411885750a7a3dec2f4953d29fa1d9c2298fc91e420d7415f45759eda103c7b9453d9eda2abc75044d39eda179c01b80770d1e1a8c22b8f7b1ee6103c967846b10ba22fc92189391e95133e03b84c38e0e015a257c5df07ae3a842398f7288ef11ac7b942c79e4a00342f282bf19a220e416382e91ee10b1e3658cd108ee25520bac2c7057e0abc0ba8f4b13fe33420bacf6d08f23c9400685e5057e0abc31680ab0d96194c45e886702ea0d3c93d8cd082b7182c0ad43f78df2174c36786d510910a1e2f78087050d0f9601e8037008636e2101c3e504061aba1f2cdf12baa373a08ac11509a628020d0c1a10b8d0aa6154840f099d0c1649c84c2847303842f095e124be203400382388443473c39f91d084330c54198838100921a9434f861f07ca061430c81c512462d3c10c82210c4a2f8438383f706420c14a42830287ef1894198804917c218641c086a50d3e187c1f28185038a248c5a78221209e244432089350ae908866918d99044206ec25a4219969e01240c286190c3e1a7c35283e5038a248c1c0833102a608646918d9904421f6a10cc62506622d3c30c861f0d3e1a941f281c50702086449c852102a61a94b0a802907da1bcc1fb42198c4a01245f081850c32187c49182190ae90fee1d495bc87cb012431280a10d3e1e2409c4381826e01240c283e507021ba419a43e587361a8c1fd429f825e599a09bc56304f90236008801b011a245a065c0fb268101feb958a0314f60a7c06583e506622ae42e1813715a23b24560954f095e26fc03f8acd0da622cc1a68055106d01fe06583e506622ae42e18137095e26fc03f8ad0853f12bc4df83e50662032c5688ab91d922b042e1829f026d12be1f2833101962b444778ab887cb5cac5018ab90a7a12bc55c8a0301962b4409b84c117b22d4c4df829f8a7e2b3453d807f825e1e9403f8343109e553c0138ab3106e0a7c1f280552be914f60658ad10a7a130421789be8a7b2ae4b958a03095f170c1a18a7a819712bc0658acb0cfe2ae402489bf1242189456084bd147a5c446008a9514f61ba419b8aaa895f12bc3128ac0895f14f450140cb809226fc06584af15721ea453d87b91405175e1ad835e812f12ac04b45d1a3fa015a0cec4d520520672269c113022e28d208ac113022a2a8224bc4d32562125c00e8135128e0cba2abc62b078e07dc2ab86c9100916beb888b728abb15746e284071b851576209840b1df914967988501207d140eb4c85250376585222ec5e51a910cf60e2892306790ca6024818502125a5433d82648553463c8bd84091cd50a3e8b4900b1dd60f9c8b04265894210c410a8abd0a2e1572101c2cb04c906e605680f9295616bca5c416ba06a080c8c7413786522e02082c2df02d61ae436a86f90f5607b4082831702a609e406986a104de1c9c6018136820b0aa4082802309cd05ae36a87070e9e1ae40f6829b0dea0bcc384884900ae002c13b40e581ca015a07dc6d508ba1d2c3b1801f01f6195c372828e81f711743a5829b08ba1d8c00f87610d9e1b5436b8279122609dc0ee95af1746511407d81b902d601344ab445d8d9e1b5422e814f0e9e0a6a0b2c18502c911760a9827984b2031c42441b9802659720b4c2672d95053e0dc8aa90dae4f3c393814f23e6261c10d8c9282cb1fe413c414f837205a4af787ab0dae1b3c0b28727003e1b5437a82f3029e140a0dcc45d03721c245518be088bb06e4384842f8016015a0dcc6d50d9e06e40cd874d003e1bbc1be41b9a5761bd43d59289037224cc8f5842f091a2dc42538aa2885f1b5c4c387ab241e0cf422e92250ba106e636a801f0dea1b5c4c387090f564a24367856b0b1e1d349ad833d038a244c42485d1037210ba2e9c7590e9e07122e8c4751682289c5b58539067e170a1dcd45d0bd20ee41af4359a28e400c16090c4816702cc3dd835904f63ef22e3c6df0092) (ReplayFast.packedGroup 6 0x4fc59f414f9d3a3a3c24f4005846605341878347107a210441787c7000a090a036d4690b92070ca33806d0995050e3058515083a519c1fa801d25fa170435f963906bd033630581c2816f002c98a40b18e9611da00cc1ef0662116411a814f003206ec00c845303de116411a814f1cb202dc0a185eb13520ffc05880cc8287053c72581ef1cb60b3428080cd064a000c1ff84e91cae1e3412d8e52816f08d472c81ef08b2053c34780b71cb60b341ac40b783de1a7c35282351cb200642298459029e392c021860d003e17ac2dc8629016e0abc0b3401983de116411a8331029e050c00c80b1856602c47154019803e006472c8e4b18be203443080430e0e39542668e50803317ac30686a3132a1c1c00c829a828708d40f78459029e396c16681430d462654baa8138828739640a1868f06b3392c728846b008607bc06680db173e222c70d41439cb2353c72581ef06b20ffc0a180cc86b31e341ac436389f6395a12dcc7f1c9e117c12d43599cb2396c27d84e91cae394c63f8e4f0e8a096e1f38dbe829f053c198949900ad053e0a783310985053e1988e5b059a36fc306814f1cb21a8c0c39764829f114c9258809117e053c72b847d1c9e0e44728414f8bda13c412d8e550d1e108c31340b783de1bfc066868f177102c630685eb003e1ae42e680b102ce1b743c88635045218fc487814f0e0e118c72680b724e60d6472a8e530cf2000a058c0b105d6000c30685eb003e1ae42e6870705363954396973d09c2394a058c2eb000600fc157860d0bd6007c35c85cd03be1e4431a82290c7e243c31e8e590e0e118c70d8053183a393c2f084d5016207ecb018e5286b30abc16682cb0566396c0018e2b02ce2584008890e837708d430686a30376007c15782cd0566396c71587070d7228e4a75432589f613bc72d87071ca906ee229976507fe03320d5c1ab037647c42a342f593c65b5a06cc02301b20aaa0f1cb93126a40a20eccb2509765cc20e8c1bf00921d6c3a88250837f10bc0248751037e5d541af41bf8bd21d9c0a0801f0ea219640ec835f03924c9c6cc833482831a8c12385e902821d443b0835f106607440df95af08a6078c66580a32aaa0abc18e41e384ee1a2c4a941bf8cd6192402a96e1014606fc03341d18bd2163cad7414187fe3f940a041bf953e388c4da414187fe51b43ad875105fe17a43b3801f06e20d7c1dd86e7025618e41db8a0482775a1c09ac0a300cd04ae17a8e430256517c88b412b85ea390c005827d05ea390c2e8900100860f4c09588732282002c898868f1dba04d4851862d0276036c228811702f20abc1ff8067013626b209ac69f0d4a1a3c800804305ea390c0058185026a1144314862b2252284c979413585ea390c20091210c162ccc0a0895882570bd40f18e42812f1cb4394894481070d640378655037606ac30681e901064e241158681027a0c941b180970bde4b7c35281bf0e0e334204bc60d06c6070c295806f010608ac190813d0caa01241ac8135025600a42218707060e0ea450e89cf168a2cfc5a181d1012d110e306806f010608ac19286a506c604f40d5865527121a041ac8067037607a43108423037e1c1c89e43638106012432a862517c1020e32a824704ba01bc04185ef24c24b7c09e8325271209ac38687070caa0d6403381bb035618340f481bf2279020e30681c306b204d403786550e0e0d8ca0b822b06420c1c50e8b4915be2d0c0419705139d020e04184b11c7d0d8e037938886b301bc9c4826b0c1a08ac09e80bf0caa015c3839359290a116c09c898f171e070c190830d04b253d409a836306b2110c981445b80de4e24135860d045604f419280bf0caa015c383935903865214190830d04b253d409a81bb035607a435186a50c3e06fc1accb8f06c63cdc1ac8ff9240e30cc66b92c9213a13a485044438c1a01bc1158321064a04f4186938904d604d432a81bb035607a42e0878d0e1a0ffc0df8f3706b10d8e1f28c591fed0d661ac8ff71ffe3f9c69a83d686b307ec8298805217e2a6488a41c3883a14620c6c4431be1061ea2f847a826b1834037822b06424e24157865504d6059c09a8123057d04d6157806f271209ac0b381350c1a08ac1908655037606ac9578363014642f4803804d032619d427d8358826b1834037822b064204d409e9389055e19540dd81ab03de09ac0b390bd057e4d541b18359009a19d4277818725fd059e30681e902cd061e15792af0e0e061c26c82b90b75061e3868430810b061c0c681c280f3278403c808514290aa615496f2867b1c3437d833c884326dc4e243618092087a083c1072d050d460e2836106a10fae4ce95790f790b1e73f84911ce90ae616685228523417c8a290032e9a3912144c4ed2059086e39e9166842f204441794cd281105fe019920482eb4ff433440f5890e228c03f40c98192490a070c5e101f102be92188872bbd019e7b98ea1015e375c033945f1ed902be0578f7b02ea3c942f080f51ee211cc0338f6d0bda038403b80570846086c7a5821725e60a241318f39046258f4574847d02fd0a2656c807706ca04e210dc0af1ef605d479285e108e6019c7b685ed01c24b34b1f87d50462231479c92430d1e26a20bac06725be3db207ac0af1ef6019c7b680f525be3c9207ac47301c200c40338f6d0bc225c4686868f0922)) (q (ReplayFast.packedGroup 6 0x150c052973d060e2bea1f2d21f102239147428e1309223094219830f0a865cf471943dfac0e4d6424188e886234d64b038dcd0906372427f8db682ff262c151918f09f23e5201cc3110202275a017c02f02fe00e212ac3f904a90f4693084e704dd0f362ea8ade877f015c20e80a487730964ade42a784ce0a9a1d5c691075607c468843ab809a249c4d743898c8a1252123c677139508963848707044a091a1c0c40b0826447a1bfccb72dd9091e3838709048d0dde6788e868673391c91a9060866f06cc6fa43098432020a17ac60b0092054c17a84b4857f517c02b42b98a02040a15bc28b00ad0a8e080898a853f5b14741428b8d460a2c13e429397860e8a145c28b0092094c2aa88de851700947f242738662015c96f935906160c520b9c74b02e50896222805684230ddc0ed414f844a01ac0a741ff8a9e0bca0eac5e92b5e0ee20e7c6e30d89073634f83d1027107262df85cf0c7209ca0dfc5152986519a04cc46d0a35011602280990a3a49ca05fc1fd017e47f482140bf817e097c8a440bf817e109c21483e6817f07bc0fe83ff017e4254821822f28be4684598971a8367373c2808e02835f26a4bab40d1a3f2237a012c1af0e1206bc18496ed035e002c0d985e904a601243a986fd05760f340df83612e0a054c1a6932701a20cbc0e693c504f218c41ec8025054506fe0d981af0e261d9c0a980d3094e558405941b3837e007c0d78309039206ca0dfc1af00920c244a481af066217a40248649037e187437e83df0cd6028c0e78003136a225454f41cf801606fc129937d25ee0e0a0dfc1af00160124b8a81cc835f06cc0d781bf03aa241c05181af0366094c005937d25ee07540df890707065a1c00141af801611ec0d981ff04a6002c9be92310eba1d4c17f876303aa06bc0df85e9039e11bc31c969483ff06cc0ea81af037e002c5d5839c83ab06cc02a85e90016187409c878907bd073e2428210837b241418541b38932012400585e9108a04e20d7c00b0a1904de0429272825f291c0e881ae81972dcc62580cb171215e40e740cb96e628bc0658c41039d032e097837b036615b45cc81ff0f56032a097cb730f5228bc0ea83bf10a649d40979297173104be5b98137172a28bc29993190ad616bc0d987a9025e06f40ffc57b173906f61c093a5037a3fb44a9810d00ee2eaa0d9c0630afa2dcc09b8b95145e14cc98c81b3039d04de517813703fd08263bf8783076204e20ffc06303fe2dcc5a48539127e4644198833916ca59c45ac41ff80c6229c5b941cfaa9e14e451741b396e6117c5a48b2516ea073c0d98a2f067222bc5ac41cfacb22d6419b8af0834b40cc75d8fe1206240d4aef921311d9057e2908085014505460ff82b92c49025615f8293059a0ada02fc56b00be02540a88ae90b12057c4e180491de24dc40a9415f95e605445748063039e12f4260881d15ce2bc421d8adb07de2bb42968d93116221549c28ae482a312e425b84371385025602f80630ad62b949b283ab06fe579c18a8ae319062d3a02fc06315de05444e18a0b00922bc43d28539265a22a445288b1112e226c42a809515da017c25d8ef115ce1e5c145405f80922bc4572861300be0c545a78a9b15c505462b5859307122bc43d292d1098222ac46381510c9212044f4869715ba127457541518ad6018c577815f0b2a0e2457884c125a211c41bd88ab0fb2229444d88a91122225c2c9846501be282c29c809515da0a7c57383a9041206940a8429f88a624b42b583ff123214fc5e08bc70d8e4f741f28a1b0a0d025604a8777053d11c63d284650ff50e262c985950ad6196c572838926ca12f42d1438995ca018c1bd838906fe2b7c5718727178d11960898a0a88c7240c1af426984d23a72011c023157511868e991b5206a038478842bd857a165a10bc0ed061e085a22fc38900c505ce3d5817281c3119c070429f8a5e0a7a0f0c1e10b4901a63bf806887e70d0c1f944478d461192222c62503f90d4634f8444849301dc12441c98c460722191c37b14e101a63c5806886270cc4399411d823a57ba14ac295064d0a96152832306a10ade15b82cf1e450ad67f2844f0df60f52149c00d00120ad415f407f8526158c149804900fe16042598b5280ff15f403f429388be59dc2b5818513e219fc23087250f5a4fdc2238463062617ac14985cc88c71eb4351876888c3118425e84b90af63032230c4610afe12cc4f544618af627ca22fc4610092117c25984bb12f5118622f84b3097a15b44f7445f88be15b4604445f897212dc2b789e70092305a22dc26704aa1c8c0e2442188424e5457c4459803237ca150c2a119c1110e02d9442885f061ca4b43afacee57d44f8419b875e066c03140bb83362d72012c0250046004c47e800b0175100691b936a87fb17942f091d287f318fc32182ba82e71b540b943f58c36152a0b6c16d02550f9e4758fd685730ae40ff437186e2010c01d8ef287cb1b5c2c780a286e326ec80b435987ca31646fa80311d6d0c963d58969038900e6262803928be478201ccc0f1d6e00e4794429b8d0219f433f8a492db1096e351844e8233115c71c868f00ae1a8c7238e3f08d6096c6de811907fe10043838e3b0cbe2a9a12dc9f9111638f471d88f91b79046670c803d0232391a0e1c3f90a7e0ff20ddc5432965059e00a8214827f) (q (ReplayFast.packedGroup 6 0x30c1128a5d02fa03b4ade82350f0d05f605b9757018603b42ee822504c609647968fe102fa024475d95df10ce22f40c1868f2486015c2299498830717b4bab860d035e087c1cf84d5051105f618a8ffc821f043c7968225206a1c4c27c902e821f00ac0a9817d021e08943899759030608c427c8e88830713e4844417d8e26183413185ed04b205f44d4821f073e08940c186911f5d060e0c186912399060e14582d709f2472c85892c91e1505f613182250516096402486250752378474482d72b7902de11280b6821f043c6f0416b89ee0e82087cf2d04623cfa084c013257903b668d9134818717b435182b7084626a205bd0351d1208d489b408b94a605aa022c5270d2101061be8056805700ac85581eb044a011402085e92a7a53f405b87411f92099c393832480830114065918d044a463c02090170116444c166802b2156357c77983712496201441780c30e7e1ce439b864b229e24e4839822f01da04248be92f3069e0d7486a830f29e104262f281df078e155c3368603244103b6112918f0082405c0459113059a492c402921f005642ac6af86ad0d524354910835d0ce24bcc63d917c81874634112918f0082405c0459113059a3bcc925880b11720dc42f28a2b2e7e16dc35386ad230e4ddc86a81090186135a022c08b088a011422b408b805642ac0f5804105160fe4480808b129a4bcc2228487114628b4574408b8e264624145918d005642ac1fc80ed0082405c480907304be3984516803500b25cec40687c704fa037cba4853b011503b6112918f005642ac020901705ae25e40238f948187228c2a68170808b00ac49c90aa805701148c6802b229e1a8c0b1828b2226030c08785e90082405c076838f001641ec839827722ea0964030821d1de5058e304860707aa429a076c045231a0a2c7308057008a463414591130082405c112918f013e202c45c80350186043c16685e50bd21a8c227870d0df61cd41ba80e72e7e1ab48c3969521a9030e112918f008a46342f4802b229e0a2c8898041202e030c39a875d0ea60bfc3748cb725321c542e6825d0d4e398401a823501cd030e022918d0d4608241bf402b805608941bd8045231a007c05b8a4d0d4608f4648871f11bd02de3518735231e0a2c8898041202e1d6c3a883b11cc200d411a80e70d4e1aac23191870b3e05fa015c02b1de502ae012827c8057010480b8225231e21f4402886701564b8c8be92ed0c5203b440687d3007601148c6802b29ee02da055c34f01da010480b8225231e21f440687d3015600ec022918d0cca114c0d380c281db0114351918c816f114ca79918a808b01148a780b70082405c779837128ea219c402924501d901160be8e6102c602dc02090171de651d4433880524960abc022417d9de6010480b803502c602dc2f0947510ce20142d681f7249641cc11a82250c1a444c8c78979119603f418b914f04ae166c11341639f2a02dc3168041202e08948c788cd100a219c3f68244816f02dc779410f8082405c11a822f1cc24b6c83940b7816e03b6112918e816f0d3c02090170bc202dc7ca810f21aa03f407682dd06360aac9ff86c1062e41cc12f8e61145a016410e825905e609dc3c680df07fe497a076c10f21aa02dc7ca8041202e00ec2f0864922260b340fd88051016202490f88b9117e23b48c5955f229e1cfcb9f80ed230d043e05b8f950156010480b803b0c5a17840ef82c102c61ab40fd92c9229e2014404880f04b220bc45f88ed2316558c889810f1412461c40083c913ee311c2fe8053045a41ca087c041202e0b040b1914f016e3e5401d85e103f6202445f88ed2316064c031880d0fa60d54324810f0306072c22084531ad2228a087c03b0bc20b040fd8809117e4b24356862d0c921fdc463810f0e6a05f43278453290e228a0bec6732421043e2f08a2881db0ba4b9e917d114606ea05bc041202e0b5c3f692c880830104087817d21aa03b406f8041009e444cacb918f016e41cc18789b1106a1f1c83b91fd1cc102de0be80ed016e5c1409182e5267905f61f48040821f55747ca40ed81da09f2020cef301da01048c695091cc252147ca827d07860922020c17d229e048c086810f033606e4730958b231e035c02084ed22fa0ba48c341b9821a03b403b802104f903b602782250d46054c889918f0372453caae8f95059e463418a82e121aa1ab407682591de648248fe8011047624e4306822b21560c3441895de8373444c77994851f2a0864087417da90a3e52080c5011d1102061118297010103c60808d331e5102b679b83ff04ea114c3518508814b581c241847f08a60a2c188935904060f7c05280ad03720b0c8f085e503f220343e98805243e105c07880f90c5e05f47428e2519b212ac57340f19bce374c66c8633091e1df40788de28373581c9ac80a5090606e414c80f1882e03c20dcc63b04a611fc4cb9366815b581c241847f08a63a5c0068e7f02fa02b40f940a587be581c9ac91e10622120c23f8453014a3a5c744800d058e39fc0be81b8814b0f7cb03935923c20c44241847f014a0b0e73d84ff1bbd029614c828b040617940fc8805243e20bc22980ad014a13fc7388e8507ca124466c843508663894314854311c25cf41a782c31c65029605682990516080c2f281f9100a487c2298de11bba124466c84331ba6) (ReplayFast.packedGroup 6 0xc0405084d106a6066c058891314dd02862f983e12e0a4df414580e4813716c4004408581364d64042409b8516089404a406989060094024876316e22eac14940658bda5af41af4061a82e053a01cc50109d23eb200ec25f00c24d2c01c860d0a420f3c05980690e1e026c18f93fd00ca09ac4878497003a153424d826c81371c3c1e788c924c209ac00e80650dce10c2034c6a50d3e1bf4032403991a20f3c0398617255647e45d8961d007208a4290806900921a941798319079a02cc02481e921160f140c883a30e5e0fd41d440698e1e185c29082292c3a01cc5d891f9255623440f483cf016607142a780690136422c1e281910b29026e01c813f02fe0f3c059888312320fbc395809b03ba277204dc19f074221ea032c3cf01660c640e2854f0331018610380a104620184032871304be399434989e480cb01841038cd102da20e403281a70356070434f86a5013603c2030c0a10462081c03083ff02aa07f455f415584ba05540a180bf85720aa2030c18f014202fc11880610e260ec455f406184621a7c352806104be2afa030c28b008609ec118820704ba055418c8143033a14046f48de71bba11ac967860500c233d442c849110ca12946ef419d808639d474c8e970c0a018423592cf19ea21641638865094902fe0c780a1040e019c668816d00ca069c280814308ae1a7c35286a3035202fc892809b08d6128467a84912259063e050823102fe097405a40a1831e1c4c050418fa69e019a078c431042a145c0ff40a181e2149480d4065975e067403280a1036607f40c78337045e38242808dd0831f06cc0c789e4836708d41198f1e831f06cc1178e1681432ebc0ce806500ce069c050818e80cb019403381a90a0206aa0ced02909aa348a032cbaf00ca0c1c1994065833a1354032853f11cd06ae0b68429038106a60b68747085239220d3c0670016063e0e085010ebd060e389828682fb0a2c2f481ae80ef00ac03b85e72e36513c4ed818302fa050c4fe41838056138c27d827b238e51a4154417d81be40c414191a482ef00f4797417581be3ff476d8b23224d05be19c9004822b0454001415f8496062a0a6c52b12c6310a094c53900b90496a4280d6823713cc278800c81f30e5c66140eb867e019a070c225171d030e5138b6b15d20fcc5bb406fa516028a035c02b0036001402280350ee20134a058a0700bd00d61458186802f0114015842300d600ac00d8005008a021403780c30e86472400b85f70e6a4aec01a82f70dba1ae45888ade806b2b3c3a18ac9006a109c74240358bc224a4405883f101a1f1c162874307fe053401a856102ee33dc1a38053210a469418686170455030e8b3808500de005c2fb8735057e0bdc49386dd0d6a26142b28b90802f005c10d916a810b0a2c15f406f8e6a45a48e58017010a0bac037945b2d4a57da037d1cb00de473a042d1cf124e01be26d91c480d70114002802b00360214a98806b00de089420c915d0e7e46a2037c419234d01aea98804d00d6472c2f6842719b60f8c7438453236601bc11291d280df3c3c018805b22d201bc0279135029a0a1416487c50f8620fc3e78349071a52aa037cf0f22d240cc2f282d300dd01aea98806b044a517c087406b809a17b41f180c300d6458439f82252369030e775873f01170894788406b99b601342f683e300b654c496f822507d6114c035873f051d01ae81a84610bc201aa042c02b08460112035c06b15c101be57080f900d703ac89f4045911e00aa00bcb2b04410016015888f0056006c00b8004804705e40704017a6b2109c02b801700de01ac04282ef24e5005e00b93592aba40bc2138e83006a008c1778709242e249c93091cd21d604a48e04023a6b2109c02b4017802e14ac15f4017809a0bbc0f49561024a0b6c134852b00460302002c01b000a00aa004c41b00ad00162f69359002e0abc17c82ef05fa0b8ca2f8005210604ac74191cd21d640bc04f830f100a2044612820b234500169ac945f0012083c0028e3f1c1a38bc7368df91b8a0c3c01d8c2518ce32ba002d20d008a3ff47e98fef1a420012022c5e503f220343e3804520b60a1483f40458bca07e4405883f101a1f1c4028865008a053414294df21bd01162f28381223e269c29792648013517c2f691371d1242240049035241a0534a6f88410f8e57241ff8242802f05f437e8016803700ac06180450035021e1a69705065d01160be80450dfa0bbc00bc04d002d01160be86550c1a0bbc0af401b818600ac022817d0116007c4478419010e1c2432a860d26b21c3cadf834b02ea505c9308c9d003609ac254401b803617b4145804d28162414265848909d62e1c15d408b82fa4d64a8a808b010e1c244ce945f051640bc87591cd1d0645948e580350d5a1cfc515408ba6b205f4384808719de2ec41d54045818600ac9ac817d0e12517c043828b207615ccbac804501161cfc08d801f26b20134a8f92bd024a267420c8023147d046e66d8a07014501160be86fd010e517c9ac9759009a4af420c811b0356011208dc04d257a18740be87090516042c16e808728be4d64bac8573003e17b41f1818302de046c51d8aa282df2ecc482816e830706a40c7843f065905f6a2f935900ad043e743851f1ca1030e01592df0056517c06140ed8bc207ea061c15304b200ac087975704c6)))) (q (q (ReplayFast.packedGroup 6 0x124112913700ee0f4c495821f26b20574032801b2bea447c0338a5d15be584427683072052242489740778016015c0248225226e1e3403880830056590403b865f128501de0588225226a3ff42f0800b1c7e3cdc0ba8ccb00ee31fc16a40838016012496f833b2c8101c6005805700922b9c00d83d3010648242f7899117ae1c3479b801302b60bfcafa807116ed020e573801b07a6002c02b8049035e02dc05885010b7a17ac04e80830a42019c15787bd02a21c3409b80fd121e0a92056c225226e0ffc0128187005602b404e82af14ba1ef49aa84fb226502b60c3802b044a44dca42850100cd027689a8fdf0639010608f8008807f002cb828d990016183429080e903ba01241ff9765085a081c11293270b96015c0a9870d04b2032c5bf80c3008256f405681710e7608d402f401783160d7438183070625003e00580b5001e061c573400f816a0f4c0078de1002e2bcc02d82f701f6028a007c15304b2031c069800f1ca200fc74482f107ee105201fc0b525be37e4594880505ae003c728828b1d0e178419881df017a24bc5728a0b15be074c16c8e2f0d5a19b404e400f816a4b7c6fc810d05160dec1688adf15ca003c744810f01ae13b45798e810ee2156c02f400f817a4b7c6fc828b1d0e282c1988d85109e1fbc01f85e105a207e4402882f15be0dec16f8e2f019e3a0462384e1001d033e505810d0d6e044c03181dd020e065205ac0b50016033c5a78e3e819f0cc405a800b15ce0094743802b0092054c1a68259055e00cc0638df91e42114c11b8613084a030205ac00b019e00ac07380e50169039e0678e5101ce158caf340e795ce00940d140e595ce009494140b5855e3c846fc82fb05f202d2067c00b019e2b9c0a98259018e034c1bd8025062a1db4100852b018215ac21583f1027a08943118b8d04e1033e005801f1ca2048c6fc802b0092089474482d31e4213d4229928303aa3a0a05ec049019502ee012804902f902c600597568157291c526801f0562183446f40a99cb639647158dbf1c9e0b041c8403980722832050c03b006237e204dd03323a640ec43a406b8a0200aa02dc06b002e2bca01ac153006a189402d408b80560a8c05e82af048e13d481a8b3120a5016e34082590092061411284450c32187c02d83d3039a04e400d804506b6248cafb809b066202844e18ae515c62bcc57781d711ba212c421926f04fe509c04540a18136016c0248185088a073408482548137016c1e9801b088a01240c281cd0d0204e41ad95f70c3e089404d840104e6440a04dc445044a016c1e9804514ba0964045c6a300920fea034c19b27462b9202dc22500921a8c22287af02a60964340805b08ae098c02083fa80b71c4c015804907523a0c27a8e88806b18942f792df2ae647f4015822500920ea405a4009844a002478580351e2100260048707028602aa004cefd00d23aec02d80090e0e1c4c7888edb011609746e2408b880a110a034c08b00125214050405b80d2016c12e8f0a80d3016c6e2809b01523b6c0a28ea91d763b6c0048f0b0e0e3c4438686fb01623b3c05584fb1e1a557c03440ab9af20022034cf0b03da1c3476d8ebb0e0e3c4404f8809117e00241e986c309aa5cf42ec82e90b42240c29f89311dfa121c05588a3080a01a2058c7071e220b3411a8009006e0f4c63586ad01ce13ec6be87351e1a01b42d08efd080a052c7908ec708a602c410c8193019e3bac39f8f0e8163241448740ab9dd60024787873f09d253a478484fb1dfe227c2a68f0c8153016c3898f0a81431404754409b809e371476d8145290a3aa202dc08b006b13d4004c0091e1600d4754822509f23c4201ac2251e223bcc01a804d241100d60028eeb00b63b6c16480171de6011400d80351e1e17740268ebb12522ac440485b7117e4b2c229940a80b73bcc022801b000a00d478785dd1dd60024785805b1d760b4c0fa8809117e137c78484f11e1a06dc66d8eff08a62fa202dd56d1de500263838ef30012090475d40099e223bcc0048f0926b213b475440099de64d640f784231e22006c7548b29100a4af400a8afd1016002426a85170d865cf4a2f8dc50022519c77e805b107e17b42f2870d0e263b6c0a28d49068e037c18682ad24d209e40b2400988464af400894671dfa20bc0f793591d52179476780090d5a26c478784ff061a3c340db8eff0c5607849308ec6810b054c13382f1010a1d3c661408585e2054c1338d4d078101a65f684552e2101061578a5d02a21ef407e82a48013010403496070cb609f4020800900d2581c32d847f006a51b41458307010a17cc129800b26fa2eac04d826107ba27b204dc25314de0f740cd40698d4600d4020828b0012315c3d5825080831a8c426828b00120c1c04285f307a617144228665099254f422984830156010438d80df14de02ec00d86e1074a2c042b88afe808302ac33284830be654f4422828b00120c1c04280411f9e29bc0cd4041909a4d9a004c6a3001201a42238352801301043518025010a0a2c004902b0ec21d8c0cd828d07b2026c45b4009882200940c285f3051602a4b5481c906fa0022034c0410d460094042828b20561d843b189dd0335010635185f305160f84034876308225aa4020406985160c04034946d010a0ecc0cd4069a8da02142f9828b0fe60f849c3937d00d2) (q (ReplayFast.packedGroup 6 0x4e00080df049d003e00685ef000a0004005804906f6054caae92df00ae2cb40ad852b03ba505c1d1800f090e16645fa936f01ed003e024800b00ae17bc0ad94172412004c00880d325be0894b8280b5071211341a28cd0801b00cc004c00b0891001e2568b54800b012403295050516002c0e88bab2a0a17d40f3800502461d743a985f503ce2d44afa8261070a18e41dd400585161d4c0128001009259dcb16800516a20c92002c001009229ac00280eb14dd0016000804902210006006804f000a054c12c800704ce002c000800d0e120a2c00d83d30e262ff4045400780020034145800500360f4c39d8009001637e401b903301be585c7f0400580162cb4006870902a609640ee800d051600040029033001640d42ee800f04c63f4c00380170e262ff200bc153001a0a2c0008005206640d42ee81dd04b2003c1318fd3000e0004006800b0092087c3898d20800f000400580051bf2016412c80490012028406f8007011e1efc40894bd043e408a007c05f0349001e004800d051600040029033001637e406f802b0e760ed400389f4800b013c0064001801a1c2400083d30036003c002805b03350016007800d00020f4c00d870906620014034811b0c25003e006800b00020f4c00d8709001e016c010805e801f002cb82800107a6006c0a980d30322017a000c00108a600ac006800b051602f40048b0d114611e420f86950bfe233c0749275038e16a2000c02b00860034005828b0e120ff40f780df001e0f5c43187d5101e00242208001002e0abc177924b216a24e404d40178016003459681dd02a6034cb8287090516037c1a68271073a1bf43878713014e1d540af90b109fa3884263904a80030034145870907fa010c1eb88630faa037c0048441001607bc000971b20a605e415781f1133a49cc023921702ad003e006871305160cc40078017144e288c6d9848c802f002c1ff8089053d003e00683310c2614ec505400d81020124006860d2eca14840288045002e01c400580e903ba017c246803e801b002c02b841d004a0ffc0078017005600342f3805101be00245578283234d003e028800f07fe02040068039021a002c00b802b009226a42e585e91c420104743408180e2002cb828d99169d00360a9800d0016015c38380510072005c015804904b202047e98083083a1e34a348d5c810700340058df900b2005c015803701be0f6cabb90228103002c00b802b001a015c3839035007209ac27d8d5d20621c342d04051801a002cbab808100a24e22040c563120a00e2028c045001a002c0288df90112015c383975700e20d0c01c8017005609ac5b4870d0a7e13746ae40518016003405b9757017601c42b18045068200e400b802b046a13a47408bb300224e24a7a83b88073011400b807100a200e401fcb4f007e08fc573403980a201c401c85630016011401286db00c60c542c2805503461e8c3aa8c93169d014600580570e0e00e403880170016015c0068051062a01ae3d5895b00aa0c2c18386fb078a5cf423740518016015c024802504a619640e8865d02a609640638173056a02aa01cc00b00ae096c0228071017a0124041803902a6096406380d3001a005c038800b263a2d3c18a86e92e0a4df402884871856413c2b3808d065627e436c8080807308dc1a1960f0db500362f78123013a079c00b800b0092015c904852b2e0a0044009800d085a183499e890f004a0cf41af88af11462464af980ee801b002c02b8707009217bc0ad9485002e00ac03880df00d6378464c8fa1001a3cfc08197330bc608cc0a595fb1ec2299401c82e90b4d01ae00580570e0e01c402281451d12005c035409d808a005c01580710016012404f80b1013a17bc02b94852412056c38380832e0a002424380110b3a218c3e480b5017e051408040bf802e00ac038800b01be37847d08f3f04660da205ac5ef0246079c005860d267a243c09c904f115e248c694409d81620272032c02500c902c60f380490246015405886590a26058c02940b180a6048c02a8045002e01c400582f902920d7c3aa848c813f005c04f802a815b002c0ee95a926fa049a04fc00b00920894a4285ef00ae056c05f409d804a0124032d0a71321014e0a980d303ce002c1129209290a048c2f7812f0022004cb82805501ae1eac15883d10c1a3662022c56300165c1402b852b00e2288c0318315169e5c444579702802f002c02b80170bda01141e9801b00e2002c02480df08461c1c4d492df0bb6027c0298df91fa641dc3df82171fde5c146cc8af512120192029c3d300361c1c21180490bda26a496f85db013e002c079809d084601242f689a90e0e0f4c00d80df00a6422492d907680a7037c2f28d4900a60164b9984ed28ce420204fc00b01be37847968f3f001a016422e4017a5be002c03880450292108ca4b804900e201142f6800b0292108c0588f2d0e0e00340048de1013e20343e989a907a6006c06f845308823d4c0f58253015a11f497986450172066c372801681631c1c1e9801b0016051404ec0a51d1252640058009013a13fc23e8e84815b037c7968fb3018a3e9204ec00b01be37846fc8e871cee0b2c4a0408380160dda022c3d3030e011203bd4ef08ce18ac9e44071815a01c4129800b00ae012411282b5089e17a40a080aa80e301c4041800b00ae) (ReplayFast.packedGroup 6 0x2e42015c03b0ad6002c02b80010092204c0d0802b16fd00ee00580570002012401285e9102600640d0403989fe019a015c48d0bda0062013c025030e1232011c0010092008cafa8a6a803301243c6815b198d0026004800b01be36f47708eb32e463b0a004c00b01be038479b8019001209340bb81c08047000402480df139a57d41a1962c801300040058587072608e4004401b801614a200cc00b01be30f40b740038032000c6f98225024a048a00cc0031be60b9c1128d4f00064b7c6f940039ca2006c72580271cb211ac00c8e370e12396c1b1801b1c9639440138e5908d6006471b87091cb61404001802b1c560b0482984f509d22e7c0118e548057006c7258e51004e396423580191c6e1c2472d8501000636fc2f3802b10b2218c42e88670faa22fc0238e1b0882037c05740318d8631fa015c01b1c9639440138e5908d6006471b87091cb636fc2f380430c9a13345cf8e5509d2176472940198056006400d8e4b059a3c8427a84fb09d214045cf8e551cae394c0368002804f0a2c71b80190036392c7288dbf08da089472d85012e36000c2068b9f09f613a472a8e57004701b4729401b83de006c72c828b1c6e006411280a500ad006e1128e5b003639442f6935b044a396c00182d7004d006e6df8e510bc200ec00d8003119a4fb401181b4803707bc72893590036395471b803905ba00c201cc6c70c9202a423e84f11cad00c69ac8e550d8e249c59d4027800636fc1c88e4f0046395c23e81b7293208942bb402389fe00aa00dcdf31ca2116400d804d0662008c112806e80470864b89827c803701342f6802707c6006c6df80231c9d00ae1128e5a804f17b41f18dbf0722393a00dc2af0566482c715401381460452006c013158e0cc45f8927110a649d4006801b17920e6c530836f1831006e0098ac706622fc4938885324ea1ea4006837b0516298449b836f09264a5c60c807f182e1eac07d895a80270cc42be812914c1003600d8c1914c2003414583310dae004a00dca61066214e42bd805c801b2f24530870917e2006c0068c1880370a2c19880138ee215ac094400d87165062003c007001a094c02485e9040900360138017000e002cb82937d023a0abc015803900260894006835901c2006c39d8df51c02380c1eb873f10be3af4920401b8002002c00d8e151b962f8c734401b8002002c1ac80ed101a2184967800b1c1208bc00d400d844a0032009c039002e002cb82937d023a004c11a801a8027001c00b800b2e0a4df408e80131c2a006a009c039000e005c005970526fa04740188eb1044a08cc009800d1d6d00c601c8007002e009c005970526fa0474018803f0466006a01fc00108e6037c1128fd90bba1cfc03b97371fa23f1c9798295169d00e60038017004e00ac005970526fa047403180490002037c157801f007e06040bd829100ce00e40208031008a162c802822509ca401c39f80772e6e3fec7ed92f30c8a068468b8944808b0114ba6847320a6015c9ac9058808337c4723858d20a60e4471c94131c7900e600b802700165c149be811d00c60abc06f8007005600fc02480cb000200e429a81db09160d3c3d284b7279a002c06f8031008240145e783bf1fb501068298041008b418470a8f3280835d340c39058807f36f47598ec32e9a3b8201cc0170056002cb82937d023a018c01f80390346289201fc1a316d100e60008049019612dc3d28d8510a649d40d18b77029a4de448a8b7c8057012406584bb0001009e00b800700165c149be811d070e006e00580570092032c0008ef100be12dc25d8ae915ce054c2468417282d005e1a580010092006c01380170341009e0a986fd0e1e0a9c1b54017800211d400b801b05ba08941a580070ab2009c01540378002044c2fc402b8e2615da013d49302a61bf43878623054e0a7200dc00b044a0d2c14580072e0a4df408e80010092035c5968153035a006c04981a108ea068c311802711be12543c58279039e03fcab8812107b20d12013d57104a9006e21f930103422dfca0b821f2559005e005804901960a2cb82937d023a000400b82dd003612ec191401b834610fc0ed401780160894b82937d023a0d2c00380d700921bf43878153054e237c3c580550421003e29580490196000477880c1097614c45734007800e47e41a5800b2e0a001c8fc904f26fa185c039811d00020124457893900ae08a40e18261083a015c039861703863a7412c801f03b2197c00785cd12ce00345c585e916fe123402f801908b23f748078f431d69003e21e8b7e800f002cb82937d023a001c0078225037a4982007c00f009226a400f800f00165c14003904f198e000402480250c1a061c2e6805704121bec1f6848708e9001e005970526fa0474031804901960cc4007800102a609aca0b81a10bf2005c11180070f6a04b43488113004e191a00bc001051601240d0800b2e0a4df408e801f034604e41a587b50e26248c1158595120a1a4406e400f801e00040248153282e0682007c5c10b7e007c4a2400d96160c2a004cfcb01323fda002c00d267a00342b481230abe07740068009000a012417c8055072e054c96f809311be4bcc534848701ea2c1c513811300cd0036091800b2e0a0b84172400980160034b82937d00120b8429b80e903ba0e8c0078c9f060a0c9a007cb4f001d))) (q (ReplayFast.packedGroup 6 0x38e2003c0671c92000c71c80011c8e37c410183911c7a06dc35940038006000472340038006391427d802e8007001c71f84c31c9213d4095802b1b7a000c71e88f900da38ea003c3d3003a2a9a001c3d3000600ac71f802d1272012c001864925762a9c07f8006805b0f4c324882d005637c401786c709ea2a9c095806d006238ec00c8bf8800f02e40038bd300ea1512015c3d3003a4c8a001c02f1b7a386471c8649105a13ec7228a0f00ce000c6f8802b005a115c38b40038d8e2a9c17385ab1c520af4001402b8c9220b46de802b0d1e089472485cb1c321c5c016d5df2592219c45e86cb166900ae324882d1b7a38e40158df1005a24e470c402f803a3922016c03d0bbe032406d8179055e045c09a402b9c7200f449c8e190c5a11441ff81190859009e31281e4803b1c2426140198d1a0632009d1f900c1003e389861f0e1a1bec12e935908ae18343838013003a121c1f6800b004e006c00782ed0a42521400c80a307460c0a013c5510d02038c190904f19de4a4a00ec01326b2187c386825d08ae1834383801d2abe0eb430685990a42006200ec61f0df609749ac84570c1a038c285801b0b32006618484a280274d6400e861f0e1a097422b860d0e0e1234009837301fe0ca40718018803b228c22987130c32187c79b814704320a6cab8801c804b12cc0114001800201f2011c0010a1d00860008420803f25440d8401d92a20cf200dc9510bad00664a88264802f25442254013800201e2008c0010dbd003e4a88a94801b2544491400b92a22442004c00104f9001e4a8802c800b2744000c00b077a0014000800d06622b94579800f2cc6018a000c0050e260014027800900020014384836100165c14974800d074e1a440518a730b05000600286fd0e1e0034003800102a6057c1d14001801604cc0028007000200349be839480130014384800d0012004caad816114bd002600880048003002400580050092060c00080a300270014177800680231c240084001800a002c004804903061c24000801186620072000c00500160024024818318761e340998709001a00041b085ed02ba24ac66382bb075e2e14535962d096616440448011055e0b64177802f002628dc0058d21000200141458ce301da2014406882f0fa6005c74a8e310cde26c200bc0010016037c203855d19ca387a009c001001637942038ddc8023001400586fd0e1e0034043816b069900360028709000a013c002828b00262db43b88011002e006400680010016012402f801b04c20e0c001810b00122dfc09f840f08fa0db200dc049002600141458bc1003e000448c81a0803300141458105062e144200bc00d0026004400b8005051601240a988df01a612543c5868914c5005e0059705000a01240b481530b960d3466187890efe1c8419780d908b500460088004802700340028c9702a6034c140839d05e2004c979849d002e1d5415d4017800a0a2c00084890e3259da009c00502a6034c0068c9704de0e7417882ef05021c4c00280490dfa0aec1e2891902ba02ca006c00b26fa0014145800100921c9c0068153165a20545e080f90d16099c34486850542173431181a0801b1c9c005937d000a0414980808506f100260028049001a0014198800100920024535962d03a65c744299275095a0004b3b804911fe004c0ac85632c5a29ac00b92971821005e5618005066216241cc80a3105624fa009c04900020dbc53540118066005a004c009000a00cc00b81530f2e0bbc1a5809307960daa004c00b2b520834009800b2b5200141d3839d0e4e1e5c66140058046002c02b8707001200142f795730042006420e84392e0a482400881870076000400d8053032e121c246897d016a1fd2011c009000a17bc00595730042006402b841d0872019c01b8062803700640c3803b0002012458f848700165c1402b8153165a268c42b86fb0e1a006c10983ed264e0bb44a240098ac600640058057004610740c383ff0076009c000813b055e002423a95f500aa16642348188801300640058057004604ec15780630c3a188c37d841d030e0ffc01d802708a606244a884030b2a025c09c8025006e0d440338905121e0022012c0d52e15008e00c800b00ae2d3c18a86fb0c46187494c84030ac6002cb828007115e0e8a00cc00b00ae012440980010046068400c85ed16fe56a4012803b0e0e2d3c18a9705042622bc01582e300d60e8a015c023004a001c18a4023804a002c02b80490bde2f5c0ad8022804b012400081a1004a0dec0058057004e14ac0158bbd0016015c0248813003217b401286fb004e00fc3cb83c4807f00040058e45081e4462015c00b00ae01244098019004a1c3459780cd0f2e04e41b3855307460d9465c80d0804b00ac0128049000200fc25d80ca807f002c1de8534805700ac013800b00ae14ac000800321fe10245de402b804a0124013800b00ae14ac000821f0056000c87e840f177900ae024800b00ae056c2f7860b015a001c0b040258092002c02b878d00761c1c0008bc10e4e009410f81bf171607640ee8a0725721412012c00b00ae1c1c01d804917821c9c5b680270a5600041d795f5140e58b498c837b0016015c3838001009207640ed80250215009e2b5802b000200fc0138474807f002c02b802b083a0354afa803b0ad61c1cad5800b263a) (q (ReplayFast.packedGroup 3 0xc222861f0c3219fc351800700360d7c00b800d0002121c22b843d0052004c61f80cd042500063d786190c3e19fc003835f001a001400040078f5e000c112861f12b2007c21e802680031ebc00192bd002a04c430c861f0cfe0d7c00680170df61a8c007801b044a111401a85412cea0334000821303c610f461f400186ae024404a833500420002002c1672579000e01a86250046009425c80048003000c71c8001003a3924722800726b213c409540078002392401c8e448003007400380031c7201340158001055e547c00c4001805637c46de80031c72000472383911c7a11f421740079b7a001c015c00325be) (ReplayFast.packedGroup 2 0x1218940008011006900063d7867f0c32187c00082bb001a001c00284390002001c38986fd0c3219fc0018503076d000e0018713044a11f4447807a800f10e433f87af00061a8c243843d00160c640008d6525e61c4c2da82f48003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36839 : (runProg 6 (evenMask 217) (s36839,get4 s36839 0) p36839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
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
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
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
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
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
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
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
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h42 h48 h70 h76 h84 h86 h88 h96 h104 h106 h116 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s36839 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3465,Z7233,(R u1 Z4 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4911 u76 76),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1819,(R Z5744 u96 96),Z1819,Z1819⟩,⟨(R u49 Z2608 49),Z6762,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z155,Z3683,(R Z7377 u104 104),Z155⟩,⟨Z1236,(R (R Z5075 u22 22) u86 86),Z1236,Z1236⟩,⟨Z1958,(R Z6100 u70 70),Z1958,Z1958⟩,⟨(R u127 Z2841 127),(R Z6863 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4054 u76 76) u84 84),Z7635,(R u65 Z446 65)⟩,⟨Z1335,(R Z5234 u84 84),Z1335,Z1335⟩,⟨(R u42 Z2156 42),Z6310,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u124 (R u116 Z3108 116) 124),(R Z7011 u70 70),(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩⟩,⟨⟨Z691,Z4460,Z7744,Z691⟩,⟨Z1504,(R (R Z5381 u22 22) u86 86),Z1504,Z1504⟩,⟨(R u48 Z2363 48),(R Z6604 u104 104),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3249 127),Z7119,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3521,Z7256,(R u65 Z27 65)⟩,⟨Z960,(R (R (R Z4940 u22 22) u76 76) u86 86),Z960,Z960⟩,⟨(R u116 Z1854 116),Z5827,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2685 116),(R Z6786 u104 104),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3739,Z7428,(R (R Z192 u76 76) u84 84)⟩,⟨Z1274,Z5105,Z1274,Z1274⟩,⟨Z2029,Z6150,Z2029,Z2029⟩,⟨(R u116 Z2896 116),(R Z6889 u70 70),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4154,Z7655,(R (R Z507 u76 76) u106 106)⟩,⟨Z1381,(R Z5282 u84 84),Z1381,Z1381⟩,⟨Z2236,Z6428,Z2236,Z2236⟩,⟨(R u127 Z3151 127),Z7038,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4610,Z7768,(R u15 Z727 15)⟩,⟨(R Z1549 u96 96),Z5423,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u48 Z2465 48),Z6672,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7138 u104 104),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3586,Z7289,(R u1 Z44 1)⟩,⟨Z1038,(R (R Z4980 u76 76) u96 96),Z1038,Z1038⟩,⟨Z1905,Z6008,Z1905,Z1905⟩,⟨(R u113 Z2743 113),Z6823,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3814,(R Z7571 u104 104),(R Z271 u22 22)⟩,⟨Z1297,Z5148,Z1297,Z1297⟩,⟨(R u48 Z2050 48),Z6196,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2956 113),(R Z6916 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z573,(R Z4230 u84 84),Z7680,Z573⟩,⟨Z1408,(R (R Z5331 u22 22) u86 86),Z1408,Z1408⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6476,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3196,Z7062,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z754 79),Z4763,(R Z7818 u104 104),(R u79 Z754 79)⟩,⟨(R Z1631 u24 24),(R Z5539 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2527 113),(R Z6721 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,Z7166,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,Z7341,(R u1 Z104 1)⟩,⟨(R Z1154 u24 24),(R Z5018 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1931,(R Z6062 u70 70),Z1931,Z1931⟩,⟨(R Z2801 u86 86),(R Z6841 u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z366,Z3868,Z7604,Z366⟩,⟨Z1319,(R (R (R Z5195 u22 22) u84 84) u86 86),Z1319,Z1319⟩,⟨(R u42 Z2140 42),Z6254,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u63 Z3037 63),(R Z6980 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4276 u22 22) u86 86),(R Z7705 u104 104),(R u15 Z630 15)⟩,⟨Z1480,(R (R Z5354 u22 22) u86 86),Z1480,Z1480⟩,⟨Z2342,(R Z6544 u104 104),Z2342,Z2342⟩,⟨Z3220,(R Z7100 u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4859,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1762 u106 106),(R Z5655 u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2548 49),(R Z6741 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3412,(R Z7195 u104 104),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3491,Z7238,(R u1 Z9 1)⟩,⟨Z922,(R Z4920 u76 76),Z922,Z922⟩,⟨Z1825,Z5756,Z1825,Z1825⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6769,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨Z161,Z3690,(R Z7382 u104 104),Z161⟩,⟨Z1248,(R (R Z5079 u22 22) u86 86),Z1248,Z1248⟩,⟨(R (R Z1974 u70 70) u104 104),Z6110,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u127 Z2850 127),(R Z6868 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4078 u76 76) u96 96),Z7639,(R u65 Z452 65)⟩,⟨Z1339,(R Z5239 u84 84),Z1339,Z1339⟩,⟨Z2189,Z6330,Z2189,Z2189⟩,⟨(R u124 (R u116 Z3112 116) 124),(R (R Z7016 u70 70) u104 104),(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩⟩,⟨⟨Z704,(R Z4522 u96 96),(R Z7749 u104 104),Z704⟩,⟨Z1512,(R (R Z5387 u22 22) u86 86),Z1512,Z1512⟩,⟨Z2382,Z6616,Z2382,Z2382⟩,⟨(R u127 Z3253 127),Z7123,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3538,Z7270,(R u65 Z31 65)⟩,⟨(R Z966 u84 84),(R (R (R Z4944 u22 22) u76 76) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 Z1864 116),(R Z5956 u70 70),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2700,Z6806,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z199 1),Z3760,(R Z7437 u104 104),(R u1 Z199 1)⟩,⟨Z1285,Z5115,Z1285,Z1285⟩,⟨Z2036,Z6165,Z2036,Z2036⟩,⟨(R u49 Z2914 49),(R (R Z6894 u70 70) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4180,Z7662,(R (R Z511 u76 76) u106 106)⟩,⟨Z1389,(R Z5291 u84 84),Z1389,Z1389⟩,⟨Z2241,Z6444,Z2241,Z2241⟩,⟨(R u127 Z3162 127),Z7043,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4698,(R Z7781 u104 104),(R u79 Z742 79)⟩,⟨Z1553,Z5442,Z1553,Z1553⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6684,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7150,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,Z7297,(R u65 Z65 65)⟩,⟨(R Z1048 u22 22),(R Z4996 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1918,Z6024,Z1918,Z1918⟩,⟨Z2753,Z6828,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z308 15),Z3826,Z7577,(R u15 Z308 15)⟩,⟨Z1301,Z5156,Z1301,Z1301⟩,⟨Z2096,(R Z6208 u104 104),Z2096,Z2096⟩,⟨(R u42 Z2971 42),(R Z6927 u70 70),(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨Z581,(R Z4244 u84 84),Z7687,Z581⟩,⟨(R Z1420 u60 60),(R (R Z5337 u22 22) u86 86),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨(R Z2318 u47 47),Z6496,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3203,Z7067,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z759 15),(R Z4775 u84 84),(R Z7823 u104 104),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5548,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2531 113),(R Z6727 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3359,Z7175,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3645,(R Z7346 u104 104),(R u65 Z118 65)⟩,⟨(R u88 Z1161 88),(R Z5030 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1935,(R Z6072 u70 70),Z1935,Z1935⟩,⟨(R Z2805 u86 86),Z6846,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3881,(R Z7612 u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1323,(R (R (R Z5199 u22 22) u84 84) u86 86),Z1323,Z1323⟩,⟨(R u42 Z2144 42),(R Z6266 u104 104),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6984 u70 70),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4284 u22 22) u86 86),(R Z7716 u104 104),(R u79 Z647 79)⟩,⟨Z1490,(R (R (R Z5363 u22 22) u86 86) u96 96),Z1490,Z1490⟩,⟨Z2347,Z6552,Z2347,Z2347⟩,⟨Z3224,Z7106,Z3224,Z3224⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4865,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1787,Z5679,Z1787,Z1787⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6746,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3420,Z7216,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,Z7247,(R u65 Z19 65)⟩,⟨Z926,(R (R (R Z4926 u76 76) u84 84) u96 96),Z926,Z926⟩,⟨Z1833,Z5763,Z1833,Z1833⟩,⟨(R u113 Z2633 113),Z6774,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z165,Z3710,Z7391,Z165⟩,⟨Z1260,(R (R Z5085 u22 22) u86 86),Z1260,Z1260⟩,⟨Z1978,Z6130,Z1978,Z1978⟩,⟨Z2873,Z6874,Z2873,Z2873⟩⟩,⟨⟨Z471,(R Z4092 u76 76),Z7644,Z471⟩,⟨Z1355,(R (R Z5259 u84 84) u96 96),Z1355,Z1355⟩,⟨(R Z2212 u47 47),Z6348,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 Z3116 124),(R (R Z7021 u70 70) u104 104),(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨Z713,(R Z4544 u96 96),Z7754,Z713⟩,⟨(R Z1521 u22 22),(R (R Z5396 u22 22) u86 86),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6636 u104 104),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3257 127),Z7128,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3557,(R Z7274 u104 104),(R u1 Z36 1)⟩,⟨Z973,(R (R (R Z4951 u22 22) u76 76) u86 86),Z973,Z973⟩,⟨Z1874,Z5966,Z1874,Z1874⟩,⟨(R u49 Z2718 49),Z6813,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3764,(R Z7469 u104 104),(R u1 Z213 1)⟩,⟨Z1289,Z5129,Z1289,Z1289⟩,⟨Z2040,Z6172,Z2040,Z2040⟩,⟨(R u49 Z2932 49),(R Z6901 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z4192 u22 22) u84 84) u86 86),(R Z7668 u104 104),(R u15 Z525 15)⟩,⟨Z1394,(R (R Z5315 u22 22) u86 86),Z1394,Z1394⟩,⟨(R u48 Z2247 48),Z6454,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3166 127),Z7048,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4733 u76 76),(R Z7799 u104 104),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5509,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2512 49),Z6700,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3317,(R Z7154 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3617,Z7321,(R Z87 u70 70)⟩,⟨(R Z1071 u86 86),(R (R Z5003 u76 76) u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1923,(R Z6034 u70 70),Z1923,Z1923⟩,⟨(R Z2777 u22 22),(R Z6832 u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u79 Z331 79),Z3832,Z7587,(R u79 Z331 79)⟩,⟨Z1305,Z5162,Z1305,Z1305⟩,⟨(R Z2130 u106 106),Z6220,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u124 Z2995 124),(R Z6970 u70 70),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨Z587,(R (R Z4258 u22 22) u86 86),Z7691,Z587⟩,⟨Z1452,(R (R Z5342 u22 22) u86 86),Z1452,Z1452⟩,⟨Z2328,Z6514,Z2328,Z2328⟩,⟨Z3211,Z7074,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4789 u22 22) u86 86),(R Z7829 u104 104),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5558,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2535 113),Z6732,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3376,Z7180,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3656,Z7354,(R u65 Z129 65)⟩,⟨(R u88 Z1218 88),(R Z5048 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1939,(R Z6080 u70 70),Z1939,Z1939⟩,⟨(R u63 Z2814 63),Z6852,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z3984 u84 84),Z7622,(R u1 Z420 1)⟩,⟨Z1327,(R (R (R Z5205 u22 22) u84 84) u86 86),Z1327,Z1327⟩,⟨(R u42 Z2148 42),Z6276,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u127 Z3062 127),(R Z6993 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4302 u22 22) u86 86),Z7723,(R u79 Z658 79)⟩,⟨Z1494,(R (R (R Z5368 u22 22) u86 86) u96 96),Z1494,Z1494⟩,⟨(R u48 Z2351 48),Z6566,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3228,Z7110,Z3228,Z3228⟩⟩,⟨⟨Z879,Z4873,Z879,Z879⟩,⟨Z1799,(R Z5714 u96 96),Z1799,Z1799⟩,⟨(R u113 Z2572 113),Z6752,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3436,Z7222,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3510,Z7251,(R u65 Z23 65)⟩,⟨Z937,(R (R Z4931 u76 76) u84 84),Z937,Z937⟩,⟨(R u116 Z1847 116),Z5787,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u124 (R u116 Z2678 116) 124),Z6781,(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3722,Z7422,(R (R Z188 u76 76) u84 84)⟩,⟨Z1265,Z5093,Z1265,Z1265⟩,⟨(R Z2024 u104 104),(R Z6141 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2884 u24 24) u52 52),Z6883,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨Z480,(R Z4112 u76 76),Z7648,Z480⟩,⟨Z1370,(R Z5268 u84 84),Z1370,Z1370⟩,⟨Z2224,Z6412,Z2224,Z2224⟩,⟨(R u63 Z3127 63),(R Z7032 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z721 u70 70),Z4568,Z7761,(R Z721 u70 70)⟩,⟨Z1536,(R (R Z5409 u22 22) u86 86),Z1536,Z1536⟩,⟨(R (R Z2400 u106 106) u112 112),Z6654,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3261 127),Z7132,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3577,Z7282,(R u1 Z40 1)⟩,⟨(R (R Z995 u24 24) u52 52),(R Z4973 u76 76),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z1897,Z5986,Z1897,Z1897⟩,⟨(R u113 Z2732 113),Z6819,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3773,Z7482,(R u65 Z239 65)⟩,⟨Z1293,(R Z5139 u96 96),Z1293,Z1293⟩,⟨(R u48 Z2045 48),Z6188,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2947 113),(R Z6909 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4210 u84 84) u96 96),Z7673,(R u79 Z555 79)⟩,⟨Z1400,(R (R Z5327 u22 22) u86 86),Z1400,Z1400⟩,⟨(R u48 (R u42 Z2255 42) 48),(R Z6466 u104 104),(R u48 (R u42 Z2255 42) 48),(R u48 (R u42 Z2255 42) 48)⟩,⟨Z3188,Z7056,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z750 79),(R Z4742 u76 76),Z7810,(R u79 Z750 79)⟩,⟨(R Z1627 u24 24),Z5531,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2519 49),(R Z6714 u70 70),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3324,Z7159,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,Z7333,(R u1 Z91 1)⟩,⟨Z1129,(R (R Z5011 u76 76) u96 96),Z1129,Z1129⟩,⟨Z1927,(R Z6050 u70 70),Z1927,Z1927⟩,⟨Z2787,Z6837,Z2787,Z2787⟩⟩,⟨⟨(R u79 Z343 79),Z3848,Z7593,(R u79 Z343 79)⟩,⟨Z1315,Z5186,Z1315,Z1315⟩,⟨Z2135,Z6234,Z2135,Z2135⟩,⟨(R u124 Z3006 124),(R Z6974 u70 70),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨Z591,(R (R Z4266 u22 22) u86 86),Z7696,Z591⟩,⟨Z1470,(R (R Z5349 u22 22) u86 86),Z1470,Z1470⟩,⟨Z2338,Z6536,Z2338,Z2338⟩,⟨Z3216,Z7096,Z3216,Z3216⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4816,Z7839,(R u48 (R u15 Z767 15) 48)⟩,⟨Z1751,(R Z5599 u96 96),Z1751,Z1751⟩,⟨(R u113 Z2540 113),Z6737,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3395,Z7187,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z146,Z3668,Z7358,Z146⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5061 u84 84),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z1943,(R Z6088 u70 70),Z1943,Z1943⟩,⟨(R u63 Z2826 63),Z6858,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4010,Z7629,(R u65 Z434 65)⟩,⟨Z1331,(R Z5225 u84 84),Z1331,Z1331⟩,⟨(R u42 Z2152 42),Z6290,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u124 Z3101 124),(R Z6999 u70 70),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z671,Z4410,Z7739,Z671⟩,⟨Z1499,(R (R Z5374 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u48 (R u42 Z2359 42) 48),Z6582,(R u48 (R u42 Z2359 42) 48),(R u48 (R u42 Z2359 42) 48)⟩,⟨(R u63 Z3238 63),Z7114,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z888,Z4880,Z888,Z888⟩,⟨Z1814,(R Z5724 u96 96),Z1814,Z1814⟩,⟨(R u113 Z2576 113),(R Z6757 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3456,Z7229,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3467,Z7234,(R u1 Z5 1)⟩,⟨(R Z914 u84 84),(R Z4912 u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1820,(R Z5751 u96 96),Z1820,Z1820⟩,⟨(R u49 Z2609 49),Z6763,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z158,Z3684,(R Z7378 u104 104),Z158⟩,⟨Z1241,(R (R Z5076 u22 22) u86 86),Z1241,Z1241⟩,⟨Z1967,Z6104,Z1967,Z1967⟩,⟨(R u127 Z2846 127),(R Z6864 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4056 u76 76) u84 84),(R Z7636 u104 104),(R u65 Z447 65)⟩,⟨Z1336,(R (R Z5236 u84 84) u96 96),Z1336,Z1336⟩,⟨(R u42 Z2158 42),Z6312,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u124 Z3109 124),(R Z7012 u70 70),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨Z694,(R Z4470 u96 96),Z7746,Z694⟩,⟨Z1506,(R (R Z5382 u22 22) u86 86),Z1506,Z1506⟩,⟨(R u48 Z2364 48),Z6608,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3250 127),Z7120,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3522,(R Z7258 u104 104),(R u65 Z28 65)⟩,⟨Z961,(R (R (R (R Z4941 u22 22) u76 76) u86 86) u96 96),Z961,Z961⟩,⟨(R u116 Z1858 116),Z5836,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u124 (R u116 Z2687 116) 124),Z6788,(R u124 (R u116 Z2687 116) 124),(R u124 (R u116 Z2687 116) 124)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3756,Z7429,(R (R Z193 u76 76) u84 84)⟩,⟨Z1277,Z5106,Z1277,Z1277⟩,⟨(R u48 Z2032 48),Z6152,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u116 (R u88 Z2898 88) 116),(R Z6890 u70 70),(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4158,Z7658,(R (R Z508 u76 76) u106 106)⟩,⟨Z1382,(R Z5286 u84 84),Z1382,Z1382⟩,⟨Z2237,Z6430,Z2237,Z2237⟩,⟨(R u127 Z3152 127),Z7040,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4612,(R Z7777 u104 104),(R u15 Z731 15)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5430,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u48 (R Z2475 u47 47) 48),Z6674,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨(R u63 Z3268 63),Z7144,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,Z7292,(R u1 Z45 1)⟩,⟨(R Z1044 u22 22),(R Z4981 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1906,Z6010,Z1906,Z1906⟩,⟨(R u113 Z2744 113),Z6824,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3816,Z7573,(R Z272 u22 22)⟩,⟨Z1298,Z5149,Z1298,Z1298⟩,⟨Z2053,Z6200,Z2053,Z2053⟩,⟨(R u113 Z2958 113),(R Z6920 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z577,(R Z4232 u84 84),Z7681,Z577⟩,⟨Z1411,(R (R Z5332 u22 22) u86 86),Z1411,Z1411⟩,⟨Z2295,Z6488,Z2295,Z2295⟩,⟨Z3197,Z7063,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4768 u22 22) u84 84) u86 86),(R Z7819 u104 104),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5541 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2528 113),(R Z6722 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3353,Z7169,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,Z7342,(R u65 Z115 65)⟩,⟨(R u88 Z1156 88),(R Z5021 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1932,(R Z6064 u70 70),Z1932,Z1932⟩,⟨(R Z2802 u86 86),Z6842,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R Z378 u24 24),Z3874,(R Z7605 u104 104),(R Z378 u24 24)⟩,⟨Z1320,(R (R (R Z5196 u22 22) u84 84) u86 86),Z1320,Z1320⟩,⟨(R u42 Z2141 42),Z6256,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6981 u70 70),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4278 u22 22) u86 86),Z7710,(R u15 Z634 15)⟩,⟨Z1481,(R (R Z5355 u22 22) u86 86),Z1481,Z1481⟩,⟨Z2343,Z6546,Z2343,Z2343⟩,⟨Z3221,Z7101,Z3221,Z3221⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4860,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1763 u106 106),(R Z5660 u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2549 49),Z6742,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3415,Z7197,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3493,(R Z7241 u104 104),(R u1 Z11 1)⟩,⟨Z923,(R (R (R (R Z4921 u22 22) u76 76) u84 84) u86 86),Z923,Z923⟩,⟨Z1827,Z5758,Z1827,Z1827⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6770,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨Z162,Z3691,Z7387,Z162⟩,⟨Z1256,(R (R Z5080 u22 22) u86 86),Z1256,Z1256⟩,⟨(R Z1975 u70 70),Z6120,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u127 Z2852 127),Z6869,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z455,(R (R Z4080 u76 76) u96 96),Z7641,Z455⟩,⟨Z1340,(R Z5244 u84 84),Z1340,Z1340⟩,⟨Z2191,Z6336,Z2191,Z2191⟩,⟨(R u124 Z3113 124),(R (R Z7017 u70 70) u104 104),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨Z707,(R Z4524 u96 96),(R Z7750 u104 104),Z707⟩,⟨Z1513,(R (R Z5389 u22 22) u86 86),Z1513,Z1513⟩,⟨Z2383,Z6628,Z2383,Z2383⟩,⟨(R u127 Z3254 127),Z7124,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3539,Z7271,(R u65 Z32 65)⟩,⟨(R Z967 u84 84),(R (R (R Z4946 u22 22) u76 76) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1866 u104 104),Z5960,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2706 49),Z6807,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3761,(R Z7446 u104 104),(R u1 Z200 1)⟩,⟨Z1286,Z5118,Z1286,Z1286⟩,⟨Z2037,Z6166,Z2037,Z2037⟩,⟨(R u49 Z2920 49),(R Z6896 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z512,Z4186,Z7665,Z512⟩,⟨Z1390,(R Z5298 u84 84),Z1390,Z1390⟩,⟨Z2242,Z6446,Z2242,Z2242⟩,⟨(R u127 Z3163 127),Z7044,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4700,Z7787,(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5443 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u48 (R Z2479 u47 47) 48),Z6686,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7151,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,(R Z7300 u104 104),(R u65 Z69 65)⟩,⟨Z1063,(R Z4999 u76 76),Z1063,Z1063⟩,⟨Z1919,Z6028,Z1919,Z1919⟩,⟨Z2767,Z6829,Z2767,Z2767⟩⟩,⟨⟨(R u15 Z309 15),Z3829,Z7578,(R u15 Z309 15)⟩,⟨Z1302,Z5157,Z1302,Z1302⟩,⟨Z2109,Z6212,Z2109,Z2109⟩,⟨(R u42 Z2984 42),(R Z6931 u70 70),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨Z582,(R Z4252 u84 84),Z7688,Z582⟩,⟨(R u124 Z1424 124),(R (R Z5339 u22 22) u86 86),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2319 u47 47),Z6500,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3208,Z7070,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z760 15),(R Z4776 u84 84),(R Z7825 u104 104),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5551,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2532 113),(R Z6729 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3372,Z7176,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,Z7348,(R u65 Z126 65)⟩,⟨(R u88 Z1162 88),(R Z5033 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1936,(R (R Z6073 u70 70) u104 104),Z1936,Z1936⟩,⟨Z2806,Z6847,Z2806,Z2806⟩⟩,⟨⟨Z406,Z3882,(R Z7613 u104 104),Z406⟩,⟨Z1324,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1324,Z1324⟩,⟨(R u42 Z2145 42),Z6270,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3056 127),(R (R Z6985 u70 70) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4290 u22 22) u86 86),(R Z7717 u104 104),(R u79 Z648 79)⟩,⟨Z1491,(R (R (R Z5364 u22 22) u86 86) u96 96),Z1491,Z1491⟩,⟨Z2348,Z6556,Z2348,Z2348⟩,⟨Z3225,Z7107,Z3225,Z3225⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4867,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1788,Z5706,Z1788,Z1788⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6747,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3432,Z7217,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,Z7248,(R u65 Z20 65)⟩,⟨Z934,(R (R Z4927 u76 76) u84 84),Z934,Z934⟩,⟨Z1836,Z5765,Z1836,Z1836⟩,⟨(R u113 Z2634 113),Z6775,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z167,Z3716,Z7394,Z167⟩,⟨Z1261,(R (R Z5087 u22 22) u86 86),Z1261,Z1261⟩,⟨(R Z2001 u47 47),Z6132,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R (R Z2881 u24 24) u52 52),Z6876,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4098 u76 76),(R Z7645 u104 104),(R u42 Z472 42)⟩,⟨Z1356,(R (R Z5260 u84 84) u96 96),Z1356,Z1356⟩,⟨(R Z2214 u47 47),Z6404,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u124 (R u116 Z3117 116) 124),(R Z7027 u70 70),(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩⟩,⟨⟨Z716,(R Z4550 u96 96),Z7755,Z716⟩,⟨(R Z1525 u22 22),(R (R Z5403 u22 22) u86 86),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6640 u104 104),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3258 127),Z7129,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3559,(R Z7276 u104 104),(R u1 Z37 1)⟩,⟨Z978,(R (R Z4968 u76 76) u96 96),Z978,Z978⟩,⟨Z1893,Z5968,Z1893,Z1893⟩,⟨(R u49 Z2719 49),Z6814,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,(R Z7470 u104 104),(R u65 Z232 65)⟩,⟨Z1290,Z5135,Z1290,Z1290⟩,⟨(R u48 Z2041 48),Z6174,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2940 113),(R Z6905 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4196 u84 84),(R Z7669 u104 104),(R u15 Z531 15)⟩,⟨Z1396,(R (R (R Z5316 u22 22) u86 86) u96 96),Z1396,Z1396⟩,⟨(R u48 Z2249 48),Z6456,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3175,Z7049,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4734 u76 76) u84 84),(R Z7801 u104 104),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5510 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2514 49),Z6710,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,(R Z7156 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3618,Z7322,Z88⟩,⟨(R Z1072 u86 86),(R (R Z5004 u76 76) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1924,(R Z6036 u70 70),Z1924,Z1924⟩,⟨(R Z2778 u22 22),Z6833,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u79 Z334 79),Z3842,Z7589,(R u79 Z334 79)⟩,⟨Z1306,Z5164,Z1306,Z1306⟩,⟨(R Z2131 u106 106),Z6226,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2998,(R Z6971 u70 70),Z2998,Z2998⟩⟩,⟨⟨Z588,(R (R Z4259 u22 22) u86 86),Z7692,Z588⟩,⟨Z1455,(R (R Z5343 u22 22) u86 86),Z1455,Z1455⟩,⟨Z2329,Z6516,Z2329,Z2329⟩,⟨Z3212,(R Z7075 u104 104),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4790 u22 22) u86 86),(R Z7832 u104 104),(R u15 Z764 15)⟩,⟨Z1712,Z5563,Z1712,Z1712⟩,⟨(R u113 Z2536 113),Z6733,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3378,(R Z7181 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3661,(R Z7355 u104 104),(R u65 Z130 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5050 u76 76),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z1940,(R Z6082 u70 70),Z1940,Z1940⟩,⟨(R u63 Z2815 63),Z6854,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z3986 u22 22) u86 86),Z7623,(R u1 Z423 1)⟩,⟨Z1328,(R (R (R Z5207 u22 22) u84 84) u86 86),Z1328,Z1328⟩,⟨(R u42 Z2149 42),Z6278,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u127 Z3063 127),(R (R Z6994 u70 70) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4310 u22 22) u86 86),Z7726,(R u79 Z659 79)⟩,⟨Z1495,(R (R (R Z5370 u22 22) u86 86) u96 96),Z1495,Z1495⟩,⟨(R u48 Z2352 48),Z6568,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3229,(R Z7111 u104 104),Z3229,Z3229⟩⟩,⟨⟨(R Z885 u22 22),Z4875,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1809,(R Z5716 u96 96),Z1809,Z1809⟩,⟨(R u113 Z2573 113),Z6753,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3437,Z7226,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3512,Z7252,(R u65 Z24 65)⟩,⟨Z939,(R (R Z4934 u76 76) u84 84),Z939,Z939⟩,⟨Z1848,Z5793,Z1848,Z1848⟩,⟨(R u116 Z2679 116),Z6782,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R Z189 u76 76),Z3733,Z7423,(R Z189 u76 76)⟩,⟨Z1267,Z5102,Z1267,Z1267⟩,⟨(R Z2025 u104 104),(R Z6142 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z6884 u70 70),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨Z491,(R (R Z4126 u22 22) u86 86),Z7650,Z491⟩,⟨Z1371,(R Z5269 u84 84),Z1371,Z1371⟩,⟨Z2229,Z6416,Z2229,Z2229⟩,⟨(R u63 Z3128 63),(R Z7033 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z722 u70 70),Z4578,Z7762,(R Z722 u70 70)⟩,⟨Z1545,(R (R Z5411 u22 22) u86 86),Z1545,Z1545⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6656,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),Z7133,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3578,Z7283,(R u1 Z41 1)⟩,⟨(R (R Z996 u24 24) u52 52),(R Z4974 u76 76),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨Z1899,Z5992,Z1899,Z1899⟩,⟨(R u113 Z2733 113),Z6820,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3774,Z7485,(R Z244 u70 70)⟩,⟨Z1294,(R Z5140 u96 96),Z1294,Z1294⟩,⟨(R u48 Z2047 48),Z6190,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2952 113),(R (R Z6910 u70 70) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4216 u84 84),Z7674,(R u79 Z556 79)⟩,⟨Z1402,(R (R Z5328 u22 22) u86 86),Z1402,Z1402⟩,⟨(R u42 Z2257 42),(R Z6468 u104 104),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3190,Z7057,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z751 79),(R Z4743 u76 76),Z7811,(R u79 Z751 79)⟩,⟨(R Z1628 u24 24),(R Z5532 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2524 49),(R Z6715 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3325,Z7162,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,(R Z7336 u104 104),(R u1 Z92 1)⟩,⟨Z1141,(R Z5012 u76 76),Z1141,Z1141⟩,⟨Z1928,(R Z6054 u70 70),Z1928,Z1928⟩,⟨Z2793,Z6838,Z2793,Z2793⟩⟩,⟨⟨(R u79 Z344 79),Z3854,Z7595,(R u79 Z344 79)⟩,⟨Z1316,Z5191,Z1316,Z1316⟩,⟨(R u42 Z2137 42),Z6242,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z3009,(R (R Z6975 u70 70) u104 104),Z3009,Z3009⟩⟩,⟨⟨Z618,(R (R (R Z4270 u22 22) u86 86) u96 96),Z7697,Z618⟩,⟨Z1471,(R (R Z5351 u22 22) u86 86),Z1471,Z1471⟩,⟨Z2339,Z6538,Z2339,Z2339⟩,⟨Z3217,Z7097,Z3217,Z3217⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4817,Z7845,(R u48 (R u15 Z768 15) 48)⟩,⟨(R Z1759 u106 106),Z5640,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2541,Z6738,Z2541,Z2541⟩,⟨Z3397,Z7190,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z149,Z3670,Z7360,Z149⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5064 u84 84),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z1944,(R Z6094 u70 70),Z1944,Z1944⟩,⟨(R u127 Z2834 127),Z6859,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4012,Z7632,(R u65 Z437 65)⟩,⟨Z1332,(R Z5227 u84 84),Z1332,Z1332⟩,⟨(R u42 Z2153 42),Z6292,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u124 (R u116 Z3105 116) 124),(R Z7000 u70 70),(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨Z688,Z4412,Z7740,Z688⟩,⟨Z1500,(R (R Z5376 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u48 (R u42 Z2360 42) 48),Z6584,(R u48 (R u42 Z2360 42) 48),(R u48 (R u42 Z2360 42) 48)⟩,⟨(R u63 Z3241 63),Z7116,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z889 u22 22),(R (R (R Z4905 u22 22) u76 76) u86 86),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1815,(R Z5727 u96 96),Z1815,Z1815⟩,⟨(R u113 Z2577 113),Z6758,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3458,Z7230,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3488,Z7236,(R u1 Z6 1)⟩,⟨(R Z915 u86 86),(R Z4916 u76 76),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1822,Z5753,Z1822,Z1822⟩,⟨(R u49 Z2610 49),Z6764,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z159,Z3686,(R Z7379 u104 104),Z159⟩,⟨Z1242,(R (R (R Z5077 u22 22) u86 86) u96 96),Z1242,Z1242⟩,⟨(R (R Z1972 u70 70) u104 104),Z6106,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u127 Z2847 127),(R Z6865 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4058 u22 22) u76 76) u86 86),Z7637,(R u65 Z449 65)⟩,⟨Z1337,(R Z5237 u84 84),Z1337,Z1337⟩,⟨(R u42 Z2159 42),(R Z6322 u104 104),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u124 Z3110 124),(R Z7014 u70 70),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨Z695,Z4510,Z7747,Z695⟩,⟨Z1507,(R (R Z5384 u22 22) u86 86),Z1507,Z1507⟩,⟨(R u42 Z2366 42),Z6610,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u127 Z3251 127),(R Z7121 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3524,Z7260,(R u65 Z29 65)⟩,⟨(R Z964 u84 84),(R (R (R Z4942 u22 22) u76 76) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1859,Z5938,Z1859,Z1859⟩,⟨(R u124 (R u116 Z2690 116) 124),Z6789,(R u124 (R u116 Z2690 116) 124),(R u124 (R u116 Z2690 116) 124)⟩⟩,⟨⟨Z194,Z3758,Z7432,Z194⟩,⟨Z1282,Z5112,Z1282,Z1282⟩,⟨Z2034,Z6156,Z2034,Z2034⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z6891 u70 70),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4170,Z7659,(R (R Z509 u76 76) u106 106)⟩,⟨Z1387,(R Z5287 u84 84),Z1387,Z1387⟩,⟨Z2238,Z6432,Z2238,Z2238⟩,⟨(R u127 Z3153 127),Z7041,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4638,(R Z7778 u104 104),(R u15 Z735 15)⟩,⟨(R Z1551 u86 86),Z5431,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u48 (R Z2476 u47 47) 48),Z6676,(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7145 u104 104),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,Z7295,(R u65 Z63 65)⟩,⟨(R Z1045 u22 22),(R Z4990 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1907,Z6012,Z1907,Z1907⟩,⟨(R u113 Z2745 113),Z6825,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3817,Z7574,(R Z273 u22 22)⟩,⟨Z1299,Z5152,Z1299,Z1299⟩,⟨Z2083,Z6204,Z2083,Z2083⟩,⟨Z2961,(R Z6921 u70 70),Z2961,Z2961⟩⟩,⟨⟨Z579,(R Z4236 u84 84),Z7683,Z579⟩,⟨(R Z1416 u60 60),(R (R Z5334 u22 22) u86 86),(R Z1416 u60 60),(R Z1416 u60 60)⟩,⟨Z2300,Z6492,Z2300,Z2300⟩,⟨Z3200,Z7064,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z757 79),(R Z4770 u84 84),(R Z7821 u104 104),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5542,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2529 113),(R (R Z6724 u70 70) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3355,Z7172,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,Z7343,(R u65 Z116 65)⟩,⟨(R u88 Z1158 88),(R Z5023 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1933,(R Z6066 u70 70),Z1933,Z1933⟩,⟨(R Z2803 u86 86),Z6843,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u88 Z385 88),Z3875,Z7607,(R u88 Z385 88)⟩,⟨Z1321,(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),Z1321,Z1321⟩,⟨(R u42 Z2142 42),Z6258,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6982 u70 70),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4279 u22 22) u86 86),(R Z7713 u104 104),(R u79 Z645 79)⟩,⟨Z1482,(R (R Z5360 u22 22) u86 86),Z1482,Z1482⟩,⟨Z2344,Z6548,Z2344,Z2344⟩,⟨Z3222,Z7102,Z3222,Z3222⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4862,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1765,(R Z5662 u96 96),Z1765,Z1765⟩,⟨(R u49 Z2550 49),Z6743,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3417,Z7201,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3495,Z7243,(R u1 Z12 1)⟩,⟨Z924,(R (R Z4923 u76 76) u84 84),Z924,Z924⟩,⟨Z1829,Z5760,Z1829,Z1829⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6772 u104 104),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨Z163,Z3697,Z7388,Z163⟩,⟨Z1257,(R (R Z5082 u22 22) u86 86),Z1257,Z1257⟩,⟨(R (R Z1976 u70 70) u104 104),Z6124,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2855,Z6870,Z2855,Z2855⟩⟩,⟨⟨Z459,(R Z4084 u76 76),Z7642,Z459⟩,⟨Z1341,(R Z5250 u84 84),Z1341,Z1341⟩,⟨(R Z2210 u47 47),Z6342,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 (R u116 Z3114 116) 124),(R (R Z7018 u70 70) u104 104),(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩⟩,⟨⟨Z709,(R Z4534 u96 96),(R Z7752 u104 104),Z709⟩,⟨Z1516,(R (R Z5392 u22 22) u86 86),Z1516,Z1516⟩,⟨Z2384,(R Z6632 u104 104),Z2384,Z2384⟩,⟨(R u127 Z3255 127),Z7126,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3540,(R Z7272 u104 104),(R u65 Z34 65)⟩,⟨Z969,(R (R (R Z4947 u22 22) u76 76) u86 86),Z969,Z969⟩,⟨Z1871,Z5962,Z1871,Z1871⟩,⟨(R u49 Z2707 49),Z6808,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3762,Z7448,(R u1 Z201 1)⟩,⟨Z1287,(R Z5127 u96 96),Z1287,Z1287⟩,⟨(R u48 Z2038 48),Z6168,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u49 Z2921 49),(R Z6899 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4190 u22 22) u84 84) u86 86),Z7666,(R u15 Z518 15)⟩,⟨Z1392,(R (R Z5313 u22 22) u86 86),Z1392,Z1392⟩,⟨(R u48 (R u42 Z2243 42) 48),Z6448,(R u48 (R u42 Z2243 42) 48),(R u48 (R u42 Z2243 42) 48)⟩,⟨(R u127 Z3164 127),(R Z7046 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4726,Z7789,(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5458 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2509 49),Z6688,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3292 127),(R Z7152 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,Z7302,(R u65 Z70 65)⟩,⟨Z1065,(R Z5001 u76 76),Z1065,Z1065⟩,⟨Z1920,(R Z6030 u70 70),Z1920,Z1920⟩,⟨(R Z2775 u22 22),Z6830,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u15 Z320 15),Z3830,(R Z7581 u104 104),(R u15 Z320 15)⟩,⟨Z1303,Z5159,Z1303,Z1303⟩,⟨Z2121,Z6214,Z2121,Z2121⟩,⟨(R Z2987 u60 60),(R Z6961 u70 70),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨Z585,(R (R Z4254 u22 22) u86 86),Z7689,Z585⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5340 u22 22) u86 86),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2326,(R Z6506 u104 104),Z2326,Z2326⟩,⟨Z3209,Z7071,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z761 15),(R Z4781 u84 84),(R Z7826 u104 104),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5553,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2533 113),(R Z6730 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3373,Z7177,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,Z7349,(R u65 Z127 65)⟩,⟨Z1171,(R Z5044 u76 76),Z1171,Z1171⟩,⟨Z1937,(R (R Z6076 u70 70) u104 104),Z1937,Z1937⟩,⟨(R u63 Z2808 63),(R Z6849 u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3885,(R Z7614 u104 104),(R u1 Z414 1)⟩,⟨Z1325,(R (R (R Z5202 u22 22) u84 84) u86 86),Z1325,Z1325⟩,⟨(R u42 Z2146 42),Z6272,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3057 127),(R Z6987 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4292 u22 22) u86 86),Z7718,(R u79 Z656 79)⟩,⟨Z1492,(R (R (R Z5365 u22 22) u86 86) u96 96),Z1492,Z1492⟩,⟨(R u48 (R u42 Z2349 42) 48),Z6562,(R u48 (R u42 Z2349 42) 48),(R u48 (R u42 Z2349 42) 48)⟩,⟨Z3226,Z7108,Z3226,Z3226⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4868,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1789,(R Z5708 u96 96),Z1789,Z1789⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6749,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3433,Z7218,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,Z7249,(R u65 Z21 65)⟩,⟨Z935,(R (R Z4928 u76 76) u84 84),Z935,Z935⟩,⟨(R Z1843 u52 52),Z5767,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2635 113),Z6777,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z174,Z3718,Z7397,Z174⟩,⟨Z1262,Z5088,Z1262,Z1262⟩,⟨(R Z2002 u47 47),Z6136,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R (R Z2882 u24 24) u52 52),Z6877,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4100 u76 76),Z7646,(R u42 Z475 42)⟩,⟨Z1366,(R (R Z5262 u84 84) u96 96),Z1366,Z1366⟩,⟨Z2217,Z6408,Z2217,Z2217⟩,⟨(R u124 Z3120 124),(R Z7029 u70 70),(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R Z718 u70 70),Z4558,Z7758,(R Z718 u70 70)⟩,⟨Z1532,(R (R Z5405 u22 22) u86 86),Z1532,Z1532⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6650 u104 104),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3259 127),(R Z7130 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3560,(R Z7277 u104 104),(R u1 Z38 1)⟩,⟨Z984,(R Z4969 u76 76),Z984,Z984⟩,⟨Z1894,Z5982,Z1894,Z1894⟩,⟨(R u113 Z2727 113),Z6817,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3767,(R Z7472 u104 104),(R u65 Z237 65)⟩,⟨Z1291,Z5137,Z1291,Z1291⟩,⟨Z2042,Z6184,Z2042,Z2042⟩,⟨(R u113 Z2943 113),(R Z6906 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4202 u84 84),(R Z7671 u104 104),(R u79 Z550 79)⟩,⟨Z1397,(R (R Z5317 u22 22) u86 86),Z1397,Z1397⟩,⟨Z2251,Z6460,Z2251,Z2251⟩,⟨Z3177,Z7052,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4735 u22 22) u76 76) u86 86),(R Z7802 u104 104),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5520,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2515 49),Z6712,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3320,(R Z7157 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,Z7331,(R u1 Z89 1)⟩,⟨(R Z1074 u86 86),(R (R Z5006 u76 76) u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1925,(R Z6038 u70 70),Z1925,Z1925⟩,⟨(R Z2779 u22 22),Z6834,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u79 Z335 79),Z3845,(R Z7590 u104 104),(R u79 Z335 79)⟩,⟨Z1307,Z5167,Z1307,Z1307⟩,⟨(R Z2133 u106 106),Z6230,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z3002 124),(R Z6972 u70 70),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z589,(R (R Z4262 u22 22) u86 86),Z7693,Z589⟩,⟨Z1464,(R (R Z5344 u22 22) u86 86),Z1464,Z1464⟩,⟨Z2330,Z6526,Z2330,Z2330⟩,⟨Z3213,Z7081,Z3213,Z3213⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R (R Z4791 u22 22) u86 86),Z7833,(R u48 (R u15 Z765 15) 48)⟩,⟨(R u42 Z1723 42),Z5576,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2537 113),Z6735,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3380,Z7183,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z139,Z3663,Z7356,Z139⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R (R Z5057 u22 22) u84 84) u86 86),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z1941,(R Z6084 u70 70),Z1941,Z1941⟩,⟨(R u63 Z2820 63),Z6855,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z3987 u22 22) u86 86),Z7625,(R u1 Z426 1)⟩,⟨Z1329,(R Z5222 u84 84),Z1329,Z1329⟩,⟨(R u42 Z2150 42),Z6280,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u124 (R u116 Z3099 116) 124),(R Z6996 u70 70),(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩⟩,⟨⟨(R u79 Z660 79),Z4332,(R Z7734 u104 104),(R u79 Z660 79)⟩,⟨Z1496,(R (R (R Z5372 u22 22) u86 86) u96 96),Z1496,Z1496⟩,⟨(R u42 Z2355 42),(R Z6576 u104 104),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3234 63),Z7112,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z886 u22 22),Z4877,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1812,(R Z5717 u96 96),Z1812,Z1812⟩,⟨(R u113 Z2574 113),Z6754,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3452,Z7227,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,Z7253,(R u65 Z25 65)⟩,⟨Z940,(R (R (R Z4938 u22 22) u76 76) u86 86),Z940,Z940⟩,⟨(R u116 Z1852 116),Z5808,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u124 (R u116 Z2681 116) 124),Z6783,(R u124 (R u116 Z2681 116) 124),(R u124 (R u116 Z2681 116) 124)⟩⟩,⟨⟨(R Z190 u84 84),Z3735,Z7424,(R Z190 u84 84)⟩,⟨Z1268,Z5103,Z1268,Z1268⟩,⟨(R Z2027 u104 104),(R Z6144 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u116 Z2886 116),(R Z6885 u70 70),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z502,Z4142,Z7651,Z502⟩,⟨Z1375,(R Z5274 u84 84),Z1375,Z1375⟩,⟨Z2230,Z6420,Z2230,Z2230⟩,⟨(R u63 Z3136 63),(R Z7036 u70 70),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z723 u70 70),Z4580,Z7764,(R Z723 u70 70)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5416 u22 22) u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6660,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3264,Z7135,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3581,Z7285,(R u1 Z42 1)⟩,⟨Z1023,(R Z4976 u76 76),Z1023,Z1023⟩,⟨Z1900,Z6000,Z1900,Z1900⟩,⟨(R u113 Z2738 113),Z6821,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3810,Z7567,(R Z268 u22 22)⟩,⟨Z1295,(R Z5145 u96 96),Z1295,Z1295⟩,⟨(R u48 Z2048 48),Z6192,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2953 113),(R Z6912 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4218 u84 84),Z7677,(R u79 Z557 79)⟩,⟨Z1405,(R (R (R Z5329 u22 22) u86 86) u96 96),Z1405,Z1405⟩,⟨(R u48 Z2260 48),Z6472,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3194,Z7058,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4752 u22 22) u86 86),Z7813,(R u79 Z752 79)⟩,⟨Z1629,(R Z5533 u96 96),Z1629,Z1629⟩,⟨(R u113 Z2525 113),(R Z6719 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3327,Z7163,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,Z7338,(R u1 Z100 1)⟩,⟨Z1142,(R Z5013 u76 76),Z1142,Z1142⟩,⟨Z1929,(R Z6056 u70 70),Z1929,Z1929⟩,⟨Z2796,Z6839,Z2796,Z2796⟩⟩,⟨⟨(R u79 Z346 79),Z3861,Z7596,(R u79 Z346 79)⟩,⟨Z1317,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1317,Z1317⟩,⟨(R u42 Z2138 42),Z6246,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R Z3016 u106 106),(R Z6977 u70 70),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4272 u22 22) u86 86) u96 96),(R Z7698 u104 104),(R u15 Z621 15)⟩,⟨Z1478,(R (R (R Z5352 u22 22) u86 86) u96 96),Z1478,Z1478⟩,⟨Z2340,Z6540,Z2340,Z2340⟩,⟨Z3218,Z7098,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z786 79),Z4818,Z7848,(R u79 Z786 79)⟩,⟨(R Z1760 u106 106),(R Z5653 u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2546 49),Z6739,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3399,Z7191,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z150,Z3680,Z7361,Z150⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5065 u84 84),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z1955,(R Z6096 u70 70),Z1955,Z1955⟩,⟨(R u127 Z2837 127),Z6861,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4018,Z7633,(R u65 Z440 65)⟩,⟨Z1333,(R Z5229 u84 84),Z1333,Z1333⟩,⟨(R u42 Z2154 42),Z6300,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u124 (R u116 Z3106 116) 124),(R (R Z7002 u70 70) u104 104),(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨Z689,Z4419,(R Z7741 u104 104),Z689⟩,⟨Z1501,(R (R Z5377 u22 22) u86 86),Z1501,Z1501⟩,⟨(R u48 (R u42 Z2361 42) 48),Z6588,(R u48 (R u42 Z2361 42) 48),(R u48 (R u42 Z2361 42) 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7117,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z4909 u76 76),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1817,(R Z5729 u96 96),Z1817,Z1817⟩,⟨Z2594,Z6759,Z2594,Z2594⟩,⟨Z3460,(R Z7231 u104 104),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3489,Z7237,(R u1 Z8 1)⟩,⟨Z917,(R Z4918 u76 76),Z917,Z917⟩,⟨Z1823,Z5755,Z1823,Z1823⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6768,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨Z160,Z3688,(R Z7381 u104 104),Z160⟩,⟨Z1247,(R (R Z5078 u22 22) u86 86),Z1247,Z1247⟩,⟨(R (R Z1973 u70 70) u104 104),Z6108,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R u127 Z2849 127),(R Z6867 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4060 u22 22) u76 76) u86 86),Z7638,(R u65 Z450 65)⟩,⟨Z1338,(R Z5238 u84 84),Z1338,Z1338⟩,⟨(R u42 Z2162 42),Z6328,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u124 (R u116 Z3111 116) 124),(R Z7015 u70 70),(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩⟩,⟨⟨Z703,(R Z4518 u96 96),(R Z7748 u104 104),Z703⟩,⟨Z1510,(R (R Z5385 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u42 Z2367 42),Z6612,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3252 127),Z7122,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3536,Z7264,(R u65 Z30 65)⟩,⟨(R Z965 u84 84),(R (R (R Z4943 u22 22) u76 76) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u116 Z1860 116),(R Z5954 u70 70),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R Z2696 u84 84) 116),Z6792,(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩⟩,⟨⟨(R u1 Z195 1),Z3759,Z7434,(R u1 Z195 1)⟩,⟨Z1283,Z5114,Z1283,Z1283⟩,⟨(R u48 Z2035 48),Z6162,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2912,(R Z6893 u70 70),Z2912,Z2912⟩⟩,⟨⟨(R Z510 u106 106),Z4178,(R Z7660 u104 104),(R Z510 u106 106)⟩,⟨Z1388,(R Z5289 u84 84),Z1388,Z1388⟩,⟨Z2240,Z6436,Z2240,Z2240⟩,⟨(R u127 Z3154 127),Z7042,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4684,(R Z7780 u104 104),(R (R u15 Z741 15) u47 47)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5432 u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6682,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u63 Z3273 63),Z7147,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3602,Z7296,(R u65 Z64 65)⟩,⟨(R Z1046 u22 22),(R (R Z4991 u76 76) u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1911,Z6016,Z1911,Z1911⟩,⟨Z2750,Z6827,Z2750,Z2750⟩⟩,⟨⟨Z300,Z3823,Z7576,Z300⟩,⟨Z1300,Z5154,Z1300,Z1300⟩,⟨(R u42 Z2084 42),(R Z6206 u104 104),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z2965,(R (R Z6925 u70 70) u104 104),Z2965,Z2965⟩⟩,⟨⟨Z580,(R Z4242 u84 84),Z7684,Z580⟩,⟨(R Z1418 u60 60),(R (R Z5335 u22 22) u86 86),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2317 u47 47),Z6494,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3201,Z7066,Z3201,Z3201⟩⟩,⟨⟨Z758,(R Z4774 u84 84),(R Z7822 u104 104),Z758⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5543,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2530 113),(R Z6726 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3357,Z7173,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,Z7344,(R u65 Z117 65)⟩,⟨(R u88 Z1159 88),(R Z5026 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1934,(R Z6070 u70 70),Z1934,Z1934⟩,⟨(R Z2804 u86 86),Z6844,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u88 Z396 88),Z3880,Z7611,(R u88 Z396 88)⟩,⟨Z1322,(R (R (R Z5198 u22 22) u84 84) u86 86),Z1322,Z1322⟩,⟨(R u42 Z2143 42),Z6262,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6983 u70 70),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4282 u22 22) u86 86),(R Z7714 u104 104),(R u79 Z646 79)⟩,⟨Z1483,(R (R Z5362 u22 22) u86 86),Z1483,Z1483⟩,⟨Z2345,Z6550,Z2345,Z2345⟩,⟨Z3223,Z7103,Z3223,Z3223⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4863,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1770,Z5671,Z1770,Z1770⟩,⟨(R u49 Z2551 49),Z6744,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3418,Z7215,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,Z7246,(R u1 Z18 1)⟩,⟨Z925,(R (R Z4924 u76 76) u84 84),Z925,Z925⟩,⟨Z1831,Z5762,Z1831,Z1831⟩,⟨(R u113 Z2632 113),Z6773,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z164,Z3708,Z7390,Z164⟩,⟨Z1259,(R (R Z5083 u22 22) u86 86),Z1259,Z1259⟩,⟨Z1977,Z6128,Z1977,Z1977⟩,⟨Z2859,Z6873,Z2859,Z2859⟩⟩,⟨⟨Z462,(R Z4090 u76 76),Z7643,Z462⟩,⟨Z1343,(R (R Z5258 u84 84) u96 96),Z1343,Z1343⟩,⟨(R Z2211 u47 47),Z6346,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u124 (R u116 Z3115 116) 124),(R (R Z7020 u70 70) u104 104),(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩⟩,⟨⟨Z710,(R Z4542 u96 96),(R Z7753 u104 104),Z710⟩,⟨Z1519,(R (R Z5394 u22 22) u86 86),Z1519,Z1519⟩,⟨Z2394,(R Z6634 u104 104),Z2394,Z2394⟩,⟨(R u127 Z3256 127),Z7127,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z35,Z3553,(R Z7273 u104 104),Z35⟩,⟨Z972,(R (R (R Z4949 u22 22) u76 76) u86 86),Z972,Z972⟩,⟨Z1873,Z5964,Z1873,Z1873⟩,⟨(R u49 Z2713 49),(R Z6811 u104 104),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3763,Z7452,(R u1 Z211 1)⟩,⟨Z1288,Z5128,Z1288,Z1288⟩,⟨(R u48 Z2039 48),Z6170,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u49 Z2927 49),(R Z6900 u70 70),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4191 u22 22) u84 84) u86 86),(R Z7667 u104 104),(R u15 Z519 15)⟩,⟨Z1393,(R (R Z5314 u22 22) u86 86),Z1393,Z1393⟩,⟨(R u42 Z2246 42),Z6452,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u127 Z3165 127),Z7047,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4728,(R Z7798 u104 104),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5459 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2510 49),Z6696,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7153 u104 104),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,Z7306,(R u65 Z71 65)⟩,⟨(R Z1070 u86 86),(R (R Z5002 u76 76) u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1922,(R Z6032 u70 70),Z1922,Z1922⟩,⟨(R Z2776 u22 22),Z6831,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u79 Z328 79),Z3831,Z7583,(R u79 Z328 79)⟩,⟨Z1304,Z5160,Z1304,Z1304⟩,⟨Z2125,Z6216,Z2125,Z2125⟩,⟨(R u124 Z2992 124),(R (R Z6964 u70 70) u104 104),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨Z586,(R (R Z4255 u22 22) u86 86),(R Z7690 u104 104),Z586⟩,⟨Z1447,(R (R (R Z5341 u22 22) u86 86) u96 96),Z1447,Z1447⟩,⟨Z2327,Z6512,Z2327,Z2327⟩,⟨Z3210,Z7072,Z3210,Z3210⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R (R Z4785 u22 22) u86 86),(R Z7828 u104 104),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5556,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2534 113),Z6731,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3375,Z7178,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3654,Z7351,(R u65 Z128 65)⟩,⟨Z1181,(R Z5046 u76 76),Z1181,Z1181⟩,⟨Z1938,(R Z6078 u70 70),Z1938,Z1938⟩,⟨(R u63 Z2811 63),Z6851,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3976 u76 76),(R Z7617 u104 104),(R u1 Z415 1)⟩,⟨Z1326,(R (R (R Z5203 u22 22) u84 84) u86 86),Z1326,Z1326⟩,⟨(R u42 Z2147 42),Z6274,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u127 Z3061 127),(R Z6990 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4294 u22 22) u86 86),Z7722,(R u79 Z657 79)⟩,⟨Z1493,(R (R (R Z5367 u22 22) u86 86) u96 96),Z1493,Z1493⟩,⟨(R u48 Z2350 48),Z6564,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3227,Z7109,Z3227,Z3227⟩⟩,⟨⟨Z864,Z4871,Z864,Z864⟩,⟨Z1796,(R Z5709 u96 96),Z1796,Z1796⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6751,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3434,(R Z7220 u104 104),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R Z7250 u104 104),(R u65 Z22 65)⟩,⟨Z936,(R (R Z4929 u76 76) u84 84),Z936,Z936⟩,⟨Z1846,Z5780,Z1846,Z1846⟩,⟨(R u113 Z2636 113),Z6778,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z180,Z3719,Z7413,Z180⟩,⟨Z1264,Z5090,Z1264,Z1264⟩,⟨Z2015,Z6140,Z2015,Z2015⟩,⟨(R Z2883 u24 24),Z6880,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4110 u76 76),Z7647,(R u42 Z478 42)⟩,⟨Z1369,(R (R Z5265 u84 84) u96 96),Z1369,Z1369⟩,⟨Z2218,Z6410,Z2218,Z2218⟩,⟨Z3124,(R Z7030 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R Z719 u70 70),Z4560,Z7759,(R Z719 u70 70)⟩,⟨Z1533,(R (R Z5407 u22 22) u86 86),Z1533,Z1533⟩,⟨(R Z2399 u106 106),(R Z6652 u104 104),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3260 127),Z7131,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,Z7279,(R u1 Z39 1)⟩,⟨(R (R Z992 u24 24) u52 52),(R Z4970 u76 76),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z1896,Z5984,Z1896,Z1896⟩,⟨(R u113 Z2731 113),Z6818,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3769,Z7479,(R u65 Z238 65)⟩,⟨Z1292,(R Z5138 u96 96),Z1292,Z1292⟩,⟨(R u48 Z2044 48),Z6186,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2946 113),(R Z6907 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4204 u84 84),(R Z7672 u104 104),(R u79 Z551 79)⟩,⟨Z1399,(R (R Z5326 u22 22) u86 86),Z1399,Z1399⟩,⟨(R u48 (R u42 Z2253 42) 48),Z6464,(R u48 (R u42 Z2253 42) 48),(R u48 (R u42 Z2253 42) 48)⟩,⟨Z3182,Z7053,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z749 79),(R Z4737 u76 76),Z7808,(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5521 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2518 49),(R Z6713 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3321,Z7158,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,Z7332,(R u1 Z90 1)⟩,⟨Z1075,(R (R Z5009 u76 76) u96 96),Z1075,Z1075⟩,⟨Z1926,(R Z6042 u70 70),Z1926,Z1926⟩,⟨Z2781,Z6835,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z340 79),Z3847,Z7592,(R u79 Z340 79)⟩,⟨Z1308,Z5169,Z1308,Z1308⟩,⟨(R Z2134 u106 106),Z6232,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u124 Z3004 124),(R Z6973 u70 70),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨Z590,(R (R Z4263 u22 22) u86 86),Z7695,Z590⟩,⟨Z1465,(R (R Z5346 u22 22) u86 86),Z1465,Z1465⟩,⟨Z2331,Z6532,Z2331,Z2331⟩,⟨Z3214,Z7095,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4796 u22 22) u86 86),Z7836,(R u15 Z766 15)⟩,⟨Z1735,(R Z5598 u96 96),Z1735,Z1735⟩,⟨(R u113 Z2538 113),Z6736,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3392,Z7186,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z141,Z3665,Z7357,Z141⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5059 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z1942,(R Z6086 u70 70),Z1942,Z1942⟩,⟨(R u63 Z2824 63),(R Z6856 u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z429,(R (R Z3988 u22 22) u86 86),Z7626,Z429⟩,⟨Z1330,(R (R Z5224 u84 84) u96 96),Z1330,Z1330⟩,⟨(R u42 Z2151 42),Z6286,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u124 Z3100 124),(R Z6997 u70 70),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z669,Z4370,Z7736,Z669⟩,⟨Z1497,(R (R Z5373 u22 22) u86 86),Z1497,Z1497⟩,⟨Z2358,Z6580,Z2358,Z2358⟩,⟨(R u63 Z3237 63),Z7113,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z887 u22 22),Z4878,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1813,(R Z5722 u96 96),Z1813,Z1813⟩,⟨(R u113 Z2575 113),Z6755,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3455,Z7228,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3519,Z7255,(R u65 Z26 65)⟩,⟨Z941,(R (R (R Z4939 u22 22) u76 76) u86 86),Z941,Z941⟩,⟨Z1853,Z5810,Z1853,Z1853⟩,⟨(R u124 (R u116 Z2684 116) 124),Z6784,(R u124 (R u116 Z2684 116) 124),(R u124 (R u116 Z2684 116) 124)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3737,(R Z7427 u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨Z1273,(R Z5104 u96 96),Z1273,Z1273⟩,⟨(R Z2028 u104 104),Z6148,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z6888 u70 70),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4146 u96 96),(R Z7653 u104 104),(R Z506 u76 76)⟩,⟨Z1376,(R Z5277 u84 84),Z1376,Z1376⟩,⟨Z2235,(R Z6424 u104 104),Z2235,Z2235⟩,⟨(R u63 Z3140 63),Z7037,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4590,Z7765,(R u15 Z726 15)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5422,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6668,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),Z7136,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3585,Z7286,(R u1 Z43 1)⟩,⟨Z1037,(R Z4978 u76 76),Z1037,Z1037⟩,⟨Z1901,(R Z6004 u104 104),Z1901,Z1901⟩,⟨(R u113 Z2739 113),(R Z6822 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3813,Z7568,(R Z270 u22 22)⟩,⟨Z1296,(R Z5147 u96 96),Z1296,Z1296⟩,⟨Z2049,Z6194,Z2049,Z2049⟩,⟨(R u113 Z2955 113),(R Z6915 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4224 u84 84),Z7678,(R Z562 u76 76)⟩,⟨Z1406,(R (R Z5330 u22 22) u86 86),Z1406,Z1406⟩,⟨(R u124 Z2276 124),Z6474,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3195,(R Z7061 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z753 79),Z4759,Z7817,(R u79 Z753 79)⟩,⟨(R Z1630 u24 24),(R Z5534 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2526 113),(R Z6720 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3351,Z7165,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3637,Z7339,(R u1 Z102 1)⟩,⟨(R Z1153 u24 24),(R Z5015 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1930,(R Z6058 u70 70),Z1930,Z1930⟩,⟨Z2800,Z6840,Z2800,Z2800⟩⟩,⟨⟨Z353,Z3866,(R Z7598 u104 104),Z353⟩,⟨Z1318,(R (R (R Z5194 u22 22) u84 84) u86 86),Z1318,Z1318⟩,⟨(R u42 Z2139 42),Z6250,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3018,(R Z6978 u70 70),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4274 u22 22) u86 86),Z7700,(R u15 Z622 15)⟩,⟨Z1479,(R (R Z5353 u22 22) u86 86),Z1479,Z1479⟩,⟨Z2341,(R Z6541 u104 104),Z2341,Z2341⟩,⟨Z3219,Z7099,Z3219,Z3219⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4823,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1761,(R Z5654 u96 96),Z1761,Z1761⟩,⟨(R u49 Z2547 49),Z6740,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3405,Z7192,Z3405,Z3405⟩⟩⟩,⟨⟨⟨Z152,Z3682,(R Z7363 u104 104),Z152⟩,⟨Z1235,(R (R Z5074 u22 22) u86 86),Z1235,Z1235⟩,⟨Z1956,(R Z6098 u70 70),Z1956,Z1956⟩,⟨(R u127 Z2840 127),Z6862,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4040,Z7634,(R u65 Z441 65)⟩,⟨Z1334,(R Z5230 u84 84),Z1334,Z1334⟩,⟨(R u42 Z2155 42),Z6306,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u124 Z3107 124),(R (R Z7009 u70 70) u104 104),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨Z690,Z4432,Z7743,Z690⟩,⟨Z1503,(R (R Z5379 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u48 Z2362 48),Z6600,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3248 127),Z7118,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R (R Z4910 u76 76) u96 96),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1818,(R Z5731 u96 96),Z1818,Z1818⟩,⟨(R u49 Z2607 49),Z6760,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3463,Z7232,Z3463,Z3463⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36839 ok36839)
