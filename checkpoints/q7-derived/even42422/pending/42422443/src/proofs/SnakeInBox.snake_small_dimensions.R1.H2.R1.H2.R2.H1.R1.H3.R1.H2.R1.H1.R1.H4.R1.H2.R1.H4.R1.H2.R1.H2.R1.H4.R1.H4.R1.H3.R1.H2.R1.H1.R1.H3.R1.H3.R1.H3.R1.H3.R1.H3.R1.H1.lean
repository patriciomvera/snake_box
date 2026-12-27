import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s28692 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244397) (lf 8117477200926966628372) (lf 90117)) (node (lf 127005338443943) (lf 7084306408210998558736) (lf 127005338443943) (lf 127005338443943)) (node (lf 100344827939109294114947084) (lf 1135002771931103278) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129454063665) (lf 105015306289202) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624500363) (lf 1134996725959720976) (lf 91266444820518) (lf 13624500363)) (node (lf 131403384971431) (lf 9298275985030361579536) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995510293) (lf 954868680561950784) (lf 51132995510293) (lf 51132995510293)) (node (lf 2039929) (lf 129755190755432) (lf 2039929) (lf 2039929))) (node (node (lf 10537312403) (lf 1080971124227833896) (lf 9003001997752602951730) (lf 10537312403)) (node (lf 35737953558569) (lf 756690504405811228) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555767837) (lf 108864469516296) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034753) (lf 1098976173398310920) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117288054694580748428) (lf 116561319460940) (lf 945870277937086544) (lf 8117288054694580748428)) (node (lf 5167947781) (lf 8855256902879259574312) (lf 5167947781) (lf 5167947781)) (node (lf 16443547813) (lf 1062972117538930708) (lf 16443547813) (lf 16443547813)) (node (lf 3359031) (lf 9002812825677532119052) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3424633) (lf 8707610890496253411364) (lf 1597579)) (node (lf 57727649128487) (lf 9150368766067990708240) (lf 57727649128487) (lf 57727649128487)) (node (lf 6510223439) (lf 9150666020136072118318) (lf 6510223439) (lf 6510223439)) (node (lf 7852679251) (lf 122609103093816) (lf 7852679251) (lf 7852679251))) (node (node (lf 1171471) (lf 963877532842246168) (lf 7305712387385840779306) (lf 1171471)) (node (lf 4362477609) (lf 6715398552731947221016) (lf 4362477609) (lf 4362477609)) (node (lf 121510330671253) (lf 116553870327884) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315739) (lf 1062926485121237000) (lf 16846315739) (lf 16846315739))) (node (node (lf 10268893319) (lf 1080971124630487086) (lf 115455700910136) (lf 10268893319)) (node (lf 11585104751532957909018) (lf 8855256896282189807644) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1135028616763703452) (lf 860278797688422412) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3293443) (lf 1062960569982205960) (lf 3293443) (lf 3293443))) (node (node (lf 1564827) (lf 138551552344142) (lf 1099008059235991656) (lf 1564827)) (node (lf 126458200121538) (lf 9150449844055423057960) (lf 126458200121538) (lf 126458200121538)) (node (lf 8121098345) (lf 990896932388569124) (lf 8121098345) (lf 8121098345)) (node (lf 3547567) (lf 7674737324360576057356) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3473791) (lf 882795691481956388) (lf 13221601413)) (node (lf 11342758052) (lf 9297996761853464100880) (lf 11342758052) (lf 11342758052)) (node (lf 1712272) (lf 9150539923744552026166) (lf 1712272) (lf 1712272)) (node (lf 13724936103172250681428) (lf 1098986074036666436) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 82209907429036952849072136) (lf 89620667269148) (lf 936846584397054000) (lf 82209907429036952849072136)) (node (lf 12550856883) (lf 9150422813661565763608) (lf 12550856883) (lf 12550856883)) (node (lf 16711868569) (lf 131948912312396) (lf 16711868569) (lf 16711868569)) (node (lf 16980549869) (lf 90163711868936) (lf 16980549869) (lf 16980549869))) (node (node (lf 1946378251) (lf 1116999922186387510) (lf 8117477227315245695044) (lf 1946378251)) (node (lf 16980123805) (lf 963856087936237596) (lf 16980123805) (lf 16980123805)) (node (lf 942183) (lf 945860934504169484) (lf 942183) (lf 942183)) (node (lf 3490073) (lf 7453151215494289850380) (lf 3490073) (lf 3490073))) (node (node (lf 4362346513) (lf 131954482479200) (lf 4362346513) (lf 4362346513)) (node (lf 1477237857751449608) (lf 1080956277062631464) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 15772246187) (lf 105014501376038) (lf 15772246187) (lf 15772246187)) (node (lf 3490127) (lf 8707809035685718540300) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1677795335) (lf 837748700024881168) (lf 8117504231320823922724) (lf 1677795335)) (node (lf 2885984269) (lf 1116971880478769168) (lf 2885984269) (lf 2885984269)) (node (lf 133604958691475) (lf 9150666026733141884986) (lf 133604958691475) (lf 133604958691475)) (node (lf 16443547861) (lf 1062972121162809418) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013707411) (lf 878304193193394216) (lf 1062958370958917680) (lf 12013707411)) (node (lf 16443023509) (lf 7896161310237346398232) (lf 16443023509) (lf 16443023509)) (node (lf 9224371956933029675162) (lf 1117024657037197408) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056431) (lf 93462246801416) (lf 2056431) (lf 2056431))) (node (node (lf 1286173) (lf 107215269249088) (lf 936857581124190278) (lf 1286173)) (node (lf 11806492703664705503264) (lf 9298275991627431346204) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1597603) (lf 860285395295158292) (lf 1597603) (lf 1597603)) (node (lf 3326245) (lf 8707601870102859120652) (lf 3326245) (lf 3326245))) (node (node (lf 1400995) (lf 8855121781696298680336) (lf 1400995) (lf 1400995)) (node (lf 42336231399437) (lf 9150422825756193669166) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 122606955855914) (lf 1957999) (lf 1957999)) (node (lf 3539291) (lf 1098959680723877908) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 8117504222524730900500) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 8855193839290336739344) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 61028331806791) (lf 1080959575597367342) (lf 61028331806791) (lf 61028331806791)) (node (lf 111225898279995991998988336) (lf 1004413779524010034) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 42333143965709) (lf 878294296514854936) (lf 990883184466690086) (lf 42333143965709)) (node (lf 1071961176664227982) (lf 7895909108658213191704) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832804051) (lf 9150548936441364922432) (lf 14832804051) (lf 14832804051)) (node (lf 13872528070710259515448) (lf 666609712007053320) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 117108525703317) (lf 878301994572759086) (lf 945863679390810168) (lf 117108525703317)) (node (lf 66524279136297) (lf 8855193845887406506012) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718556749) (lf 122609640030216) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249050873) (lf 6979780616) (lf 17249050873) (lf 17249050873))) (node (node (lf 221207) (lf 131954482479180) (lf 8707854109065387671632) (lf 221207)) (node (lf 125908377182341) (lf 837761894768394280) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274567) (lf 860280998322323492) (lf 7047274567) (lf 7047274567)) (node (lf 3326265) (lf 936825693676175372) (lf 3326265) (lf 3326265)))) (node (node (node (lf 872488965) (lf 3187075) (lf 7748398213060121411620) (lf 872488965)) (node (lf 31339370061861) (lf 819734302119346192) (lf 31339370061861) (lf 31339370061861)) (node (lf 53331750412305) (lf 7822257256844736544822) (lf 53331750412305) (lf 53331750412305)) (node (lf 7718199347) (lf 12818645048) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956875) (lf 1080971123154092056) (lf 1062942977796014122) (lf 9731956875)) (node (lf 7583834161) (lf 783709903281045528) (lf 7583834161) (lf 7583834161)) (node (lf 12618104422856248672326) (lf 138546787237964) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16846119099) (lf 81367081844744) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 837769597188259894) (lf 1098999263142838328) (lf 14429642899)) (node (lf 12550758555) (lf 9297996768450533867548) (lf 12550758555) (lf 12550758555)) (node (lf 778331) (lf 122604942131212) (lf 778331) (lf 778331)) (node (lf 3178765) (lf 1062963868517138440) (lf 3178765) (lf 3178765))) (node (node (lf 1826967) (lf 1135023667417153620) (lf 1826967) (lf 1826967)) (node (lf 5436399685) (lf 981877083783921704) (lf 5436399685) (lf 5436399685)) (node (lf 108807751488355205487820840) (lf 1098983323445657636) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3342661) (lf 7674755338759085572108) (lf 3342661) (lf 3342661)))) (node (node (node (lf 882795696851353733) (lf 136352529055779) (lf 1062939679261130788) (lf 882795696851353733)) (node (lf 3959808043) (lf 7896071233846752313360) (lf 3959808043) (lf 3959808043)) (node (lf 16107839632) (lf 7822284280641524072506) (lf 16107839632) (lf 16107839632)) (node (lf 139104933028083) (lf 1004418178912763974) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 87970662170764) (lf 963877533110681628) (lf 6979780656) (lf 87970662170764)) (node (lf 102816619585683) (lf 8043645190834743672856) (lf 102816619585683) (lf 102816619585683)) (node (lf 136353804877976) (lf 1135039055815114828) (lf 136353804877976) (lf 136353804877976)) (node (lf 1056891) (lf 936838887815544840) (lf 1056891) (lf 1056891))) (node (node (lf 3959644171) (lf 107214866579514) (lf 8707800059272789360708) (lf 3959644171)) (node (lf 516155) (lf 1116978477548535836) (lf 516155) (lf 516155)) (node (lf 1925349) (lf 122604942589964) (lf 1925349) (lf 1925349)) (node (lf 3440925) (lf 666609717644263436) (lf 3440925) (lf 3440925))) (node (node (lf 10805813393) (lf 1117024662070427760) (lf 10805813393) (lf 10805813393)) (node (lf 58829979623499) (lf 9298239969427482083368) (lf 58829979623499) (lf 58829979623499)) (node (lf 8389533805) (lf 105014769352746) (lf 8389533805) (lf 8389533805)) (node (lf 3293523) (lf 1062926485121990668) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2751602697) (lf 107212048007184) (lf 945846088681275428) (lf 2751602697)) (node (lf 7315267621) (lf 1134986279256702992) (lf 7315267621) (lf 7315267621)) (node (lf 8929206034056162730178) (lf 963875879145537600) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147479) (lf 1062972121565462608) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161436819) (lf 878307491728326696) (lf 114356189265968) (lf 14161436819)) (node (lf 30239992635415) (lf 9298122867041077215256) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555817045) (lf 122604941836296) (lf 53332555817045) (lf 53332555817045)) (node (lf 2023647) (lf 990885382684229640) (lf 2023647) (lf 2023647))) (node (node (lf 85837127537679366701088780) (lf 981890282822516800) (lf 1062958370959196230) (lf 85837127537679366701088780)) (node (lf 1597507) (lf 783718699239850024) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 882810540257738772) (lf 7852597349) (lf 7852597349)) (node (lf 3309863) (lf 8707610877302113878028) (lf 3309863) (lf 3309863))) (node (node (lf 11342749829) (lf 6420169578360718196752) (lf 11342749829) (lf 11342749829)) (node (lf 51132727140421) (lf 7896071250339426730030) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449731119) (lf 107764957872176) (lf 7449731119) (lf 7449731119)) (node (lf 3440993) (lf 81370840236052) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 990873288862040084) (lf 1335429)) (node (lf 8486322024707295297670) (lf 6862972500923845558288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100948774286038799349235726) (lf 9150539919346505515054) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 141303419347153) (lf 122607492726834) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 86321394720907) (lf 837759151089598488) (lf 801734195516145706) (lf 86321394720907)) (node (lf 3288719377) (lf 6420223625954293252120) (lf 3288719377) (lf 3288719377)) (node (lf 121510330785941) (lf 9150566950839874437184) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615731) (lf 801717702841434120) (lf 8389615731) (lf 8389615731))) (node (node (lf 14295474325) (lf 95668450983982) (lf 1098986069003108408) (lf 14295474325)) (node (lf 66524816023577) (lf 7084333436405832597532) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053766869) (lf 14966128648) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249018049) (lf 945863679390810120) (lf 17249018049) (lf 17249018049))) (node (node (lf 86441664369572614215221262) (lf 116561319460942) (lf 8707854110164899299410) (lf 86441664369572614215221262)) (node (lf 1026937276495052932) (lf 9297996775047603634216) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 882810541331480612) (lf 16040911015) (lf 16040911015)) (node (lf 3522875) (lf 1098955282677432332) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 90163711967268) (lf 1409392645)) (node (lf 57728185999397) (lf 8855256889685120040976) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436448785) (lf 7896071254737473241142) (lf 5436448785) (lf 5436448785)) (node (lf 16309182643) (lf 1004413780731969604) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222791) (lf 878294296783290396) (lf 8707746001783609655338) (lf 11745222791)) (node (lf 62125695639569) (lf 9150368770466037219352) (lf 62125695639569) (lf 62125695639569)) (node (lf 14430134471) (lf 1080980466318344268) (lf 14430134471) (lf 14430134471)) (node (lf 14020102025499227619420) (lf 936830091722391560) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 7896026202252887867526) (lf 107214598160438) (lf 7674737355146901635140) (lf 7896026202252887867526)) (node (lf 1581243) (lf 7896071240443822080028) (lf 1581243) (lf 1581243)) (node (lf 1827031) (lf 122604942196748) (lf 1827031) (lf 1827031)) (node (lf 3522833) (lf 120953259130888) (lf 3522833) (lf 3522833))) (node (node (lf 1318945) (lf 1080981571400237142) (lf 1318945) (lf 1318945)) (node (lf 5436399625) (lf 1134999473396219944) (lf 5436399625) (lf 5436399625)) (node (lf 7181262891) (lf 860285396503117862) (lf 7181262891) (lf 7181262891)) (node (lf 3244363) (lf 8707773006888699510796) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4764803079) (lf 878287698908119056) (lf 8707745998485074772004) (lf 4764803079)) (node (lf 837765199679471754) (lf 9150449830861283524624) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 50033618214931) (lf 9150449853951027707962) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104933028069) (lf 1062958376529264710) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 114359947894924) (lf 1080971123422527516) (lf 945863679390810160) (lf 114359947894924)) (node (lf 1466517) (lf 9298023787849274884120) (lf 1466517) (lf 1466517)) (node (lf 1794139) (lf 136347495694414) (lf 1794139) (lf 1794139)) (node (lf 974959) (lf 1098968476816801800) (lf 974959) (lf 974959))) (node (node (lf 10537361547) (lf 981891933633462330) (lf 8707854102468317904964) (lf 10537361547)) (node (lf 1564859) (lf 8043744272225569259548) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 860277698713649172) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 738667307924226060) (lf 3359007) (lf 3359007))) (node (node (lf 12953329809) (lf 6198790635077291409424) (lf 12953329809) (lf 12953329809)) (node (lf 128656485138570) (lf 7822239238048180518958) (lf 128656485138570) (lf 128656485138570)) (node (lf 139104396091627) (lf 1004410480452206634) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408215) (lf 7305649324896429572116) (lf 3408215) (lf 3408215)))) (node (node (node (lf 5033271307) (lf 963877532305375248) (lf 1062939679261524004) (lf 5033271307)) (node (lf 1351139264657915916) (lf 9150548910053085855760) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 1744981) (lf 1116998268757835840) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 1062972121699680338) (lf 16712130791) (lf 16712130791))) (node (node (lf 46731190542357) (lf 954870334661230632) (lf 1062964968028782640) (lf 46731190542357)) (node (lf 100617327796375) (lf 1134990677303361560) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398294605) (lf 105014500835336) (lf 51133398294605) (lf 51133398294605)) (node (lf 9445859000902036996286) (lf 3758489608) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10478164982626875768844) (lf 1080969474624847936) (lf 8117513259410799607882) (lf 10478164982626875768844)) (node (lf 680003) (lf 783718700582027304) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 909832138022010900) (lf 7315693637) (lf 7315693637)) (node (lf 3408175) (lf 7231889365801174908940) (lf 3408175) (lf 3408175))) (node (node (lf 30239724216359) (lf 702640711941718032) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132727140365) (lf 9150449847353957941294) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040943791) (lf 115461539381296) (lf 16040943791) (lf 16040943791)) (node (lf 3539297) (lf 7748515297854340235284) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335431) (lf 3342709) (lf 747687701318516772) (lf 1335431)) (node (lf 22542605918217) (lf 7822203192758487072784) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465229) (lf 9150566940944269787182) (lf 5436465229) (lf 5436465229)) (node (lf 1153054011731837136) (lf 107764957872184) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 79174300680324) (lf 89620398833688) (lf 936842186350526506) (lf 79174300680324)) (node (lf 62125695688745) (lf 756688306724732952) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832803989) (lf 1135012667535917120) (lf 14832803989) (lf 14832803989)) (node (lf 8255135803) (lf 909804095508938760) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691192343) (lf 963877534318641198) (lf 945870276460675128) (lf 3691192343)) (node (lf 32439015923739) (lf 8855220867485170778140) (lf 32439015923739) (lf 32439015923739)) (node (lf 138553297944788) (lf 134155384815624) (lf 138553297944788) (lf 138553297944788)) (node (lf 3195139) (lf 909835981346619400) (lf 3195139) (lf 3195139))) (node (node (lf 1564833) (lf 13087014990) (lf 9003074072938827055186) (lf 1564833)) (node (lf 6912860231) (lf 7896071247040891846696) (lf 6912860231) (lf 6912860231)) (node (lf 66528037642343) (lf 909832139095752740) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440961) (lf 8117450174931155845132) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 990882084149395492) (lf 4630683653)) (node (lf 57727649128457) (lf 837748700763078672) (lf 57727649128457) (lf 57727649128457)) (node (lf 6510223377) (lf 9150449851752004452406) (lf 6510223377) (lf 6510223377)) (node (lf 68727597867109) (lf 107764958167108) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 82208726765350394861289480) (lf 837759151358033948) (lf 936842187961401386) (lf 82208726765350394861289480)) (node (lf 11289668611578869858322) (lf 9150404799263056248856) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 14430036119) (lf 119853210615884) (lf 14430036119) (lf 14430036119)) (node (lf 16980599021) (lf 1098959680723648520) (lf 16980599021) (lf 16980599021))) (node (node (lf 10330428900450345598984) (lf 100066497658934) (lf 8707755023276515573828) (lf 10330428900450345598984)) (node (lf 2072763) (lf 9150449837458353291292) (lf 2072763) (lf 2072763)) (node (lf 106390194929471084095471648) (lf 1004411577950584844) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326229) (lf 1099008059235991560) (lf 3326229) (lf 3326229))) (node (node (lf 6509830173) (lf 1080983770423492698) (lf 6509830173) (lf 6509830173)) (node (lf 7046995977) (lf 9298113868637915480104) (lf 7046995977) (lf 7046995977)) (node (lf 15906726059) (lf 882810541465698342) (lf 15906726059) (lf 15906726059)) (node (lf 3359055) (lf 8707800028486463782924) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208417415) (lf 878297594512916496) (lf 9002902910864219226148) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 963849490866470928) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410953392339) (lf 9298122885732774887482) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712114389) (lf 1004418179181199434) (lf 16712114389) (lf 16712114389))) (node (node (lf 5570207763) (lf 878297596123529256) (lf 1098986069003108400) (lf 5570207763)) (node (lf 16443138197) (lf 1134990677303197720) (lf 16443138197) (lf 16443138197)) (node (lf 104576584825608357357895706) (lf 9150566961834990714964) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105583) (lf 91266444738568) (lf 2105583) (lf 2105583))) (node (node (lf 14698111123) (lf 1116999922454822970) (lf 9003074065242245660740) (lf 14698111123)) (node (lf 35737953509409) (lf 9298140883638609985564) (lf 35737953509409) (lf 35737953509409)) (node (lf 1990891) (lf 860280997248581652) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 7674584201973245181964) (lf 3178789) (lf 3178789))) (node (node (lf 352291) (lf 7084234350616960499728) (lf 352291) (lf 352291)) (node (lf 59928820162635) (lf 7084387489496965791790) (lf 59928820162635) (lf 59928820162635)) (node (lf 131957302051044) (lf 945860936517435434) (lf 131957302051044) (lf 131957302051044)) (node (lf 3359067) (lf 936830091722620948) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11476770955) (lf 107212048171024) (lf 7231889380094826070054) (lf 11476770955)) (node (lf 61026049777679) (lf 1116971880478933008) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135158341) (lf 1080969471202017344) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 1062970471157170268) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182981046450943836164) (lf 981891932425502760) (lf 1098999263142838320) (lf 10182981046450943836164)) (node (lf 1107989974220161190) (lf 6420223628153316507676) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 51133398229021) (lf 12818251784) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658067553) (lf 120952453464072) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537312397) (lf 1135012670153392192) (lf 9003002010946742485066) (lf 10537312397)) (node (lf 1728707) (lf 7084369471799921393704) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 990896931314827284) (lf 16443613413) (lf 16443613413)) (node (lf 3162419) (lf 9002776796880513089548) (lf 3162419) (lf 3162419))) (node (node (lf 88859811084653856798556166) (lf 9150287701274697891856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551661581) (lf 981880382318805038) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856913457) (lf 12818645040) (lf 62129856913457) (lf 62129856913457)) (node (lf 3260771) (lf 7748524305053594992660) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 8707773011286746021908) (lf 155653)) (node (lf 127005875314855) (lf 756683907336044560) (lf 127005875314855) (lf 127005875314855)) (node (lf 100344827939109294114897932) (lf 954858784151945262) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 111225898279995991999184976) (lf 882810542271004722) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1155085) (lf 1135014318145765392) (lf 1062940778772758566) (lf 1155085)) (node (lf 855780147877691534) (lf 6420169582758764707864) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045589) (lf 8855392024062220468288) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528440295481) (lf 129757338239080) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14295408787) (lf 1116999921246863400) (lf 891820483057057848) (lf 14295408787)) (node (lf 35737953558553) (lf 756690504540028956) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725987057741) (lf 122608834625544) (lf 68725987057741) (lf 68725987057741)) (node (lf 8657969249) (lf 107756703383560) (lf 8657969249) (lf 8657969249))) (node (node (lf 270363) (lf 117660831105100) (lf 8707809073069113884752) (lf 270363)) (node (lf 55531042086981) (lf 9150404808059149271080) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 1099000914557960212) (lf 15369543845) (lf 15369543845)) (node (lf 3424567) (lf 882782497342423052) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3449251) (lf 765702099828031524) (lf 1597587)) (node (lf 31338833174537) (lf 9297942718657935556624) (lf 31338833174537) (lf 31338833174537)) (node (lf 7583965263) (lf 9298239972726016966702) (lf 7583965263) (lf 7583965263)) (node (lf 7852679219) (lf 115461539381304) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154255887) (lf 981891931351760920) (lf 882798990016839722) (lf 3154255887)) (node (lf 3288670225) (lf 6862972505321892069400) (lf 3288670225) (lf 3288670225)) (node (lf 134704470204565) (lf 119852807864396) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315707) (lf 1098955282677071880) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282175639) (lf 1116988376039227438) (lf 1062964968028782648) (lf 12282175639)) (node (lf 11585104751532957843482) (lf 9297978754052024352796) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 138553297895580) (lf 1004393985764278284) (lf 138553297895580) (lf 138553297895580)) (node (lf 3326211) (lf 1098989367538040840) (lf 3326211) (lf 3326211))) (node (node (lf 1826971) (lf 981901280086278228) (lf 1826971) (lf 1826971)) (node (lf 117661100425350) (lf 9298023796645367906344) (lf 117661100425350) (lf 117661100425350)) (node (lf 66528037642281) (lf 1004423674189283364) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178821) (lf 8117459182130410602508) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 3506559) (lf 891802890870915108) (lf 11074183301)) (node (lf 1384614) (lf 864770298393133072) (lf 1384614) (lf 1384614)) (node (lf 16107839632) (lf 1080963973644025910) (lf 16107839632) (lf 16107839632)) (node (lf 13724918087124272316500) (lf 1099000917779185732) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 82209907429036952849055752) (lf 107212853313564) (lf 107756703383600) (lf 82209907429036952849055752)) (node (lf 12282388627) (lf 864774696439644184) (lf 12282388627) (lf 12282388627)) (node (lf 16711852185) (lf 136347495694412) (lf 16711852185) (lf 16711852185)) (node (lf 16980549853) (lf 882795691481792520) (lf 16980549853) (lf 16980549853))) (node (node (lf 3959660571) (lf 1135014320695902262) (lf 8707773037675025088580) (lf 3959660571)) (node (lf 2072733) (lf 981870486714155036) (lf 2072733) (lf 2072733)) (node (lf 942187) (lf 1004418175020449804) (lf 942187) (lf 942187)) (node (lf 3522841) (lf 7674512144379207122956) (lf 3522841) (lf 3522841))) (node (node (lf 6509830161) (lf 136352529055840) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 1116985074618466344) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1062954526560845862) (lf 1941613) (lf 1941613)) (node (lf 3162451) (lf 9002956940865608237068) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1677795333) (lf 878304191582781456) (lf 936838889426518052) (lf 1677795333)) (node (lf 7315218469) (lf 79171280289808) (lf 7315218469) (lf 7315218469)) (node (lf 133605361377491) (lf 9298276008120105762874) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298276040563618513108) (lf 1099000918181838922) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14161191059) (lf 864783491727163427) (lf 936859778536783920) (lf 14161191059)) (node (lf 134152365310100) (lf 8043744270026546003992) (lf 134152365310100) (lf 134152365310100)) (node (lf 9224371956933029609626) (lf 1135039055815114848) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056415) (lf 882798990016725000) (lf 2056415) (lf 2056415))) (node (node (lf 51129505521685) (lf 954870336271843392) (lf 9002947965552190685254) (lf 51129505521685)) (node (lf 96718788228421268019740704) (lf 6715398561528040243240) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8929278100447367282850) (lf 1004400583371014164) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 9002749775282748817420) (lf 3162407) (lf 3162407))) (node (node (lf 1466531) (lf 9150269686876188377104) (lf 1466531) (lf 1466531)) (node (lf 59929625469003) (lf 864786791067549742) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211023) (lf 1098983323848310826) (lf 7584211023) (lf 7584211023)) (node (lf 3318163) (lf 882786895388934164) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 936830093333495828) (lf 1106053)) (node (lf 8486322024707362447522) (lf 9150341744470226436112) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 61028197556295) (lf 1116988373153202222) (lf 61028197556295) (lf 61028197556295)) (node (lf 111225898279995991730552880) (lf 945860937054306354) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5167521805) (lf 783715955561054232) (lf 8707854085975643488294) (lf 5167521805)) (node (lf 8781505959233624260750) (lf 8043483061248158040088) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916741) (lf 9298122889031309770816) (lf 14295916741) (lf 14295916741)) (node (lf 13872528070710259417144) (lf 738667307118723080) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10268876933) (lf 878304193596047406) (lf 990899676335603768) (lf 10268876933)) (node (lf 66524279136281) (lf 9150341751067296202780) (lf 66524279136281) (lf 66524279136281)) (node (lf 51132995575837) (lf 120959097602056) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249050865) (lf 129749620293640) (lf 17249050865) (lf 17249050865))) (node (node (lf 221199) (lf 136352529055820) (lf 9003002014245277368400) (lf 221199)) (node (lf 125358554259650) (lf 837761896110571560) (lf 125358554259650) (lf 125358554259650)) (node (lf 7047274535) (lf 105014366699556) (lf 7047274535) (lf 7047274535)) (node (lf 3359035) (lf 945832893065134092) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 8117333094534983532580) (lf 1409359877)) (node (lf 26940786647049) (lf 7822239221555506102288) (lf 26940786647049) (lf 26940786647049)) (node (lf 62127843434513) (lf 864791189114060854) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662547) (lf 129755190755384) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956871) (lf 1116999920173121560) (lf 7305793452179133595690) (lf 9731956871)) (node (lf 7583703057) (lf 8043564126041450856472) (lf 7583703057) (lf 7583703057)) (node (lf 12617996332616565440534) (lf 963886874261880908) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2072701) (lf 801722100888010760) (lf 2072701) (lf 2072701))) (node (node (lf 12282159239) (lf 878304194132918326) (lf 129749620686904) (lf 12282159239)) (node (lf 16845856939) (lf 864776895462899740) (lf 16845856939) (lf 16845856939)) (node (lf 778327) (lf 860285394758287372) (lf 778327) (lf 778327)) (node (lf 3326221) (lf 1098992666072973320) (lf 3326221) (lf 3326221))) (node (node (lf 1564815) (lf 981902379597906006) (lf 1564815) (lf 1564815)) (node (lf 7047012421) (lf 92365419806760) (lf 7047012421) (lf 7047012421)) (node (lf 1925227) (lf 1099000915631702052) (lf 1925227) (lf 1925227)) (node (lf 3424585) (lf 7748542315054057996300) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1105927) (lf 734170311808974864) (lf 7305793448880598712356) (lf 1105927)) (node (lf 102816082649227) (lf 8043645186436697161744) (lf 102816082649227) (lf 102816082649227)) (node (lf 1728595) (lf 8043645209526441345082) (lf 1728595) (lf 1728595)) (node (lf 16712114419) (lf 990900782491205702) (lf 16712114419) (lf 16712114419))) (node (node (lf 114358941237388) (lf 981870486713819164) (lf 129749620293680) (lf 114358941237388)) (node (lf 133603213598867) (lf 864774697781821464) (lf 133603213598867) (lf 133603213598867)) (node (lf 136353804877976) (lf 1135043453861691468) (lf 136353804877976) (lf 136353804877976)) (node (lf 1056879) (lf 990882084149297160) (lf 1056879) (lf 1056879))) (node (node (lf 6107127819) (lf 107214866595898) (lf 9002947964452679057476) (lf 6107127819)) (node (lf 516151) (lf 1134992876326453276) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 1062972117002059788) (lf 1990885) (lf 1990885)) (node (lf 3473693) (lf 8707529812508821061644) (lf 3473693) (lf 3473693))) (node (node (lf 12953329821) (lf 1135039060579942512) (lf 12953329821) (lf 12953329821)) (node (lf 99740291233316286277107722) (lf 9298275998224501112872) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584194637) (lf 860285396771553322) (lf 7584194637) (lf 7584194637)) (node (lf 3342675) (lf 1098955282677825548) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2751668233) (lf 89619861979152) (lf 8707809048879858073636) (lf 2751668233)) (node (lf 7315267597) (lf 8855391997673941401616) (lf 7315267597) (lf 7315267597)) (node (lf 8043744303020015894674) (lf 981890277923455040) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147447) (lf 1004423677276291154) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 107213658619944) (lf 1062963868517138480) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 981868288093667352) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555817037) (lf 105013292728328) (lf 53332555817037) (lf 53332555817037)) (node (lf 2023615) (lf 93465468026888) (lf 2023615) (lf 2023615))) (node (node (lf 10478164982626875818004) (lf 981891934036115520) (lf 1098987168515031110) (lf 10478164982626875818004)) (node (lf 565315) (lf 783718699374067752) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 1004410478975811604) (lf 7047258181) (lf 7047258181)) (node (lf 3375405) (lf 765688905688498188) (lf 3375405) (lf 3375405))) (node (node (lf 15369314469) (lf 6715317483540607893520) (lf 15369314469) (lf 15369314469)) (node (lf 59928820162629) (lf 8043645202929371578414) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175194347) (lf 122608700391472) (lf 16175194347) (lf 16175194347)) (node (lf 3473761) (lf 1098959680723943444) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597573) (lf 3178869) (lf 8707854076080038838292) (lf 1597573)) (node (lf 1384489) (lf 7084333429808762830864) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465358) (lf 8043744282121173909550) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153054011731837136) (lf 1062954527366152242) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 86321394720901) (lf 878304192119652376) (lf 93462246850602) (lf 86321394720901)) (node (lf 7583703087) (lf 6715371531134182948888) (lf 7583703087) (lf 7583703087)) (node (lf 117112149942421) (lf 9298140903429819285568) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615723) (lf 76969572139016) (lf 8389615723) (lf 8389615723))) (node (node (lf 7822122132367603810436) (lf 107214061273134) (lf 936857579513495608) (lf 7822122132367603810436)) (node (lf 66524279021593) (lf 783712102170083356) (lf 66524279021593) (lf 66524279021593)) (node (lf 121510733455517) (lf 129755190755336) (lf 121510733455517) (lf 121510733455517)) (node (lf 17248952513) (lf 107759119400968) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319067) (lf 117660831105102) (lf 9003002015344788996178) (lf 1319067)) (node (lf 1026937276495052932) (lf 864783492532666408) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781959) (lf 1004410480049553444) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 7305793435686459179020) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3441021) (lf 882795691481890852) (lf 2483134469)) (node (lf 57727112224777) (lf 9150404794865009737744) (lf 57727112224777) (lf 57727112224777)) (node (lf 62128917192781) (lf 8043645207327418089526) (lf 62128917192781) (lf 62128917192781)) (node (lf 9224480056519836713138) (lf 1004417079266902084) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187857) (lf 783715955829489692) (lf 891806191687614506) (lf 1187857)) (node (lf 62126769446929) (lf 9297942723055982067736) (lf 62126769446929) (lf 62126769446929)) (node (lf 16577650899) (lf 1135023662652096588) (lf 16577650899) (lf 16577650899)) (node (lf 14020102025499227553884) (lf 945837291111350280) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1253401) (lf 954870335600754742) (lf 7748524331441874059332) (lf 1253401)) (node (lf 12953542813) (lf 8043645193033766928412) (lf 12953542813) (lf 12953542813)) (node (lf 12987084341976450695248) (lf 882810539720867852) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3178773) (lf 1062970465587003400) (lf 3178773) (lf 3178773))) (node (node (lf 2214830105) (lf 1117010368419266646) (lf 2214830105) (lf 2214830105)) (node (lf 7047012361) (lf 92365419823144) (lf 7047012361) (lf 7047012361)) (node (lf 16040960235) (lf 1004400584578973734) (lf 16040960235) (lf 16040960235)) (node (lf 3375437) (lf 9002920912068589207564) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4765048839) (lf 756694357259911184) (lf 7674737337554715590692) (lf 4765048839)) (node (lf 1053944579064422562) (lf 9298023783451228373008) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102158438020456222141603906) (lf 9298023806540972556346) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028053) (lf 1062972120894373958) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1204243) (lf 1116999920441557020) (lf 990899676335603760) (lf 1204243)) (node (lf 2007219) (lf 963853888912982040) (lf 2007219) (lf 2007219)) (node (lf 51133398278219) (lf 1117024657037197390) (lf 51133398278219) (lf 51133398278219)) (node (lf 115457138689183988937637950) (lf 765703198936973320) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550643867) (lf 102265520914490) (lf 9003002007648207601732) (lf 12550643867)) (node (lf 1564855) (lf 963856088607408156) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 1004392886789505044) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 738667308461096972) (lf 3440927) (lf 3440927))) (node (node (lf 864779649611399312) (lf 6420151563962208682000) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1053962173196812426) (lf 819750796135940142) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104396091621) (lf 891817740988891178) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424599) (lf 738671709728833556) (lf 3424599) (lf 3424599)))) (node (node (node (lf 5033517067) (lf 981874338628845584) (lf 1098968476817358884) (lf 5033517067)) (node (lf 1433647) (lf 9150566924451595370512) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 1135012667535753280) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130775) (lf 1099000918718709842) (lf 16712130775) (lf 16712130775))) (node (node (lf 83418980732527781374738436) (lf 963862690173468712) (lf 1098993765584617520) (lf 83418980732527781374738436)) (node (lf 135801968418983) (lf 9150666008041444212760) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605909) (lf 122606686879752) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105473) (lf 107756703318024) (lf 2105473) (lf 2105473))) (node (node (lf 86322065875085) (lf 1080971125838446656) (lf 8707809069770579001418) (lf 86322065875085)) (node (lf 1614019) (lf 8855220874082240544808) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1004413777510744084) (lf 7852564549) (lf 7852564549)) (node (lf 3457327) (lf 7305676342096147333132) (lf 3457327) (lf 3457327))) (node (node (lf 56628540203047) (lf 7822122127965194256400) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928820162573) (lf 9298023799943902789678) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911023) (lf 122609640030256) (lf 16040911023) (lf 16040911023)) (node (lf 3162467) (lf 882786897804951572) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 7674593222366639472676) (lf 1597575)) (node (lf 57727112241189) (lf 8043564121643404345360) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750412365) (lf 1080959575597514798) (lf 53331750412365) (lf 53331750412365)) (node (lf 140753663541456) (lf 122608700391480) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 85771571798154) (lf 107212584878104) (lf 93465468076074) (lf 85771571798154)) (node (lf 35737416622097) (lf 8855193843688383250456) (lf 35737416622097) (lf 35737416622097)) (node (lf 16443416773) (lf 9150666030031676768320) (lf 16443416773) (lf 16443416773)) (node (lf 16980599027) (lf 936825693675814920) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838675991) (lf 981891932828155950) (lf 114356189265976) (lf 5838675991)) (node (lf 67623924949035) (lf 9150368772665060474908) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510666338460) (lf 860268902083624972) (lf 121510666338460) (lf 121510666338460)) (node (lf 3219847) (lf 936857579513495560) (lf 3219847) (lf 3219847))) (node (node (lf 1826977) (lf 131952334995534) (lf 1062970465587101788) (lf 1826977)) (node (lf 5302181895) (lf 8043645199630836695080) (lf 5302181895) (lf 5302181895)) (node (lf 66527500754985) (lf 1004413778584485924) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473729) (lf 882782499758440460) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 90166933192740) (lf 4630814725)) (node (lf 57728185999369) (lf 837748701971038224) (lf 57728185999369) (lf 57728185999369)) (node (lf 7583965201) (lf 981884780365316150) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867093) (lf 122608700686404) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82209907356971112272592904) (lf 878304192388087836) (lf 8707854088174666743850) (lf 82209907356971112272592904)) (node (lf 11289920815357227327522) (lf 7084387477402337886232) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 9076798001593970114710) (lf 1080983764853276748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050861) (lf 747687700647411720) (lf 17249050861) (lf 17249050861))) (node (node (lf 87971199107220) (lf 107214598307894) (lf 9002902928456405270596) (lf 87971199107220)) (node (lf 16980074653) (lf 9298023790048298139676) (lf 16980074653) (lf 16980074653)) (node (lf 12987084341976450596896) (lf 909832137485139980) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3375385) (lf 6051198665889813790732) (lf 3375385) (lf 3375385))) (node (node (lf 2214797329) (lf 1117012567442522202) (lf 2214797329) (lf 2214797329)) (node (lf 7047094281) (lf 963862685677174824) (lf 7047094281) (lf 7047094281)) (node (lf 16040943819) (lf 1004410480183771174) (lf 16040943819) (lf 16040943819)) (node (lf 3408207) (lf 9002947933666353479692) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355901063) (lf 878301992559493136) (lf 909817291662245924) (lf 13355901063)) (node (lf 3288686629) (lf 981863889644388368) (lf 3288686629) (lf 3288686629)) (node (lf 133605092925651) (lf 8855419042361449857082) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664461525) (lf 1004423676739420234) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5570453523) (lf 819747502097350696) (lf 936857579513495600) (lf 5570453523)) (node (lf 1351829) (lf 963853888912998424) (lf 1351829) (lf 1351829)) (node (lf 104576584825607806998102042) (lf 981902372954128470) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105567) (lf 1062940778772611080) (lf 2105567) (lf 2105567))) (node (node (lf 14698111115) (lf 1135014320964337722) (lf 7674755370644922777670) (lf 14698111115)) (node (lf 70922862534705) (lf 1080949679992864796) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925315) (lf 1004396185324437524) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 7748371178268217606156) (lf 3195173) (lf 3195173))) (node (node (lf 417827) (lf 684626313297985552) (lf 417827) (lf 417827)) (node (lf 44535388921869) (lf 837765193437495342) (lf 44535388921869) (lf 44535388921869)) (node (lf 138554573168874) (lf 990896932791222314) (lf 138554573168874) (lf 138554573168874)) (node (lf 3391835) (lf 945837291111579668) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13624254603) (lf 1080953530431176720) (lf 7305676356389798494246) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 1134986279256850448) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 46734814781461) (lf 1116998268757852224) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 1062972122370768988) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981046451145187332) (lf 107213658783784) (lf 129749620686896) (lf 10182981046451145187332)) (node (lf 1107989974220161174) (lf 6715371533333206204444) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 68725718605853) (lf 14965735432) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067521) (lf 6979715080) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506572181645) (lf 1135014321366990912) (lf 1062960569982451786) (lf 121506572181645)) (node (lf 1613893) (lf 819747496258879528) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1004423673115541524) (lf 15906676933) (lf 15906676933)) (node (lf 3195187) (lf 76969572433932) (lf 3195187) (lf 3195187))) (node (node (lf 88859811120682653817520134) (lf 6420223621556246741008) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59929625468941) (lf 95663954690094) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129722695761) (lf 129755190755376) (lf 62129722695761) (lf 62129722695761)) (node (lf 3309923) (lf 891794097059708948) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 155655) (lf 3375473) (lf 9002920916466635718676) (lf 155655)) (node (lf 100617059360903) (lf 756683907470262288) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523139655) (lf 981880382318821422) (lf 44535523139655) (lf 44535523139655)) (node (lf 111225898279995991999184944) (lf 1004411580500721714) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 42333143932939) (lf 878287699444989976) (lf 7674728331454972461094) (lf 42333143932939)) (node (lf 1071961176664260774) (lf 7084252369413516525592) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 8043744292016778559552) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 134155384815720) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86321931657349) (lf 1134999476013858856) (lf 909834881834975288) (lf 86321931657349)) (node (lf 66524816023607) (lf 8043537106642709839900) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555702301) (lf 122609103093768) (lf 53332555702301) (lf 53332555702301)) (node (lf 8657969217) (lf 108856349229064) (lf 8657969217) (lf 8657969217))) (node (node (lf 270359) (lf 119859854393420) (lf 9002956978249003581520) (lf 270359)) (node (lf 46734412128261) (lf 9297978760649094119464) (lf 46734412128261) (lf 46734412128261)) (node (lf 1099008066820014244) (lf 860278799299035172) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3506487) (lf 891789696731381772) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7158066364012550996100) (lf 3506553) (lf 765702100364902436) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 6863008529720864587792) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436465169) (lf 9298276001523035996206) (lf 5436465169) (lf 5436465169)) (node (lf 7986896979) (lf 122609640030264) (lf 7986896979) (lf 7986896979))) (node (node (lf 5301739535) (lf 107212585041944) (lf 936842186350592042) (lf 5301739535)) (node (lf 7583703081) (lf 7084333434206809341976) (lf 7583703081) (lf 7583703081)) (node (lf 9003002017000365523092) (lf 6443089996) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846250203) (lf 738671705165299720) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429659287) (lf 1116999921649516590) (lf 1098993765584617528) (lf 14429659287)) (node (lf 12550824107) (lf 7084387479601361141788) (lf 12550824107) (lf 12550824107)) (node (lf 1826911) (lf 860280996711710732) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 990906273405468680) (lf 3350935) (lf 3350935))) (node (node (lf 1237135) (lf 116561319559252) (lf 1237135) (lf 1237135)) (node (lf 126457193447558) (lf 92364211847208) (lf 126457193447558) (lf 126457193447558)) (node (lf 7584161833) (lf 105014367158308) (lf 7584161833) (lf 7584161833)) (node (lf 3260741) (lf 891789699013197836) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221666949) (lf 107212852977692) (lf 936838887815708708) (lf 13221666949)) (node (lf 1384612) (lf 864770298527350800) (lf 1384612) (lf 1384612)) (node (lf 16107839632) (lf 9150666024534118629430) (lf 16107839632) (lf 16107839632)) (node (lf 13724936101522781798484) (lf 1004413780866187334) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 114908697059469) (lf 107212853329948) (lf 108856349229104) (lf 114908697059469)) (node (lf 16308953267) (lf 864774696573861912) (lf 16308953267) (lf 16308953267)) (node (lf 16644751572) (lf 138546787385420) (lf 16644751572) (lf 16644751572)) (node (lf 16980484317) (lf 891802890870751240) (lf 16980484317) (lf 16980484317))) (node (node (lf 6107144219) (lf 864793393975787578) (lf 9002920942854914785348) (lf 6107144219)) (node (lf 138551351525532) (lf 85768350040092) (lf 138551351525532) (lf 138551351525532)) (node (lf 106994141370981130044981282) (lf 1004423672578670604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 7748299120674179547148) (lf 3375389) (lf 3375389))) (node (node (lf 6510092321) (lf 138551552344160) (lf 6510092321) (lf 6510092321)) (node (lf 50033081294923) (lf 1134999473396383784) (lf 50033081294923) (lf 50033081294923)) (node (lf 8389501035) (lf 1098983323579875366) (lf 8389501035) (lf 8389501035)) (node (lf 3227987) (lf 990868890815528972) (lf 3227987) (lf 3227987)))) (node (node (node (lf 22541666230281) (lf 864780748316999696) (lf 8707800041680603316260) (lf 22541666230281)) (node (lf 7315218445) (lf 1080943082922950672) (lf 7315218445) (lf 7315218445)) (node (lf 133605092909203) (lf 105558351380544) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023543) (lf 1004418179583852624) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 864783498371137576) (lf 990902974870536240) (lf 14161207443)) (node (lf 1499191) (lf 963853889584152600) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 1135043453861691488) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 891806189405683720) (lf 2056383) (lf 2056383))) (node (node (lf 51129237020685) (lf 963875879145463872) (lf 8707854103567829532742) (lf 51129237020685)) (node (lf 17248559265) (lf 6862972514117985091624) (lf 17248559265) (lf 17248559265)) (node (lf 1876069) (lf 105013293023252) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 6272640659568023879692) (lf 3211559) (lf 3211559))) (node (node (lf 1351717) (lf 9297843639466133225488) (lf 1351717) (lf 1351717)) (node (lf 51132458688525) (lf 864786791201767470) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584210991) (lf 105015306240048) (lf 7584210991) (lf 7584210991)) (node (lf 3375457) (lf 945837291111645204) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 8707800032884510294036) (lf 1138821)) (node (lf 8486285992611741450374) (lf 9297915697060171284496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 43435743043599) (lf 1135002771931119662) (lf 43435743043599) (lf 43435743043599)) (node (lf 111225898279994892218925104) (lf 990896933328093234) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 5167620109) (lf 878297595049787416) (lf 9003001991155533185062) (lf 5167620109)) (node (lf 3288719401) (lf 702645111196188696) (lf 3288719401) (lf 3288719401)) (node (lf 16443416787) (lf 981890278326222912) (lf 16443416787) (lf 16443416787)) (node (lf 140754200477940) (lf 747674506507681800) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14295441557) (lf 864786796906020910) (lf 107759119401016) (lf 14295441557)) (node (lf 35737953443865) (lf 9297915703657241051164) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725718556701) (lf 122610311200776) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050817) (lf 891820483057057800) (lf 17249050817) (lf 17249050817))) (node (node (lf 188431) (lf 138546787221539) (lf 1098992666073170000) (lf 188431)) (node (lf 116561454579844) (lf 8855274917277769089064) (lf 116561454579844) (lf 116561454579844)) (node (lf 6912794663) (lf 860285396368900132) (lf 6912794663) (lf 6912794663)) (node (lf 3391803) (lf 76972793724940) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3375485) (lf 765702103586127908) (lf 2483101701)) (node (lf 57727649128485) (lf 8043600150440423374864) (lf 57727649128485) (lf 57727649128485)) (node (lf 6510223437) (lf 864791189248278582) (lf 6510223437) (lf 6510223437)) (node (lf 16577880275) (lf 891820491177246788) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745239183) (lf 1135014318682636312) (lf 7674728333653995716650) (lf 11745239183)) (node (lf 35737416572945) (lf 783709904489005080) (lf 35737416572945) (lf 35737416572945)) (node (lf 12618104422856248672278) (lf 981901273039798348) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329366109) (lf 882786895388639240) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642887) (lf 878307492667850806) (lf 1099008059235991608) (lf 14429642887)) (node (lf 102816351084699) (lf 864776895597117468) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 1004400582834143244) (lf 778319) (lf 778319)) (node (lf 3457297) (lf 1062964968028782600) (lf 3457297) (lf 3457297))) (node (node (lf 1826959) (lf 117660831187030) (lf 1826959) (lf 1826959)) (node (lf 4765294601) (lf 1080956277062467624) (lf 4765294601) (lf 4765294601)) (node (lf 7315742795) (lf 860280998456541222) (lf 7315742795) (lf 7315742795)) (node (lf 3457353) (lf 8117477196528920117260) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1006706695) (lf 878285499884830736) (lf 7674728330355460833316) (lf 1006706695)) (node (lf 129205167055019) (lf 864770299735310352) (lf 129205167055019) (lf 129205167055019)) (node (lf 50033618231379) (lf 864793389479493690) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664576213) (lf 108864469794886) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 936836693155233932) (lf 981891931620196380) (lf 891820483057057840) (lf 936836693155233932)) (node (lf 8929061901273685835922) (lf 8855301930079440338968) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16644751512) (lf 963886874261880910) (lf 16644751512) (lf 16644751512)) (node (lf 1007735) (lf 90166933094408) (lf 1007735) (lf 1007735))) (node (node (lf 6107389979) (lf 954870335869190202) (lf 945863680867319876) (lf 6107389979)) (node (lf 516143) (lf 981870486714171420) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 1098983321835044876) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 9002677717688710758412) (lf 3490077) (lf 3490077))) (node (node (lf 10805780625) (lf 1135043458626453624) (lf 10805780625) (lf 10805780625)) (node (lf 128657491845314) (lf 6863008546213539004462) (lf 128657491845314) (lf 128657491845314)) (node (lf 8389501005) (lf 105014769418282) (lf 8389501005) (lf 8389501005)) (node (lf 3424597) (lf 9003074034455920082956) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79790579942186610048679940) (lf 107212048023568) (lf 990882084955062308) (lf 79790579942186610048679940)) (node (lf 7315169293) (lf 9150539902853831098384) (lf 7315169293) (lf 7315169293)) (node (lf 8929188018558074372242) (lf 105559559340096) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986667575) (lf 115461539561554) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 92369916117032) (lf 1098992666072973360) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 9298140881439586730008) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 122605478772744) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958111) (lf 1062942977795899400) (lf 1958111) (lf 1958111))) (node (node (lf 10478164982626875817996) (lf 105564055797824) (lf 8117504252211544850506) (lf 10478164982626875817996)) (node (lf 581699) (lf 7822203205952626606120) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 891817739512496148) (lf 7047258149) (lf 7047258149)) (node (lf 3391789) (lf 6567806579146423091212) (lf 3391789) (lf 3391789))) (node (node (lf 1026913085091496068) (lf 7084252365015470014480) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535388872717) (lf 864786792409727022) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194343) (lf 111063492804656) (lf 16175194343) (lf 16175194343)) (node (lf 3490145) (lf 7305793440084505690132) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138823) (lf 3277173) (lf 1062930883168501780) (lf 1138823)) (node (lf 26940786663461) (lf 783705505100316688) (lf 26940786663461) (lf 26940786663461)) (node (lf 100949364644900102929432590) (lf 963865984212058158) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753663541484) (lf 1098983324385181746) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 702640716170477700) (lf 864780748853870616) (lf 882798990016774186) (lf 702640716170477700)) (node (lf 35737416622121) (lf 6862945483724127797272) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832804037) (lf 1080969471202164800) (lf 14832804037) (lf 14832804037)) (node (lf 8389615707) (lf 882782497342062600) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237015) (lf 95668451000366) (lf 108858631045176) (lf 1237015)) (node (lf 11511308765289750265880) (lf 783712102304301084) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 139103053766813) (lf 129757338238984) (lf 139103053766813) (lf 139103053766813)) (node (lf 1157563659344281792) (lf 1062957271447273480) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1319063) (lf 119859854393422) (lf 1062964968028962898) (lf 1319063)) (node (lf 1630279) (lf 864783492666884136) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 891817740586237988) (lf 16577781927) (lf 16577781927)) (node (lf 3375425) (lf 7453367388276404027404) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630618117) (lf 3506557) (lf 891802890870849572) (lf 4630618117)) (node (lf 31339370061833) (lf 9297978747454954586128) (lf 31339370061833) (lf 31339370061833)) (node (lf 53331750395921) (lf 864791190456238134) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007157) (lf 1004418178778546244) (lf 2007157) (lf 2007157))) (node (node (lf 26939175837705) (lf 878297595318222876) (lf 8707755008982864412714) (lf 26939175837705)) (node (lf 91882494649641645491159056) (lf 7084369463003828371480) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14430134423) (lf 981902372551442508) (lf 14430134423) (lf 14430134423)) (node (lf 14020088513050675347548) (lf 81370839941128) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 31337759285257) (lf 963877534855512118) (lf 8117459212916736180292) (lf 31337759285257)) (node (lf 16980123835) (lf 864776896805077020) (lf 16980123835) (lf 16980123835)) (node (lf 12986944728738600452128) (lf 1004410478438940684) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3277077) (lf 1098999263142838280) (lf 3277077) (lf 3277077))) (node (node (lf 2214830097) (lf 1135024766928781398) (lf 2214830097) (lf 2214830097)) (node (lf 7047094341) (lf 1080956277062484008) (lf 7047094341) (lf 7047094341)) (node (lf 16846266603) (lf 105014500982822) (lf 16846266603) (lf 16846266603)) (node (lf 3391821) (lf 8117504218126684389388) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208351879) (lf 878294295977984016) (lf 891802893152731172) (lf 11208351879)) (node (lf 1053937981793255562) (lf 79170072313872) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102158438002440724053245970) (lf 102261024456762) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980582645) (lf 1099000917913403462) (lf 16980582645) (lf 16980582645))) (node (node (lf 1812111379) (lf 1135014318951071772) (lf 107759119401008) (lf 1812111379)) (node (lf 12013838485) (lf 981868287690899480) (lf 12013838485) (lf 12013838485)) (node (lf 67626206978123) (lf 8043744303011894837332) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105595) (lf 91262686642184) (lf 2105595) (lf 2105595))) (node (node (lf 14698127515) (lf 107214866743354) (lf 1062957271447568452) (lf 14698127515)) (node (lf 1564847) (lf 9298122869240100470812) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 860278798225293332) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 7231862344203410636812) (lf 3490079) (lf 3490079))) (node (node (lf 303139) (lf 6715299469142098378768) (lf 303139) (lf 303139)) (node (lf 44535388921925) (lf 9150404811357684154414) (lf 44535388921925) (lf 44535388921925)) (node (lf 1135039063399416036) (lf 909832139498405930) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3473751) (lf 8707601874500905631764) (lf 3473751) (lf 3473751)))) (node (node (node (lf 9597722763) (lf 981891930814890000) (lf 9003074047650059616292) (lf 9597722763)) (node (lf 26941189349415) (lf 9298140877041540218896) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327672045651) (lf 954868679756595264) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130743) (lf 120959097700444) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981046451145187346) (lf 963877533915988008) (lf 120953259130928) (lf 10182981046451145187346)) (node (lf 135801968320663) (lf 9298239960631389061144) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398294557) (lf 105014769303560) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067577) (lf 108856349163528) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361549) (lf 1116998271643877440) (lf 9002956974950468698186) (lf 10537361549)) (node (lf 1630403) (lf 9150368779262130241576) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 1004417076045676564) (lf 7852564517) (lf 7852564517)) (node (lf 3506479) (lf 765688909446594572) (lf 3506479) (lf 3506479))) (node (node (lf 88858040197222780681601030) (lf 702640713149677584) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59929625468997) (lf 95662746730542) (lf 59929625468997) (lf 59929625468997)) (node (lf 1080995317913796782) (lf 120959097602096) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3195235) (lf 8707745989688981749780) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1204363) (lf 3375481) (lf 8117315080136474017828) (lf 1204363)) (node (lf 31339370061863) (lf 783705506442493968) (lf 31339370061863) (lf 31339370061863)) (node (lf 62127843434573) (lf 1116988373153349678) (lf 62127843434573) (lf 62127843434573)) (node (lf 140753663525072) (lf 122608834625592) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 85771370446980) (lf 107212584894488) (lf 1062942977795948586) (lf 85771370446980)) (node (lf 62126769446959) (lf 9150341748868272947224) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295802005) (lf 9298239982621621616704) (lf 14295802005) (lf 14295802005)) (node (lf 16980599019) (lf 990868890009567240) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838921751) (lf 95668451147822) (lf 1062963868517138488) (lf 5838921751)) (node (lf 11584834533905444192282) (lf 7084369465202851627036) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1135028616763703452) (lf 1004384090159480844) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3260675) (lf 108858631045128) (lf 3260675) (lf 3260675))) (node (node (lf 1269911) (lf 131954482479182) (lf 1098999263142936668) (lf 1269911)) (node (lf 6912925767) (lf 864783493874843688) (lf 6912925767) (lf 6912925767)) (node (lf 66528037642341) (lf 945860936114782244) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506497) (lf 8707745985290935238668) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 3408255) (lf 1062939679261065252) (lf 10000375941)) (node (lf 11342758052) (lf 8855274904083629555728) (lf 11342758052) (lf 11342758052)) (node (lf 62128917192721) (lf 100062001201206) (lf 62128917192721) (lf 62128917192721)) (node (lf 112434676557187077582389332) (lf 1062957277017636932) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 82209907429028706310520840) (lf 864780749122306076) (lf 9003001993354556440618) (lf 82209907429028706310520840)) (node (lf 11289920813158002606098) (lf 837753100017549336) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16711868629) (lf 1117012562409111628) (lf 16711868629) (lf 16711868629)) (node (lf 17249050845) (lf 765702099425329160) (lf 17249050845) (lf 17249050845))) (node (node (lf 1269787) (lf 1080963977066709046) (lf 7674755369545411149892) (lf 1269787)) (node (lf 1581213) (lf 85767142080540) (lf 1581213) (lf 1581213)) (node (lf 843877) (lf 1004413776973873164) (lf 843877) (lf 843877)) (node (lf 3408153) (lf 666609713886167052) (lf 3408153) (lf 3408153))) (node (node (lf 4362346521) (lf 1135026965952036954) (lf 4362346521) (lf 4362346521)) (node (lf 1477237857751449668) (lf 981877084186689576) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 16040943787) (lf 1004413778718703654) (lf 16040943787) (lf 16040943787)) (node (lf 3440975) (lf 8117513225325939146764) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13356032135) (lf 837748699420712976) (lf 8707773020082839044132) (lf 13356032135)) (node (lf 3288686605) (lf 79171280273424) (lf 3288686605) (lf 3288686605)) (node (lf 118211795902611) (lf 1080966172667281466) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980549861) (lf 122609103339594) (lf 16980549861) (lf 16980549861))) (node (node (lf 10134659219) (lf 878301994170105896) (lf 990900775847247920) (lf 10134659219)) (node (lf 2007205) (lf 1080947480969461784) (lf 2007205) (lf 2007205)) (node (lf 9224371956933029675210) (lf 1080981565830070358) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105535) (lf 93461709930504) (lf 2105535) (lf 2105535))) (node (node (lf 14698373275) (lf 105564055633984) (lf 7748542346939895201862) (lf 14698373275)) (node (lf 11806208975238511067168) (lf 1116978477548699676) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1925283) (lf 105013292957716) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 8117306059743079727116) (lf 3260709) (lf 3260709))) (node (node (lf 1351843) (lf 8043465042451602014224) (lf 1351843) (lf 1351843)) (node (lf 51132458688581) (lf 837765194645454894) (lf 51132458688581) (lf 51132458688581)) (node (lf 138554371817700) (lf 1004423674591936554) (lf 138554371817700) (lf 138554371817700)) (node (lf 3473755) (lf 990873288056373268) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11476787339) (lf 1080971122617221136) (lf 91263223595046) (lf 11476787339)) (node (lf 91277957943849737030778894) (lf 9150666003643397701648) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327135158293) (lf 1135012667535769664) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577650871) (lf 1098999268176199772) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321931657363) (lf 1080956280485314600) (lf 1099008059235991600) (lf 86321931657363)) (node (lf 1107989974220062870) (lf 6862945485923151052828) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332555767885) (lf 107764957872136) (lf 53332555767885) (lf 53332555767885)) (node (lf 8658034801) (lf 129749620228104) (lf 8658034801) (lf 8658034801))) (node (node (lf 14832345237) (lf 13086867532) (lf 9003074068540780544074) (lf 14832345237)) (node (lf 5704884293) (lf 7822239234749645635624) (lf 5704884293) (lf 5704884293)) (node (lf 15906676901) (lf 122605479460884) (lf 15906676901) (lf 15906676901)) (node (lf 3309875) (lf 76972793659404) (lf 3309875) (lf 3309875))) (node (node (lf 100617059377319) (lf 6715371526736136437776) (lf 100617059377319) (lf 100617059377319)) (node (lf 100344827939109294114947140) (lf 1080959575597350958) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722695729) (lf 129757338239024) (lf 62129722695729) (lf 62129722695729)) (node (lf 3342691) (lf 8707754996888236507156) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 155659) (lf 3408241) (lf 7748569341049868779540) (lf 155659)) (node (lf 127005875364007) (lf 756683908678221840) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028331806795) (lf 95663954706478) (lf 61028331806795) (lf 61028331806795)) (node (lf 111225344864161882050265136) (lf 909832140035276850) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1946296333) (lf 756694357796782104) (lf 936839988938145830) (lf 1946296333)) (node (lf 1071961176664260750) (lf 702645109854011416) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544308438262509879364) (lf 8855401031261475225664) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13872528070710259515496) (lf 1099008064269221996) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10537345173) (lf 1135014319756378152) (lf 936856480001851448) (lf 10537345173)) (node (lf 31339772715033) (lf 756690505747988508) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725987057693) (lf 115461539381256) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657838145) (lf 114354578456584) (lf 8657838145) (lf 8657838145))) (node (node (lf 270351) (lf 13087014988) (lf 990906274210873424) (lf 270351)) (node (lf 97926681115943859833552900) (lf 7084387486198430908456) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 1004393987374891044) (lf 7449944167) (lf 7449944167)) (node (lf 3522871) (lf 909804095509299212) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 3539321) (lf 7305676355290286866468) (lf 1089541)) (node (lf 57727112241161) (lf 7084369458605781860368) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192783) (lf 7084387493895012302902) (lf 62128917192783) (lf 62128917192783)) (node (lf 8255332403) (lf 120959097602104) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301985295) (lf 1080953530968047640) (lf 93465468141610) (lf 5301985295)) (node (lf 4362477585) (lf 783709903146827800) (lf 4362477585) (lf 4362477585)) (node (lf 1761367) (lf 131948912164940) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 765693303332175880) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159251) (lf 1135014320159031342) (lf 1062970465587003448) (lf 12282159251)) (node (lf 16845856947) (lf 837755297698627612) (lf 16845856947) (lf 16845856947)) (node (lf 794719) (lf 105012756086796) (lf 794719) (lf 794719)) (node (lf 3178761) (lf 114356189265928) (lf 3178761) (lf 3178761))) (node (node (lf 1564823) (lf 1117009268907638868) (lf 1564823) (lf 1564823)) (node (lf 1035945575395639430) (lf 963862685006004264) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121032745) (lf 1062954526426628132) (lf 8121032745) (lf 8121032745)) (node (lf 3293509) (lf 8707754992490189996044) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221798021) (lf 107214597963811) (lf 90166933258276) (lf 13221798021)) (node (lf 1400875) (lf 7822284257551779889168) (lf 1400875) (lf 1400875)) (node (lf 16107839632) (lf 864793388137316410) (lf 16107839632) (lf 16107839632)) (node (lf 13724936103172250566740) (lf 945864786217418822) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 114909770817677) (lf 954870333855924252) (lf 114354578456624) (lf 114909770817677)) (node (lf 16308986035) (lf 7896071238244798824472) (lf 16308986035) (lf 16308986035)) (node (lf 14363033752) (lf 1117024657037197388) (lf 14363033752) (lf 14363033752)) (node (lf 9445872513900345131228) (lf 909817289648668680) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6107127827) (lf 878307492936286266) (lf 936856481612562500) (lf 6107127827)) (node (lf 532543) (lf 1080949679992700956) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 105012756545548) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 8117234002149041668108) (lf 3391773) (lf 3391773))) (node (node (lf 10805813401) (lf 1117024659922944112) (lf 10805813401) (lf 10805813401)) (node (lf 58829174317131) (lf 9150666016837537234984) (lf 58829174317131) (lf 58829174317131)) (node (lf 68727060930637) (lf 1099000915765919782) (lf 68727060930637) (lf 68727060930637)) (node (lf 3277139) (lf 8707854071681992327180) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1677860873) (lf 878307490117713936) (lf 8117513238520078680100) (lf 1677860873)) (node (lf 3288637453) (lf 1116971880478785552) (lf 3288637453) (lf 3288637453)) (node (lf 133605361344659) (lf 954868679756578880) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147507) (lf 122609505992784) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161240211) (lf 864783491928686632) (lf 1062960569982206000) (lf 14161240211)) (node (lf 31339772796967) (lf 8855401009271242670104) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 105012755791880) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 936842186350477320) (lf 2023663) (lf 2023663))) (node (node (lf 10477894764999764770828) (lf 963877535526600768) (lf 9003002008747719229510) (lf 10477894764999764770828)) (node (lf 140750441922720) (lf 7084333443002902364200) (lf 140750441922720) (lf 140750441922720)) (node (lf 7315726437) (lf 122605479067668) (lf 7315726437) (lf 7315726437)) (node (lf 3227943) (lf 747674507178983436) (lf 3227943) (lf 3227943))) (node (node (lf 10773348921001831055364) (lf 6198808649475800924176) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59928551710733) (lf 7822284274044454305838) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960495) (lf 12818251824) (lf 7449960495) (lf 7449960495)) (node (lf 3408225) (lf 990873288056438804) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 8707809040083765051412) (lf 1204357)) (node (lf 8486322021408760414342) (lf 6715398548333900709904) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 61028197556239) (lf 954858784957300782) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192107217) (lf 1004423675128807474) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 81000833945388945089052676) (lf 878301993096364056) (lf 1062940778773151782) (lf 81000833945388945089052676)) (node (lf 4362477615) (lf 8855139800492854706200) (lf 4362477615) (lf 4362477615)) (node (lf 14295916693) (lf 8855419045659984740416) (lf 14295916693) (lf 14295916693)) (node (lf 2056315) (lf 765688905285599240) (lf 2056315) (lf 2056315))) (node (node (lf 10537312389) (lf 878307492130979886) (lf 1062957271447273528) (lf 10537312389)) (node (lf 66524816023593) (lf 6715398554930970476572) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718491165) (lf 12818645000) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249018097) (lf 936856480001851400) (lf 17249018097) (lf 17249018097))) (node (node (lf 516119) (lf 138551552344140) (lf 9003074071839315427408) (lf 516119)) (node (lf 125357547602052) (lf 9150422822457658785832) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911047) (lf 105014366765092) (lf 16040911047) (lf 16040911047)) (node (lf 3506491) (lf 1062926485121597452) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630585349) (lf 3391869) (lf 8707628904894762926116) (lf 4630585349)) (node (lf 31338833158153) (lf 819734303461523472) (lf 31338833158153) (lf 31338833158153)) (node (lf 7583965261) (lf 7822284278442500816950) (lf 7583965261) (lf 7583965261)) (node (lf 16846315731) (lf 1004411581708681284) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222795) (lf 756694358065217564) (lf 882798992432857130) (lf 11745222795)) (node (lf 62126769446953) (lf 8855220865286147522584) (lf 62126769446953) (lf 62126769446953)) (node (lf 12618104422856248573974) (lf 116554675683404) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792889672658419804) (lf 891794094777597960) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429905047) (lf 107214598144054) (lf 7453376426261984362564) (lf 14429905047)) (node (lf 9224227823600260169882) (lf 7822284264148849655836) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827035) (lf 105012756152332) (lf 1827035) (lf 1827035)) (node (lf 3490065) (lf 1098993765584617480) (lf 3490065) (lf 3490065))) (node (node (lf 8191210140627507527822) (lf 1080981569252753494) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7047094343) (lf 1116985074618302504) (lf 7047094343) (lf 7047094343)) (node (lf 7315742763) (lf 105014500917286) (lf 7315742763) (lf 7315742763)) (node (lf 3162443) (lf 909804097522712588) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2617319431) (lf 734172510832263184) (lf 882795693897973796) (lf 2617319431)) (node (lf 129204361715851) (lf 8855301925681393827856) (lf 129204361715851) (lf 129204361715851)) (node (lf 63228026216531) (lf 8855301948771138011194) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662549) (lf 122608834904134) (lf 16443662549) (lf 16443662549))) (node (node (lf 114359947894926) (lf 107212853477404) (lf 936856480001851440) (lf 114359947894926)) (node (lf 1466533) (lf 9150449835259330035736) (lf 1466533) (lf 1466533)) (node (lf 16644735128) (lf 131948912312398) (lf 16644735128) (lf 16644735128)) (node (lf 1007727) (lf 1062939679260966920) (lf 1007727) (lf 1007727))) (node (node (lf 10537361555) (lf 963877535123947578) (lf 8707809066472044118084) (lf 10537361555)) (node (lf 1581247) (lf 954848889352650780) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 1099000914021089292) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 6272631652368769122316) (lf 3522845) (lf 3522845))) (node (node (lf 12953329817) (lf 5756068777307456864272) (lf 12953329817) (lf 12953329817)) (node (lf 119860392116362) (lf 7084369475098456277038) (lf 119860392116362) (lf 119860392116362)) (node (lf 110016824881924623630630988) (lf 882810541734133802) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3359063) (lf 738671705970737172) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2885787659) (lf 954870333050617872) (lf 8707854084876131860516) (lf 2885787659)) (node (lf 1351139265060618252) (lf 9298113855443775946768) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 8929206034056095482002) (lf 1080969471202000960) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 122609640210514) (lf 16712130803) (lf 16712130803))) (node (node (lf 15944596496403) (lf 107213658636328) (lf 990907372917112880) (lf 15944596496403)) (node (lf 93696104730989123407757334) (lf 1080947480969609240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 105014366601224) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958079) (lf 1098971775351734280) (lf 1958079) (lf 1958079))) (node (node (lf 10478164980977407000588) (lf 107215269396544) (lf 8707800062571324244042) (lf 10478164980977407000588)) (node (lf 614467) (lf 8043564134837543878696) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 1004411578487455764) (lf 7852630117) (lf 7852630117)) (node (lf 3359023) (lf 765688906225369100) (lf 3359023) (lf 3359023))) (node (node (lf 1368103) (lf 702640711807500304) (lf 1368103) (lf 1368103)) (node (lf 59929625501773) (lf 8855301942174068244526) (lf 59929625501773) (lf 59929625501773)) (node (lf 16175194287) (lf 122609103093808) (lf 16175194287) (lf 16175194287)) (node (lf 3514795) (lf 7453367392674450538516) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3309941) (lf 1098959680724336660) (lf 1204359)) (node (lf 31338833174565) (lf 783705505234534416) (lf 31338833174565) (lf 31338833174565)) (node (lf 1712209) (lf 981880382721572910) (lf 1712209) (lf 1712209)) (node (lf 132507124990160) (lf 1099000916571226162) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 702640716170477700) (lf 878307490654584856) (lf 891806189405732906) (lf 702640716170477700)) (node (lf 26941189333009) (lf 7084306412609045069848) (lf 26941189333009) (lf 26941189333009)) (node (lf 16443482325) (lf 1116998268757999680) (lf 16443482325) (lf 16443482325)) (node (lf 8389615675) (lf 891789696731021320) (lf 8389615675) (lf 8389615675))) (node (node (lf 1677910035) (lf 107214061289518) (lf 1062960569982206008) (lf 1677910035)) (node (lf 1531963) (lf 783712103512260636) (lf 1531963) (lf 1531963)) (node (lf 139103053717661) (lf 134153237331976) (lf 139103053717661) (lf 139103053717661)) (node (lf 3162371) (lf 1098986069003108360) (lf 3162371) (lf 3162371))) (node (node (lf 1319055) (lf 10939531342) (lf 1098993765584797778) (lf 1319055)) (node (lf 5839118407) (lf 7822284270745919422504) (lf 5839118407) (lf 5839118407)) (node (lf 15503777959) (lf 1004411579561197604) (lf 15503777959) (lf 15503777959)) (node (lf 3408193) (lf 7674728317161321299980) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483200005) (lf 3539325) (lf 936838887815643172) (lf 2483200005)) (node (lf 57728186064937) (lf 7084387473004291375120) (lf 57728186064937) (lf 57728186064937)) (node (lf 7584096337) (lf 8855301946572114755638) (lf 7584096337) (lf 7584096337)) (node (lf 68727597867123) (lf 1004423676336767044) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 44533509398537) (lf 878301993364799516) (lf 8117477213021594533930) (lf 44533509398537)) (node (lf 1466419) (lf 8855256894083166552088) (lf 1466419) (lf 1466419)) (node (lf 16577650887) (lf 117654187327564) (lf 16577650887) (lf 16577650887)) (node (lf 14020102025498824900700) (lf 1062930883167813640) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10330428900450345598996) (lf 981891933365026870) (lf 891820485338775620) (lf 10330428900450345598996)) (node (lf 1532061) (lf 8855301932278463594524) (lf 1532061) (lf 1532061)) (node (lf 12987084341976450695200) (lf 891817738975625228) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293461) (lf 129749620686856) (lf 3293461) (lf 3293461))) (node (node (lf 4362346525) (lf 119859854442586) (lf 4362346525) (lf 4362346525)) (node (lf 5436383241) (lf 1134999473396236328) (lf 5436383241) (lf 5436383241)) (node (lf 15906726091) (lf 122606687027238) (lf 15906726091) (lf 15906726091)) (node (lf 3457357) (lf 936825695286984716) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355835527) (lf 783715955024183312) (lf 8707755005684329529380) (lf 13355835527)) (node (lf 1053944578863022218) (lf 954842291477512208) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102158438020455122562727954) (lf 1135009369000869946) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712114405) (lf 1004417079669555274) (lf 16712114405) (lf 16712114405))) (node (node (lf 3422724115) (lf 783718705078321192) (lf 1062957271447273520) (lf 3422724115)) (node (lf 16443138213) (lf 83569326784536) (lf 16443138213) (lf 16443138213)) (node (lf 104576584825608357357961242) (lf 981901273442500692) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105591) (lf 990883183660941320) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 1080971125435793466) (lf 1098986069003403332) (lf 12550627475)) (node (lf 1581121) (lf 981870487116922908) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 1004393986301149204) (lf 1892515) (lf 1892515)) (node (lf 3522847) (lf 7305649320498383061004) (lf 3522847) (lf 3522847))) (node (node (lf 319523) (lf 6862873421732043227152) (lf 319523) (lf 319523)) (node (lf 51132727140427) (lf 9297978763947629002798) (lf 51132727140427) (lf 51132727140427)) (node (lf 1135039063399416036) (lf 1004413778987139114) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3490135) (lf 882786895388868628) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10403029131) (lf 89619862126608) (lf 765703199339659302) (lf 10403029131)) (node (lf 26941189316623) (lf 1080943082923098128) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132995624981) (lf 105559559356480) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 122610311299164) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182981044251920580612) (lf 981877088682983464) (lf 1062970465587003440) (lf 10182981044251920580612)) (node (lf 855784546461073558) (lf 9298275989428408090648) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 68725718605901) (lf 12818186248) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658067569) (lf 114354578391048) (lf 8658067569) (lf 8658067569))) (node (node (lf 10805813389) (lf 1116999922857476160) (lf 8707854105766852788298) (lf 10805813389)) (node (lf 1663171) (lf 9297942731852075089960) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 1004418175557320724) (lf 6778560549) (lf 6778560549)) (node (lf 3244337) (lf 8707628891700623392780) (lf 3244337) (lf 3244337))) (node (node (lf 88859811120685952419553314) (lf 8855139796094808195088) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 51132458639373) (lf 954858784151928878) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974385) (lf 122610311200816) (lf 1974385) (lf 1974385)) (node (lf 3228003) (lf 7453376399873705295892) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1335435) (lf 3408249) (lf 747687705076613156) (lf 1335435)) (node (lf 26940786663433) (lf 8855220860888101011472) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535523155985) (lf 1135002771931267118) (lf 44535523155985) (lf 44535523155985)) (node (lf 1990771) (lf 111063492804664) (lf 1990771) (lf 1990771))) (node (node (lf 85771571798148) (lf 963859940656201752) (lf 7231925411090868355114) (lf 85771571798148)) (node (lf 62125695688721) (lf 9297915701458217795608) (lf 62125695688721) (lf 62125695688721)) (node (lf 16443416725) (lf 9298276011418640646208) (lf 16443416725) (lf 16443416725)) (node (lf 16980599003) (lf 76972793364488) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893331) (lf 107214061436974) (lf 1098992666072973368) (lf 10268893331)) (node (lf 11585104751532957909034) (lf 819740899189112860) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 138553297944732) (lf 860277698176778252) (lf 138553297944732) (lf 138553297944732)) (node (lf 3285391) (lf 1062958370958917640) (lf 3285391) (lf 3285391))) (node (node (lf 1269903) (lf 136352529055822) (lf 9003074078436385194076) (lf 1269903)) (node (lf 5839052807) (lf 8855301938875533361192) (lf 5839052807) (lf 5839052807)) (node (lf 8121032805) (lf 1004418176631062564) (lf 8121032805) (lf 8121032805)) (node (lf 3522881) (lf 9002893890470824935436) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 3441023) (lf 1098968476816900132) (lf 11074117765)) (node (lf 11342758052) (lf 9150422809263519252496) (lf 11342758052) (lf 11342758052)) (node (lf 1966289) (lf 1116992771199696950) (lf 1966289) (lf 1966289)) (node (lf 13724936103172250681444) (lf 1062972120760156228) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 82209907429036952849072140) (lf 878307490923020316) (lf 1062942977796407338) (lf 82209907429036952849072140)) (node (lf 11289920815357025861650) (lf 8855274908481676066840) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14430150809) (lf 1135026961187029068) (lf 14430150809) (lf 14430150809)) (node (lf 139104664527069) (lf 90163174998024) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1946378259) (lf 1080971125167358006) (lf 7748542345840383574084) (lf 1946378259)) (node (lf 2072769) (lf 954848888547278876) (lf 2072769) (lf 2072769)) (node (lf 942181) (lf 1004417075508805644) (lf 942181) (lf 942181)) (node (lf 3424537) (lf 7305577262904345001996) (lf 3424537) (lf 3424537))) (node (node (lf 6509830169) (lf 131952334995552) (lf 6509830169) (lf 6509830169)) (node (lf 1477224662940811272) (lf 8855419032465845207080) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 16846250155) (lf 1004418176765280294) (lf 16846250155) (lf 16846250155)) (node (lf 3457359) (lf 945832894541742092) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13745036271623) (lf 837759150552727568) (lf 7748569349845961801764) (lf 13745036271623)) (node (lf 7315267627) (lf 1080943082922934288) (lf 7315267627) (lf 7315267627)) (node (lf 133605361361107) (lf 1116994970223116346) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980549845) (lf 1062960575552520266) (lf 16980549845) (lf 16980549845))) (node (node (lf 10403094675) (lf 837761900606865448) (lf 108858631045168) (lf 10403094675)) (node (lf 2007189) (lf 1134990677303214104) (lf 2007189) (lf 2007189)) (node (lf 8191345281055680184474) (lf 9150666042126304673878) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056439) (lf 801734195516096520) (lf 2056439) (lf 2056439))) (node (node (lf 8043618171440365453450) (lf 107215269232704) (lf 9002920943954426413126) (lf 8043618171440365453450)) (node (lf 11806492703664705568800) (lf 9150666010240467468316) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990851) (lf 122605479002132) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 738667311682322444) (lf 3309861) (lf 3309861))) (node (node (lf 1368227) (lf 684626314640162832) (lf 1368227) (lf 1368227)) (node (lf 59928551710789) (lf 8855274920576303972398) (lf 59928551710789) (lf 59928551710789)) (node (lf 138554573168868) (lf 105014769811498) (lf 138554573168868) (lf 138554573168868)) (node (lf 3490139) (lf 1062930883168043028) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11476885643) (lf 1116999919636250640) (lf 936839987327270950) (lf 11476885643)) (node (lf 96218744414351) (lf 9298239956233342550032) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045637) (lf 7896161332227578953792) (lf 64327672045637) (lf 64327672045637)) (node (lf 9150697582724241866934) (lf 1099000919389798492) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268876947) (lf 1080956277062393896) (lf 7674728338052042227762) (lf 10268876947)) (node (lf 9076653868811560468630) (lf 7084306414808068325404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057749) (lf 122608700391432) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658034785) (lf 990889780730806280) (lf 8658034785) (lf 8658034785))) (node (node (lf 14832345229) (lf 116553870311459) (lf 8117513262709334491216) (lf 14832345229)) (node (lf 6778626117) (lf 819747497601056808) (lf 6778626117) (lf 6778626117)) (node (lf 16443547845) (lf 1062954525352886292) (lf 16443547845) (lf 16443547845)) (node (lf 3326259) (lf 1062926485121531916) (lf 3326259) (lf 3326259))) (node (node (lf 96218610196615) (lf 6862945479326081286160) (lf 96218610196615) (lf 96218610196615)) (node (lf 100344237589254090412032012) (lf 1116988373153185838) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722499121) (lf 134153237332016) (lf 62129722499121) (lf 62129722499121)) (node (lf 3211625) (lf 7748542319452104507412) (lf 3211625) (lf 3211625)))))))
set_option maxRecDepth 524288 in
private def p28692 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x48928fec70723f948661bb9218a43f18c490f520586ee48128f1c36b23c546f61bb91bc871f0dcc1c752038a5e480a8ebc35523ad4a1e02091c6a37f14548df482b808a20aa142c35505090a2e1aa828a84a30784128425583c20952129c1e104a5137629784dc871b0dcc1c6438b86e60e2a1e7c377079d0f361bb83cc85f30d4c17c42fd86a60bf217fc35305fd0cbe1a8832e841f077c107420b83be082a108c1df0421095e0f08256a36701f48d9446f86f211ba235c37908d508260ef8208897714c425d42f786a60bda17dc35305f50b360f182cc84b3078412c43a786ea0e9a1d2c37507490e861ba83a087470dd41d143d186ee0f421e9c37707a5139629784e489c314bc27044df8a5e137a271c52f09c549d61ba9274a48715f490d446986f211a291bc1e1246d15862b09242a3cf0d4c8f34391808a0e42942c5ef0c35488e15e922301f11d1e29385370fce20c43a383490286477c0b680a101060322941c13725031fa439fc8230e7d1f5e3f787d68f07208c3c1527f80aa06ba93ec5ef0c2949ee0e680cea4f31cdc40b43938af60e4a93bc5d10ba6158a8e9c15b23a549d602e8597074d49ce05880af004949c628081b90de646a409e816924264942937c0130a9a027a936c55500360832935c3530cea048c17d52698a4e1c1c29b526785460a94527525d8e0e1404078925124264972932c2a5051a0a8c64d8bf114a2498e1aa80ad23ad49760db814302d54536242847d22991f4637f852b24ba11343ec87db107620c43f287d10a6e061425652618dfe1404928925f83721fc40b5874f8f421d3a923c1c5248d49760a68699089a135a92dc1cd027514ee293853aa4b314c426252578bda17ac2b1525586a6048c17b52538fd220864118820a4a3149c0dc85010a6d2de69288b79152e0c145494b7986220c2c5bc525186260c241878ab4a49f493c444831111d1493e189830f112d48fe1ef83f91f6548ae2c1922a953b48fc54e50d9a1b23f8423d90f2a49b49345ae84fd16914936280850b1985492e38591fb247a158a924c90312ee0c3445552478a4e1c1c29b9245a3fe46e2921c5550036083a920c193033a04ea91fd23f061a0c0c5c1523f97420c1c61c4ab9833606a409d4a9d95722a741808ace88d314bc2988468a47b16542c886f0857b076c15e523b838e04ea8fdc70b23f511b61bc846ca47323bc44e830d12c148de2e0808104ad0a261aa8288a46717cc2f885629f5b3eb49198f9907be3f1a919cfad24660f747ce523583ba0bec108523387c63eb67d88fad07ea3e52664ccbb199213b4660523187ca0f848a8522f8ae20e1a3d3c7e30f4d1cde3f18736a45b1ea439cc7930e7148ae023809ea293165c8a443618df20d1c0e28360a45317942e48608a44f1bec1af52258a4e1c0c21e8538a4471de4399520fa41e1c24378522186ea14c41d3477990521de2068c5c90b963312065c0d1032e032a90fc0e908dd0bb61a582eca3fb0d1c8fe521d86ea015c1d3521b807e027a90cc07b079d485e2988129004a053c0d7476f90761dba90ac5270a7205a4909c7e7242320c43a3520f8d3a1a6c2b141ed83a202b4067409f83ba07b204dc09b001a027a106c1df041946f603d83d0a293077c8de50e3a1d60f7c8714367869e1c441b34fa99f524524904913c9f533ea41f083df1f713ea68b783f91f5148361a78366a417051426c520987ce0f7c7cb52078bca0a64305520580f60f4a901c6a108be1382900c527038a47f429c91ff8f3a1fb63f787eca3fb07141b140dd807a037401251fb8bd61bc21c7c045071d47e605681d1019147de24280d701f147d62b681e6a3e7058429051f183aa1d640f351ef82fe02728f6c54d0a8e0e928f5c6ad090619128f4c329035d200640d8800a3cf19f409782fa8f5f1ebc41487a2a3cb0084006838ea3c715cc01c8485070d478623e80d901f1477e0dc81910a6e1d4441d87e4a3bb03e48edc75d0e6b200c39a51d9832e065414486e705f9475e2f78288a3ab0d2c08c866b05de1a2c3c0883b1039474e34f84e0a3a3474413482671d414746745826b1d9d473e03c80948c3b0ddc8e746178c2e1b6430e51cf8b8202041e840df85ba3faa06ec0df01ba06ba8e6c7791052204a143c355050d472e091813aa1a704a40d747ff90521eba3a5c74b0f6f20343db439186e60e423e3c3e321a51e2609281ae8e4b1c943c4471f8e3e1f1a38dc71b0ffd20ae1b9849d07191dee1b98583071d1d963b2882b0ef5128e4158764872315fc251839085070d5414151c986e60e428e2d1c51ebd1d8e4148762a38f0dcc1c751c58b063e6a396c7eb0bbf2034396412d8392024c0c04129825204b401245db8bbe15242ed51c38256049c01251c18242047c01251bf8d3e0554270429b81460a6c06051bd80ba083a8ddc78b107620b28dcc34706c102e604380b8a36f3ddc7b5826d21393dde134826704b63dda8dacf51207a099481151b383be09fc128503fa0ea40fc1358f62a36318042ff912aa20b46c488b83f9220946c61f383e1221d18f62b486850c7946be0ef801b0aaa08428d5d1ab235b10bc21b8423194946ae2188cc10872297a218c42d0862106453151a98dba1b6c8d3c05500b206ba014d1a5234e00a40168f3aa34f469475280331d1146960158031006e3a2a8d1c1c506bd) (q (ReplayFast.packedGroup 6 0x13b4359537184c2362a99cc11d26714b4e12492d2a6df0c8c9b791b8a55b092434c814d255a0c8c9b7c78d0f2d4db603c936b8b7209529b4cc97084231ea9b3cc1d0842302a9b2c1c525594d8e21b8cc70836334a9b0c2a3010e3d429afc1430d3213bc9aec32326b74bcc0b65359814a06d4214930726af1cb405f53558162081414452318a4e046c918853aa6a70a0c0d282fea6a3019c09c45bf8b7e095a875c44921d54d3e0dc8433260d4d3634a86b2a6974d2c5ae850f19854d2e283850316914d26141824b23850b261649272a68f104c9a2c7bf0fd54d0e27f81bf26834a2493286b0a67f02940518c0aa5971be4965533da4e60a2299dc37906ee137a99cc66d05d91cf639e8166a42b1bdc0da85c9010e485297cd2f90f794cce90686d70db24cca99bc74f02d94bce3a6878e906f050c34b883702d947de2e482ab087a1be491292f30fd61b3c8fb533586921e2c3918321022a0adc17d44d7828a135a3fac71b0fe94cc60fe828505061b9c998533383fa0a24998c1a505f94cbe0f78242a65b01041c9532ba4ca4a22994c19f019d4c9e908816ca54f071495350e3a1c6433a992c7d30fd14c8e3ed87e6a64346e40b6874d0f394c7e05280bea63b4b6498dc7cf0fca14ea98cc14f02a2009298bc4bb0912133a98ac11902711cc63ed87ba8b4b169403487308cef19dc3785313878a4c462f48412a61f1bec8dc530d8bbe1fac29a530b8e464c263f28534a60f141c37c8538a60b050c34b8322a60716e412947898a621e2297fc6fb25fd4c06389861aa5ff46e435988150f2d1eb63d687eaa5fb041407e8024a5f7092419152f98fa612ba97bc06701811836050818b0c194bd60e18067250314ec9408138a5e71c0c9339224a5e301041c652ef85060a242f88256a5db050c975c16d24221f9c29a52e98ec21ea2973c37d078a44f2972c1cd25c74b5c970c1a502754b7e34c83c509b14b760538414a5b71aa427252d9872e19b408e84aea5af073406452b182460bea351c03d012d0b2e8dc92b1017d055e351815705960cba96ac5c70dee143c0a28695078a1acc96184d8906f1acc3a7c74f106d4b4e0a692d18d320c8a967c12305f94b3637c85030b9a4b2e9338538a59315ec1c552c782aa138a962c69509b14b0e3c98834a583071c0848180a57f070c2f19295a52a1822949c6971086179412488050ede1e2c949827aa57b057435484e28e871d0c3f0460d8646091c14346078c1a1b2c30352bb836e4aca95cd2ad256f1e7495ac7ed0a754ace38291b8a5631cbc3ce52af815a0a1a956c70723714aae909816ca55302b494652a78e0e46e4952d1ff0a714a8e0a1816c80f701ec04e52a182da4a7e9098538a53b1d340b6529b8bc60e5c20a52998d9246e294bc79f10211cf6908873ca52b4a3c29d515b878a0e5c8ad529383160c8a948c5dd24f94a3e3f6880ea51b17bc143473181821cc4305528b8d2a135a933c6b324cb20543f3524f844e40ea925c79d0fda49a2924c7f90fc948c639187e4a45f072c90647558e421d52914c1cf2419489e0c887fca42b02fc30487318e622042905c6951035482605280c0a403141c9444fd788f23f5a8fdcea508fa3b428fbc80b0c1147d62f782848f231e443f851eb902a1ada3a3c1b90e8d477e0ef924aa3b315cc8f851d58a4e477a3e8c6690fa1468e0dc9214953b0a8493245378dfe14da421c6f7245115be2b791ea90830d1c900483f8616475205cc1b5017120f6150926690770f9c918469d8d3a47ea418d24f249120be5bc8a9c90530d1c913482386d648ba30cc7130c31206e294920a901b06648ec47ef83aa47d23f1c3d924111f7e01c91f68573076c15c4363868e0d8a13dc34d04f50a6e0e0829a8a73149c29c42ef86960bba0fdc1d703f507de0eb81f683f3075c0fc41f583ae07d218fc349063d09f61a6827c83cf07540f342bf83b60afa15dc1db05751e861a391a286bf0d1c1af435d868e0d721c3c36b070d11561b8845488a70dc422944d98a521362209c52d08251d4e3d087528f3f1e843cf47918f421e423c3c7a10f0d1d0e3d087428e631e8439841918fde06423a6c7ef0e991f063f787c08f271fbc3ef472f8fde1cba3a0c7ef0e8100263c980088ec31e4c3b0472b8f261caa3bfc7930efd1c863f187208f931f8c3e4480b901a202a3dfc80d0f7d1eb640687ac8ee720343b947cd90461f323e9c8230fa51eae41187aa902b20c441747db90621f6a3dac8310f691e36418878c8edb20c43b647f990761fe2391c83b0e451f6641d87d88f9f20ec3e747b990761ee23c5c83b0f151e0641d87809007200c40a47b190361ec23bbc81b0eed1fce41487f28e2f20a438b47c390521f0a369c8410da520e641e86d28ffb210c36947fb907e1b4a3fcc8390da515163fc85448fef1fdc2a247f58fea15123f9c7f30a891d5e3fe85448eab1fec2a241918eaa06423a9c75703211d463a981908e471d440c840098e460022390c72100111c7638e80088e331c6400447178e2e002218ec34906390c861a4832086470d2419144db8a52136a26bc52909ad12a629584a8895b14ac25644ab8a5612aa257c52b095d10462968410882b14b420a43cb86de0f2a22bc37108ad4a2629385368a67149c29945358a4e14d21c9c3730725474e29791d2a4d3071493452258386) (ReplayFast.packedGroup 6 0x31862bf928698b3193432d9232977319a43434b8f8bca10ec14f860a96c316e42ea4b5d814e4c42591c71f0a892c8636b86e70c292c0e334811b095d2bde0e180a5268e14ea3eac0a50faa1f3c3df87e5082a1b2c3484af58df24d0255fc0a901560092042c085028205b255ec14315331a5c1904a958df213b429c4a8f89d60f1420d916c900f1c1c348476b838610a498f4691838610e429d468383a20d9a2d1c249260903760e880ad01ba4df2137c50702d907b608d86690959037606e81ed18b20cfc06840dd83da31648fc8079274a03745e0833104ae15242dc921b0d0503760f681d106ce02b48fc807927620a049d28247067e09bc90686db067a0cc45ae82570aa215242ad85b9243603749aa86831716168c5e2426f84de1a4437b876a8b471a5c1a486f7160e2dfc5d993050cd6168a3b5c1ed03a20d9c8fc8079274a020c19e833116ba095c2a4921b0ed62c1c5c581b3106e143c5d5476b8626318a348c26f03da4e948fc807903a20d9c19f8ce5178a0cc418982a504ae16e4865426f83da0cfc57881ed048e47e40418691067a0cc4152826f151a2af49d0876a8d2307b49d28a988b471e342968c608b33437c1d690d4863b43ec79b822b20e107b60e88367063a316405691f900f24ec49d281e101060cfc90686db067a0cc412b85510ab607b420b85990b46201c06e8691161a17245844807953e172454d4691a35204f400586f3274e03b408692712346141c5dc45a38b3247e40f08079274a074405693b1241a0cc412b85510ab607b420b836718b2152490d833d0db61bcc18e8281048e020c19f8c630b460374005935523524e9c09e80ed0d2206e40b392130a751a4634885c916c20c24591469196be0c2459045a38b4617243488a8e8b472bdc57a85a3054a3bec117c22f20751a460dc93070b921f949d08abe8b3347e403c93a50662095c2a4921b0b721664341c69118c516662cc81b903a20cc490686f306ce0c749d291f901060cfc3418a9f152a1d1e28388368d0747e403c93a503a202b49d8920d0662095c2a8855b067a1b6c9d580dd869e03748e5820e8b3b499435b4599a3f201e49d281d1241a0cc412b836718b2152490d85b9246e0cf436a86f30a4e091c19f85990b3a1a445868afd16120d2434b8747100e2e3c581868318c3178c41c4b8f83a20cf49d28c591612483437981ed082e180c2f18b028e8f1a5c3c6881506461acc9b9813d09ce138c582459da256432c824822d0b422c222cccb0b0d224d6a18ecc59171e166418e81bf23f201e49d282470106318419e833104ae16e42ce91d90e8d4d6e5af8b0b23b30a94865511789da32f2630cc590b320c742e485cd198d2e3e2cc831d037e07448fc8079274a091c041920d0e221c4c19e833104ae15242dc921b0b3a1a442e4874796be3184283930502864d6a348c691046e08a48384691a07a08c487d459d8df22e3c5858bc70a0e172441b4599863a1be40df81d1015a47e403c93b105024e9412381e1067e0cf462c920d0dae0cc491b82570b5615442a4855b0b72486c9d693552766009c02081ed082e14ec3f287e70fd61e2c40a880b0b320c4c9bc93870a06171c96586b70d9e1a1430145998df214ec3f388150fca1e2c6319379270e140c2e38747222e443c82492cb0d6e16742cc836f23b2075434887f298c7318c9bf9047045643229bfc239046640c2631cef11e1208b47604c59a3f201e49bf47478df2140c21985c725121fa43f5882110161d1c3454c578d2e4b2a5aac79125111d1e3688602863b1d1c19e831c965314ec3c3d39f0f0e1fc23a3c1d10de6483218ec1bf03a202b48fc807927620a049d2824701060cfc1a793af06ce4d5490686d70daa1b6c3898331246e095c2a4855b243603740f68417063a0bec8f382e3022a067431a853b0fd21f94410878b165231645aa874709ce138c9c14b55961a315c5aa4c599722316462bc31327212ca65b08ccb18c614143a3431d837e0adc17881af027a14ec3f287e70f16484418e8c57165214140b653b3a386009416182faa7630cc497753afa74a47e403c80ad06624bbc12b8551275b083c9d5c00b0139037603c81e101b94ea603c809ca74b47e419e93a4a74f470409d53a580f2027401f8244a74706e40a284ef25574aac944535f83724d7a9c7c30b271d4e863c59304a73f0c2c08c866b05dd3df67be826d04d640ea7becf7d04d23d7a9ced39d1ef609a47a9539d84da09ac818539b9f1e099c8245399a0e243ec1338fc881a3034467185cd1981135e34a84d682b348dc0f084e500fe056412b855b00494e5e09784baa72b1a549655393837e04e29c8c6690d114e3e08c8c5ea71b3eb441d914107f245da9c5c0e701ca06ba9c4c69725994e1e5c68bc9260a2c229c2c45909994e0e9c18b598a0614142758b58a7074de466483130b460a9486452d1828a4b429c0c26b20dd4de65d88b89260a2c02940c1d12419317e37f81bf2501316e34b869518b52d769bc833f19ca0cc462f8697067a2d740a1824700f20c8c9bf878b19c220b42e486f726961aca9bfc7130662095c2dc927ca6f34de453c81d1015a4df614386d924194dee005801501394de619e93778166026a668ccd114f2106c5334cd1886a107c668415386a2054c0d753758daa186a98ac06726294dce38185c90d2a))) (q (q (ReplayFast.packedGroup 6 0x8f66c6836d05ce347c1a9834f19fa354411e81330efa30bc18882df1b1a0db4173803d1b52188c32181791026044c3bc80d305791df66c68cfd1aa208f424f8da90efa123c6ce477d8c460db41738353069e036c15e877d0ef21f2440984570c8a190c188811109322c7427d8da0847b35441b682e706da07bc1a98d8b047a0874549810d16f933f60768d8d06da0b9c0f781a703320d4c6c58cef027608f410e8ce7826a2a4a38dc1f70a820af216bc65f0689038638d82cf01c20b4c6d440e18e360b3c68f80e11b623622070c71b01d20b3c6ce862105ae347c6c8847919ce03846a8835106a60b3400780d3003a00e468b8d0f1b4e36e426884570f961ce467e4d0f8e3603a41678d9d0c420b5c68f8d9108f2339c0708d5106a20d4c166800f01a6007468786450d560d3c2b78cea9a2f367423c86211a1e191437281a11b3213942d88d170d5600e439a871f01f2115c0b084fb0a3e368268bc36b06da075c2a2858b1b49343e01c8479102e1cdc67ec0f902c20272673c0e91b3a11e431085590a96339c6d38cfd1a1e191440987c308ae13449028d9909a6345c6d04d0f8ab2152c35585dc99cf339c67eccfd1a1d339e6738d0f85a23542673c55901d2367423c862119ce205c32286ab1a1d339e3108ce69a1f0d441a786ad19d736b46d04ce788f61f243d3845723c613441ef92051b310b5e38d82d70ae60b3c6c842d78e36339c16b82cf1b510b5e2b582d71b49339e6c882d71c811c6e38d85770aea4e9a38dc0e906da1c6c1688ceb0076343c6a08d1b01b211ec697821703ce1d7c39b80f7026a339a687cd6d01d239b423d80d900760db4714821703ce1d7c39b80f7026a343a716c03b1036079a6cac01d001e026240dc81b06d935b66ae8db104b6356269dc01d0139345e36285dc99d733ac6994d07842a37a2675cde91b62096c6e7481b842a085c6f3474386a20d5469d471b81d20db410d871b00761d0c16c80e10c3e1fbc3ae88030772341c68b8d9508f2190a3adc6850c851d0e38d8743077233aa3a1c71b00760dac1b6858b043603a40eb87ef0eb21d7c3ae87370f4e200c3ad848523c60ee468387c301b218848f080f70fe6115422b86430c8a06cc08d83c90d2a13e440d86850e8604e23adc3b905a6345a38dc36d04361c6c3f7803705a235a238dcd330eb61c6c7168e3d1ada0db42c5821b0b524dfc9d3c2d31c8138b69d38e2ca75709d46f453a786a20d542dc8d3aa6ff1a1470c534189a60f2a956c28f25593a0614882a717dd39d624d91c89ca3036407b402f807600bc6774e4b82f2027267ec0d701b236340748d9c95831a04321436d86da2b0467e8e4a9c9b0b6c09d4dc186a20d4c1aa82531b820942725ce39268239341d68d0e9c5b373c12d8de89a0317dc2ec4cfda682340467e8e2c9a034d041d583b91a0103861a8835301c20b32723c8030c85374e2a885dc9b2b345c3428cf899fb0ecc67e4d6d8bfa37a269dc07904b1344e01687ee86db2b049a0836d0b0615ec1aa83530a8e08441a88549002a09646898d3b0766365472882631ba534ee6d28e8104c6377a689cd1319de098c67a4d0b8016471a1b6cac106da0d4c1aa838f250e471c1c5800b004e011c238848b092a08246878ceb19ce33bc6838d0b04261fbc06c816523b9296600791c88e4315441e8436d94b234ec560934106a20d4c1aa838f250e471c1c5800b001a003c0138047091612549bf82090422084c2a8855304b20f4c166836d0e4239d40cc81a10302392c7238d6d23b7134c5a14e75872e0ecc6518e6d09a639d252ccd3b15824d040cc81a114b20e3c943838b092a4dfc25f8181196a32dc5a08d6d09de0ecc73a4a59871634ec5609341034e06ac0cc86eb091612ec569928700ce032452c4d6d9a6e35b40b28e4a9a772b041c58d3b238d375629680a7032127564ea830513b1351e06b91da9a774d041a8835306aa002c0068047008208442a882591a76351c6e982611b29351e1a8835504b2351c677826119e9351e1a8835504b24dfc1e9872107ca0ecc24a8e749a77351c69b83b319cd1c866ea82611b310db66a38d1b1a6e34ac69d8ce71a3e34941b681db01ae014403987ef0e421d7a9bfc6e50342122c24a84e0a6830d4c1aa8dc58b2e01741084dc3806e04d48ed4dc18aa200541084db98b6e48126dac4b1074d36be2bf838a9b5b05fc1a24d8582fe0d441a78d558d860d12690c35306aa0d3c5e7830b15492b065608d851a422b046c28db127064d02074c35106a603a431882cc9a4336b412d8dae99e3326c1858c3695832b0416d8d5495830b740768dc11a4236c46d68db5034e0d4436e81990dd60d546e2868d0d0a33c409d8135156209245604db186a20d549be4d219b6a0d4436e86eb06aa0d3c69082dd1b8a36c46e0868d0d0a31445f882491b5a4e0c6e1826b1b5d36c66e08d2105b6355401882dd1b8a0b3c6d88db50ad24dfc23884851b724e9602393a18b0647229c1c35106aa4c0a9bfc62301ae4dfc15e877d0ef21cdc40980f70622190a9bfc305060603dc93c8642a6fb01e412851db81ee476c3f75379806e4dce07b935ba3b6079a9aac62901b611529a3c8030eb94d066e1826d1a414c7e1a486970ff14c463c08794a4e307840ef8284a3b31c4c91451a98e1e18528b6c6970d65339604481b502d9) (ReplayFast.packedGroup 6 0x3d340ea86210a8a1d643e1859b1e8216b43f985891e7e0e9c253845309a2134c1cf8f468b370f4c26884530766129c1d38f3e8adf09a479e454584661fba265c547099615061d283b31ff9132e2a3826d07660e947e8439f8a320d0c28d43159d6e3a941368e88801315242b28547004e003400580d90996188418a80091d9e3a2c1cf87cb0f861ce44098ecf0c424784322856f02c21aac2918eca873f0dc422a8457094e13441d383d31d8a3b1c2c480710b5a0f9c4bf839f0ea9002631080d906e207540048ea10a82115422b84a709a20e9c1e98e971d3216242d684d30a8a3a7440187350c8a478435591f28a8307543e5871f0f861d8440987ef0c8a190c2cd85c50a89002631080090f961f0c3b088130fde169c321400984da188406c845508ae129c26883a707a63c7c7908071073e002218ac5470aca150431080d9062a204c40b87c30e6e115407b84a7026a0e9c1d99042862b159431080d90c861a0418a87cb0e7203dc09984ce862b188406c831508a91d9e1d990568a83188406c823303ce1d643af875d0f861cdc40185408e330ecc7ab44cb89963a8c06c8f630466370c7c844cb81b2132c83a8f390466370c89644a389461c62265c4cb04da3b42265c547001609b41d983a520b1014629e8051073b4684839826d1f95014606c85490aca151c013800d00160e748388f371f921d9c31080d9004e0034005845508ae129c26883a707a645a48bd805100e200221cec62101b215242b2854706e2132c8e28e9f03aa1d9c22a8457094e13441d383d31f4a3ebc1ce84c50d0216b472385448ecf1f2c39c876101ee01ac0f3400983aa188406c83710e2e002439988130f96150607b864308aa04cc2a044cb84da3b3431080d9099611543e587c30e72204c8f086450ade0584355852320d9132e136862101b20dc425383a720aa01443b3897f073a132c22b84d107a6416c03885ad0ea9132e3e587c30e72204c07b86430266132a3b3c0d907ce416c1e984d1098e115c09987658f961d5e39c80f68a83129c265c681099514f680a8fd304da3d2218ac4a709890b5e33e9396857715242a383a5002a0f4215cc7770ecd08f62a081e683ef0aec11e802f01c20b8c2bb803b0eae15dc01d847105721d7c3d3838703ee36146bc853d07ba0c546b841f780760ae43af87371b620d441a781f70eca058416b476588e203e406c848d1c150ae62bb8e2c83ef035c2bb803b08e20db43ac875f0ef21f0c39b87a701f20e1c15c82e7042e07dc15e42b988e2123424b8e231c4e13e439241f78c52035c1b681f7057212341248dd88eaf0db46958d1b1a5e035c173821703ce1d643bc82bd0c5212346a0474383ea1a2229ecd7907ea35fa15dc02f01c20aec1b6423d805e03841b6823d0577380c6998d691b6200dc06b8dcf057614f49d581f68e3715d431181e7057a15063bc87588a7b341c1b641f78a821d640f3853f0a7a0af43b281f68a831d8c3bc871a85770384701836d05ce386211ec02f01c20db401d8577047a34ac68d80d70576349469782e7042e079c3ac87630ef20af42a0861f0c5207ec6a0804b00a634dc1a8835509620e9c2368551003a096215dc2bb1a5e0db417387568e4f4c3c39187948577035c2bb803b08f63504697836d05ce085c0f387590ec61de415e854103f6012c0298d3709620e8a11ec351069e08f415d8d610902121470687431c290aee11e877d05761df440d836d03de0d4c1aa8df904ea38a411f82e716c50aee393836d0b16086c2bb803b1aca0b9c0f387590ec60aec0fb472786da086c2bb803b090212140f387590ec61dfc0bf836d0b16389c173872703ed1dfe1a8834f068a1dfc36186c104c639e2549c1b726411dfe1a78351068a39f436282631d0d1df66d88351069e356424084851bb6378c3a1c17f1aa908f611e8db11b9637341b6835306aa0d3c1738bd1185e0a3c6e4423d85c61d0c11e8d6106da1d5c1738d64847b15dc01d836d06a20d3c131823d01ae1d5c1738e2b0d820d140b0817f01f2389c39a83dd0f4a0e1a3abc35106a60d54614824917a108f62bb803b06da0d441a78e130d820d140bf8e011c1a085c1ee823d03cd1d0e3ab8e071ae2035c3a182631cbd1d0e2bb803b06da0d441a786c1068a05843a18e1e8eaf098c18a8e1306da0d4c1aa8dfb04ea2f441738e2a8e8703e410b935a862b1b0418a472581b61c92393c2751be91c9631484568c7f37543fe45719b62373a18ac5790b6e177215dc2751ab908f63af87a7070d07d63cf882680db0afc3bf8756805f03846c88d8f1a3e08f40178351069e01b46a8848119d501b61a8834f02f20d12017c6ab00da36741a1802f05be19542b8402f805e11c46c6836d05ce36a417185730c4618fc01e80e31032044c3928133062a088c677406d88f211cc6d486c31b4100be6c6836d05ce00bc09983111a420d4c1a78351184e36c41248d88805f1a042b88d8d06da0b7c6d4862308fe36840bd8cef005e013c1118db11b1207d49bb806c83eb0db417387270ec61de40fa8249057515c62388d5108f612142408d9d1b523684361862b1b1a0db417381ef06a60d5433185491b4a1d0c1128d891b1608fc13a8b62847b36341b682e7047a14fc2b885731b4e1df46d447c989a6115a3bec351069e1b041a282df02c2354406b80392445)) (q (ReplayFast.packedGroup 6 0x187c2a58e852442393c1c98e770906335472e8a89239238ec1ee839719410e4e297932d0726146428d8e3b0d5605842b9864524f21f7a079c04b1a923a0c29786bf1d0a18840798e77265a146428d8e3b0d5605840bd857308f235f401c8ad301f503ce35f8e851d06335472e852f09a611d4249857b01e51afe74187350d7e39da39ac52f18511afe741857919aa3974269849308ee11cc68b8d7c8927012c6a48cd51cba14bc94380f3995a0f7471d404b9d06335472e852f09261afc73b83e50e6a38ec025897f1cde134c2398cac8097012c2468e6e80971afc39a849f1cee335472e84d31516020c0d192c108e238ec01a807106de2a24298852f1afa059406c88cb169a03cc39983970e2e393c02583a28e6b126c35f857919aa397473b83e5010614c40cd81a30a5e47241c8800f1afa0604235816523b639ba35fc6bf092e336a249ce83092639dc39a8d251a422b7a1c9c5310a5e11c4242847d1c7639bc1c9800f08d534be2448e511cdd349666a8e5d07c238ec2bd84950715348629781610d8a147a249ca8b1a42124c6928e6f021a038a692ca8b021a335472e8e851c7611fc692449399aa3a142498e6f093a11d472e8d258dc6114a249c49301c5348655c8a8a8eaf1d5c3d44cdb8a5e1462575c52f00a302040284ae98b861ada56fc4710932125424484971afa38ec7378e850072478c06c8d20951714bc5458adf0d56147c0b0851908e214c424c84950912125c6be8e3b1cde3a1401c857301b218840798737102e2b0656084cc8ef7011c3bd4adf95162b7c7418d2515d2336c5754ae99516349456c86c309322ba46be4d2595160e7e297839e9a1f05fc6a44cef8a5e0f3c1e6800d0a92472266dcd0f07be3972666c6cb0a712bb6410868a95bf14bc3be8e5d199a2bb456f83c515b133363628a8a95e311c424a84891c7639bc01c857301b218845704ae988e23a145458ae915d7125471d4ae98a6214bc01c857323c61ea43d28739100603dc32280d301b2187c2378e6e95cb14c429787a687a714c429783a10746154400a83d295c713bc56a4ae181ee2b4e93c8644951739dc569834315c214bc5718a8b0a0a2b52571c4ef09d62a1a570c52f151a2bac27c8ad695b70bec17e82c50406158a569ce7715a62b6c57884f715ad2b6e27684eb15b12b4e73b852f15d62bb42818ad4951314c42978ccd15c62b945698e7709de13b4544834315d12b4e5708e3b0a62333456d852f15c62b4c1e28d0f1cb92b8624a8ae099ab14bc90c861d0efa35246f082651d053336570810d15712b86298852f15c2333473b8cd519b613c465b4cd59cee14c429784fd09d232d2666c52f0a3633bc0be8ab8995714bc0be851a95c314c45708cab1c7620ac55c4cab999a39742988d0f19553336297853119aa33341e28caa9a4348b40794d1f8c2a346e0d6819b0af64a1c0644d17872238ea687c52f24321df46a483f91d05341e242847b1d0a25fc737460ba51e182a67ec1850a7533be2988adb0a5e2b8c5698cfd19de0f146a48e831cba099430e8de099df14c456d852f15c61df46774cfd8a622b6c2978ae3243233be56983c51cb933ae1d183a10016151c8e34c298d7e1462071c5310a5e038a5bec5c51a9125fe315846881c7038c23547a786f2487a3bec52f0eef16dc1e647358a5e1b1428c45c5877233a211ec6f90d6d01160ef81dd047d009e29384ff0c7614dc92986888013166c39a877d0012011c0228ea501b218842388027001a171476383d309a2115c3e587390479171602380451d4a11c401387a6847b47840b2877680130984675802712fe1cd42cd847118521df4004800d047a17145be4ceb804e25fc39a85750b3611c4614877d0c420024006826d04c233ac11ec26d0aea18840b2823d01f2177439b86ab102e1912675c47119d62df412b8317057e1de440986450d56177424a8f3299d7125477f4c29808a099c754497f8efa003402280d901b63aac13085c51d4d1df602380450efa3a941368eb704c216e4753477d8b361df42388047004e25fc136826104ce3bf42dc8edc97a301c41f2934092ff3b1c3d3c7a70eed1df63be85b70b8225fa5bec4951dd125fe136881b84c23bb23bec0470b8216dc76782651d791dde24a8eca8e6b011c768873504da3ce239ac7771e46011c768859b08e200342db83d309a21df43e187250e6a3c023bec59b008a3ae406c80270e6611c43be80f88eef011475c859b08e2009c3bb87a780e203640b283e509a603e439987ff0f860f2c3bfc54308ad1df60b28777892a3cd239ac26d04c23ce477785b90b89114e22584e708a5171619282568b3700241c5453d8d3e1372229c4dd09a60f94656439d8b7217721c4c33904ad0c562dc85d8847b11f431080d902ca478439987c308ae134426982611e423bb4028c5c107a500260208047008a002c1bd857f0af60e24004805108fa08f479c91fb04da3a8a11ec00b001a009c028847d073a0c547e6847d0aca3d8c119854901b2098c7bc8257062e0c9411e8f80862b002c028847d207e002c028826d062908f6314823d057d0c5623e826721f9014629e83150a8e114c028456f8a320554291454182aa1392265c4cf0ce6131a229c54104da09ac7e740519e9615bc79d40098a9215942a38027001a002c1b8805100120c542658f4b1e76) (ReplayFast.packedGroup 6 0x1a3429880ed157213322e2c531099a16be32c84c68b5b14c41d0449f8a62340c93a8cf285b314c416c849f098d16ae2988e1d24ea36da2b3c5590a961772250c07904a911ce5be8d3488a70e441b7c035000234741b78d8108e6124c6b5436f806a347429785670b56360c25085ad0002038c6a9856d03aa114c01a8d1d06de1fdc40084731ad61ec438f8d7b1aea1ab41f185fb0b9d16ae01a8d1d000211cc2d5857f1ad516b62d685af1ae62bac6ad45ab88e635ac0208e748acf48646b9454384d2357a250c5310a5e18843118d770f4e358a071c0010942038c2b3852f02fe146c24a85428b5305ec29784990a3512862b380e302f614bc28d84990acd038e2b3803501c63472170c5fd1a51038e00081a90db61ba469885a905fa348c170868d1a9e1a1407184a10b8a34d2071c2e11a9e038c6a180430b56310417382d51a5916ae23c93a11a6916a629892751a7200041d98ce88acf0b6c2b3458989a638822b3c5a9006a000437186db0a6214bc68e84531b0235ec2b382dd1b061b1c35692191ae60dbc2d683e3131a263c65f84d31aee487c6b186230fee20042c445a985ba00d416d852f1a3a36e46b9836f2486084c01f8d7b0002114c2be86db0dd2360c2b482cf1ac6359c34681db0c461a142d583430bb616a42ee45ab8d0a15a41b78453013a49349a580790c7a356c3d188128b5317dc2d587f50b510f4e246897e806b00d43be8adf07a600d457582651ab50f4e56f80351852000457583d304ca37421e9c3ab07720f4c6814adf80022b7c01a4c29893a33ba56fc3d31ca60ecc68a47af887e35d23d4c43f1c650dae21f8e56806b1ea41b58cab00691ea601a849906d51e9633587f8892316e412b40e38922038a3d1c5b10fe51c966c392751b2d0d8e0e2870724960d8a1b5c36b0e4a35ac1d580008e4b1c7c00083af1ae90dae6b7836b1ad61c946c0857b0e6b14c468583a28e4b09b43bd8d528b13173c2fe8d5e86d711cc0004035800200d46bd8d7306d6150e6b58473877233b2229c5310b1616246ab92751add0dae1f285310a5e1cd46bb84d306d635bc65a839719450dae2988cea806b114c01a849d119500d656f845300022964650836b0ad600d41fb85430e4a396473184730c420e1c3d187a50fe607540ed8d9b05aa38223d2c5310b1616246de92751c891c96000856b0f4a0ee439247a587ee00d42398bd10f5e0e1a392ca591a11150e56f84531942000452c8c2915be114c65080010a8615161dc8d048a872b7c2298ca107ee00d4000856b08e60e1c3d187c30e4a150c70b82d51b5634643d48761006a15122a1c54308a62b7c650847307ee00d4000856b070e1e944018cd90c85336e006825699b31a141dc8cfa994300047188e4319421a1470d4cd59b7649d47174ca19c86296471a847509a61b6c374868d0a6214bc66c810d09992d362988dc724ea3952545ca8b00012b7e000882b151738dc1dc8d0c8eaf099c6fb445380022a2c3a8839108a60b846d1826d04c239ec1e58ddc88a71d5c3718b4d08a6328227ac52f09ea2b7a650c97f18530ee4684445388e6114a5a6c3e512fe1b8c2978e3509a6114c65c84ff197e1b0471f82e104da364a578d28f0c111d5e4bf8e591cb638c41fb84730eae39842978cad195e13b43608cb28ea32ae43a84adf8a0232e2545c49f05ba354c1338d5e8e4b134c392475784da0b846cd43cb8af21b041ce400187961d5c00085310266196426648238d0e20843fd47c58c422b4c8f047b1892a1d9238fc6ed0db6110468f843e8e3b1c7c38e4757800204cc3a8c531098d0f2e000813305b31b6c29886e902fb1a3426640f3a4a61a2a025c7d30ea1000666a8e5d009616b40798e3b07be05f473b8a8b1cde134c239800105b23a143108457000e000c1e587af10450b665458e6f02fa39dc66a8e5d09a603cc71d8473009600043928e110eae0b646be400187be16b43e2871f0f621e941e5800110451d5e0798e3b02fa39dc5458e6f08e6335472e804b07be00e406c8756951705f473b804b19aa39740798e3b07be14c42978379243e384452c8d7d0072120406b87578eae208a52cc48f01c505f652c87a90e7203cc71d8a8b1afa00e40be84711a5d2a2e24c817c94b305f4238804b01e638ec66a8e5d07be208c01c84991af905f60be8a591ccd2a26027871694b303cc71d83b71a2105f620b852f0a36343c297851b0a32139c02580f31c76335472e83df04d605f41a08d7d1a0e32bc9538c668ecb14bc0bf851a81e71d9407988cb8db61ba434692588ecb1cd473780f31d0a335472e804b0b861b8c36d852f092a39dc36383e309a61ab465f4735891614bc298846b08d20e4e2a58a5881e72a2c1c88ab8809703cc0258393093638ea1c9c04b01e611c466a8e5d091a127c24b8e6f1afa39dc06c803907ba134c1c983870a7e1d9422b439381e6012c2468e6f093e35f401c80d908e21d5a025c0f3009639dc24c8e831d0a35f40258e77072638ec07985311a222bc41d686ab1c9e0e8435fc5471ba50e4e24a80f28097012c6a48e83072638ec249c57b250d0e4e27380f319aa3974545837b07ba043471d8e8508e214c42978d7d094a00e48f18379243e1ea4708873901ae03da079c04b1a923a0c298852f01e639bc1bc921f01c611ac234897f1c2235f400780170aa6)))) (q (q (q (ReplayFast.packedGroup 6 0x9ac7aa4bbf95362f246928bc1177e378e0df8d1c9ab3378c1558293054a27ea41ecd59107a0aa41558a008beb151c2fa4e21a0ca09ac7ac4dd585520a4c6ea4dd99bb20aa414982a516cd387e0ae832e9bb337645cf828f16e5387675d82211d99386e3d18dd29c2f31e42108c949c2b0ee48284e0d8a8e08346d48da59c1a369412f902d0766409a709d02f04ba3d826bfc0af1afd384619e809a9c1b3b3c12f8ebc9c1709ac12f8f4e9b331c040de8d989c130a9c2128c789c0f2b346b68aee9c0b19ac0134e01854e325463c8c9b0386029421486ff082a4d1429d4d8d833e36341414de39bc628241468a1e9bc70a441518b729bc3016c25c83a685930b240d2934885931bbc37686e7035e0b2417f4ddb992a0a3c60d4db39d02293c1478a1e9b6336c46d94dd985420a345f74dd3978235ac5cf4d599ab220f45044db38dde1bb41d3921d002a36ca6e6cdd31b9936c637786ed09722df400a80b11b6137562e58be295bf3fcc56f90169ba718042ff90149b9b40342fe900a9b9702b46a74dc788860ec26e1c66b0232489a6dfc1bd084235aa6dec32505fd36ee37f8db9837e14ea6dbc41b1b1136ce02d8db1a5de47a41414dad8016369a6d0cdad0bfe36826d6d0710c0241926d5c49525e136a602e83a49b4f01dc0ba809c9b4b41c43b38ece9b4317f48314d9d839a35226cdc12f099936669cf931106bd365e26684cf09160b5a6c7c6d90dce195c34647ad8f5a14ea6c6c32900fe4bba6b1c6ff1ac52bb61af8aed0f3136260de8d6a9b071bbc37086ed0db204ec9208ad91b05361e0e28d629b0b06e46b14d83834a47046bfc079050535f6941853a9af30e5c2574d77838a35aa6bac1cb013535ce0d280c89ae30ecc1dc91389adb49a48ff87a09ad71c1c95b87a09ad33c2c05a8f8e9acf13dc6b2c3c522ed358e079853a9ac307f49674d5f8cd61a2a6adc15d09c9356615382a3173d355e929853a9aab19ac6a8c6030d1620844044d4f8392352621f80ce9a8f02b41414d418fd6202c3014d37a21e0ee47854d31978e0aa45d04d2f80f20262696c193033e0322694d15922fa0f847e64d25975a17345e4420d8a92151c1064d238392032215ec0d705790836140820d002a09523e2c47d0f89348637093749a3f06fc91842cb83820b2a3adc5690eb5009e37a80269a3b13b49ca47d5884a1f5211dc23b1b852bde2148af69a333df49cc426f837209ba68bc6f9268534560dd93149a2710e497a4cef852233ba450c1b911412a560e18a94902f13bc40b4d11806e079a2b5c4770ad5343e1a68dd49a1b073c09d4d0b814e4c4a684c14d25bd341e211929a8a6f149c29b48438526210a682c7132419123633e848c89eb142c27a4d0383724c1a3d0c7070f4133ee29791be99e70a3c14688e499df0a344294ced8022004c92b472588fa1c92675cc63045208dc7664cd9974a10a45d54cd58cd60bb265ac07900ea0a1a655c539268a10522cec7030b8e16749a74ca182aa1382620c06b060e4e4a614c6e70dc218cc92b4bd180b60e8a5bec58f0749295602b81ae886310c452a8a5d084a329252ac43908422952117c235047608ba5a9c0a508521042575c1c9015606ba56fc47f090a40421d8cb5315be2bac1d983b095bf2d4c56f8f0f075e3c4a5a9cb7d15d62d4c1d84b7d95be3c325a9caeb077644c21d8c3b1228d2bae1db8aea96a30eac1da9052969b2d341d583a923192d368b583b522c52d062c581f895d70ee41d6916087630eec1d8913695bf2b7c79383ab1e352b7e1da83a91e392b6691e820f024249fa096c19d025912362469396914313bc944489f913e22842b14ac1837606fc53c4a95853e028c21e9357244904b60e48181025a02448e048418e0e210252cc2a92575263603c825692ff1b6437086c691971c449144817828a1f22400c1b902d51fde0e1842915291f260dc816c8f4f06dc951477f8dfe4e423a8c79f23f91c9601b87c4857b188c15e46438dfe06fc98d81ec8bf714c4297850509de32d22e7c5310a5e2d045a884eb16a516ae2768ad88ad703643e4449f8f861152229c03723ba079a07bc0f7093e034e24d80d308a5127e071804688d710fc73244698dfe4e8a1c9c4d30efe2f4207bc3ab008d038e1d98cfe81a703b43a84047872611ac069856b1002011c2b291c901a615a45a6856b08d1034e24f839308d6038c06981350b55034e2fd85cf06e61c945a687f708e20e4c23580e301a6127c01580f70e6e205c32186850b551c962e7849b0bf70e4c23593a50b9f20041dc849e88d714c43924393872611ac46543938726173c2358b4d0c42127c01682330ada14c423883b9100212741b780d303ce4dcc3ae813310062b02235c7a701da11ac238875088d7127c11980d31b8616aa234c49b10010e4e1c983d316990e4e298852f06f2487c2fd897f131a11c4242846b08d20e4c400498d893e08cc689875d100600b4311856d0a62190c6a38681026613324bfca5906dd20062988cd481a7036406b80d30b9e18c42fd40d38a6214bc06980d908de173a351c1790d451fde298852f0c42188c2e7921f0bf51fd61a1809a8f6311f432147a785be0dba3d1cbc108422ed22fdc5310bf5012e02584ae8c7b4d1c0f345fb9c0a49d46d945cf8a6236fc93a8e4885b3173c1b782d9021a232a2e7c6db0dd2) (ReplayFast.packedGroup 6 0x3d3e1ca8d689e1f3c3c151828d13a6285450e89e91446140c2e681bf0df2023441b833114213c3e7a78f631e1e281a7b1c29116e23c3e1988f0e9ea712242914f0f9ea627445028a0313fe3c3c7aac41b27113d4e14881c319b22d949c48b689e9f2ddc1488a0c99b310d466c4f4d83661bd4283932b04793d2678d8bc09e8f14140448fb49e830a9415589d09e7f484c7444f3d823a12b26bfcd7f25dd3c867908b089e772f241518a7e9e47046439f88211e4604e279ac1bf0dfe14ec3f48821054628c49c78f238472357a790c2a313ed3c6e1518a769e270aac5034f0f837e06ec5034d25854a3492785d21325112f1e5e382a314f93c067db86851f753bfe133825d20553bbe7778f5304b63dba777c26704ba4092774ca770522306a6e5c9f705222c62042c0851b960cfc2ed4ee185260aac5104ed185260aac5074d41886e3502764c2ab05262872763c9e1054e2b32760d2f908293aee55b83051aed3aae1888303188936261888d8896a32d448314ea98a0e35b2753c3051abd397e21b8e5e9d4b1b9c36c868c9cab07f411f4aaf9caa2aba5a8cb5120993a6608d8e7c9d0b14147444e799d0a08e41168ec89ccf046466a4dcb9cce17d473c883d010a15ec2a38dcb087e032c1d88d7f013a002c1d24e8983724a8a743c5c3011a141420083c3078a2e6c743813d0f913a1e36284e29d0b418c1158f269cf3385473c80849d0728c41538c36998f14146634e818e0e4a943d04e779cee30da73ec3970cd212ba73cc57b1cc939de55b8d89188539d60df8b289cdf1c0c29d4e6d8e0614ca39ec1b30e7a04da6a8c6fd1aa1391e0788e468e5b1bf43964e67810a399c2fa483f8b4220fa733c57b0afa09040ff8b7d1ccb10fc1d84e6387720ecc8254e5d9d9241341dc90629cab0a4c1548e551cba2fb26a0c5a11a810e1e9408387155f0a4c1548aa4870f2b341478aae850310846bb41e580760e1a042c54f0502079412280849cbf108c63b432d865a06ba72ec1bf0bc210dc6a04e5b8cd60c2c3454e5585520a4c2d08bf09a831c0c6a0853a9ca7142435b4e51a3d61e5a706d1051f1e3e0c1ef8f869bc74e142674d55825e0bf25dfce8f1ee60ecc7ba483f8dfa20fa5dac03b03cd23fe85f90b1075642d23a3cfc91d420ecc7d3472d8b4235522cecf3722aa0eb48b44229838614ec106c72d017502160428747040b10fc0654085810a393c3a3412d825a3bb20a7c145266e4d32096d0b5076642fa042c28104b609a4042821504563bb41068eda810b0a04096814f010607542b285e1173e2ed447f8bc1161207143838bad0a0a106c29c87e7242202140b7816d006e34440c5813f0eb232ac1cd8716829f09a404181e50a921b8415482a5029e2e7457f8703037246f45c985050a721f9c90887b5102e05b42018b9b027a0dec27185850c6a1b0c2ce8ba2829f0aa4706412d8e8e3764056828104d215342a485470dde1b8437681c90122024c0a791bd040a05d40bf8179035e138c0968d831bc62efc114821521052efe5da8bad1782106c5df4de385520a945ce8b95152e2e8c5cd84271bc5393e36c92809c874a7c40b4205815a15342a386ef0dda0724048809302ea0cec0d7814f1b064bba0b7c16f030605c20a7c6ef0dda470c0a981af25de053c10280248e8f0a047218747042a09a47bb8267041a3da2723c14324c105ae0c4816a8e8f20f436c920d0362072c41e8331067e391c71b826904ce0aac4ff8a07141a1c0c3a34e498a0e340c90981709c8f2ed45048bc9171a2c245e0826908521a5c28392ca9c87384441e4e37854a0aac4f34e2da4ea48741414e1580ba2df2709c4a7099935a626784cd091212ea2c1cf8904d644722bfc2a90556291a15cc2a905562942140c2b91c361b641409281241a073c2c191d11a3238b411a8d8f1a4a1a1481f857f1ad2390c0338a9a9ad317f470a4d2594160aac5e345838db24a042c18581088a1b9c36c9281241a06540e7868d1c6e384c19f8d2514fe34dc2e68a5e9a4b0a8c6928d689c6f38dc72182a315362f1c1858e351701390e5048a7d1c770c4c4f04e3785560a9450589d1061627f471ac2cf05f535d66ba8f8f04ba42a2140c43f050138b69ce90489aeb09ac12f8f6e8503032c41e8db304860a040f582c885731b6415c920d250235d2715d11d04be429215cce1b057136ce6d982a905560a4c5094e1b83d60912709d1b1223a17f488d4e0d972a109c5ce4db19b620a841898acc9b632a6c1888b9e9b0701641074a9d8b962e4a15cc83d1bb202b46ce8a9d1b6220f46ec8d8f0a9a15246c18041105e384c0638e0d057136c66ec883d0a8e3b048238e0d07760ecc8229043018e36c26c1c6e70b0a360c4178e0d05a60be2709c83d1bb202b40678e0d1019360e8208ec10772411a54ecdd9107a1534373803f05b60b3c54e81cd2562360a54ec581059e0b6c2c1843f1539382e19b809c9a6334c415082a51935381e69b825f214e3b841dc90a29a6f34dc8954a9d8dce1b64346883d1bb202b42a380cf076206c40ca83a507420bec00a805d105e4bbc19c8e0b1c26133c25884a509ce381c70d806b153a169c7844e1385520a942e48ba29c1744ac78583bb22390b267058e12857336346a382c913190ad65a082b9056938a62e68d1c8beb15242fa4e2798460a4453f4e23a0a2)) (q (ReplayFast.packedGroup 6 0x17843738c8b0a661fa43f287cd0f724b741ca83971732049425d84bf08962e5c31d8486a023386c5b34f0f8d2e18ec35846938d26390e2108b948cb7139c27e897f0cb62e5a243c37d090d322e2818b928f831fb43e0853324a22d7427489ed078614545254c69884210b45fa4c4b87021eee36c9228878f140c2994381810a17bc37086d9078e312c1c0904d0cb61b1c27385110a2e406c563848d102e0a3c5628ac3150a2b2468581b90f75205e5528aa715062aac38381c5011a390a3a2c1b9102d0e060428f0f078e0e042f786d90e89312e1e383811e1e02142f786d90ba61d16559828f25022b421e3c0850dc21b6480d83c70ba6185c20b8745051e413432d86c709ce144428b8c4b18da31dc6468b351a1606cc3ddc08d028a4c9c3dd4c4b89ce06fc29a81bf0a4e145c28884e70fca1f9c3dc921118d2312c6858c8b1659312e599808d1d120ce46254c698f720d342f086e718ca31ac59580a725ba05141ca83970e4631a408a84bd262d1d1604283c70ba6185c20b901b0bde1b8436c904d0cb61b1c27385110a2e41440de9011180e2fec60b8b17011a05140b687450fb23424829c33917b940463838d8920222ffc58d8c19011a4e8a828cbe317da2fac58881bf102f14d43f3808d2422205a808c6d90dce4042826cd8f099d412e03e8254a09302340b750479efa4d1468550118ca21a32645c08d102d0f1e6c780850bde0e0480d904503d6178480d8381010a17bc82283c70c2e105c823828f18fa32640df8c9f1efa1f943dc92dd072a31cc6858c930fd21f4c74c8c8b0a8e133c22c82d72021411e04285ef0c2e105c6c78c1f17e6362461243c7810a0e0480d857d0af6183c04285ef078e4116822828f051a2e8a822cbf305422dda821c42d084232a2398cd090e62342a620c119188141063f3808d207f4844744502f814e3b0608e8ec09fa710645c94fd197ca106460a4e5197e218ec5f34d6b8dea06f47288d6696db2f9c1508b6c891b12341478ac508362b0a246caa908362a9a1c0c085091a0e0480d85ef0d262a421c0c48d010a35ac1c04f4f801600546cbc1c9013935ae37386d90c2e15e43464381a036123404285ef07021a4c5a8cb51051a3d3a5a8cbed05422dc21c0c085203612343498380969b15f42bd8fd28d27185c2bd857d078f151c7e94381837e1be404285ef0bc2317c349828d051e2e5447380a71726140c20d928919561f943f383950f721ed45ae83c7073217342b2861716a22d3431b83808d2706fc37c85ef182a140c94487f10f3e359c5b3869317c9359e1888828982b2f8c1508b688d27106c3494b518c2e15f42bd8b508703075413387f308061d641c081e696f34cac8b644e188422e92246c0850bde406c2708ac71b1e1232563caad051e2b2a246c4e120362de4042860f082e1b842f086f9091a0a3c5628ac30a0614cc3f287b91a162d7496e8ac907860e5c8208ac6891b138480d8b79010a183c20b85ef0a8e2a9455881c51ad607ac1828fd1154213342678d97091913866c7901b010a17bc81f84e1192e0a3c60e44e1a07e406c5bc80850c1e15242a386e10dce30541478c6d18ee17340f58fd1099a133c33085850916125425d819d09c20f346b38c8c982b1bd481f901b16f2021430785ef0a8e2fb45fd8c07037a0c442e6835f0f321e5c3e988151d32394c60a8c0f03d619847e8902ea08307ac267866108b2161424a84dca07f021420b86f9037e40fc28185390fce1ed42e68b790c1e07ac26786610b0a0dec24a840304ce41ba81fc1bf0df2406c5bc80850c1e105c2f785470bc240ac1478c7118ca14ec05387e90fca1f4c3dc8e99082a31a41ca81eb099e1984817c5851b2e122c808d011048140ae5f18bff204b2fd41888dbe96f302142f78b7920362a4654882a1051a2a92548ca91051e2a5a5bccd8f16f13d3e1478b9c9d830e5c3368ec09db312242724b79810a183c20b85ef20362de462fcc5f05420a345f84c5f96ea0a3c5d04b798bc21b9c37a8b790626169c150828d00d62fb45f28be318be06fc2e68503031a04546558f4f23352de637a902516f20c4476c8b66a04b1bd4812828f099e2e545ce8b93014e06fc2e68503195644ac89383ab092a443a76ccb95173a2e4c05381bf0a064a2465587e5072a1ee46858b9b072e3b645cc502596ce2dac6df8b70a037393c7874ed9a036133a349cf630c2d0856250825500fa03220f9c22d042a3b62036c69303e601b27e5d11b22260eac8834b4d8af22d347e5448d8a8e16147e8848ca03f122c25d50118dce36a41088059097508861109010a037116416b5011a0c608548434dc38286370a110c22d0442406a7fec14302324752115c239043e08ac80f4fd387623f466d482409ca71bd431d8e529f0302340788f809eef20549a642c99eee0b227e7c79906bd3f2e2bc857b0c1e452a11ec4fd0b9a18ec11e4faf837e009c31d86cd1a2d3e9e522841b14853e46526828f14393e3e4e9828f13b1145628a92c699a333445304f0f9c363c3a7c4c4410c2d3e1e199834115464e245594f818b9a143c3a7c16f0e9e1ada7bec6ff0a753de698680ba9e1f02142f78f0f1eeb3dd47bc82a1051a284a7bccf7513f60a3c5004f7585460a9c1488b669e1f02142f7833d067e3c3a7b9c2c123cd3da685c83b921593d8e2be860f1cf1) (ReplayFast.packedGroup 6 0x180a533c2a90bc206e46a085cb158523f606e85ef23560ad41c085f10be61b642f086e711fa278456e82a3014a2a6c4068ab71d823d8c57348fd856a0e042f885f30db21b9c9028f40856b0e042f782b511fa271c4e48cd32466299c64d8d3120c63aac6df4a67856a17bc47e936301ba17bc66983810be217cc36c85e10dce2f1c53e880d014a31147608f6319bd23f62f782b526c606fc1c082a90e0623f4533897523b60ae463d92330a761fa43e98fd318724b6464486e7015a17bc12181ff16fa29c40ca8d4894e3322c25d4a678db24a0415a88fd101a1c0c15585ef26c606fc1c085f10be61b643738a67146614ec3f487d325b23d8c53848fd8bde349406e8d30856b17bc47e8a9d1e6a30b41098c31056a329e210842d194d0ad62f78da104e60ad26d0c30b062230da15ac0b3056930c661683811fa623f2616cd751e6a2a7447e81bf0bde36c46e987a308420a8463c42b59cee06fc7be87e910421bfc9c78e751abe018482882b4953b23f462581bf070217841548f35086e3df43f487d3153a35d485c830b1fa630b44968e992466350461885c304d2133c6d091a1859e415a85ccd75086e421e2d0911a9fa7312c05686e71fa52a760df82a9054a178454e8d409e6b393c47e4d758bde10fa47ec1bf0bde1b9c8d584471efa1fa439f88fd107a35d479a90111d060c2c68a8d77149d3cd62f082a9055616846a085c30b9209a4135825f099e294c6d08fb7217219345c0c03f239d23f61c085f10be61b64373920523fe17bc1c08f3506260c2c8d888fd1702421c9194f358bde06fc8d58f7d23fe1fa439f91a11e6a282468a8b80a3430e0484391a1099947fe0df83810be217cc36c86e723fe48167b184cca3ff0aac15285e11a82172419f8a0ca3f7139c9014dd38702032c90d8e791ba547ce9ce939aa3d34b346384ceb859e0912650cceb031247a2619c5131941309e37086e7185e30cc61391eb88be0b1c31951e981e24982843c6d90dce421a8f1c305127d477644b830b1259476e4bb82a9139103ce7be866901e535d62f783810db2476c8ee923323c635d48f482ab127e0c2c45451e990b60c2c4264d75802600842f791c50db248340e580950be20e04198833f04ae42b46ba51e393920aac43f51dd83c2077c1418197241a25c68ee887b054e25c28eec2a9055621928edc5ef0dce20347909233238b47144b982a710f9471615482ab10cd46fe8df8973054224028dfc2a5055223a28d8c85505562402790c1e103be078c9a94e379c6e3c82692cd25178d4686373812f23420b5c1ba923303be078c17f51a18be217cc37383790c6248cc0ef82fe9e773cec15282ab141945ae21083970a764d1496e401980320e928b4c0cb250e0ec28b1c0a708423b028aac123256204ec16a8244a297105c95a51478216027289cc0ff027544de0e184290a7507d60db882903ea420a6d4c6e7025e0b5c6d482fe8fb714b468486990fb505ae0d9816b06bd44c607881bd0a1a20a40b5c7990f3a1cfc3a6816a80db19ac08c834d0dea06cc3c087230ff24e7c66a813f00d944b62318cfaa257106c685511da436032a887c5dd0c2d441e0d280ce9e47141c79187e92511441615b90569ca31bfc72850d39c36495a85fc211048542d609284c482d303b40b450b18dde1bb4064809302ea0244869464d8dc21b6428b864d0d8d42b62d985d69a2f1a5c68b50a983be078c17c50a78b7a12820b5c16b026d1f6e3ed8838a14b04f427250a38b661762843d20d032a386a594c1bf0dfa17dc6ac932f1651420e37a863b0d1141ce91990638dce404282dc01300420272650c45f19413f4e0fe8fd305f1416608e8d78895b20842568635272140460fe9010a0af1b84373845b0c9e18ca82ac45f0c65414618881bd0fe241363cf835ea03707f41215011858a0be26c7c6d90dce363a7e9c2c5058248cc01092ee8c63078c1bc86310ac53d8e914920d008a06540cb8f6309760de4267845b0ac53f4634b8143244d203699981fd10193d8e1d2801503fe4ec2728d32f1ce9386e16282fa9b1f192c34644ad8cda047437086e70fa61e0c2564d7d858a4ac2675c1bf01e24a0c92846438236190c9c8847d1af932ae82a83ad209d322e22d84ce98d302947604c4b83c2077c6a344ad895a4ce422582b70c65056e26e815b07a12e66334868a972f0e546554b758bde17c41c085d896db33ac11a8c628f9b39445f946939fa20a347e98b948cbb2db4146828f172d0e0670d80850702312c2f78b50890f3e441488bec87030e0462580850bde121c1098d8f18bd121e70d80850bde121c14783811b1e2dd2243ce1b18960e046c78ba0878f1be41e34381810a17bc1c08487051e31a2243c381189602142f78487051a196e2108be4890f02146258381082e1a4a1c0c6ff189602142f786e10db20e04150828d17c63d8c2438bf30cba1b1c19c834309ce2f6458890410a65121e04283811ec617bc14682a11896169c5f185cd225608d479b43819c3602142f78381090e071414786ff18961b8436c86e7182a14ec3f392110cb641142e9865d0d8e0ce41a184e716ca2be404687a68cb71bfc0e2853b0fce20546bb85030b9a0c148b68b6316ca0b0495844879c3602142f783811896404437f8b93090e41142e9865b06720d0c2998b8720822bfa243cb950dfe))) (q (q (ReplayFast.packedGroup 6 0x215e7c78291054e2a92199c9f1056a215c47e89fb05220ccc5404a158b4646ec8b6433394f21be45608a6119a2140c2e685390fce205450a89f9066645b451f4a1594c2173453c85030df22b040468837066228fa4fdc2b513e2215c47e8a21056a307415a8c250df2302c21481bb267e2ffc281808b0a721fac2ef8067017527d619e8b1a90af244442b8291051e29341c08291051e21946d9886724ae17ac37081bf14a6291452185dd1f4e17347be87e50fce1ee440a8d0b16ba292c1e189f513da30cc7298a4693eb290c2e685030dea0584046826f0136394c09e8fc71db2291a42bcdb312220e0437089f510b2284c42b8a2324ae28741888ea91f5e35b44f48a1909da30cc50d49f5854e27d45f6474f97e61f345f380f10a1a1d3a4fac9110bc20a9c5f28bf30dea44dc3f3881524222bdc0dd83c31b660a9c5f28bf30dea17ac1c086e117c6177428185cd01160f145f589f516220cdc8b68bd893eb2f8c2e6816102da026c729813d1f8e3b645f349f1856a1b842f0833f122227c44fa82a717ca121c37f913715ee1f9c908833917b22f8c1e1808b078a2fac28a8e85162127d64f882b5067e244450b8a1306223e446db8a1493e30ad419f891105220a3c526828f05220ce451b89f1068627b24f8c1bf14863e9c282808d1e7e3df2488c91114420a9c5f8491185220a3c52848fd867e180e31886d90c0623f49408291069a0e0436c85e10dce29ec43c887714c61bd492b852d067a0cc44fa920d147606542d186971c361e34517866b107123f630182ed056a1b649408ee88c0718c4148828d05da0ad41c086d90c0623f494086d9067a1b9c42789e710a227c492b920d032a386c4f584211ca123f619e92811b952186924853a90bb106c96646038c620bb415a86d92502180a313c45f1851180e37f81bf05220e0436c88fd0662180c185920d032a189c51a8a250a0e2d542d146278dce386c17d90a924ae0adc4418863157a141c5aa460387020cc437f8291069a1b642f0860314ce189c5378881110629a45208a3524ae029c0a18119241a22cc8ea819323f629d2313c6ff037e149c1a6850725121fa43f2878310421e2c2d1885d10c2289451c866b1cce029c3fc86890c4e18e403648fd852229fc28392890fca0cc43c585a3147922ce277814523a911a628386ff08d209ac9a64631867e18c2416d0412511193628292a082b72fdc0ad864d06f20ddc26e891a82b717ac3708bf92406117c0ad474b87a21372326c91124ad18c636c92810c61135e92b8c2920ae112c22f81ed09ae304a318c2ed056a0e0436c86e70c9a0c2c9068195039618c45878dcb116a22cc86946318db248340ca819303620e04416863117a6283c5eb86ff010e0cc41378143179918c62f586ef0dc21bb436c86e721520bec17e923d0c62386c92b837710b21394043891b08d2247a326c2ed056a193447e874b067a2c5a3a5c33d13d22c3c3a589fb162923f632685e103660cc447e8a1d183e301c5e98bdd0dea1a5c29680a50696370a47ec1b30a4e1bfc47e8a9d1446283c50885070d2e0d2c335924925112a7637f81b3010e2a740a1826f17ae27ec606426f8a0e3c2c1374a9d979a2f6c4fdc4291ca123f637f81b311fa27ec5118f23141d23f61518b7716d62d8c5b28507014a0d2c7fe464d8db223f43268a67867a299a47ec16111fa299e1c086d90dce0cc42de920d2152065417d8e1b059e33b492b8021012a3bba47ec1b3105b306c6118a1f0dfe141c043928906621f9c81f8bde8ff7070c702474b93d20a8c57c464da45e2c62301c6ff19410bb615a82ed1baa2aba176c33f05d916f62de825285db0ad414982a905da2fcc2e48aae85db1b649408ee11d920a4c15585f71b66356436c86e7142e109c5948ed1241a065467582fa856b17bc15a82ed15de0bb430182b505522b2a0b5c0f10a1605aa176c64d0c060ad42f7838119c2325415081bd0e020c445e084cf05da3f3a058c01501624bba359cc95054e29da176c7830fa617bc4df89c12466333c6708e9919ba406c621866b02324414176464d91fa312c35982a90c060ad41c0896f18ee48cc5ba84cf18b219344bf8b3509ce14440d98c8d18da05141e285cb083a02340b6874b08011ace1548603056a0e0435988fd189617bc85685f10dc225bc63b8c99246617242678c6d083a30cc64683c5079a10fc8b746b385520a9430182b5070223f46258a670dc21b9c64b8b3512de2e7463b8c990dfa48cc29685c90c9e404461a830b02321acc34b8695189a47ac64646b38cd60d2c37085e10dce1fe43fd882d0f061acc66a84fb056e41546464a678552180c15a8a668e5b0c2c3964a67992e2cd464c8c810dfa18ec7c08c6c91fb0aac1548603056a2932301c0dd0c060ad42f78aef0c060ad415589de8c0717bc15a860319c203741558603056a29e2301c33d0c060ad406e833f0bde17847a48b5b199e338c53b880d036614b437a80a518860d2c335811906623f4462e460381ba0ad430182ab0bde28bc8d584470616421a301c2a5101a3c4a15ac5ef056a23f43018af305522b3a301c8fd056a0e042f7860315ba2b3421082a115363aec2f788a7115241ca301c8fd056a0e0415282a9055610dc54b89d91fa62ad433585a105521bfc29385e114ce2a1419b834315762b442e4931f100a) (ReplayFast.packedGroup 6 0xcca036c0f106860ccc078806d02b60a3c17686d92502326c64e86f5066e313c64a81bf18de140c2e6863124ca45b2078c06d02b60a3c17686d906664a0464d8381166e32540788c8302e2327432f8339189e09248518c6f12fe0234288935f191d07b60c9932882e30a3c64a80f119061bfc0d986e10a0e27c49448c4f0fd21f9c3e987b5102a11a4647815d02e213941e18c6f011a173470b840082e3112c22c81ed190d03c60788c9d0672391c62740f18dfe49443f392110a0203c40d9863b1e9a09ac0b8406d895a01b40ad828f067a0cdc6288343193e1a5c64b9369037e47a2256c06d02b60a3c19986d925022ce40d984ad06724da464b8c7118a2023428292ec895b056c14786d906664a040368c9f070225d44bb925718f62ce42678c97051e06cc2f086f913e245ac6288c89058e415a13bc5eb0bb901b6036834300da133c13b815b051e0a3415a86e10db2215c20b860f0cbe1b1c2738511095a2bfc5a88b930e8a2e6a256c06d0702215c30782b50c4e091425681e9238e381a256c6e10db2215c307806d099e197c1c086c7048a0b3c0ee827702b60a3c256485780da09dc0ad828f051a0ad4370885715fe2e545a881b31c863df430b87e7172648443da8e8690af133c3a5c245099a0e040ee874b20b6468492b474f8e9e10b42108c648e9f31dc20c8c6c8e97032c19946278bd60ce41294277867e01b60ad828f07021b8403684cf11fa09dc4bd897918fa2cec92b8c331932324c63981bf2086411a13bc8fd099e01b40ad828f051a0d3415a838104ee0cdc31384170e9e1f345a88b870e962e4a3e6c60f056a0e0419b85bd0f9a0774167925720ae13323e6c33303920b2406284cd0482077c85847a792de10b44af474f92de251c4af874b837e4e22256c30b0bda122426684ad1b5224b2313c5eb0702443a30fcb7d1ad1180e94384a4895b125c2448c2884ef1bd459688bd117e495c59a81bf04ee12b43f284211ef912b645f88bd24ae193c596852d0bc24c7c3fc8b250d2a0b1c3138b3284ef19a43358b31163a0b1482b416b8b46050c50a878f04d64a72036c1b302c217ac0ad828f07021b8430185dd099e01b464c896d12de31b437a850f24ae02342e68837189a05ac22f815d09ca18748de832f059e0b220b5cc6d18ee147c64683cd1ac901b6267838102b60a3c30181b300da25ec4bc8c7d18e6495c20d808d0a0a1d147be8c930fce117c908864f18523a241638c5280db1bfc267838102b60a3c30181b313e2141c94487e90fce1f4c40a8469095a1b8413b861f24ae06cc37f850725121fa43e987e50a4e11c4327806d02d512b637084ad0c3f0de41bb896b1ab6251a256c30b0dc209dc23892570c9e05ae0b58c27025e0b14614844b08be07b4642427783c2078c4b48e1f128901b630f88210f0617843358d5f1cce4e7c25686890ad2076c15b827700da415c4b2416b88e21b9c3278e1b184d056e17682b502b630840b58b1917fa1d2c1a08ddb06822fbc1888db718111d2e15a815b05da2ff40b58b191842308c19e8bef037a359c3ce87ed1bb618c637a8503251105ae17682b502b630840b58c2317fa0cfc5f78ddb09af0c442828d6c82d70bb415a815b184218c460d8bef06223aa20adc15b067e05ac0ad82b513ea05ac15a8c2507022ffc2e6808d183a143c0d986f90e9e20dc5f0416b91fa056e15a84d702b62fc460e8bff02d60d0c58d416b9816106c38381bd0a0a023429c87e724221e9c19c8be082b7135c15a815b02d60d0c58b416b82d60c440ad83810e961f3418886e11ada36dc2758915162a245c6028c3324ad1f361408bf48e9705ac3a583111ada36dc27e8c028e9740940b5c15b06862c420adc38103661f34380831106be1e743a6815b02d6247448f92570bd61b845fd808d0e961e9c829474b97f6139c27c8c1708be474c3a5416b86221c045fd816b181d056e380831103660d7c3ce87ed07021b846508d6d1142139c282815a8f9b2f8c5f6808d17ca06cc20d85051efa1f9c90883391d122f6226bc2b50702135c61287cd16362ffc9b38c1d17e206f49668697066e2f823e6cc2517e206f437d8bff0b9a0234287883717c230743a7c9251246495c605841b1a3a392460c80f1058e304422f864f1851135e15a84d710ae307a26bc38109ae0ad437a874f17da06f46b38797102a1f343708bfb162e247448f85cd24ae30cc60b84f726991f3615a8bfb181e1734729474f89ae0ad43a787cd062235b4281902a8f9b06fc1c086e1121a243c5f28be31622495c20d85cd186634745f5474f8e9e0c447d78d6d0a062fda3a7c7cd17ce2c4468b833717b1135e15a874f03660e045f6891d183e247c3808d6724ae1e643ce87d30f26274c6078bfb0b9a023428788371ad62f7431a82c709ad274e18891308e9f0ad43a78857980230345f983111b6d1d3e37f81b307021b8428392890fce1fc43da88150f3e11a46b38beb121a243c5f28be324ae106c2e6808d08021d3c13783c308be4292199c2b50666215c19f89d306660a4415a885713ca0cf44e789df0666274c14889e3056a215c4eb89da93e3141c2d18a150f1e09ac3a68e8893af141c37a85cd142a0cc44eb49d3856a0ccc55689d310ae0cfc0e18aa908522acc4f88a831f0e2a9a4f8caa90852021c2838d030fce484474483311545)) (q (ReplayFast.packedGroup 6 0x2754188830b144d1eae52889e3060628ca3b9c7011b0d1d2e37f84211b0908a637f80670872344c0c6822882df1d340b7433386661084216897c8da74774182888e8d2725dc18189408cbb1294267465b8a0e2de21e0c7ad0781193e380835e8c6313bc63546018b1e0e9a2ffc5c71a3917f62ff86010bfa3ca22ffcf270bfe3cda315c6ff0e023252313c70115d916f655b83051599160e7558cf0863f016418f44ad838a06e40df8a84891b32540df8acc890f163c1d04469832a35ca22fc45f0999118e0ca910688bf1b9c25d8a7106f2495a22ccacb03662cd21dfce5f1c2d0ef60dc8e488667261c20c8998847b048411e431f8dde1b8437686d9063d0b168a9919d0756459a11ec27d217d085628f84a482e70e5c20a87bd0f721f4c3f28cfd1af105c637786ed00eb01dc03a81ae80db336410a404380da05cc02181710bde1eec41e42158842281202bc057074905c60b9806d00861b649148f74808701b402185ef0569010e03681cd02e608f402180cf01560e045be916880870d5c6ec81cd0bd6085402183330bda1bbc06282c507420e946f08789001600540b892408667032c30782c8847b08f42fb806d056a05cc2fb86d92502376211ec38102e608f403686d906664a045b68b9e825b369412d826902590cce0e6921b250203240568dd8847b05cc03686d90bde4a0462f823d008707341c0809f2436010c97142c5870245a430782c4847b17b40e6823d07420cca1c3c07f035d0cce2f585ef070245a43078215058b0ccc94382c8847b17b40e68381024a12fc11e80cf22d202ac1d2423d8bd617b42f7860f047a30541468b92847b0e041c5865d0d262d4437f85e106fa13f429987e90fca1f9c3d587b9102a08f482282c5072a38541df838704562e52162c3810dce12ec19982c506f207842b14387a5ba0efc1de823916cd0b1637384bb066618ac231825312fe0cec28d417382e61b640369229058a36cc3738d61070e0a9c1548a7d1462299435983c3860a0a021c3c6d900da48a41628387055629340b98db3148a109c15c83810be6111c2d083c314920e841cb9160878712fc121824503fe07a45be91c907610e1e36c806d24520b140b98a4f1b6631e40528e0919361b9c6b08e830cd60d2c64a85270dfe0e044b891c5246617843488ec11c021f9464383950ff2049425d8463191e1a5434c8c9d0672313a199cda504b609a447f431fa47a0842162c06d039a1b9c8aa806d058a02b493d8173087d0bb68e0913900490b1e16e86c6858b01b413e81cd0486091410881211c990ad60568d9c84fb164412141738bde1b64036922907021bbc37086ed0dce05cc163891104fa4b3c16282ed05690b1637386ef0dc21bb4148828f10ce0ad66be91de84fb17bc36c9229063e0b1413e82a7056a0a0450b427d8db248a42f7831f05da17ac2f68381121a158c19c8bd90bde2f3c335834b058a284c5f28429014a1bfc29385e10dce1a4413e87e5024a1ee43fc84150d320e545f5846309750c7e2f786d924520e04148828f1f22289c19c8a370cd6291405385ed0bd6219c43285630dfe149c1a686e10bc21b9c21091631492049425f8a470f821ff434c8a4b225a118c4f684bb037214045cb42c781e201b213eca1317ca2f3c199865b17d905ce2f585ed0bde1b64036922907021b9c078891104fa0bb40b98d7d2152158a0b9c6d900da48a42f780f112220c7c22083810bde0cdc36c922904fa0b142f585e102e6026c2ee84bf08620e1c2c141738bde0b1c15a8bf3162205cc5f3431f80da03c422085e10db201b491485ef070203c4488827d058a0c7c2de85eb0bba12fc2188e2b070f0ad45098be5179e0cce6348be8863f1bfc29382c7056a284c5f98bcf17b22f9c0e1866b263e13fc3f28536858f0c7c15381c5058d0c7e5098bf3179e1fec5f342ed921e0a9c42c42c79446283c7028a18858b28741538486856b0a9c1828a0e84fb17ac2f685ef07021b842f086e7069a0a441478867090e294c4328a450ac6149c37f80a71afa289c335827d13da27c415a8a37082e340c3f487e50fa61ee43fc84130d2a0f0c525815d09ca112c2318f3d149109f63358a45014e1bfc29385ed0bd621944338563069a1b842f08337146e092434b86d310721dcc3c6827d063e0c8c1738183029a38145258c33148d0ad6148828f0dfe17b41c085eb10ca219c2b18a530a0e27c451b82c702e6291c3278c291f4e290c22f8745149505ce28386ff0c7649443f38617102a2ba2078c6e7039a45540e685ed0bde03c4122824303d2084400a8121027605c405592d682e31bbc37680c5035e056e0b9809c81e349ec05590be80db0ad403680f10db20e1c19940f1856a01b407883330db24a0454840f1899e03c403682b5158e12340b8815b066e0bb41a182c485db056c17681550a264cec3e642c5858a0a3c0e28ab3154e38a455542c595a22b0c5648abb0a060f1c9918d0882b70bb430780f100da0ad4563815b091a1bfc0b882c50cbe25fc27385110a66205c3f2828f0f722b0c6858ac8858b03c403682b5158e056c16284cc85db133c2f583810e96185c1a185dc858b1bfc1c082ed111622345598a83154a495c7549057060a0b1455042ed87020a3c44b889515a22a1492b89f120ae0b1c55d417195520a3c562415b95620a3c56740f19c9e) (ReplayFast.packedGroup 6 0xea67e583af221a0ea488a4a39838a4ab250dc29325251f4627487d0942f19e480849f58616399a4e9c5e925b9169633c8d7c8a2b1a7c28a43f388564afa1f6c43b0b490fae52083ed07d631c21f6c301061e30fa1f5c30918550f6e8f990cb206209b47bd43d99f52088611083eb07e60f647ca43bf877e0a840b8422184420f6c1f6914284433e741ea8fb081e30884078496992d246b46534969a35a33048d6842d0832333a3d1c4f90a0a335a2ddd19708f6405a003c16501f2001c04744e193a627d486c421b8afa027a0b8ca1b0f4503c681b90e9043641fa042c085149225a450a8171067e17b407886ef0dda010c696846909c2073492d81af1056015c2cc44e189ce25a437384cf1ad2133428884951c2a35542dd882f21923bc45328e0d147213845d54a158c1e032a130c2c9147609824bfca17142a08cc10c908892231c0c4bf41f383e6244251cce0d1471299e24591c894cb089c83e4a63905e28820b8c6e10db21b1c32f82df02e12926042820494832ebc5c9830516f528fe15082a518dd28ee8da8263236d09867bf903d04c2427215acefd046640f2132c265056928e65c9884117550996132826d1d79284e509908f20e2086479b4a1394263b3c10d8eda942708cc5094a35896203aa2fac5f5256528ce74983b91f0528be5ce8b7f060a2f0a512c1c503722bfa510d0c921860ee47784a1b884610dc5d94a199d2e0eac74f45f5a52e17d250bced71d96086c7984a15a0da089c80e422ba382496a0f9c22b03e63872509d021044e41c23aacfe31fd611e47f2407380e6121423d912480e7444423e910880a7014c0eb80730ea9283e5078ead1d6611e475c4a0f941e121423d8f2e941f3c5c23e8f109223283c77d89111d7d283e507924f2031283e11982192101278e77d82311d7d274e86c847d090a434248ec00f1a752446119821b1da923a6310864490370a3c5b548119dfa0abe75f82631db9021615780f1010a206c2f78381214e204490d812c90370abc40886e10db2206a408cb7d06864dea042c43f11d2021494383b10b1e204232ac65f0ca923a621f88e89037206c2cc48e98f7a0abc37086d91037318497884950d8d0abe15785ed0c1e174c8b488118c3e3d3c5be42afa14615ec042843f0f790a6640882af12e60a6448742af855e0a5449048119202236414e88e890030b5c26647bd8f7a3bdc87483b9219d1ef63de83b507763bca3decefb076e435232ac655099d187e02b80ce8b33166477d8ef507563bca2ccc59907660ee4866431f899e131409284ba858f0b1c7718eeb076a3b9a163cf690776274a15ace8f04c63a2a11ecea110363b3a0b8c4cf039a2042078c23d12d217bc0b8823d01e21b8436c84cf0cbe1b1c15a8e1504850ad62678489099a17bc3738d6905ae0c7c121427da1ae43841d68efc847b0b1c15a82c702e309f40e686e7048608f48aa87bb02e234b43de448d9c4209a47dc82671c410b1e4b4848d015a03c43738d4f040a0b1c21f937b08c6187a349d03b2136098c87d42c7858e0912246c9690919181684a8263206512b681a8263212d12361a180430db24a0407884590dc21b642f084cf0cbe1b1c19c84e70a221234349924710021e543cd8911123a1e2c40587010b4212b4302490d93c6433c86d83ab21d111664868458858f1b8436c82c6940b06e4976491d9982023448e49fb89de32b248ecce118ba1c040a18a92905b07740f48024902342d409d480193f62d6c21787050b962042315d01f09990ebe7e583b5075e440a246c339068611643158801091a1bf494487e50f1624745f18b2b188e31ac12492d08c5732346268b3518da2fb40a28699011a09249ae44ad8b9632e462a92d317f511662568458891b3254246862b105927ee9238b4492e3004400f809c923b10cc2e592948c1739bc2d0860a9223244466185cb19c120066388c971936324459c84330e891a4e48689711239117e22f86928e4b051427788008da715d40b287248c133dec84982612061117e369831123b903c622f8d7501e1018e03181388beb1c14304445f8b6603c42f785d90be62d32078c5f501e20d0c22f49e393ca278a4facfd71fb527961d783b52199278e86a83a921bd117e2fa89690ba6183c1228463019607740f4809d002a2df422f49d7a56e47f22fac5b30bea17624eac3ad1f49274e1db90ae905b31bc59b89d3105a313a4e9cc6f0a0a2cda4bfcaf10a691d263e9874892f307144bac707257125c638091b890231824408879f237125a636c86e712cb195434649238e0a181494b92b2922b42a456d4171827605c48a349118f36202c48a89110e0e248c21b86089247331c5af491d921a4d949598ce0922b1e743cd87ed101649a4488cce119861c142178608921b12b40de81b715191176267845d09991e46681879126091a4e34988aa90c319a443048ff8dfe355c3bf45bb8b760f32326c1c30c9923f631d84ff15e920ee7d6938d10760fec1fb9142912f1bec68492c322d92256436841b10d11936044864c9117051468f48578dea480241cc5c722d91f6e27887da847b048c11e481783863df23fdc1c50a751f36230846509911f0640a86ae8f7b1bbc376831f24fe0842106c20d0a7103ce37f80f28f77041c91d47ad81da0b8a025c66d072e047402546278cd60c1431347ab8f56))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17dc2a6855b0bb20dcc1bb883b067e263a205c5f70a9a156c1b983770d56175c41d897d11860aac052842b0bc648521fec3fd09f6141c4db43fd919e13b446643f387e6143428389a487e7231c27f88ce823b04742f783f2823b25bc433896112be107c2af854d06e60dd41bb837903862d342738b1b12d61a944a383fd023a25ec37c86970a721f9c90888150d3e102c3db897716a622fc28989630cc618ec35783df22752d4e04492a28d3f2d34273886712c2257c20f81c3023a25ec37c85390fca0de41bb8b1b12d61a944a3852d263e1a7c4bb87b787e61b2e22080f48d3f0dd41bc866b0cd224b416b8966823b0de41bb8b1b12d61a944a383490a5e2d342738867038625844af841f07e6029429683550e1633ec34f88bf0de2050c08e89770dfe2bb208ecaa50ce624b44b3811d26150ff65a684e710ce070c4b0895f083e02941fe86cb08261ee498443fd90ce25844af841f169a139c05281c30f6e0ff41ff8539041a1f943dc83ad16a50ff64b08867014a257c20f81c3169a139c3db8b1b12d60dcc1bb8083011222fc289896307fa170c5aa43fd86fa0ff258dcb4d09ce219c0e1896112be107c05283c51636170c3db808b08011ede3d987b70f721fac66684129637257c1b9837716362d5622083d8969b2584220886712be107c010801306ee2a3c4b58b31117e025c7a34b3b822212921f9c97310ce0aac4af886712c225cc215837306ee25bc222870307e6170c8714b39928e1a54352896a966f0e5c3ea92d8966b0dcc1bb938d130d1d5e383875696671b7c18f4b3182aa4cea596c50909e226f2594c2a7051e2162592c37306ee20ec4c04b1d89d6260258dc0210026026258bc2c113bd1d5e3ab8a6e962b19d417d819506cd154e2a385530ae129965328a069623071c0a94b0f975a0aa45c94af396fa0a22178c2f113bd2bc637f864c85ff0b0417f4aef8d721afa576c1430a0a02345574ae98d7e0e92573c50703724b2a329c7090d1a194c26345b38b6616d43784a5194a2376253ac11906164e4a532c2a71739294641e804315a5282e36b920c93af48cc2b185b9050d0cb652882a114150bc6178832c8ca3143c53a46498c9219442b142b993ae0ae45324adf870242b256dc5b915b50afe31182be8ae7185c02185730bb92b7665a809c95b71244129807d05112b4e05682888b37166c1c64ad18b722632567c70b24f92b2e0918d829593073c8e5472193be133215dc2bb238e002c006872107492b1e3e58454958b07f41444ac38cea4b3a0a7c4fb029d19de298867695771c2c94244b3896619fa3eec50325951efe1e28699029a342455d87dd030e1efc20940c38b062bca05ec0bd030e030a3a9c34b02321d4a2ffc4330bfd2b0637d814509f62a4a55ec4eb078a2aee29c932309b11f1e1ef87c690733a948d440bf8522028c05f464d886a193237bc6f7107125763899280870f094403e83868eab0ab418791fc80e701cc3aa489b92be257401248999136226401241f1852a07c255bc55d0a9e1772545c1e104c117562ad854d0ba9277e33a82fa85870b0c17b4571a4ae1852251c4a303f109d613a8e3d1bd209ac12f85711a6509d64ef8de9270609d46e7825d06da07bc11f80e11c0638e41b686dd06a61bac1aa82dd1c321a3472082e70d0a2f524efcde92706373c4ef8d332486096c6c849df9bd24e0c12e8dce84eb0db413a8dce91d306f40e089de8eaf1e743f68806879717a481741f1860207c483e41d987962a2a037c1d900de1c5a1e5c3cb0ef6368a1e5cabb11d20f2c3ab4ab5877200023abc75711d3377412d8df68eaf23a43ab8d4491d339fc4748ab5156e01e45608e0f15861de415f831715792b0e01b85750eb2079c6fb822d00012b0603c8325157b124455d48e99af637dc1338abc8c7b15d431e88e8957b351403c803d1c952aee73d82691bed2ad606c80d715692ade3118621156b383c5728e6a88af036423e862108ad2ace38986149563141c0dc8af4906f143c2e68836955f06e49554aad85a6479a419c3051066208484141f5860a07d2555c69f09c92aa636f86d50d191a960ae92da8d431a84352856280f700f403d42318462344203dc17900f52a9e0e28e80954b0d4c33a86f0954717bc07a4597815a475c02ec05d0b2d2a86339868c953b0e0430d4a918022007c04c4a8da34e0842542d0ab215e0ecc7714a839f8a3e8c1d98e9c95032a047318caa8b2f165c1d24a819d9a3b0c1d58ec494e317bc8eb8a71050929d60a1930525e63392317c015015e083c8eb43d18c3a29d41e8462d8c5e18b43784a7d9fea454423b914e8b7f0cac2df4a798af6471a53ac0af050d29c60578256821f46ec19141018202043c9394a6f83820a9c8dc466f8ce219bc2b14a6b8e2248ba534c70f24ee19bc324868c949319d46b047df83764d422b9c70b0c35121e2b987df0c462b4a0a8c3a1090e04162c986f081fb041407e835524e606bc0a892fc8b7716ec8a68ade8aff2924153857e949329245234a65854e29f2524c2a914d515fe2bf8c828b7716ec8ab49d78572326a00cc55700311e3636a86148c171bf421b860a8ee31c043b7c1c513ad03ee14782490e0a179407d827b030e062c9b740fb8ee21dbc3c687950646060c95940f781ee000207ac70f0c35000e07d800301e9290638186f91939) (ReplayFast.packedGroup 6 0x204a3d3c1bf0dfe139c92f92888c7f22b428a89cd037e0d341b9837506f21294076811111aa2d7c3f4873f026e0c2c40089428a2b0dd41bc811b02321e9a1a6c6350c7e22b44e681bf0dfe0d3424b8b31137a145494484eb131d14563f48821169a1dfa1a6c63f139a22b431a88d5092e1bfc0df852706ea0de4555809701ea249c1a68b5b104a1dfc185894305ae26d408d8b5f0fca14544598b63814e268228ac34d137a145499d9281027a220c051872296bf1bfc0df92890a0a263a5adc6ff037e0dd41bb83790fda22844de933b09ba04f40ce86df1342343c25d811b13691dfe37f837506f21dfa555c6ff037e0dd41bc831115561dfe344877f16ab19ac3d34aaba09a209a31fcb55092e18fa4b3c37506f2242416b891890cf0dd41bc88f505ae23723a1c37506f219a433588668c7f18d44b386f90a4e0dd41bb83790a0e0ff444288d30d4a4cec26e81bf117604f40ce86df0d1e0d2425d88c51192046c334863f116a025c6b383110e8518fe2f4863e92cf259c07a837706f22aac34786970d2a1374198895092cf0ddc1bc81c524d22bd43f387f10d1e1a5440a879f09ba259c4514b558c6a125c5988ab116aa49a459c4b5596621be43f387f1102a1e7c5aa81bf1672259e6b3896713752d5659888a30d2a1ac25a6c31116730cf407a4acf93560b5c49b47c18f821f9a558c4ed0a062612555cab115ea06fc4424a93868203d2547c7070df6271253ec91f053a270251dc347069a025c48f497b8bc626624b9c2b3053e025c07a888d11962492461c8c30a2e263a4b7c3c5241525ae4a786a51355259e34a86fb0d61258e1538087152525862bb8bb492bf19d417c494786022422496c9c509ee26da487c43503863de245fc6f904dd226e47a839711dd1c362f1897c8a6b139c28184eb139a14f44dd451586ee0de436a870d09ba26f205ec44103861c1c28a853b0fd6177c05e851500420dcc00983750a6a02d404c8f97075a3e8229ac37306ea243205ec53512fa0a9c04580bc8f4f250c16b89b48a6b029415380c08a2b10a421a897c8803170c51d40f58f4e22fc07a897b012e243c010855b06e6004c1bb837904aa10044b586a50a7a14444a3896312be0274124837d011a3dc2200c097121e25844b787a7117e06e428a84170046006c010801309de14d43f287b908011cc627587308a2b25bc07a897b06e60ddc4b0842112be226c45f851512d60f14547913d0a2e0df44b1489b92be25bc1ba837712c2108404b890f014e17a429380f512f60d342af802300360dcc2aa83790372141429a87e50f721054685839712d6259c352853d0a221edc16b82cd12c604f4108892d06fa1c8c84282e921fd1ede1bb837915551e9e07a834312f51006685889a81eb03d42e6895e81eb1e9c4af896f0a061be407a92670a6503d61bb83790d2e2ce204bc09701ea100406e8961117e25ec53e89730f6e251c34b895f0b8e1074573896e8f6f100404b80f501ba25ec53e897312c222fc011801b0042004c1bb83790d4a1edc4b54a7d81ea025c20080dd117e25bc0dc92a9048e25ec011801b0042004c1bb837914fa1e444a386a512d61a54966889a94fb025c06e87a68f6f4b5444d46af87fa1edc46a4401812e037404b80210ab60ddc1bc840112d61a943578973083f095c954440181ea22fc4b781b9083e258427784210a6a1f9c3da85c312be0f1404684008d5f107c2a6855b1a01107e1bb837312be008400980f5013a0f64567843e88170cdc97740f58042156c07a811d866e095a07ac097015a03d40e4817f019103d604b80dd06ee0de495786e10a8225ac36c86e7255225cc2a6855b010a25ec2eb85c901ea010c20540f58d1a0dcc1ba83790cb20b7c4b184f314fa45941d5919a812f047404b841f0d5e0cfc07a84e7067a235446891f7119d1abe010855b0bde341419881970d5d1e1e19e88b6883f047404b8787083d282e0e7812314160bea4bbc5270a5a26623fbc8e10d4a23e220fc41f0e2615342ad9290883f03d404381610042004c04a84e70a9a156c2eb841f05563dfc2e48976883f021c1bb8379133a272c20f87f713721a944ab89c10d2e4d64573825f0f211fde0da814502da48443f387f71381107e20f89888f0f0cfc08e453992760b5c4d640f590f203d443e87130042156c29c8257251a065c90645398a721f9c19e885106f20ddc3528875066a220c37c88a08a730cf4428837906ee1a9443a814509ce48443c340f5867a21440dc886d09ce1c0c21385390fce484407a886306f20ddc3528875028a139c3c340f589ce03d23e4c85b05ae21c207ac0f51d111e1e3e480f5811a21a204bc11d012e03d45a6878723b20dd41bc88008f0f03d443f8b4d10f2216c19f88831a0a06c40cb81cb039e475c428884d03de1e1c42b40f5969a21e42f780210ab634140cb81cb251a21448d480f516aa170c20b8ae704ae0cd44414b5586ee0de434784dd10ea1a5419f8882969b0dcc1ba8dc6812f047419e809696372c6c4e1870313912c6e37e86ff138125de2e5898e8817439c87884d321ed025e08e80210026025c20547b78f6e2712433c8b705ae23223dbc4ef13791abe12b82868a7b0ddc1bc853c8d3f15342ad85dc8c3310d420f899888170dcc1bb840b0c3215342ad833f0bb9186641d89890bde110430c440b8816)) (q (ReplayFast.packedGroup 6 0x3d20a3c417076103ce0e2837306ea0de41d491211fd2105c06c80030ee603cc3998667093d03e6030804d01f222c44698743097e232437c810d06e60de42d38149012e03d40a3926d1012203c40288210fda1e2c5dc868b0c6a0c2425288b709ce49541988537056e22ec0c18a988293169c0e2830f01e6108446241479162025c07a88b5039e051c68288d0828f10dc90340f986e601340868379097e018407c84a524de147c1bc854d0042156c1bb86a504ae177482d826081f3141c37c81b925121fa4410837706f218d424b8af50d1e1a5426e89ab137623e42d38bb880c3018402684bf135a271408680f9119e270c37a88fb028e27040a48879039a25ec2d3811706e60dd41d88417239624ec1848d510b8e261a0a4c97b036a018c15883ec828f23ec2d3837306ea0ec420b814710f201a478e83971331051e0e691cb133224ec2b083cb24c6247a07cc04d00c2270c0a3804d1386018407c88cf021a006c2aa8149012e03d456490be829306dc313814a828f07340e780f510f203e446789c50dea0ddc1bc8999028e255435286af136e05144b1414790f203d425f89ad0a56045c37a810d06e60de434b814302921a1c31a84a509ce258a07cc9c50dea04342d089c101f2476407a88cf0042004c1bb83790d4a1abc4db814512c621e404e92e481f347641a24061938a270c37a804d021a0dcc1bc81c7026e26dc294869500c2129419b84bf0c6a25544d6814d028e169c47d899901f227048ec80f512aa045c0a48689060a052e8e5893a8293045c51d8825103a1f5c3c587f91cfa416419085e9022a24ec15b891f03fa0bda0a3c9c50dea045c3438987103e20544e289b70d2a24b435840f9822e28ec4bd85a11045018659c84e7026e26dc4c389c50b9a266444b833712a901360268061119e03e44db81378a262cc207cc061009a233c4e289c30dea229426880f9138204dc4c3892d028e2ce41af87970b9a3dda0a3c1bd167104de18880f50e2648ba07cc04d01f1045e1ba83790cd219ac29c40f9938625ec4e288a506ea0de44c3842f0b8e1cb426682d7127503be29585291355018602689c5009a01844c34063814a2662030c04d13861bd445281b302c20de41bb850f00c2147c3528955011a20da030c54d0ab6177482d8b34809b0184077804d069a141c37c81b925121f9c908806301da4122031c1610a9a156c1b9837706f2129428f85dd20b608840dc86f906ee0de4966808d0d1e4294137406180c203bc02685070df206e494487e50f160d341bb837900c603e404b8913130a1a942d1894881f33aa4188898a80c705841b9837909a2018c076821481af0dd41bc893105ae264a06ac37506f21f22031c6f90a0e06e494487e724221c92030c0ef009a0d34011801b0042004c44c85070df206e494487e7242205841b9837706f201844268b530112224c35288a30a3e05140b484a480c3227428386f903724a243f3881524221f943ec87b90f160ddc1bc841b12de228c352889325464c148b686f7048e0f9c4548b5d25522232026c0ef0df20d34011801b00420dcc0098379009a221408884a509ce144c44c88a30d2a227420d83c50a661f943ec92c503064b32026c0ef0df20d341b9837506f206fc02688d30222129427385132512262c4dd87e90fca1a5439f87830f72384c4d982d71282267c2168c41023221240df8369157a342c1e2818b028e052c49284110826025c1cc839b0da20c0c1778063094501360df80ef0df20d34293837306ea0ddc1bc804d0e761cfc3e787e91b764a2427384a502221d0c1fe86a52676137445d819d0dbe231498f84bb08122c0c464404d81de0d341ba837910020134185878708bd01360df86f90a4e11c41b4837306ea0de403084a509ce4a243f487e5104201343ec8a75027222dc42381150312063c08d81170a2624d4497893709761a54962928b0cca1fe41e480d50d121a2c2c384550c722c8a030c0ed022204dc08c88b6809b06fc37c852706d20dcc1bc8783009a035403081190cd627d472d939f026e1a240ed80d70ad2089c2c5804f01da00ac8f084a50e66139c3b187790fe64a245a081f90fca179c98f40618df2013406a87d308e20dcc1bc88b7022212942738513125e24dc03080d9005603e439987c308aa2c0c1d98b9881ab189431b868880c306fc37c92890fca1f6409b8189258a0f14498404d8f0606fc1b9837506f2013409b8119116e04447f883ad1ff101360df86f90a4e11c41b4837306f203b401584a509ce4a243f287f1009a035407c87330ef20524243814d029607e442380610e2d07e633589f5057e1a220a4c36906ee0de435285131176211445b814915124e7a026c7d909ce00ac238837706f24a2c24386a50a2622ec3a188b7263e1a2c4fa8753273e09e42c380d7009a089c0fc80f90e6e1da2243c37306ea0de449b8e5b07660ee489940ef88e20dcc1ba8379115a27340df86ff0a2a18fc27392890fd21cfc3c1882101de133416b8943061627d453a8e5b0f4e1dfc09b8487076644ca3d3c5150dfe06fc1858a751cb61dfc09b802b0ad21f12077c37706f203bc0a28143137a1a944ad40ef915a06fc4e686ff0c7e139c94487e910421e0c39f847106e60dd41bc87a701de133425382d712860c2c4fa8a751cb6167c3bf862307660ee43229133093e) (ReplayFast.packedGroup 6 0xafe04b80611636013415882b7136e26e40e2860b13720aa404b42b7856e13ac20d87be856f0d240268039022e1f6c4d242b18d9e178c4e089b9038a106c0a68abc80c32c6c1a4804d007226444cc899d132a25f429387d1086613a434c80d70a6619ac3f487ed0ffa20842f28917012e0c1475385f9108101361ba804d06f201844dd83770a821b7c01c831e80c3270c4c5899f009a00e44d384fd09a2018428c834101ea49a43f287d91a120cec4ac406180c2267a026c98b0072269c158851b137601344cf42b186ee0de435289590562270c46981b90072269c4c584fd133e106c97642b191a602344c54227966608861bb837909ca15bc26e41f987ce1daa09bd2652699018e8c8915108f2467a030c039134e262c026c37306ee13c41e2837d228100e601c89c30072018443f804d012e249405180631156262c29a80670116243a026c039133e00e4030887f014a270c214834706ae00e403188ab009a05ac4dd837506f21c1c6bb845f05ae04dc4d9888b11a501860318039138601840fc8925012e0d5c6bb88310072270c0fc8925012e0d5c031804d08be07f40428ad283f3018401c8063115606fc0fc80f50e0e1fec147924480c300e403041f9867e0132031c04d00c606120cec0850c29018e01c89c300c21c1c3fd87f10f3e1fa43e981c5097e26cc8dc82a1051e010c481892500c60a9c43f4063815a2b144cf92d9128100e601c8063033a12fc0fc8421132507e61b98375076211040ce84bf0072264c02680630dfe07340b589ab130613ac29987e50f721f646858d091232253c056833b20b603220cec063007201340b586ab08e20dd41bc84cd05ae067420b81f91b761f943dc8221044e36ec3f488210f061bfc1b9837506f20c2c3358e5b13ea1a242cf83b30772188c322913310261f0c9aa427980ce216a110c04d0072018c1ba8379099a0b5c0ce81f902d6105c9c789371b761f943dc8220844f24dc110c931125e342c4b38d89012d07e6026816b00c60dd41bc84cd05ae067444788a3082e1bfc011801b0042004c44e889909d614cc3f287b91a16223404b81db860a35b20cec1db0a9a156c1b983750ae62432031c039009a0dd41bc89ad05ae12fc49d88a500c606740edc37506e639920cec19d036606f454988ce833b2664185811902d626dc2948a3b03b61e049cf81ef24c6247c053819c83b71e5419f864f01e9018e25f88a506ea0de416b893b061604640b589b710f206ec031873b1a29018e43c80630a5228ec0cec723029a0ce44aa4039809a05ac1ba8377007206744db887903b607e44c3915b133108561b983771076261a0fcc0390881076e30c8986833b00e40ce8439112906760ce804d0dfe1a443f8879f067e03d41539364833b00e4026816b10ea0674273851710a21d14434419d809a384c1b983790cbe0434252403986660674026816b1c2626dc09986ab08e20dcc1ba837706f2197c0868999130e0e5c1e2915d22be3fdc897844f08a200e41bf8ae0833b384c02686ff02d60dcc1bc865f026e0cfc08680f5094a1fec27387e90fca1f4c3dc819d03b61d1446283c51cfa0e5c0c6841083b70734334899520b2472c49b419d839a19a44be9059239624ba0c7c6ff1141061619f80f482d7144429e41378a2e0dcc1bc865f167503e61ba83790cd22d52079ceef0c1102f6849903104c6432a030c421133d0136026806101e602f407c8137021a156c0c2816b054e0aa40c7819d10fe21b4140830510b607f492a82c114e1067608680210ab6004c97292af1c16095a0c7c87d139226740e682812396478a0c2c04302d504de086813682d7071437c837306ea0d84486914b0f3904de25f8137051e2ca449281cd2396245c1e18908826f1be41b9837506f20d8492387990f3a139c41087ed094a1fec31a842113ca267c5dc899281f302f4026806101f203d48ec8097067a0cc437c837306ea04dc468892112ae141c0b58598826f10dc73787e70fd6205440586f90b92210c45a890b0a0e45b207cc0f523b2025c0dc833d066222d446888bb086e286a05ec061017a07140dc80f5067a235205ec0bd11aa2ce402680bd11aa071c4e684bf136a19a4030810d01f205a409b877282d310844d040f9817a235402684bf136a2734030837306ea03e431a8169075e105c47f4169809a071c4e6810d026f0c148e5894281f302f403089cd009a03cc086854d0042156c1b9801306ee0de425284e7118617746b681690d0a220c04c8d2901163ecc1ef8f9e817b013425f89b5139a01841b98375017a04dc2d083af1396105c8ec8d7701e902f603089cd0dfe0134079810d01f205a444186910fd6202c05e809701ea249c8ec8b8f139505a64e6801b0aaa07348e58943060a025c85f40f98b42272c8ec80f5060a250c091925b017b02f444140f381e6273402684bf136a018437f89070b4e03e446a81b9026e0c3c04b8927134205262f4916a826f19a43a589a081f3241c2d384bf136a19a437f80f9067a1a2c07a882705421d4207cc149120d03ce030804d097e1be407c813701e6240c47c869509da05a43f28533084223ba0b4c8f50f9e23bc2108e7d030a06240a5cabd11d503ce09b804d021a03cc4dd84ed067a03d46b681c70602472c4a040f3809a169c0798149861e2ce2079c161021a04cc238833d01e6))) (q (q (ReplayFast.packedGroup 6 0x134190810f01f226f40fa80f512ba02fa031c05312a203e401c855f0a9a156c19d8663137a17742e6806281af014c4a88039044102fe02686ff0a661fac2ef8875017e022c48d80d70ed506164db83c51331043e07c805306ee0de408789570d4a26e44e0843f06e60ddc4ce841b25cd05a61588509042a2352087c0f900a615342ad8169053e043c0c2853d12a213c40c7418589ce0a7c0b480f900a601341b983790d8613840c98185068209bc07a895502de0c141b1419381da013437e805306f233ec3db8955117604f40c9819f0866468c04180890192218a14fc16906720a7c1bc83770d4a00e428c429f81f215342ad829f031f17640c7429f86f20ddc352813684df129c01c81070991088619b851a831f0dcc1bb90f70f8e43920c2c0390a3505be1ba8379129e0b5c495416980a6043c1548293012e03d419a890a826f13f427889b6821f03e401c855f0a9a0ddc1bc86630baa043c3528b2d0a32172c031c37306f2018a087c55f0a9a00e4331804d0dfa03e4029837306ee25544ad85030c76171c8be9159233e018428c868f044103e6026810f0e0200e41bc837700a6253435289a301f2231c0a284f9011a2abc4d240f9807203e44d4805306762532087c03901f226a4029894d066a03d207cc03900a6253402686f50b9a0de41bb86a5134613dc4d280f9026e063a07cc03900a6253419b88c680a700e40b780f9009a1bd40878053134a140c2e689a5118e2ce48b6926524d1045e1bb869f22f9018628183d507be1f041e34053821e03e42af854d007201843318317009a008c00d80210ab60da41b9855506ea0ddc1bc863b0a12060c1668117012e09641088053009a03e408785090306045c07a803900c20cf4291411782d2045c37a81691e1e20cc49d40db9a5248fc8a283e71f3d014e8bc919322a6459c88090bd211a18a406d8383070a16342d8805283070dd41bc82d700721312087c18502de013407c88cf0072231c31d83f30dea1a5c13788fd0d62060c087426f82de013407c88cf0072231c0b48097049222d20c2c039009a03e44c08987167205a634b81c511f903e6030898f00c20dd41bc816905ae26d40268039135203e44de87d1138903e60308039135205bc46a821506ea0de40b482d7136a14ac1a98185009a03e41a483770a5e15040aa89c50dbe268437f841b0a661fa43f287f110421fe43cf85e9124e025c13788ad038e048c6b081af120e02b43aa888284df071437f83110c8508562738b31165905a6030894302de23540c2804d01f20d240b48b31138a139c29386ff131e268420d85330fca1fc43fc879f0bd209bc493416980c2271403089bd029a250c0b788d5030a013401c89a909d205a43f287f10f160c8c10a879f04df025c18287a0842b092449341698dfe05a4299418586ee0de434786990a8226f20b7c061056e1a5c10a82b70d2e01840b08039053e1484158855f0a9a198c026816f056e013437a8697028600e44d281b90cb609bc2e18083030905be37a837306ee0de431d91792326454c35883e108f605bc41a42b780c200e414f82b1009a263c4de89c5031e1f943ec8d0913410ac6158850f0a1626a2158c98f0a1a260214fc06100720dd41bc8226842b013401c8987131e26040dc88fc830b00e403081610a4601341b98377042a2c9441d81b911fa263a030c06106f233ec0108013013a06140308d2d0f6d0616030853d09ce0de467d804d030a233c42886ff03864a243f8879f0dfe0ac20c2c04d053e06144c388690dfe49443f8879f05630cfc53780f4830b0134158870103090ac619f80f500c214f427387b7027a258c5768878853f01843db813d009a00e44d2898115e221ba0edc37306ee0de48a0917108f6400206bc2a7012d0186026803900c2035c4d189b7130a1bfc57684fd119a076c43a8435038602fc29d891b0fe2025c3cf8a6e83b70c5c010855b04ae0d04954899501ea246c20d828f254d035e14f80d7030902fe21a81c3102e022c3f585df017d035e01c82b124d21f943ec81db1a12035a0edc039056201341ba837913021f444c182d703b624ba158c4e91639035e026803913221f440ed80d6853f018401c8987053e01343808039134a13c418b80210ab6266468482b70fc217a43cf891f04ae29bc9548878853f261c4d284f1062e00842ad8377012e03d412c891f13320f141a0851b049242da0fcc44d1e79018658d8349009a00e41ba8379057e01844c0898713121c344c288690fa2149c2748699244a0bbc4c1406180c22c6c01c8373088a07e404b834d0bc6107415b89a3136e246c43a84fd053e070c57b8a951222020c3f141f9963600e415882b7134626dc4dc887509fa106c29981c505662bdc3f589110bbe07e215fcb1b0072018418f82bf06be025c05682b1056e268c4db88cd09fa106c0e2814324ba4bac451808325ad0d7e58d834d0bc60adc4db8aed11990d364e089b91242106c39842bf80c20c7c15f834d0bc617a4490434d963600e415b89a3136e26e448d84fd068203d414e924686430dd41bc86690cd62b3a18fc52d16360d24026803906ea0de44c0898713121c344c287d109d2109c34c898305de39b215fc0610a5a2c6c1a4804d00720dd41bc8097057e26044c389890e1a26143e881c509d21a644c1853705df0b5c3f287a5125d) (ReplayFast.packedGroup 6 0x46fc3879263255207bc2b08acb04ae19d417880f70d19018605f8039039a01841218245235e49ac16a91ca80c300e405f84c306f213041ad83590042156c1bb80ad149249ec20b80611332264c4c889310a7619b415487e9133a1f4c95481f904ae1a944ca4061817e02b493d841700722924260835b06b2018415480db927e270498e89b081af4c9496c406180721534010855b00c102fe01c80130a9a00842ad82a9051e22a444680618e1e4aa493e825706721772026c2d7113d004e0098039017e013406b81bf086e1a0c07780f4809b02fc2fb8013009a04cc01c837506f20b9416b867500c2131c07a8659037a0c3406d88fb10ce238421b80a70d1a39bc48386d90fca1a5c3c587b912ea48e414c860d1a0d036e05f801300c203d40de80db086e03be154897481b7018407a85f706e60dd480d8a7d0b3102fe009813300720dd41bc80bf05ae19d4263865900c2036c06a89c081b706fc05f82e50026013409980210ab603d4186870701b6240443392390292107c46c40db837e00e4099837506f20b5c26386750cb203541ba837905ae26c438380210ab6095c99889210292267206ac70f0d1902fe009804d026600e42a6855b01b603d4181893f01aa1c3c34686e7099646a405f85dc81b7018400940d7802600e449d83030d0603d206ac13300720dd41bc86350caa196426384a705ae05bc49d89431a2e24ca05fc039097a00842ad82570d0603d405f86530dce4aba05fc039097a05ac32986751256242449d8a39126d029e384896480c7021c1248f6a80270134009806324da49bc0f980210ab60964470885511b2019c12482911db9018e0098133012e0d5c181830d2472219c42a839700ce0dd41538ef48027013401c80210026025c18180a700c609e2053c09706ea0de405380d5017e0b5c3ab893a817f406c49a40a7812e06f41b9837506ee02fc498885b014a10941cb80a71e1a3c6405d83e1125d02fe01c802100c707f403181a525dd004e01c80130cea0dcc1ba8599048a0b74594868d0e2203d2011c2650479006e1dc90b280270084026855b04b2006c2af802306e615541ba82cd042202fc07a80d70026218c42c824901b603bc1739079075a41ea077c37306ea42841d6909e8027013405f80f501ae00e400d85550422008c2af82cd0026008407c8a6b00ce22d404a80ee81f3013405f80f501ae006c2aa82110046157c166806700721c44010855b04b2036c91780210026025412488bb01df021c74682e71d21036e76f82e71da5035e010855b04b2004c495827910b6242406b88b7012a09240438e8e81af15342ad83410396250c68285d7127e09242e48eec817f0dcc1ba830304f2216c48480a7028e0a6a053c5df0fd6201c49d40538bde1b2a026c0530606013449d8053060601341bc83770d4a24dc49880a7017e035c49f85e3037a109c73787e50f72104c1e2892e817f24c40de837306ea2424147890d082e24ec49787070a761f943dc912a809b00e40538053068e0de41bb86a5162e0ce408a804d151e0cdc4ca899911662312026c053061a029c06d80390582257c0fe833906ea0de416b81bd06ee1a9418b8a8f017e246c4db8149009902fe01c83390582257c0fe8b17022a0de41bb86a506ea0b5c07781bd01f2247c4e28337119e0a3c05f40f980720ce45478b17022a06f41a388b301f21fec944841b09da263a07cc0390582257c0fe87f10f3e0cdc9b2828f1169036e01c8b17022a0ce41bc834706ee1a9447c89070df623ec4598337116102fe1a381450e4d029e05f8053060624ec05f8053060604cc0de80a701ae24fc49884230e0a0de41bb86a5126e062c29d87e50fb224bc1e284eb258a0ce44a140d786f20ddc3528937007215342ad85ef154624ec8d48417125e17742758745067622da05fc13300a60c0c0de830d014e062c1ab837906ee1a9401c82c10672257c0fe9239120e23e437d869511f610840a540a7867200e405f867506ea0de416b80db014e1c3c2d7868c814f035c48f80a71331036e5b1892681af035c49080a71339035e1bc83770d4a035c48d85ff1225035e14e837906ee1a945589246817f2424053893080c719d417e40618d0600e2029c33101e900e6030805312920ce401c404d86ee0de44b5403981ae013405f8061130e018c01c806100a60ddc1bc89490d4a261201cc0d709fe13442af854d0072198c1b983750a320b1206bc0610072260205fc63b00c7263c030c33301f200e4031806101f2014c02680390abe15341b9837706f202fc331810f0a32148c352895b0c76045c8ba9145247e11ec0bd9004817f014c07c806101ae043c1b9837706f2036c89f914508fa3fbc05f8f95011a0ce41a188ba81b70ddc1bc80db22ea12147ff80bf1f560fe4362917281b70dcc1bb847908f6401405f86c501b5043e1b9837706f245048b8847922f1035e03080f90d860b7c0ed40bf82f6416a030c0f900720184031c4e7026e14f40b4406180a60ddc1bc80610d4a2554031837906ee1a940298cfb117606e43db813d009a1bfc29987e724220de41bb86a5117602340b6406386f2018401c8375044d01860298039030a018c4a589950442013437f80f90072157c2a68373017e198c4d0863b0d2a01848a940bf80a60ce44a5406380a60f144a88183126e035c03188cd0672)) (q (ReplayFast.packedGroup 6 0xf8c72b41479cc20f5c73441378a9215742ac829a822f15242979219079e479408b8e3f07f634d208bc3f507ee352a087c52f021e2d3c5a284f116ad043e29784f502ba32ba079c5fb0b9d035e1c6838b001647b205cc145078a0ffc3d987b90fb2104c36784d8812b05240f78240811339540fe8a1703d207ac0c9823d053d01a62818aa680c7195c325822080c32574417402382ee473a00fc08900d201ac031829703ba007c0ef81e10022008c198833d1172025408780d726c1008e03080230106045a011c023011201a40358063052e077400f81df03c2004405c8337012a3d4406bcf67042e03ca05cc06b03be2514448820d03e224a2011c06900c601840328022811301a40358063052e07740ef81e10431018e0318061110201a4109818900d6077400f81e10022092442f80d7066e0cc4439884f012a219434a84fb080204da031c069042606240ee81df03c2078a030c06904260624030806900d607740ef81e106720d0c10c88b880c301a410981dd003e077c0088161067e0ce40c480950112018c0a1814710be043c05c93611ece177c10b806080c701a4109806b03ba077c0f083390312018c42f82198492078e83b902304323b72031c33f0672078c397801f02c2004404a80690426062403581e100c602e603580a3003e0584008809500d2084c0c481dd03be043c9b080b904323d9a0f1c01f02c2004404a80690426062403581dd03be1e7413d80a326c2021c0f18f67128a085c1ae427b8f3a1e3c0348213031201ac432885f25324bea034c04500d1078e03582490eea1e3c13d86cf25f501a616181e300d2008a0f1c18900d6078c0ef81e1041a236c16088af066e237c124907721220b9c84942c1841a236c16189050312214c03581e3003e077c0f0801102c2021c04a82c10662237c1248f6d1eca0b9c7b742c38312214c035801f03c2004419c834311be025403188ae8583058435588e5068a2b0406b88f680d301a44298067110d045e55b811680b7016c52a42bf855217d215bc087054e0b2a159c0810b8209520adc1c311f901de01e807702b504162c781048027004c4eb42b180261922156c0130aa50a7e009933c853b004c350429b802615c214cc01326310a560098a6884f3004c33741018026040207ec01301f909be009891484cb004c416426380260bb212cc013157d08f60099232846f004c93b42358026483a118c013242d08ae00991c2844f004c8e04129802604a2012c013004908860098562842b099c1348f9c841b078c0ef925483f320bc079416b837205aa0fac1b9117d076e2f78ac4839715b411841c5893636ba0e0c1c511d1064e09382c2831f1c1c520418999de01aa0c2ccf300d5060e03c85be82e7004c139806b24e5001e018800682df10840b9416b8df2196a0b4c6f913e1057628587a2829706cc42b4149860636620a3c945028622f209bc295036e4bfa087c8b9010e217a078c6f90a75008e5488ab7004501ae08781df03c2351c035810f026e1112035c10f028e03c4625806b029610a409b887a81e3051c08780f103be0784625927123ea0a0c2f086d910f6065c90681dd03c221940e282a9213240dc13185f481e3052405980f1021e077c0f091f5008a23940ee854f003e15740f08011067a0cfc04a85d704c105260a381c3021e05240a5813724e21b9c790893d1aee0c0c18288a7138e130459b89ae8297077c0f091f5133505261598974828f043c4cb8137137e178c29681e303be07846259271050621dc03586e70db21b84050819f032e3c84197893912a6051c906896c828f0d2c0f181df03c20acc38281c12182426483f831906360ba41759226826f077c0f091f481e3043c0ef81e123ea043c625813701e201ac43d8429133503c60ee81df01e104de0878c4b03ba077c4df80f100d704dc0358876826f10f4215899680d7109c435402383ba0784011406980d201ac425411783ba2a2a08ac4390ee1043e0ee81df021e08fc46b410f83ba077c0f940f9821a0b8a06bc15d01ad03de35b86c90d6903d6009822a81df12c493a40db837206dc0da8a4c81af078c0f086a9065d02260db81b510c900e60dc8505086a0224106401381ae036c00980391e11036e06d83ab01ad036e06b801306ea44541dc8f0481af0dcc0098375220644341d98f02817f17a48b140978e1e4a02030c79b06b90136383876e8073004c1ba83ad07724452010c675014d004e009837306ea1662009c0130072008404b80f50e224a04465884d05222232010c021009a004c4bb835b06b200e41bb8379055a222447784c109861094052889b11ea23ec47887d5166e14ec46e87e50cea1ee420a86d10d9e12bc2548189089a4cd43fb402180720084026835b06b2004c426885510da130411b823510e221e41cb889507810136026802106b60d6400980390d0201848d580bf12e622a44ce84c11492036a05fd1ab002600e4426886d10f221f42608a491cde21c406b885a80c30134010805300710136594802186b60d64009803900c2008402684c1017e23d447788fb0292236205fc061004249b401c8013009a2b0c14a8946809b222414a888c804301841ad83590026157c2a6855b0aaa0dd41bc8021111222744528237046a0c0421083c1111e0e5c026402186ae01840e680ad06aa00e4010855b0aaa) (ReplayFast.packedGroup 6 0x197c0688c55168a31b4087810d05f6330c61e84c306062b5a087c6db0dd2043c3468cc2821f06dc2978cb90d320d246528531196e149433487010c9e1e743ca87930f161fe426d92d30646101c2078bfb048e0adc9548a5c8213011c07180fb01e62b94225852f197204dc6628111067a0cdc6368c55029a042455c8ad6821b06a43748305021904261a3852f19721a546528531196e06a429286e9023606f408488290606043617d8c3c82131e643ce87d30f260644255840d09b503ee0878343028d03ce07d804701c614bc65c8531196e06a437480d106860cfc0878b4518da03cc076810d05a200d456b82fb02361cf41818c3c81e7038c02380fb0db61b8c2738343021e197c36380010ba62d1425280f301c632942988cb70e6a0e5c6b781651a7103ee02380e30a5e32e400084e70352066c0d186e9026e051c088833d030231b490c80f305a6196466182fb187a0c142c48e2481e71bb436d80f3094903460a2814d168a0cec62a404781a214bc0718047021204dc08b8001035a066c19f815d01f635dc20b842902c2033c52d416181a2045c09b852f01c60cfc0ae80470212000407d8d770852105c0d6819b09de033c4f7415d8c622caa084cae3150d03ee09b86db0dc6139c087865f0d8e174c2e880e30a5e0c0c188830d01f62ea42778b0081f706a437480d504de30fa068c0470002038c36d86e90a5e03ec1a1814701a248bc084831102ba196406a40f389261c7c309404781e6011a07dc33d0686038c297810901f635da0aed1171995042663584ed18e503ee071852f0e9e410c2768281194503ce071852f01f60d0c07940fb8352066c084813a808f011c00080e309ce1b8c0d486db0dd2043c09b88c109862d2407d815d16560c3c1828b01163e197c2d282fd0d8e080c11b40fb808e038c09b80fb067e2caa07dc281022d011e00080e309ce14bc0b081e309de045c087804718d603ec2618cbc81f714bc37181a90db61ba432f86c70ba2174c140830f060a2ea41378c3a808f14bc071833f03c50006000804702c2043c0868047000203b4071852f01f632e46608ad7028a06cc0b18c6d14b21e743a6803502cd058e023816102bb0cfc09b40fb808e058408b80e30db6066c297815d09de06e465d8e6f0fe21e7c52c920d18d5011e000804701f604440a3c0e30a5e03cc65c8cc509e632ba07dc343008d03ce07984ff09d232fa079ccb309da32b2068c5ab15a9011e071852f022e2d145a3815d01c62d1407d81f11655000607184e70dc61b6c0cd81a30a5e03440c08117026e00040ae8047168e178c0a386c70b8603cc54381bf057e483459540f38dc604dc36d84e7022e178c38181470d8e170c29780e3168603cc087852502c60afc5958335164e0d2434c84c310c22d220b1c0e301e6043c08b818702c6130c5a441638cd205ba0a3c1370cbe043a07dc6db03364832023c4e70346066c0688181000214bc071811702ba0dbc0b2843f1a7d000627381a3033603440c0813706de045c07186ed035a14c42978cb919822d142f1816302ca00042e18777028e34f426984d51a8611bc00e833f067231b42488c55055203ec15f892317f6101414581ef008d00061b784e70346066c068818101c62d140b28cc11a960b84000413781c614bc09b8cc5197213ec5a2413783c62d2c2768b4281a3139c37186db026e06246c080d10d8e0b742a18d5281a304dc0c48d8101c614bc66480d10b9232a421387ae831304dc29780e309ce06240c98cc9041a03446628cb909f62d1419e8c6d055237f2106c52f01c6139c09b81890326332429780e303c608342768ca31686109c19e81f118d508366548b4b084e0cf463981f1855225e20f1c4ef0a0e32fa0c9c6e30db60f4c3634189826e14bc90c84e70dc61b6c0c481931cc2078c297921901c6034466485c91952109c1b54193826e06240c980e30a5e134c65d8cb91946109c0f88cbf0b9210fc73441f189ce1b8c36d81e28327139c37186db1ce2064c0f1c65f0d8d064e071852f01a233242e48ca9084e11aa0c4c13701c614bc0c981891ce2078c73880e309ce1b8c36d86c71ce61ab42418cb283c714bc071818905ba367c1348df28327043c297921901c6396423b8cad195e32c42768cb30682319c1548dee826f176c1a181368313134c23b8cac826f043c09b84e7123a14bc298814708de124c252415d884e2d1c2778cba821f038c297810f02ba14044fd415d968613a459f41478ab2152c2ec41378d82176a08bc0e30a5e328c65284ef1679038e08b80e3026e0f5c1ee87a9028e045c09b80e3087e0f941eb84931a7d051e08b813707ba0f8c0a3871f1c7d045e297877d022e0f3209bc0e3026e38c41f4836a826f038c21f81471cae124c1f88d3c81c71bb436d86150dda1b6c30d81370a5e038c1e6818902ba38c20c4c1370a5e038c1e68545000104de1ee83e507ae038c37686db0c2a000409b8d351c66110467f81931b2615f42ee83430a624dec1d18188832737ac67f825b1ba24db42cb8189876638ba09bc49302ba34fa071c0e30dda1b6c30d40e3826e16dc2a880e30b5a391409b85b701c616e46eb8def031200042a49287075638c20c4c25d1a79038e09b83e501c611cc0aecd1b0881038e2a49287000215441ee85310742038c71741378db604da0a3c14707de)))) (q (q (q (ReplayFast.packedGroup 6 0x914011833103d209cc03581eb042e0cfc16782db101a0d542df826504ae1564039808102b2147a044c28f04d634da040c2dd05b61972039c0e501ce03cc0758365096603ea011c24503d607a41218023088e471c14b4023848a008c139806b03d6085c1a1820503d22b72011c27300d6091404481eb042e090c0f7820103fe09fc011808100e603f406184bf01dd03f625e80ef892a02ee93a8dc680e70914139806b03d6085c121820103fe09fc01180810552022416e82db04924e942bf80732482371c93a80ef03fe0b3c16d827300d603f4092834501d6092c1324073848201cc0778dc680e7283c0398067026a09ec2e48ff507724052040c1eb059e0b6c139806b010234b42348d23068a0934125822104ca03ac23084670a3902060f48cb523dd008e122824303fe0804139806b011207ac10b81e9059e0b6c124835502520aa405d92410046020496084bf09860d1438a824b023e0992040c2db2482090c16e81e9059e4e942bf81f10102099411380eb01de0b8415b831709fe09ac16284851f31008e139806b196a008c13140bb8252091412181ef04e601ac04481e903d6092406180bb03a60cdc91b91c703e102ee122827300d60224094824304820aa413f81ff03d6085c0f482db04920d540418cb50306473c0118265066e045c118815924ea111c17091ab0632063c6dc81bf04321f943f5827b18b61e2c2ef82a700ce02ec3068c4e82530914121827f03fe0804139806b03d60b3c16d812925ca34b42348d23068a0934125822104ca03ac2308465098d04a6122824304fe07fc139806b05ba07ac10b81e905b60d5465a826501ea04a43018d97022d04a6180827f098e09cc03583550252365c079430186520c0218dc1170c050c060ba834485530c0415382a914fd074e13f81ff04020b740f582cf04e601ac1aa834503a609341258329065603cc110827904ca0394319411f803a047c2df80eb01f6057433f40df81be0c6c240848322210c6e88584852251037e06f8fe308fe3f9a000c00107490c5e18b8ff31d6a0eb47fd4317862e0ee41d58eae862f3ab41d98fec8493091416d857d04e601ac16781e9042e092418b92af050e01740cf81a502e603ac2218a6707610c66783911b0766444a18bc2450afa0c52187c67b0cf20882186c447235612320f8c83b03e10c0652982ab19390b8635982a905c10bc625a863285df09cc0358325049a018c17142ed80ba04b215cc041275108562a483371319076668c91d107720854711415f950209a415b4103899e040c25284b51bc6057a061c2b90482030c0ec42e580ba2a0412d801a83b30764172883f273e046452787850e821f7a175c67709990ba6816825d1ebd0b9651382ab186d0b861558a4c83b30a9c15481d885b30ca403f849085af067c0d28173146a4872166c4a10a92486a165c355044e05ba07fc197034a03fc09d42c39d263e0c1d68f84858306640d580ce82071954267845d0206129215fc6dd0dde185214ec01505390af60948bd0856f16746b88f1507563c7a14fc77b0761006e542829f00363b9214fc3ab075a3baa14ec1ef06da07ac14d816301f6177434d8220853707bc1b6826504220bd403a42998e1e018c13c868c852f01741d8428f94663e320b4cb8d16e62c245e0816917910a366118b1917be05ac60d428b828607d2140c9f7147a29dc53f8169143d09ee5188303149d07c60f882a7055631ba137c50514090926142824906722b6a05bcf01016e3a7c3428ea2849315f45b04087854e0a8c0438afe848309041548ec6848327641558acc8187030c15587aa846b28fc587422f8a3e148c14e8ed8842707bc1b680f30456054a02cc03f015a07bc1b6921b0a8e15241c08cb5255e027412b821300b2046a10cc5fd026a373210bc0431b1e08f2109c20f053208ac079420d9d9e41941dd9070840739741018ec30776413a101c3b5076e3b320f8ca5f0552290a0f2c0850511078e09880f283b3052451841bd8cee08da086c279021906be0208d2e814b02940d741b7839a03320d7c81b172906b608d809c83532bfc1478af883473d749c0903882bf057c07940c38b0616f4061419b895a43820c9c5751a210296150828d17c9012e052804a832307ac2ee41898926032a026c4390099016e0e480ad00b603220c3c19725c105f61a9812301e503f609281c701fa04ea07fc0ff021605ca0b7c1cd015a03ca025c52d0696012a0b3c05900aa03ca018c03102ca4782082c6750d190006000810482c700042d9416180020e1a07ec00101f901d6000807482bb00043164151800205420a9c001151905360008aa4828f000456c413780022baa08dc00102a5045e000938a8223000434e410f800248f2086c001046903ee00086f081e700040d740d3845e2db44f1405b8002024c0488227038e0d5405681af16220a640ff8d7e806b000402d83a48003034c00081d905b2125c2e28ab901da00d40878ce881a700040ec81a90db614c40cd86e901a603ec24c813b02f9034e07980d301da043455a80351a69043e000876503b1043600085a903b1042631182e7057a47343ad40fb80020e7c0ec40f3833606a409d85c481c71ffc3e1839281a329ec1518bc4808f25842bb92e903c9000607181a90dd214bc0008047197203cc2258ae501f6042419c8343067e) (ReplayFast.packedGroup 6 0x12e1aa9263039a051a01cc27300d60d5407d8289061e165410740278cfa1332012c9d105562a6a00bc2d90b7200241aa801706721aec35c833f09220054012883d062a0214013854700b62b6a012c27300d60d542f785d3004a29c2013c3390922005435c86bb06aa021456d80fb021e083c179867d05ea1c8200bc5b9048e00241aa85db0bba1afc2f7857d0af2005c06e8331067a1c4c980849114e2105c317810516da34140d880270072281c5838bab0ca22e2a01cc03900964b34045868f0d2e03ec57e82f300d1012e5808791171100e64f3879113fd009e5868b91141a03445d88bcb02862bc200bc6bf0bb60b640048039002e0cdc0e38491015e05f43174017807204cc00b85b90bba15e42be85650b86091c0048345064a009c20b804b05420a8c52989ed148601b4526404b80a6299402582a713ce280c036c08d00d31eb41de404b8df22e4c5008aff0a1e19340438d03027e0ef43f3876d0f6a2054138840301ee12149bc4027868a0c9400b80390b7217742bc857d0aca176c2f780090c361bcc36b870f2562009c15082a314a627b4526832d144e036c1848e0501f2291a013c13300a6299401382a713ce0cb44fe83051d51009e04d8b9314022bfc5d084350c9a021c780813f1eb20ef401393788073005c2ed85c3001200e419b804b082e01a415082a3146e27645298a43149a1a5c0df87dc80d3014c5328069054e0704501938913fd01a65c98a01170e140c0e18c56809717bc004861b0e1e017c15082a30095017e0298a6500da017c15389d11b120cb202fcb9314022e1c08b8b94807316e42ee857d16da176c04a8611082e0d1419580170b7217742be85650bde170c123800900a6299404d86f900d22e4c50088e711c62bfc54b864d010e340c0c5813f02820ef43f38039234a1db402f871723e209c2034c2a700e62744501814d00d20c0c4fe4095802e16e42ee85790afa176c2f7861b0e1e00245b6809b14ca01cc5008a971742021c05b822880e70a9c19689e713a2135c50140178d7e176c16c800906aa498c00b805b959605ba00bc0ad002e0cdc0e48ad10191005e2dc85dd0afa2db400485db0bde01cc30883450656016c22c861d0b86005c5838bab173a023437d814f012a2ef200bc0090bb617bc0398611068a0cac02d8355064a116430e8597082e498c2dc85dd0af215f405d85c31a3a028405a814d00aa002c00b800905c62a04076811304ce123c1de86a5160902d620b80091aee20bc7b984cc81432e6c04ad2bd1ea61a9202dcba3153e2f1402d8bb7029a36fc1818b8480e7176c93180bb052d016e5868ba3153e2f2c5e284d717610156087820e80a72e8c1538a0c8093281c1558bc0804b03ec087830f041d008e7c98f9b07663a52009cf5704ba409a004c0230bde002400980252601002601180090026185c012d2a908810026011801323ea07f410081ef251a015405781a5033e028495485ef04e601ac1aa80ff19d6009455d870b0ba21ae436286c1046e0d0c20b83d10186026c271815d0cee38b402980eb02e60994024837b00e6016c040826704ba02d4004902881032efc12d82e90e323a2a02dc0fd00b6020427c89cf13f202544f54081945a277404a8a7280e73bfc541405b93da2914525808d09f202e2029c2db04890096675802300264a3407f802523ea015405781a5033e4aa4139806b068a0404122826501d6014c22e404b94a6293451b8697010100960118013251a067c012927d0daa33ac19740258046004c8fa8201251a0154057819f04e601ac122857d059e01cc132401380460914009833f0bde039c559401380460094385927d048a1dec02d857d0b7209cc03585ef06aa1ae407d8279061e1b0436282db06720d0c121818715a20804972801302ba19dc252927501aa037c02580e481bf283c2dd83b9076644cc89d8475226903563bd80df01aa012e1538b2f189230bc63a8c7f036a050c02540d593e6295c04682c280b71c2c93e857d0b7209cc03585ef06aa1ae407d82790672090c8d9820105d6004a013c1c302b61b340134025804603bc93e86d50dae185c12280d5004a09cc03582cf05ba090c10081ff021a0d1402d8440821b07ac139806b049a092c11082650c661194086411783863d52072c0e5148d043623084c481cb29b41828a2a81ab17bc139806b235215f42dc827905ba0352012c02301de185c1228441048609fc0ff82dd05b649f436a86d70bde03941a28025099d039612181ff04020b7416780e481fb29844ed8a43029228a2077c24501cf15f41ce40e583d609cc035824d0496088413287cd0c65030e2f7827300d60d542e9810c804b09cc03583551a4607240498cb502fe26340128549063502ee2bd839c810302040df89d8810329145268a4310ba294a011c24500460924139806b05b60b3c0f581e9042e0a141438201033e06940b980eb05ae299c03fc01b04be0ada039c157065e1a9c110402380460cf4121802300e648a436a86d7039e037412281e905ba09cc03581eb059e08040ff8263049e08843198a67088e0a5a039c243048a1dec122802301ba0b740398711154202ea039c27f03fe08041228023066248dc16e827300d607ac10b833f05b620341aa8073003a093c03f8221099e020411784a48103057422d836503c501ce13f81ff0402)) (q (ReplayFast.packedGroup 6 0x22c011801700120cfc19885db0142025404385cd0b92027a050c331069e0744234928102c21b5c71a82c8813f297c1488bfc812b389c15582931445023668e8b6e811700240458d59048a090c6e28449053d022e0118204810f021c14082910519021e155829313d2288c508816b1439008e00b8e11002e008c0e8833d25021b5c854891d011600fc043408b81060232011c023011501a625c80208047008c3bd8017067a008c0e8804112e2247412c80cf082e01a2046c017067a0cc419f8009048a2db40b4829316ca2be45b8828b16ed01a600b833d06620cfc12280688047008c045ce11002d008e011803f002e07440ee833d123a021e12c8d488103151c1d2807e8047002401182451ab1008e00b833f002e07441a7805b004603140408091012605d407984b91bc2155c1138683099902060408245002e0744011841700d10206198801680e7059c104406980124dec10481f302d20a4c5b28af916e22ddc5b4869703724b32011c05b0012080c30f825b0aa212841634017801236cc00b82048037002419c82431b8a008c02f825d2606006a02fc2b704d6008a02ac1c90301012654082670045005e02a877b00aa00fc6d3804906a6015401f81dd002e00246d98dd900be031c010812b025e049c115807900d201fc93a824280d30d4c35d857d0bb215440b1829b0485017e0048dd907620174121404980aa1dec00b8055001237646d9803f048600240f78dc506da0ec4063804900fe01e425082510aa20ca40a9404983de0db435c86bb1b4e012202dc0091502057c12d936d0035005e0048db31bb201540ee803f19d6090c0f785db06da005c8f392750ef601fc1d88079060208ac01040178012376402a8db30486176c01f81dd0ef600246e2807f076201e42508301002e031c2a8821280ab00241228dd88093043c0a940179b82065c00b4021818e03140794017a09615440a9400980420cfc02a8017001220f49578d47070217c42ec80488043008402ac01723ea0174004804900aa48ac9218059803609740114055802e47d4024805d05ca124c009c08104ce0974174801307663af2010c01700aa176c02482850042010a024c017001201740244055802e002441e92af1a8e2b7c70a804985da48ac03f40398dbe0c9c17d402580c61a32010c27300d60d9c0cb8283050e16442f880631d49005e0108025002e282c1688ac8802f008401c91f9002e009446580431566002418682db01fe0cc468682890242083c2a3855119b6027a01cc021004a002403c80550d460cc46868187131a00e46bf40258042005c012805b00862acc010802500b601648fc824700120124692405b8e222c54169810480930cfc19e8f3b1c6e012415182a513c23c6c0a587e50f160cc49828a3c804b008402c91f9002e0024012805b2456017c029c0530047008c50c83b913a9017e8a4833101620d9c0cb8af280b700848fc80170e2249f41864025848e010c5598d25004a48ac044805f067a016a02fc2a3054a38ea012cd1923a2169c2d0802500ce282202dcd25067e012601280491e7638dc0a587e50f160cc49829387055627fa02cc0211c22015606e8020807315446c14021802e00847c480390042005c93e870b0e1e1b5c00480ad08d2348c96b8345064a0bec02d40398042005c93e870b06aa0c0402a8039024605bc3dd809a80730154010801724fa1c2c18080790bde00e43518069030e0a2201cc617001209cc03592630b2e031c165805900710156010801724fa1c2c18080790e1e1b5c2f7800900aa021c039809b02ee022c14481f300be06946de408b8042005c93e870f06aa09fc6cd80f2810f002430b827300d60d5405692630b2e031c02c80f3007208aa02ac0090042005c93e870f0e160c0402a807316da026c19b805e80d30024010801724fa1c2c180805500e606bc03440739702085490d40558012185c139806b06aa498c2cb80c700b2059c1078547250e057a010c009107a02b40108055087e06da02ac009107a00840e6801700f201cc04e937b008200f401f808723960152043c009107a073405683551b1a0a243c4860102bd01ce139806b02ea024c16540558012452441e802104e601ac0e6805900f2005c04e80398082057a010c009107a02b401081c9007210fc066403980f2002441e8021015a102c03c8009107a0084049827300d607241aa80ad02ea03cc1158d830aa20472010c009002e01cc01c937b00aa0084004883d010e031c01c937b00f2027401f8041007a01545288043030602b400b83550672057c93a8aad0cfa03ec35e8102810f002403c809d00820ec402e8a5080ab060c03c8009107a02b41aa80870e1201540f24087801229441078551071100e60048017007201ce21f8235077e1874246922b07b1009e01380fa80db34648e8805307661d1c1348f5680b720bc8f9922b011100e61a2832b0652092c1268325001220f4056801706aa247404e937b007e010401e805b0072031c079806d0cea0be410382ee80db04bc0048a5124ea057a01cc009107a02b41aa8463162e010c38a80fb007219f42c286610991016e004883d015a09cc035835500b6031c079813100da0a2452886e7070217cc11e806305e101b60048069a292057a02dc009107a02b41d8914915e5014e133826b056e48ac68c876723a1) (ReplayFast.packedGroup 6 0x7dc0204049801a006401392d708d2005e05480ab002d006601391d900320162012cb7f16e22eec5d984190795006600686b90ba61744385860f00320d4c07d830f002229e40314019801a105c2e9870b004e010c00c838f09264b9200cc6b90012012400c801b81a6318a00cc0830b32288400c83eb145e006c4bc8339004a09bc5c340498012015c96b80ab00021662013c00d00ba15ec036804909262854006835303121844013405d8092003403486bf0012166402e8de1074219f417e4069801a1c2c2e885d30d720164031c353001a002430780fb0b320064187404992ba0122030cef90766437202dc0230b310126021804900c200340048a21092602ec0fc4049801a1ae4385804300c200340048ef12192379c26683b3218a12dc07d860f0776431a01fc4e309ca12242364017956e005a006c00d0c2d00965858afb060a2bfa00fc17905a20122006c01f001a0094063801f0e1e002415f927d0c2a17b4853805b0d260ecc0cd8b7d1b5a00d2012c03f03ba009201fc03f04c1017e5bd8bab174a2da405f8ba680a72aa45508150807f0784012c01f0e1e0ab459086150bd6009201cc0091a4e37ec1368d8a803f010c00f8039018e0afc004921b0a8e00fc9158da7008300d42cc403992ba01045908043003e11a4915800900720bf2020c043003e48ac004846905b6496c531401f803e010c004808b057e018c34992a900b6010419e8ab326f62df41d9819a80830314063804100f2016c004869300a64dec1d983b903360e942a3928700be435a02dc0091021014e06280c7082e0244049817500421e24039822703e601ac47688db079623ca020c4cd00a604bc0108da702ea01041a2805b00ba01f2031c95d003e01d4031806880f3472c03b817c80eb01e40f080c5018e165c03a8255001615441d2406380f20314063800900fe018c08d808080c700244c6854900c501fe03c81e1001201fc1134069857e022c00f804300d2366c18080208103027403fc0410b3101a6004882f1de243241d990c5060201a4266407d8012066c13e805f075a0aba02dc4cd00a604bc33e82fe80a720bc02d401f80862c84045895d04c2007c0f0846900a64b5c03e80ab002f073400b925a80a709841a2832500a6017403f4053899e0024029401f88d2021c69180ad003d01fe1ed82f7105d01d603c937d057a06b202bd38300ad01b635c85b50bb900360ee870f23520ab441c85810019018e943859880bf0024302405b801202f202cc70b010a186a02bc0091b924dc469340538c561662021c009048a1dec121803980ba166200fc1c9066e058200dc09102f2024c07a40178216098a00ac16300c5004e03a809c801b17ac14c4009801a005c7c4800d0012004c7ba833f0026003400480171eea110400a40138026003400f8017048607bc1b682450afa00e438586b90ba2043c14c804301f60c3c3bd801a80730024122857d048633ac009839d0ef600e402c4049865e0d1201ccdc523ce49d2009c24505ba004c75280428027005c00687f5048a00fc121801f0012124c14b86110136365435f809902ee0a72006c017001a0724004833d066e004c15f803908d234b409b816105920b6c167877b2476012402f808900ba2df417b86150e1e20ba024c24300ba01fa01cc0170026185c15f800d066e0cf40048091012605d40108251007207743bd82bd00fd00e61228185057a04b2009c00d066e0d0c0e48009002611a40438d2302c21afc02b80490ef60162009c00d0686072400b80090122024c0ba86bf156e00e4167821b048607bc109836d034a02ac06292350dae004a01cc00d06861afc0bc81750106072424981f7006a016a009c0130c350056389930100272a7413b400d802a005c006808b002611a401c806d05b60b3c16e922b24b60224029805d05ee20e4417403983a200e2036d1d11a3208e400482c90566005c30b8417014a2d441a29045035228940ec806d0766141c68180d70fca12543dc92bd0346274c134808c8027005c006808b0c2e005400480c726f600e4009922b059a020490d408b8e16067201ccab306ce010a009c0170c2e4dec04182bf002a00245a89045002601741d181f3035207d409e8068802704b415c815e801b005400b80090072032c3088087002648ac10d800b001a4dac02c802380022bbc1d240138072021c00b80cb0c22285400a800900460cfc19c86b90ba2061412980fb0026164c0de8150804700e40438d2d0d7e008c0e880350091021e0cc81ab0191008e0048015002e00e40658611142a170c1a2904506a22db40d4802301f6012425b81508093004c05d8048807300249b680152486020c00b937b00721c2c04286b90c36021c2498275005e096c67a83b91bbd00e69bd80150d7e00e2043d243002e1844249800100b500e69218493074a016a011c0090d1e348420b8ae716a100560048017048607bc0ef801506da008c38580850c2a1ae42e985d1021e03ec187821100164dec53c801a802b090c04384691a5a017400a82450ef6017a00ac339048633ac00486bf002a08441228039032216e4197401584860174004800b002a29e49b58058810f33ac004801726f624740438245007e0b741328da7107201e419780430f19021e19c8ceb26da091401f81911b4e16d4197402392ba0d1200bc017067a))) (q (q (ReplayFast.packedGroup 6 0x45f200bc01500261dec0e28fc720de467c8c8859b0c4211c424e90132336036400b84a708aa1f2c3b081cb224d005e06c83710ef641bc01981d524ea422c4bf8f33009e064c3ac87c300de1c5c22b90bb00e213440289176802b12c424580248027035c00980210ef6008c00490368027004c24a849d091611c401081c50046005c803918522fe460400a9118802f005c00e918d1e56036411d911e802f0e543bd8083250e159400b802d0d5a006c75880492015006e01f802a802f00b48c38f252316402411981e70c42036422987590eba4de40d987c31006115c22a804b028a2c0c3a4816c8027125424e847100421dec0e280130046005c830826d1f69005e00b8fb71eb23a6c7dd8f43046600aa00bc00921da40dc35680090da63f62009c49509161dec0098fbd04da419a009c1c50042122c24e877b0026005c011826d20bd005e3bd8f5b1f863d1400a8f8a802741a41368fbe801f07148c79189001e11c4245849d230600ac806400f87160e342cd8547001636d48c1400d9e5a3adc79c802b1e65001e0078007165600341888027150d00360078b45000e2cac0048771009a010c00689ee800f003c00389ef001a004c5a38039002e2a1a003cb45001e001c01c8037163e002437f801f038610e43488d05150e1fac0cb80670626177c0608b010146076c5894007801e00245a286ff038610e43488007005e006c5a3403780822a1c01b804700822a1c00989ef001e00241828115168900de0208a87002627bc007866b168e00dc2d0843b16560c143b98b448083003c1858119168a003c37f8d13002e27bc0068b46801f01545a48045001e0154020805280ab2d140048b2b12f2003c0214053867e2d2a007cb3d00a600344f7800f23b2019c543401ba3b22a1a007cb4900a600344f78b450852070c00492090bbe1fac0078b0100aa2c7c6828b01032a277c167801a801f2d1400689ef03862d2400780f1169501560048d05039e2a1c1838ef080a72d14595800d0eae27ba023d1d91655011634189ee80832d1c5a2843d0012172435585db016643aa00bc009168a005c0034039968e00245a2801f150e005c189830b0c162c0458f85e5101a2c4a01bcb45003f073c6828b47067e2d2c37f801313de1a443f5880b0872168400f4027802627bc0048027168900ae01b8038800b3f7c878802b000900f67b08f4b1f9a00a401c8fc0800b139c0028fdf21fa00e481e403ba0ba400c01cc1930ebe1cdc3ac87c30c7a115c27d91e0805f019c0dd87e90fd61cfc2ef8139031a00ba002c041000a3f6c23a801c800b010423b848321e500060028000805f06ec97b4021807a25a200bc1bf03662d12003c60b0b4210dc022400382ca1ce43958761000e000c0328192802b072c3ae88030d0a120c3568020802304d40b28002800b00246f38df90022379416980111bca00546ae80e91be200146ff85690d0a012c40c876103961dec6c54015802a0b5401c4011800a00441c8801106da0b9c11281ef06a637fc00b868517060b6c11f401186da0b9c6ae836d044a00ea002c36d04ea00440048de7044a00bc0708d27000a379400a8d5d008e0b746ff403b83de069c0cc8353048633dc09d8ce6805f00bc16d82dd001235740178de7002209d41b68dff090a04241678de4805f020c01c4011801237e2002c36d0b1609d40708011005e07dc01d87ef002a1d646a68d2b0ec60b9c0024047890a0422002c71b000a07ea01ec00d086100b601680371d6100760048fe0802b00540bd803d013a026c00e80130932044a00ac083105609d416f801505b600bc0048dff1bea11fc02383dd00f637b2025c6210f610126119863c804b0e2c1c685470049008e011843e808b1b446b14043968e10dc5a240199dee0ecc86d40138026010c083818724f5004e0e680190086033c1608463030e00f40094043801a10fa01cc057007101068778fdd08fa43e201fce79206e43a41198ef6806b055426f4027887225e2012c00b074d008e00684408043191c29f8640803f00242e48606802f1bac36e868c802b005c00a4019801a081200bc36d0446087467b401586da379c10f8cf8801f011400780450e160afc59082ad10720444158400f852a19c4053400d80120034007857d00864474915821b00161844921808700b5004616f81f6801f005c04b80170e1e00340048011156e1afc0078493002a020c0d086e5003d003e00680110ace1afc00b870f0086002450a80190af602ec03685dd255205342db820b14f24b241c780871a5a07cc005800f01f6008c339805f092a00fc012805516b2018487a4019801a004435f8ab7002e1c3c0048019033200562cc83a100a619cc00a4019801a004435f8009010e34b402040118022005c00686c10e1e0024249868d0ce219cc1d085988023003435c8017142a174c2e8870f0012021c07d86710ce609e41d0801114f2166200bc02723b2005c690801703da0034024849301060064010801fa706007c0fb4021801a0124249801700321afc01381cd006a0ec200bc00d0032009c0e6804b06a6048c00b802100ee472a00bc123002e4b5a025c00d00321afc01381cd00120124249805900961b940204059801a012424980190d7e00240ba937b074a1662025c00d0092124c041861100321afc01381cd00860024025936d003e) (ReplayFast.packedGroup 3 0x5c00a80130ef607142cd8471093a000c93a8a13005200f40028fd51d9e41d4810862103ae013c00382bb20b9001e06c837100e21c742b540058b3612743bd84710026071400b8003002a49d4509800d00120012001c59b093a11c400b801500261dec0e284a7003e000c7e48ea1046600f2001c1c50ef6004c00a80170b3611c424e84a7003e00a425f801b0576009403883e509a6000c00e800701b2059401a80e315aa1ca4033808e80070f940014025a2f645f4119803a80373adc00d8f38800700247ef862101b2000c563401f9ec23f5483a801b81b2188422a87cb0e7200c2003cfcd003a059400383e50576)) (q (ReplayFast.packedGroup 2 0xc18e822d0569000e3bd80130002124c011820d0c2e36ac007824502e100060098015000212542cd92c9001243c2000c0030af6471c00580050d761ae40004005800615ec8e3800b15d1000e41580150026071400b800323324654796877b20d608cc3bd906b1f82403c24181930ebe1cdc00891228007) (ReplayFast.packedGroup 0 0x840048023000600043de4003803243a2000c0230002124c009877b041a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28692 : (runProg 6 (evenMask 217) (s28692,get4 s28692 0) p28692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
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
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h68 h86 h88 h90 h92 h94 h100 h102 h103 h108 h112 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28692 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3813,Z7148,(R u1 Z4 1)⟩,⟨Z950,Z4773,Z950,Z950⟩,⟨Z1948,(R Z5480 u102 102),Z1948,Z1948⟩,⟨Z2878,(R Z6402 u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z239 65),Z4046,(R (R Z7317 u88 88) u116 116),(R u65 Z239 65)⟩,⟨Z1168,Z4903,Z1168,Z1168⟩,⟨Z2154,(R Z5734 u112 112),Z2154,Z2154⟩,⟨Z3071,(R Z6702 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u90 Z491 90),Z4244,Z7629,(R u90 Z491 90)⟩,⟨Z1399,(R Z5064 u102 102),Z1399,Z1399⟩,⟨Z2361,(R Z5994 u68 68),Z2361,Z2361⟩,⟨(R u63 Z3271 63),(R Z6817 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z719,(R Z4596 u102 102),(R Z7820 u116 116),Z719⟩,⟨(R u36 Z1725 36),Z5244,(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u113 Z2576 113),Z6164,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3572,Z6970,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,Z7186,(R u65 Z30 65)⟩,⟨Z977,Z4811,Z977,Z977⟩,⟨(R u36 Z2035 36),Z5506,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u49 Z2920 49),(R Z6464 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z300,Z4100,Z7414,Z300⟩,⟨(R u22 Z1193 22),Z4953,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2180,(R (R Z5789 u102 102) u103 103),Z2180,Z2180⟩,⟨(R u127 Z3162 127),(R Z6729 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4360,(R (R Z7675 u92 92) u116 116),(R u79 Z543 79)⟩,⟨(R Z1470 u30 30),Z5124,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2399 u102 102),Z6038,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3325,(R Z6861 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z749 79),(R Z4648 u103 103),(R Z7852 u116 116),(R u79 Z749 79)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5266,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u36 Z2664 36),Z6218,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3620,Z7002,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R Z7228 u92 92),(R u65 Z68 65)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),Z4848,(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨(R (R (R (R Z2078 u100 100) u102 102) u103 103) u112 112),Z5636,(R (R (R (R Z2078 u100 100) u102 102) u103 103) u112 112),(R (R (R (R Z2078 u100 100) u102 102) u103 103) u112 112)⟩,⟨(R Z2988 u26 26),Z6566,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z378,(R Z4154 u102 102),(R Z7494 u88 88),Z378⟩,⟨(R u90 Z1262 90),Z5000,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2278 108),(R (R Z5811 u102 102) u112 112),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u94 Z3221 94),(R (R Z6752 u68 68) u92 92),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z620 15),Z4464,Z7744,(R u15 Z620 15)⟩,⟨(R u94 Z1542 94),(R Z5159 u102 102),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2515 49),Z6078,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3437,Z6893,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z766 15),(R Z4712 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z5307 u112 112),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u113 Z2745 113),(R Z6282 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3686,Z7025,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4003,Z7274,(R u36 Z150 36)⟩,⟨(R u22 Z1082 22),(R Z4874 u102 102),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2119,Z5705,Z2119,Z2119⟩,⟨(R u90 Z3011 90),Z6624,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u65 Z440 65),Z4208,(R Z7537 u88 88),(R u65 Z440 65)⟩,⟨(R u90 Z1334 90),Z5036,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2344,(R Z5869 u112 112),Z2344,Z2344⟩,⟨(R u127 Z3254 127),(R (R Z6781 u68 68) u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z671,(R Z4524 u103 103),(R Z7779 u116 116),Z671⟩,⟨(R Z1630 u30 30),Z5192,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2539 113),Z6118,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3496,Z6915,Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4748,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1931,Z5452,Z1931,Z1931⟩,⟨Z2806,(R Z6340 u116 116),Z2806,Z2806⟩,⟨Z3741,(R Z7094 u88 88),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3828,Z7154,(R u1 Z18 1)⟩,⟨Z964,Z4781,Z964,Z964⟩,⟨Z1983,(R Z5485 u103 103),Z1983,Z1983⟩,⟨Z2883,Z6420,Z2883,Z2883⟩⟩,⟨⟨Z262,Z4056,(R Z7392 u116 116),Z262⟩,⟨(R Z1180 u88 88),Z4915,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2163 108),Z5741,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3094 u44 44),(R Z6713 u68 68),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z498,Z4320,(R Z7646 u92 92),Z498⟩,⟨Z1403,Z5070,Z1403,Z1403⟩,⟨Z2365,(R Z6008 u68 68),Z2365,Z2365⟩,⟨(R u127 Z3291 127),(R (R (R Z6826 u68 68) u92 92) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4612 u102 102),Z7828,(R u15 Z731 15)⟩,⟨Z1758,(R Z5249 u102 102),Z1758,Z1758⟩,⟨(R u49 Z2597 49),Z6174,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3587,(R Z6975 u92 92),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,Z7196,(R u1 Z36 1)⟩,⟨Z981,(R Z4829 u102 102),Z981,Z981⟩,⟨Z2039,Z5591,Z2039,Z2039⟩,⟨(R u49 Z2932 49),(R (R Z6482 u92 92) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z328 79),Z4112,(R Z7432 u92 92),(R u79 Z328 79)⟩,⟨(R u22 Z1197 22),(R Z4958 u103 103),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R Z2210 u44 44),(R (R Z5795 u102 102) u103 103),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3166 127),(R (R Z6734 u68 68) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4422,(R Z7684 u92 92),(R u79 Z551 79)⟩,⟨(R u94 Z1481 94),Z5137,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6048 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3372,(R Z6867 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z753 79),Z4672,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1819 36),(R Z5280 u102 102),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2669,Z6230,Z2669,Z2669⟩,⟨Z3641,Z7009,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3966,(R Z7236 u92 92),(R Z87 u68 68)⟩,⟨(R u22 Z1025 22),Z4853,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z5656,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨Z2992,Z6580,Z2992,Z2992⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4168,(R (R (R Z7509 u88 88) u92 92) u116 116),(R (R Z400 u68 68) u88 88)⟩,⟨Z1273,Z5007,Z1273,Z1273⟩,⟨(R (R u108 Z2291 108) u112 112),(R Z5815 u102 102),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R u63 Z3232 63),(R Z6757 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4480 u102 102),Z7752,(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5163 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2526 113),(R Z6092 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3454,(R Z6898 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z786 79),Z4724,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1879,Z5311,Z1879,Z1879⟩,⟨(R u22 Z2768 22),(R Z6294 u88 88),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3704,(R Z7034 u116 116),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4016 u102 102),(R Z7280 u116 116),(R u36 Z160 36)⟩,⟨(R u22 Z1089 22),(R Z4882 u103 103),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2130,(R Z5719 u102 102),Z2130,Z2130⟩,⟨(R u63 Z3024 63),Z6648,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4212,(R (R Z7549 u88 88) u116 116),(R u65 Z452 65)⟩,⟨Z1355,Z5046,Z1355,Z1355⟩,⟨Z2349,(R Z5956 u68 68),Z2349,Z2349⟩,⟨(R u127 Z3258 127),(R Z6789 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z693,Z4534,(R Z7794 u116 116),Z693⟩,⟨Z1659,(R Z5213 u102 102),Z1659,Z1659⟩,⟨(R u49 Z2543 49),Z6130,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3505,Z6930,Z3505,Z3505⟩⟩,⟨⟨(R u90 Z904 90),Z4753,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1935,Z5458,Z1935,Z1935⟩,⟨(R u63 Z2826 63),(R Z6362 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3760,(R (R Z7115 u92 92) u116 116),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R Z7167 u116 116),(R u65 Z22 65)⟩,⟨Z969,Z4801,Z969,Z969⟩,⟨Z1999,Z5492,Z1999,Z1999⟩,⟨Z2899,(R Z6440 u116 116),Z2899,Z2899⟩⟩,⟨⟨Z275,Z4074,(R Z7398 u88 88),Z275⟩,⟨(R u22 Z1185 22),Z4922,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2169,Z5745,Z2169,Z2169⟩,⟨(R u63 Z3125 63),(R Z6718 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4334 u102 102),(R Z7651 u92 92),(R u90 Z504 90)⟩,⟨Z1413,Z5091,Z1413,Z1413⟩,⟨Z2380,(R (R Z6020 u68 68) u116 116),Z2380,Z2380⟩,⟨(R u127 Z3297 127),(R Z6842 u68 68),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4624 u103 103),Z7838,(R u15 Z741 15)⟩,⟨(R Z1762 u100 100),Z5257,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2633 113),Z6194,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3596,(R Z6981 u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R (R Z7203 u88 88) u92 92),(R u1 Z40 1)⟩,⟨Z985,Z4835,Z985,Z985⟩,⟨(R u36 Z2043 36),Z5602,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u113 Z2958 113),Z6540,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4124,Z7451,(R u79 Z343 79)⟩,⟨Z1201,Z4964,Z1201,Z1201⟩,⟨(R u108 Z2217 108),(R Z5799 u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3200 u30 30),(R Z6741 u68 68),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z562,(R Z4440 u103 103),Z7734,Z562⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5142,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6056 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3399,(R (R Z6878 u68 68) u116 116),Z3399,Z3399⟩⟩,⟨⟨Z758,Z4684,Z758,Z758⟩,⟨(R u36 Z1825 36),(R Z5284 u102 102),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2719 49),Z6242,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3665,Z7014,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3980,Z7255,(R u1 Z92 1)⟩,⟨(R Z1070 u86 86),Z4857,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2096,Z5661,Z2096,Z2096⟩,⟨Z3002,Z6594,Z3002,Z3002⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z4180,(R Z7525 u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z5011,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2295,(R (R Z5833 u103 103) u112 112),Z2295,Z2295⟩,⟨(R u63 Z3241 63),(R Z6763 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4496,Z7764,(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5178,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),Z6102,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,(R Z6903 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z792 79),Z4734,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1920 u102 102) u103 103),Z5436,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2781,Z6312,Z2781,Z2781⟩,⟨Z3718,Z7044,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4028,(R Z7290 u116 116),(R u1 Z201 1)⟩,⟨(R (R u22 Z1101 22) u30 30),Z4892,(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨Z2136,(R Z5723 u102 102),Z2136,Z2136⟩,⟨(R u127 Z3049 127),Z6668,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z472,Z4228,(R Z7555 u88 88),Z472⟩,⟨Z1381,(R Z5053 u112 112),Z1381,Z1381⟩,⟨Z2353,(R Z5966 u68 68),Z2353,Z2353⟩,⟨(R u127 Z3263 127),(R (R (R Z6794 u68 68) u88 88) u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4542,Z7804,(R Z697 u30 30)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5218 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2547 49),Z6138,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3538,Z6936,Z3538,Z3538⟩⟩,⟨⟨Z922,(R Z4760 u103 103),Z922,Z922⟩,⟨Z1939,Z5462,Z1939,Z1939⟩,⟨(R u127 Z2847 127),(R Z6378 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3764,Z7131,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3849,(R Z7174 u88 88),(R u65 Z26 65)⟩,⟨Z973,Z4806,Z973,Z973⟩,⟨(R u36 Z2031 36),Z5501,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R Z2909 u88 88),(R Z6454 u92 92),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4086 u102 102),(R Z7404 u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨Z1189,(R Z4933 u112 112),Z1189,Z1189⟩,⟨(R u108 Z2175 108),(R Z5749 u112 112),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3140 63),(R Z6723 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4348,(R Z7667 u92 92),(R u15 Z518 15)⟩,⟨Z1464,Z5099,Z1464,Z1464⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6028 u68 68),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3319,(R Z6848 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4636 u103 103) u112 112),Z7842,(R u79 Z745 79)⟩,⟨(R u36 Z1771 36),Z5262,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2652,Z6202,Z2652,Z2652⟩,⟨Z3616,Z6997,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R Z7211 u88 88),(R u1 Z44 1)⟩,⟨Z989,(R Z4841 u103 103),Z989,Z989⟩,⟨(R u36 Z2048 36),Z5606,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2976,(R Z6558 u116 116),Z2976,Z2976⟩⟩,⟨⟨Z374,Z4142,(R Z7471 u116 116),Z374⟩,⟨(R Z1256 u26 26),Z4989,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 Z2224 108),(R (R Z5807 u102 102) u112 112),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u94 Z3212 94),(R Z6747 u68 68),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4454 u112 112),Z7739,(R Z590 u44 44)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5146,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨Z2478,Z6068,Z2478,Z2478⟩,⟨Z3420,(R Z6883 u68 68),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z762 15),Z4700,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1834 36),Z5297,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2733 113),Z6254,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3680,Z7020,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3992,Z7264,(R u65 Z128 65)⟩,⟨Z1075,(R Z4870 u102 102),Z1075,Z1075⟩,⟨Z2110,Z5697,Z2110,Z2110⟩,⟨(R u90 Z3007 90),Z6608,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u1 Z415 1),Z4196,(R Z7530 u88 88),(R u1 Z415 1)⟩,⟨(R u90 Z1324 90),(R Z5028 u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2319,Z5845,Z2319,Z2319⟩,⟨(R u127 Z3250 127),(R (R Z6776 u68 68) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4508,Z7768,(R u79 Z657 79)⟩,⟨Z1623,Z5186,Z1623,Z1623⟩,⟨(R u113 Z2534 113),Z6110,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3488,Z6910,Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4740,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1927,Z5443,Z1927,Z1927⟩,⟨(R (R Z2802 u86 86) u102 102),Z6326,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3733,(R Z7088 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4036 u112 112),Z7297,(R u65 Z226 65)⟩,⟨Z1148,(R Z4899 u112 112),Z1148,Z1148⟩,⟨Z2144,(R Z5729 u103 103),Z2144,Z2144⟩,⟨(R u127 Z3057 127),Z6694,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4236,(R Z7563 u88 88),(R Z484 u26 26)⟩,⟨(R Z1389 u92 92),Z5058,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2357,(R (R Z5982 u68 68) u92 92),Z2357,Z2357⟩,⟨(R u63 Z3267 63),(R (R Z6802 u68 68) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u94 Z714 94),Z4550,Z7814,(R u94 Z714 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5236,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2572 113),Z6154,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3553,Z6945,Z3553,Z3553⟩⟩,⟨⟨Z940,Z4766,Z940,Z940⟩,⟨Z1943,(R Z5476 u102 102),Z1943,Z1943⟩,⟨Z2866,(R (R Z6390 u88 88) u116 116),Z2866,Z2866⟩,⟨Z3771,Z7139,Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,Z7150,(R u1 Z5 1)⟩,⟨Z952,(R Z4775 u102 102),Z952,Z952⟩,⟨Z1950,(R Z5481 u103 103),Z1950,Z1950⟩,⟨Z2880,Z6410,Z2880,Z2880⟩⟩,⟨⟨Z247,Z4048,(R Z7341 u92 92),Z247⟩,⟨(R Z1176 u88 88),Z4906,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2155,Z5735,Z2155,Z2155⟩,⟨Z3080,(R Z6704 u116 116),Z3080,Z3080⟩⟩,⟨⟨(R u90 Z495 90),Z4248,(R Z7643 u92 92),(R u90 Z495 90)⟩,⟨Z1400,(R Z5065 u103 103),Z1400,Z1400⟩,⟨Z2362,(R Z5996 u68 68),Z2362,Z2362⟩,⟨(R u63 Z3272 63),(R (R Z6819 u68 68) u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4600 u102 102),Z7821,(R u15 Z726 15)⟩,⟨Z1729,Z5245,Z1729,Z1729⟩,⟨(R u113 Z2577 113),Z6168,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3575,(R Z6972 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R Z7188 u88 88),(R u65 Z32 65)⟩,⟨Z978,Z4812,Z978,Z978⟩,⟨(R u36 Z2036 36),Z5507,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u49 Z2921 49),(R Z6470 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4104,(R Z7424 u92 92),(R u15 Z308 15)⟩,⟨(R u22 Z1194 22),Z4954,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2182,(R (R Z5791 u102 102) u103 103),Z2182,Z2182⟩,⟨(R u127 Z3163 127),(R Z6730 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4362,(R Z7676 u92 92),(R u79 Z544 79)⟩,⟨(R Z1471 u30 30),Z5126,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6040,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3327,(R Z6862 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z750 79),Z4656,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5267,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2665,Z6220,Z2665,Z2665⟩,⟨Z3632,Z7005,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R Z7229 u92 92),(R u65 Z69 65)⟩,⟨(R (R (R (R Z1021 u68 68) u88 88) u92 92) u116 116),(R Z4850 u102 102),(R (R (R (R Z1021 u68 68) u88 88) u92 92) u116 116),(R (R (R (R Z1021 u68 68) u88 88) u92 92) u116 116)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),(R Z5647 u112 112),(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨(R Z2989 u26 26),Z6568,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z379,(R Z4156 u102 102),(R (R Z7502 u88 88) u92 92),Z379⟩,⟨(R u90 Z1264 90),(R Z5003 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2284 108),(R (R Z5812 u102 102) u112 112),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u94 Z3222 94),(R Z6754 u68 68),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z621 15),Z4468,Z7746,(R u15 Z621 15)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R Z5160 u102 102),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u49 Z2518 49),Z6080,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3439,Z6894,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z767 15),(R Z4716 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1871,(R Z5308 u112 112),Z1871,Z1871⟩,⟨Z2753,Z6286,Z2753,Z2753⟩,⟨Z3697,Z7026,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4004,(R Z7275 u116 116),(R u36 Z156 36)⟩,⟨(R u22 Z1083 22),(R (R Z4879 u103 103) u112 112),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2121,Z5707,Z2121,Z2121⟩,⟨Z3012,Z6628,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z441 65),Z4209,(R Z7539 u88 88),(R u65 Z441 65)⟩,⟨(R (R u90 Z1338 90) u92 92),Z5042,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2345,(R Z5870 u112 112),Z2345,Z2345⟩,⟨(R u127 Z3255 127),(R Z6783 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z684,Z4528,Z7781,Z684⟩,⟨Z1631,Z5209,Z1631,Z1631⟩,⟨(R u113 Z2540 113),Z6120,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3498,Z6916,Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4749,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1932,(R Z5455 u102 102),Z1932,Z1932⟩,⟨(R u63 Z2814 63),Z6346,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3756,(R Z7108 u92 92),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R Z7155 u116 116),(R u65 Z19 65)⟩,⟨Z965,Z4782,Z965,Z965⟩,⟨Z1989,(R Z5486 u103 103),Z1989,Z1989⟩,⟨Z2884,Z6426,Z2884,Z2884⟩⟩,⟨⟨(R u22 Z263 22),Z4062,Z7393,(R u22 Z263 22)⟩,⟨Z1181,Z4916,Z1181,Z1181⟩,⟨(R u108 Z2164 108),Z5742,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3096 u44 44),(R Z6714 u68 68),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u90 Z499 90),Z4324,(R Z7648 u92 92),(R u90 Z499 90)⟩,⟨Z1404,Z5071,Z1404,Z1404⟩,⟨Z2366,(R Z6014 u68 68),Z2366,Z2366⟩,⟨(R u127 Z3292 127),(R (R Z6827 u68 68) u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4616 u102 102),Z7829,(R u15 Z732 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5254 u112 112),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2598 49),(R Z6178 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3589,(R Z6976 u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,Z7198,(R u1 Z37 1)⟩,⟨Z982,Z4831,Z982,Z982⟩,⟨Z2040,(R Z5599 u102 102),Z2040,Z2040⟩,⟨(R u113 Z2946 113),(R Z6486 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4116,Z7444,(R u79 Z331 79)⟩,⟨(R u22 Z1198 22),Z4961,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R Z2211 u44 44),(R Z5796 u102 102),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3177,(R Z6735 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z555 79),Z4424,(R (R Z7685 u92 92) u116 116),(R u79 Z555 79)⟩,⟨(R u94 Z1482 94),(R Z5139 u102 102),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6050,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3380,(R Z6868 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z754 79),Z4676,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1821 36),(R (R Z5281 u102 102) u112 112),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2700,Z6232,Z2700,Z2700⟩,⟨Z3654,Z7010,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z88,Z3974,Z7248,Z88⟩,⟨Z1063,Z4854,Z1063,Z1063⟩,⟨Z2083,Z5658,Z2083,Z2083⟩,⟨(R u90 Z2995 90),Z6586,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4169,(R (R Z7510 u88 88) u92 92),(R (R Z402 u68 68) u88 88)⟩,⟨Z1280,(R Z5008 u112 112),Z1280,Z1280⟩,⟨(R u108 (R Z2292 u100 100) 108),(R Z5816 u102 102),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u63 Z3234 63),(R Z6760 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4484 u103 103),Z7753,(R u15 Z633 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5164 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2527 113),Z6096,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3455,Z6899,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z787 79),Z4728,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1896,Z5312,Z1896,Z1896⟩,⟨(R u22 Z2769 22),Z6298,(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3706,(R Z7035 u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4018 u103 103),Z7281,(R u36 Z161 36)⟩,⟨(R u22 Z1092 22),Z4886,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2131,(R Z5720 u102 102),Z2131,Z2131⟩,⟨(R u63 Z3025 63),Z6660,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z455,(R Z4220 u102 102),(R Z7550 u88 88),Z455⟩,⟨Z1356,(R Z5047 u112 112),Z1356,Z1356⟩,⟨Z2350,(R Z5958 u68 68),Z2350,Z2350⟩,⟨(R u127 Z3259 127),(R (R Z6790 u68 68) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4536,(R Z7795 u116 116),(R Z694 u30 30)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5214 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2544 49),Z6132,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3527,(R Z6932 u88 88),Z3527,Z3527⟩⟩,⟨⟨(R u90 Z905 90),Z4755,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1936,Z5459,Z1936,Z1936⟩,⟨(R u127 Z2834 127),(R Z6364 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3761,(R Z7117 u92 92),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3842,Z7168,(R u65 Z23 65)⟩,⟨Z970,Z4802,Z970,Z970⟩,⟨Z2001,Z5494,Z2001,Z2001⟩,⟨(R Z2906 u116 116),Z6442,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z284,Z4076,(R (R Z7399 u88 88) u92 92),Z284⟩,⟨(R u22 Z1186 22),Z4924,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2171,Z5746,Z2171,Z2171⟩,⟨(R u63 Z3126 63),(R (R Z6719 u68 68) u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z507,(R Z4336 u102 102),(R Z7653 u92 92),Z507⟩,⟨Z1414,(R Z5093 u102 102),Z1414,Z1414⟩,⟨Z2381,(R Z6022 u68 68),Z2381,Z2381⟩,⟨(R u127 Z3299 127),(R (R Z6845 u68 68) u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4628 u103 103),Z7839,(R u79 Z742 79)⟩,⟨(R Z1763 u102 102),(R Z5259 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2634 113),Z6196,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3613,Z6992,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R Z7205 u88 88),(R u1 Z41 1)⟩,⟨Z986,Z4836,Z986,Z986⟩,⟨Z2044,Z5603,Z2044,Z2044⟩,⟨Z2961,Z6544,Z2961,Z2961⟩⟩,⟨⟨Z353,Z4130,(R Z7458 u116 116),Z353⟩,⟨Z1202,Z4965,Z1202,Z1202⟩,⟨(R u108 Z2218 108),(R Z5801 u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3201 u30 30),(R Z6742 u68 68),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z565,Z4444,Z7735,Z565⟩,⟨(R u94 Z1529 94),Z5143,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2475 u44 44),Z6062,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3412,(R Z6879 u68 68),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z759 15),Z4688,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1828 36),(R (R Z5288 u103 103) u112 112),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2727 113),Z6244,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3671,Z7015,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3982,Z7258,(R u1 Z104 1)⟩,⟨(R Z1071 u86 86),Z4858,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2104,Z5662,Z2104,Z2104⟩,⟨Z3003,Z6596,Z3003,Z3003⟩⟩,⟨⟨Z406,Z4184,(R Z7527 u88 88),Z406⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z5023 u102 102),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2300,(R Z5835 u103 103),Z2300,Z2300⟩,⟨(R u63 Z3247 63),(R Z6764 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4498 u112 112),Z7765,(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5179 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),Z6104,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3463,(R Z6905 u92 92),Z3463,Z3463⟩⟩,⟨⟨(R Z810 u112 112),Z4736,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R Z1922 u102 102),(R Z5439 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2790,Z6314,Z2790,Z2790⟩,⟨Z3719,(R Z7050 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4030,(R Z7291 u116 116),(R u1 Z213 1)⟩,⟨Z1129,Z4896,Z1129,Z1129⟩,⟨Z2141,(R Z5724 u102 102),Z2141,Z2141⟩,⟨(R u127 Z3050 127),Z6672,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z481,Z4230,(R Z7556 u88 88),Z481⟩,⟨Z1382,Z5054,Z1382,Z1382⟩,⟨Z2354,(R Z5968 u68 68),Z2354,Z2354⟩,⟨Z3264,(R (R Z6796 u68 68) u88 88),Z3264,Z3264⟩⟩,⟨⟨Z702,Z4544,Z7806,Z702⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5219,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),Z6140,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3540,Z6937,Z3540,Z3540⟩⟩,⟨⟨Z935,Z4761,Z935,Z935⟩,⟨Z1940,Z5463,Z1940,Z1940⟩,⟨(R u127 Z2850 127),(R Z6380 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3765,(R Z7134 u116 116),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,Z7181,(R u65 Z27 65)⟩,⟨Z974,Z4808,Z974,Z974⟩,⟨Z2032,(R Z5503 u112 112),Z2032,Z2032⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6456 u92 92),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4088 u102 102),(R (R Z7408 u88 88) u116 116),(R (R Z297 u86 86) u102 102)⟩,⟨Z1190,Z4934,Z1190,Z1190⟩,⟨(R u108 Z2176 108),Z5750,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3151 127),(R Z6724 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4352,(R (R Z7670 u92 92) u116 116),(R u15 Z519 15)⟩,⟨Z1465,Z5100,Z1465,Z1465⟩,⟨(R (R Z2396 u102 102) u112 112),Z6030,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3320,(R Z6849 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z746 79),(R Z4638 u103 103),(R Z7849 u116 116),(R u79 Z746 79)⟩,⟨(R u36 Z1772 36),Z5263,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2656,Z6204,Z2656,Z2656⟩,⟨Z3617,(R Z6998 u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R (R Z7212 u88 88) u116 116),(R u1 Z45 1)⟩,⟨Z990,(R Z4845 u112 112),Z990,Z990⟩,⟨(R u36 Z2049 36),(R Z5620 u102 102),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2977,(R Z6560 u116 116),Z2977,Z2977⟩⟩,⟨⟨Z375,Z4144,Z7484,Z375⟩,⟨(R Z1257 u26 26),Z4991,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2241,(R Z5808 u102 102),Z2241,Z2241⟩,⟨(R u94 Z3218 94),(R Z6748 u68 68),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z4456 u112 112),Z7740,(R (R Z612 u68 68) u92 92)⟩,⟨(R u94 Z1536 94),Z5147,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2479 u44 44),Z6070,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3432,Z6884,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z763 15),Z4704,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1837 36),(R Z5299 u112 112),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2738 113),Z6256,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3682,Z7021,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4000,(R Z7269 u116 116),(R u65 Z129 65)⟩,⟨(R u22 Z1077 22),(R Z4871 u102 102),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2112,Z5699,Z2112,Z2112⟩,⟨Z3008,Z6616,Z3008,Z3008⟩⟩,⟨⟨(R u1 Z426 1),Z4202,(R Z7532 u88 88),(R u1 Z426 1)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5030 u103 103),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2321,(R Z5853 u112 112),Z2321,Z2321⟩,⟨(R u127 Z3251 127),(R Z6777 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4512,Z7769,(R u79 Z659 79)⟩,⟨Z1624,(R Z5187 u112 112),Z1624,Z1624⟩,⟨(R u113 Z2535 113),Z6112,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3489,Z6911,Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4742 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1928,(R Z5446 u103 103),Z1928,Z1928⟩,⟨(R (R Z2803 u86 86) u102 102),Z6334,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3735,(R Z7089 u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4038,Z7298,(R u65 Z227 65)⟩,⟨Z1153,(R Z4900 u112 112),Z1153,Z1153⟩,⟨Z2145,(R Z5730 u103 103),Z2145,Z2145⟩,⟨(R u127 Z3062 127),Z6696,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4240 u112 112),(R (R Z7564 u88 88) u116 116),(R Z485 u26 26)⟩,⟨(R Z1390 u92 92),Z5060,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2358,(R (R Z5984 u68 68) u92 92),Z2358,Z2358⟩,⟨(R u63 Z3268 63),(R (R (R Z6803 u68 68) u88 88) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z715,Z4552,(R Z7815 u116 116),Z715⟩,⟨Z1712,(R Z5238 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2573 113),Z6156,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3555,(R (R Z6947 u88 88) u92 92),Z3555,Z3555⟩⟩,⟨⟨Z941,Z4769,Z941,Z941⟩,⟨Z1944,(R (R Z5477 u102 102) u112 112),Z1944,Z1944⟩,⟨Z2871,(R Z6394 u88 88),Z2871,Z2871⟩,⟨Z3773,(R Z7142 u116 116),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3826,Z7151,(R u1 Z9 1)⟩,⟨Z960,(R Z4776 u103 103),Z960,Z960⟩,⟨Z1978,(R Z5483 u103 103),Z1978,Z1978⟩,⟨Z2881,Z6416,Z2881,Z2881⟩⟩,⟨⟨Z256,Z4052,Z7355,Z256⟩,⟨(R Z1177 u88 88),Z4910,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2156,Z5738,Z2156,Z2156⟩,⟨Z3086,(R Z6708 u116 116),Z3086,Z3086⟩⟩,⟨⟨Z496,Z4250,(R Z7644 u92 92),Z496⟩,⟨Z1401,Z5068,Z1401,Z1401⟩,⟨Z2363,(R Z6000 u68 68),Z2363,Z2363⟩,⟨(R u63 Z3273 63),(R (R Z6820 u68 68) u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4604 u102 102),Z7822,(R u15 Z727 15)⟩,⟨Z1730,Z5246,Z1730,Z1730⟩,⟨(R Z2593 u116 116),Z6170,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3578,(R Z6973 u92 92),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3863,(R Z7190 u92 92),(R u65 Z34 65)⟩,⟨Z979,Z4826,Z979,Z979⟩,⟨(R u36 Z2037 36),Z5508,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u49 Z2926 49),(R Z6472 u92 92),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4108 u112 112),(R Z7427 u92 92),(R u15 Z309 15)⟩,⟨(R u22 Z1195 22),Z4955,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2187,(R (R (R Z5792 u102 102) u103 103) u112 112),Z2187,Z2187⟩,⟨(R u127 Z3164 127),(R Z6731 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4364,(R Z7677 u92 92),(R u79 Z545 79)⟩,⟨(R u94 Z1478 94),Z5127,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2401,Z6042,Z2401,Z2401⟩,⟨Z3328,(R Z6865 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z751 79),(R Z4660 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5277 u102 102) u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u36 Z2666 36),(R Z6222 u116 116),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3637,(R Z7006 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3902,(R Z7231 u92 92),(R u65 Z70 65)⟩,⟨(R (R (R (R Z1022 u68 68) u88 88) u92 92) u116 116),(R Z4851 u103 103),(R (R (R (R Z1022 u68 68) u88 88) u92 92) u116 116),(R (R (R (R Z1022 u68 68) u88 88) u92 92) u116 116)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),Z5650,(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,⟨(R Z2990 u26 26),Z6572,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z383,(R Z4160 u103 103),(R (R Z7503 u88 88) u92 92),Z383⟩,⟨(R u90 Z1265 90),(R Z5004 u103 103),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R Z5813 u102 102) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R u94 Z3223 94),(R Z6755 u68 68),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z622 15),Z4470,Z7747,(R u15 Z622 15)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5161 u102 102) u112 112),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2524 49),Z6088,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3451,Z6895,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z768 15),(R Z4720 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1873,(R Z5309 u112 112),Z1873,Z1873⟩,⟨(R u22 Z2762 22),Z6290,(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3701,(R Z7031 u116 116),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z158,Z4006,Z7276,Z158⟩,⟨(R u22 Z1086 22),(R Z4880 u103 103),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2125,(R (R Z5717 u102 102) u103 103),Z2125,Z2125⟩,⟨Z3018,Z6632,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),Z4210,(R Z7542 u88 88),(R u65 Z447 65)⟩,⟨Z1341,(R Z5043 u112 112),Z1341,Z1341⟩,⟨Z2347,(R Z5871 u112 112),Z2347,Z2347⟩,⟨(R u127 Z3256 127),(R Z6784 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z689,Z4531,Z7792,Z689⟩,⟨(R u94 Z1648 94),Z5210,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2541,(R Z6122 u92 92),Z2541,Z2541⟩,⟨Z3500,Z6917,Z3500,Z3500⟩⟩,⟨⟨Z864,Z4750,Z864,Z864⟩,⟨Z1933,(R Z5456 u103 103),Z1933,Z1933⟩,⟨(R u63 Z2815 63),(R Z6350 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3758,(R Z7112 u92 92),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,Z7156,(R u65 Z20 65)⟩,⟨Z966,Z4783,Z966,Z966⟩,⟨Z1990,(R Z5487 u103 103),Z1990,Z1990⟩,⟨Z2885,Z6434,Z2885,Z2885⟩⟩,⟨⟨(R u22 Z267 22),Z4064,Z7394,(R u22 Z267 22)⟩,⟨(R u22 Z1183 22),(R Z4917 u112 112),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R u108 Z2165 108),(R Z5743 u112 112),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6715 u68 68),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u90 Z501 90),Z4326,(R (R Z7649 u92 92) u116 116),(R u90 Z501 90)⟩,⟨Z1411,Z5072,Z1411,Z1411⟩,⟨Z2367,(R Z6016 u68 68),Z2367,Z2367⟩,⟨(R u127 Z3294 127),(R Z6839 u68 68),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4617 u102 102),(R Z7831 u116 116),(R u15 Z735 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5255,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2610 49),Z6182,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3591,(R (R Z6979 u92 92) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,(R Z7199 u116 116),(R u1 Z38 1)⟩,⟨Z983,Z4833,Z983,Z983⟩,⟨(R u36 Z2041 36),(R Z5600 u103 103),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u113 Z2952 113),Z6534,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4120,Z7446,(R u79 Z334 79)⟩,⟨Z1199,(R Z4962 u112 112),Z1199,Z1199⟩,⟨(R Z2212 u44 44),(R Z5797 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3194,(R Z6738 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z556 79),Z4428,(R Z7687 u92 92),(R u79 Z556 79)⟩,⟨Z1490,(R Z5140 u103 103),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6052,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3395,(R Z6872 u68 68),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z755 79),(R Z4680 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1822 36),(R Z5282 u102 102),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2706 49),Z6234,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3656,Z7012,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3976,Z7250,(R u1 Z89 1)⟩,⟨Z1064,(R Z4855 u112 112),Z1064,Z1064⟩,⟨Z2084,(R Z5659 u112 112),Z2084,Z2084⟩,⟨Z2997,(R Z6590 u116 116),Z2997,Z2997⟩⟩,⟨⟨(R Z403 u88 88),Z4172,(R Z7522 u88 88),(R Z403 u88 88)⟩,⟨Z1287,Z5009,Z1287,Z1287⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),(R Z5817 u103 103),(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨(R u63 Z3237 63),(R (R Z6761 u68 68) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4488,(R Z7756 u116 116),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5167 u103 103),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2528 113),Z6098,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3456,Z6900,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z789 79),Z4732,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z1918 u102 102) u103 103),Z5431,(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R u22 Z2773 22),(R Z6302 u92 92),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3710,Z7036,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z162,(R Z4020 u103 103),(R Z7287 u116 116),Z162⟩,⟨(R u22 Z1095 22),Z4887,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2133,(R (R Z5721 u102 102) u112 112),Z2133,Z2133⟩,⟨(R u63 Z3037 63),(R Z6662 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z459,(R Z4222 u103 103),(R Z7551 u88 88),Z459⟩,⟨Z1364,Z5050,Z1364,Z1364⟩,⟨Z2351,(R Z5960 u68 68),Z2351,Z2351⟩,⟨(R u127 Z3260 127),(R Z6791 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4538 u112 112),Z7799,(R Z695 u30 30)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5215,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2545 49),Z6134,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3528,Z6933,Z3528,Z3528⟩⟩,⟨⟨(R Z913 u86 86),Z4757,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1937,(R Z5460 u112 112),Z1937,Z1937⟩,⟨(R u127 Z2837 127),(R Z6370 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3762,Z7128,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3847,(R Z7170 u116 116),(R u65 Z24 65)⟩,⟨Z971,(R Z4804 u102 102),Z971,Z971⟩,⟨Z2002,(R Z5495 u112 112),Z2002,Z2002⟩,⟨(R (R Z2907 u88 88) u116 116),Z6446,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R Z294 u86 86),Z4078,(R Z7401 u88 88),(R Z294 u86 86)⟩,⟨Z1187,Z4925,Z1187,Z1187⟩,⟨(R u108 Z2173 108),(R Z5747 u112 112),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3127 63),(R Z6721 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z512,(R Z4338 u103 103),(R (R Z7657 u92 92) u116 116),Z512⟩,⟨(R Z1418 u26 26),(R Z5094 u103 103),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2384,(R Z6024 u68 68),Z2384,Z2384⟩,⟨(R Z3316 u112 112),(R Z6846 u68 68),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4632 u103 103),(R Z7840 u116 116),(R u79 Z743 79)⟩,⟨Z1765,(R Z5260 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2635 113),Z6198,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3614,Z6993,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R Z7206 u88 88),(R u1 Z42 1)⟩,⟨Z987,Z4837,Z987,Z987⟩,⟨Z2045,(R Z5604 u112 112),Z2045,Z2045⟩,⟨Z2965,Z6548,Z2965,Z2965⟩⟩,⟨⟨Z365,Z4132,Z7459,Z365⟩,⟨Z1207,Z4980,Z1207,Z1207⟩,⟨(R u108 Z2219 108),(R Z5802 u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3202 u30 30),(R (R Z6745 u68 68) u116 116),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z579,Z4448,Z7737,Z579⟩,⟨(R u94 Z1530 94),(R Z5144 u112 112),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2476 u44 44),Z6064,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3417,(R Z6880 u68 68),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z760 15),Z4692,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1830 36),(R Z5289 u103 103),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2731 113),(R Z6246 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3672,Z7018,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3984,(R Z7262 u116 116),(R u65 Z126 65)⟩,⟨(R Z1072 u86 86),(R (R Z4868 u102 102) u103 103),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2107,(R (R Z5676 u102 102) u112 112),Z2107,Z2107⟩,⟨(R u90 Z3004 90),Z6600,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u1 Z411 1),Z4188,(R (R Z7528 u88 88) u116 116),(R u1 Z411 1)⟩,⟨(R u90 Z1322 90),(R Z5024 u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2303,Z5838,Z2303,Z2303⟩,⟨(R u127 Z3248 127),(R (R Z6765 u68 68) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4500 u112 112),(R Z7766 u116 116),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5182,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2532 113),Z6106,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3465,Z6907,Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4738,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1925,Z5441,Z1925,Z1925⟩,⟨(R Z2800 u102 102),Z6318,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3721,Z7051,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4032,Z7292,(R u65 Z221 65)⟩,⟨Z1130,Z4897,Z1130,Z1130⟩,⟨Z2142,(R Z5725 u103 103),Z2142,Z2142⟩,⟨(R u127 Z3051 127),(R Z6690 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4232,(R (R Z7561 u88 88) u116 116),(R Z482 u26 26)⟩,⟨Z1387,Z5055,Z1387,Z1387⟩,⟨Z2355,(R Z5970 u68 68),Z2355,Z2355⟩,⟨(R u63 Z3265 63),(R (R Z6797 u68 68) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u94 Z705 94),Z4546,Z7807,(R u94 Z705 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5220,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2550 49),Z6144,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3542,(R Z6943 u116 116),Z3542,Z3542⟩⟩,⟨⟨Z938,(R Z4764 u112 112),Z938,Z938⟩,⟨Z1941,(R (R Z5473 u102 102) u103 103),Z1941,Z1941⟩,⟨(R Z2855 u103 103),(R Z6386 u88 88),(R Z2855 u103 103),(R Z2855 u103 103)⟩,⟨Z3767,Z7135,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3858,Z7184,(R u65 Z28 65)⟩,⟨Z975,(R Z4809 u112 112),Z975,Z975⟩,⟨Z2033,(R Z5504 u112 112),Z2033,Z2033⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z6460 u92 92),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4092 u103 103),(R Z7409 u88 88),(R (R Z298 u86 86) u102 102)⟩,⟨Z1191,Z4935,Z1191,Z1191⟩,⟨(R u108 Z2177 108),Z5751,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3152 127),(R Z6727 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4354 u112 112),(R Z7671 u92 92),(R u15 Z531 15)⟩,⟨(R Z1468 u30 30),Z5116,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R Z2397 u112 112),Z6032,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3323,(R (R Z6853 u68 68) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z747 79),(R Z4640 u103 103),(R Z7850 u116 116),(R u79 Z747 79)⟩,⟨(R u36 Z1773 36),(R Z5264 u112 112),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2658,Z6210,Z2658,Z2658⟩,⟨Z3618,Z6999,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R Z7213 u88 88),(R u65 Z66 65)⟩,⟨(R (R (R Z1017 u68 68) u88 88) u92 92),Z4846,(R (R (R Z1017 u68 68) u88 88) u92 92),(R (R (R Z1017 u68 68) u88 88) u92 92)⟩,⟨Z2050,(R (R Z5621 u102 102) u112 112),Z2050,Z2050⟩,⟨Z2986,Z6562,Z2986,Z2986⟩⟩,⟨⟨Z376,Z4146,Z7485,Z376⟩,⟨(R Z1259 u26 26),(R Z4998 u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2271 108),(R Z5809 u102 102),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u94 Z3219 94),(R Z6749 u68 68),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z618,Z4458,Z7741,Z618⟩,⟨(R u94 (R u90 Z1538 90) 94),(R (R Z5157 u102 102) u103 103),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u49 Z2509 49),Z6072,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3433,(R Z6887 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z764 15),Z4708,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R u36 Z1839 36) u44 44),(R Z5303 u112 112),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R u113 Z2739 113),Z6264,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3683,Z7023,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4001,Z7270,(R u65 Z130 65)⟩,⟨(R u22 Z1079 22),(R (R Z4872 u102 102) u112 112),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2113,(R Z5702 u112 112),Z2113,Z2113⟩,⟨(R u90 Z3009 90),(R Z6620 u116 116),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z434 65),Z4204,(R Z7535 u88 88),(R u65 Z434 65)⟩,⟨(R u94 (R u90 Z1332 90) 94),(R Z5033 u103 103),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨Z2342,(R Z5857 u112 112),Z2342,Z2342⟩,⟨(R u127 Z3252 127),(R (R Z6779 u68 68) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4518 u102 102),Z7770,(R u79 Z660 79)⟩,⟨(R Z1627 u30 30),(R Z5188 u112 112),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2536 113),(R Z6114 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3493,Z6913,Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4746,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1929,(R Z5450 u112 112),Z1929,Z1929⟩,⟨(R (R Z2804 u86 86) u102 102),Z6336,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3738,(R Z7091 u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4040,(R (R Z7308 u88 88) u92 92),(R u65 Z232 65)⟩,⟨Z1155,Z4901,Z1155,Z1155⟩,⟨Z2146,(R Z5731 u103 103),Z2146,Z2146⟩,⟨(R u127 Z3063 127),Z6698,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z486,Z4242,(R Z7566 u88 88),Z486⟩,⟨(R Z1392 u92 92),Z5061,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2359,(R Z5990 u68 68),Z2359,Z2359⟩,⟨(R u63 Z3269 63),(R (R Z6804 u68 68) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4592 u102 102) u103 103),Z7817,(R u94 Z716 94)⟩,⟨(R u36 Z1723 36),Z5240,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2574 113),(R Z6160 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3560,(R (R Z6956 u88 88) u116 116),Z3560,Z3560⟩⟩,⟨⟨Z948,Z4771,Z948,Z948⟩,⟨Z1945,(R Z5478 u102 102),Z1945,Z1945⟩,⟨Z2872,(R Z6396 u88 88),Z2872,Z2872⟩,⟨Z3774,Z7143,Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3827,Z7152,(R u1 Z12 1)⟩,⟨Z961,(R Z4780 u112 112),Z961,Z961⟩,⟨Z1980,(R (R Z5484 u103 103) u112 112),Z1980,Z1980⟩,⟨Z2882,Z6418,Z2882,Z2882⟩⟩,⟨⟨(R u22 Z261 22),Z4054,(R Z7380 u116 116),(R u22 Z261 22)⟩,⟨(R Z1179 u88 88),(R Z4912 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2157 u44 44),Z5740,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3092 u44 44),Z6710,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u90 Z497 90),Z4252,(R Z7645 u92 92),(R u90 Z497 90)⟩,⟨Z1402,(R Z5069 u112 112),Z1402,Z1402⟩,⟨Z2364,(R Z6006 u68 68),Z2364,Z2364⟩,⟨(R u63 Z3274 63),(R (R Z6822 u68 68) u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4608 u102 102) u112 112),(R Z7827 u116 116),(R u15 Z728 15)⟩,⟨Z1737,Z5247,Z1737,Z1737⟩,⟨(R u49 Z2595 49),Z6172,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3579,(R Z6974 u92 92),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3864,Z7193,Z35⟩,⟨Z980,Z4827,Z980,Z980⟩,⟨Z2038,Z5587,Z2038,Z2038⟩,⟨(R u49 Z2930 49),(R Z6478 u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z320 15),Z4110,(R (R Z7431 u92 92) u116 116),(R u15 Z320 15)⟩,⟨(R u22 Z1196 22),(R Z4957 u102 102),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2189,(R (R Z5793 u102 102) u103 103),Z2189,Z2189⟩,⟨(R u127 Z3165 127),(R Z6733 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4368,(R Z7683 u92 92),(R u79 Z550 79)⟩,⟨(R u94 Z1480 94),(R Z5129 u102 102),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6046 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3351,(R (R Z6866 u68 68) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z752 79),Z4668,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1817 u103 103),(R Z5279 u102 102),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u36 Z2667 36),Z6226,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3639,Z7007,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3922,(R (R Z7235 u92 92) u116 116),(R u65 Z71 65)⟩,⟨Z1023,Z4852,Z1023,Z1023⟩,⟨(R (R (R Z2081 u100 100) u103 103) u112 112),(R Z5654 u102 102),(R (R (R Z2081 u100 100) u103 103) u112 112),(R (R (R Z2081 u100 100) u103 103) u112 112)⟩,⟨(R Z2991 u26 26),Z6578,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z394,Z4164,(R (R Z7505 u88 88) u92 92),Z394⟩,⟨(R u90 Z1268 90),Z5006,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),(R Z5814 u102 102),(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨Z3224,(R Z6756 u68 68),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z631 15),Z4472,(R Z7751 u116 116),(R u15 Z631 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5162 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2525 113),(R Z6090 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3452,Z6897,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z785 79),Z4722,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1874,Z5310,Z1874,Z1874⟩,⟨Z2767,Z6292,Z2767,Z2767⟩,⟨Z3703,Z7032,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4008,Z7279,(R u36 Z159 36)⟩,⟨(R u22 Z1088 22),(R Z4881 u103 103),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2128,(R Z5718 u102 102),Z2128,Z2128⟩,⟨(R u63 Z3019 63),(R Z6644 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4211,(R Z7544 u88 88),(R u65 Z450 65)⟩,⟨Z1343,Z5044,Z1343,Z1343⟩,⟨Z2348,(R Z5954 u68 68),Z2348,Z2348⟩,⟨(R u127 Z3257 127),(R Z6786 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4532,Z7793,(R Z692 u30 30)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5211,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2542 49),(R Z6124 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3501,(R Z6918 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R Z888 u26 26),Z4751,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1934,Z5457,Z1934,Z1934⟩,⟨(R u63 Z2821 63),(R (R Z6354 u88 88) u92 92),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3759,(R Z7114 u92 92),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,Z7161,(R u65 Z21 65)⟩,⟨Z967,Z4800,Z967,Z967⟩,⟨Z1993,(R Z5490 u112 112),Z1993,Z1993⟩,⟨Z2888,Z6436,Z2888,Z2888⟩⟩,⟨⟨Z269,Z4072,(R Z7395 u116 116),Z269⟩,⟨(R u22 Z1184 22),Z4918,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u108 Z2166 108),Z5744,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3124,(R Z6716 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u90 Z502 90),Z4328,(R Z7650 u92 92),(R u90 Z502 90)⟩,⟨Z1412,Z5089,Z1412,Z1412⟩,⟨Z2368,(R (R Z6018 u68 68) u116 116),Z2368,Z2368⟩,⟨(R u127 Z3295 127),(R Z6841 u68 68),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z736 15),(R Z4620 u102 102),Z7832,(R u15 Z736 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5256,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2632 113),(R Z6186 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3595,(R Z6980 u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,Z7200,(R u1 Z39 1)⟩,⟨Z984,(R Z4834 u112 112),Z984,Z984⟩,⟨(R u36 Z2042 36),Z5601,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u113 Z2955 113),Z6536,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4122,(R Z7450 u116 116),(R u79 Z340 79)⟩,⟨Z1200,Z4963,Z1200,Z1200⟩,⟨(R Z2214 u44 44),(R (R Z5798 u102 102) u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3198,(R Z6739 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z557 79),(R Z4436 u102 102),Z7733,(R u79 Z557 79)⟩,⟨Z1499,Z5141,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6054 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3397,(R Z6873 u68 68),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z757 79),Z4682,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1824 36),(R Z5283 u102 102),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2707 49),(R Z6238 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3661,(R Z7013 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3978,(R Z7254 u116 116),(R u1 Z91 1)⟩,⟨Z1065,Z4856,Z1065,Z1065⟩,⟨Z2095,Z5660,Z2095,Z2095⟩,⟨(R u90 Z3001 90),(R Z6592 u116 116),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R Z4176 u112 112),(R Z7524 u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z5010,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R Z5832 u103 103) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨(R u63 Z3238 63),(R Z6762 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4492,Z7757,(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5174 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2529 113),Z6100,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3458,Z6902,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z790 79),Z4733,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R Z1919 u102 102) u103 103),Z5432,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2774,Z6310,Z2774,Z2774⟩,⟨Z3716,(R Z7039 u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4024,Z7288,(R u1 Z200 1)⟩,⟨(R (R u22 Z1100 22) u30 30),Z4888,(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨Z2135,(R Z5722 u102 102),Z2135,Z2135⟩,⟨(R u127 Z3045 127),(R Z6664 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z460,(R Z4224 u103 103),(R Z7553 u88 88),Z460⟩,⟨Z1366,(R Z5051 u112 112),Z1366,Z1366⟩,⟨Z2352,(R Z5962 u68 68),Z2352,Z2352⟩,⟨(R u127 Z3261 127),(R Z6792 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4540 u112 112),Z7801,(R Z696 u30 30)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5217,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2546 49),Z6136,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3536,(R Z6934 u92 92),Z3536,Z3536⟩⟩,⟨⟨Z917,(R Z4759 u102 102),Z917,Z917⟩,⟨Z1938,Z5461,Z1938,Z1938⟩,⟨(R u127 Z2841 127),(R Z6372 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3763,Z7129,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3848,(R Z7171 u116 116),(R u65 Z25 65)⟩,⟨Z972,(R Z4805 u103 103),Z972,Z972⟩,⟨Z2030,(R Z5499 u112 112),Z2030,Z2030⟩,⟨(R (R Z2908 u88 88) u116 116),Z6448,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R Z295 u102 102),Z4080,(R Z7402 u88 88),(R Z295 u102 102)⟩,⟨Z1188,Z4926,Z1188,Z1188⟩,⟨(R u108 Z2174 108),(R Z5748 u112 112),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3128 63),(R Z6722 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4340 u103 103),(R Z7665 u92 92),(R u15 Z513 15)⟩,⟨Z1447,(R Z5098 u112 112),Z1447,Z1447⟩,⟨Z2393,(R Z6026 u68 68),Z2393,Z2393⟩,⟨Z3317,(R Z6847 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4634 u103 103) u112 112),(R Z7841 u116 116),(R u79 Z744 79)⟩,⟨(R u36 Z1770 36),Z5261,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2636 113),Z6200,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3615,Z6994,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3879,(R Z7208 u88 88),(R u1 Z43 1)⟩,⟨Z988,Z4838,Z988,Z988⟩,⟨(R u36 Z2047 36),Z5605,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2966,Z6556,Z2966,Z2966⟩⟩,⟨⟨Z372,Z4140,Z7464,Z372⟩,⟨Z1235,Z4988,Z1235,Z1235⟩,⟨(R u108 Z2223 108),(R (R Z5803 u102 102) u112 112),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3203 u30 30),(R Z6746 u68 68),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z588 u44 44),Z4452,(R Z7738 u116 116),(R Z588 u44 44)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5145,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R Z2477 u44 44),Z6066,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3418,(R (R Z6881 u68 68) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z761 15),(R Z4696 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1831 36),(R Z5291 u103 103),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2732 113),(R Z6248 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3675,(R Z7019 u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3990,Z7263,(R u65 Z127 65)⟩,⟨(R Z1074 u86 86),(R Z4869 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2108,(R Z5679 u102 102),Z2108,Z2108⟩,⟨(R u90 Z3006 90),Z6604,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u1 Z414 1),Z4194,(R Z7529 u88 88),(R u1 Z414 1)⟩,⟨(R u90 Z1323 90),(R (R Z5025 u102 102) u112 112),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2318,(R Z5843 u112 112),Z2318,Z2318⟩,⟨(R u127 Z3249 127),(R Z6775 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4504,(R Z7767 u116 116),(R u79 Z656 79)⟩,⟨Z1606,(R Z5183 u112 112),Z1606,Z1606⟩,⟨(R u113 Z2533 113),Z6108,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3467,Z6908,Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4739,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1926,Z5442,Z1926,Z1926⟩,⟨(R Z2801 u86 86),Z6320,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3722,(R Z7085 u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4034 u112 112),(R Z7293 u88 88),(R u65 Z225 65)⟩,⟨Z1135,(R Z4898 u112 112),Z1135,Z1135⟩,⟨Z2143,(R (R Z5728 u103 103) u112 112),Z2143,Z2143⟩,⟨(R u127 Z3056 127),(R Z6692 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4234,(R Z7562 u88 88),(R Z483 u26 26)⟩,⟨(R Z1388 u92 92),Z5056,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2356,(R (R Z5974 u68 68) u88 88),Z2356,Z2356⟩,⟨(R u63 Z3266 63),(R (R Z6799 u68 68) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u94 Z711 94),Z4548,Z7813,(R u94 Z711 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5221,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2551 49),Z6148,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3547,Z6944,Z3547,Z3547⟩⟩,⟨⟨Z939,Z4765,Z939,Z939⟩,⟨Z1942,(R Z5474 u102 102),Z1942,Z1942⟩,⟨Z2859,(R Z6388 u88 88),Z2859,Z2859⟩,⟨Z3769,Z7137,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3859,(R Z7185 u116 116),(R u65 Z29 65)⟩,⟨Z976,Z4810,Z976,Z976⟩,⟨Z2034,(R Z5505 u112 112),Z2034,Z2034⟩,⟨Z2912,(R Z6462 u92 92),Z2912,Z2912⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4098,Z7413,(R (R Z299 u86 86) u102 102)⟩,⟨Z1192,Z4936,Z1192,Z1192⟩,⟨(R u108 Z2178 108),Z5752,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3153 127),(R (R Z6728 u68 68) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4356 u112 112),(R Z7672 u92 92),(R u79 Z539 79)⟩,⟨(R Z1469 u30 30),(R Z5118 u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6034,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3324,(R Z6854 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z748 79),(R Z4644 u103 103),Z7851,(R u79 Z748 79)⟩,⟨(R u36 Z1774 36),Z5265,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u36 Z2661 36),Z6212,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3619,Z7000,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R Z7214 u88 88),(R u65 Z67 65)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),Z4847,(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u103 103) u112 112),(R Z5623 u102 102),(R (R (R (R Z2077 u100 100) u102 102) u103 103) u112 112),(R (R (R (R Z2077 u100 100) u102 102) u103 103) u112 112)⟩,⟨(R Z2987 u26 26),Z6564,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z377,Z4148,(R Z7486 u116 116),Z377⟩,⟨(R Z1260 u26 26),Z4999,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2272 108),(R Z5810 u102 102),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3220,(R (R Z6750 u68 68) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z619 15),Z4460,Z7742,(R u15 Z619 15)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z5158 u102 102),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u49 Z2511 49),Z6076,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3434,Z6892,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z765 15),(R Z4710 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u36 Z1840 36) u44 44),Z5304,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u113 Z2744 113),Z6272,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3684,(R Z7024 u116 116),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z146,Z4002,Z7272,Z146⟩,⟨(R u22 Z1080 22),(R Z4873 u102 102),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2115,(R Z5703 u112 112),Z2115,Z2115⟩,⟨(R u90 Z3010 90),Z6622,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z437 65),Z4206,(R (R Z7536 u88 88) u116 116),(R u65 Z437 65)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z5035 u103 103),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2343,Z5860,Z2343,Z2343⟩,⟨(R u127 Z3253 127),(R Z6780 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z669,(R Z4520 u102 102),Z7775,Z669⟩,⟨(R Z1629 u30 30),Z5190,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2537 113),(R Z6116 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3495,(R Z6914 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4747 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1930,Z5451,Z1930,Z1930⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6338 u116 116),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3739,(R Z7093 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4044,(R Z7313 u88 88),(R u65 Z237 65)⟩,⟨Z1167,Z4902,Z1167,Z1167⟩,⟨Z2153,Z5732,Z2153,Z2153⟩,⟨Z3068,Z6700,Z3068,Z3068⟩⟩,⟨⟨(R u90 Z488 90),Z4243,Z7590,(R u90 Z488 90)⟩,⟨Z1393,Z5062,Z1393,Z1393⟩,⟨Z2360,(R Z5992 u68 68),Z2360,Z2360⟩,⟨(R u63 Z3270 63),(R Z6814 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u94 Z717 94),(R Z4593 u102 102),Z7819,(R u94 Z717 94)⟩,⟨(R u36 Z1724 36),(R Z5243 u112 112),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u113 Z2575 113),Z6162,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3561,(R Z6957 u88 88),Z3561,Z3561⟩⟩,⟨⟨Z949,Z4772,Z949,Z949⟩,⟨Z1946,(R Z5479 u102 102),Z1946,Z1946⟩,⟨Z2875,(R Z6398 u88 88),Z2875,Z2875⟩,⟨Z3794,Z7146,Z3794,Z3794⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28692 ok28692)
