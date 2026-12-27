import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s21163 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7379535397975390371892) (lf 57349) (lf 57349)) (node (lf 12416622741) (lf 122609103339594) (lf 12416622741) (lf 12416622741)) (node (lf 9224371956933029609626) (lf 972858890620960788) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3227955)) (node (node (lf 9731956875) (lf 13691846728) (lf 9731956875) (lf 9731956875)) (node (lf 1581121) (lf 828743699054886920) (lf 1581121) (lf 1581121)) (node (lf 7584161895) (lf 882803390479368242) (lf 7584161895) (lf 7584161895)) (lf 3162467)) (node (node (lf 963870385950048390) (lf 118753631862792) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 99135754527527676485877768) (lf 7248609288) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139104664576181) (lf 9003002007648207601732) (lf 139104664576181) (lf 139104664576181)) (lf 7084387473004291375120)) (node (node (lf 4362346513) (lf 122609103093802) (lf 4362346513) (lf 4362346513)) (node (lf 102158438020456222074355730) (lf 115455700910092) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 2105535) (lf 13690896408))) (node (node (node (lf 873778601320824964) (lf 113261777895476) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 9076653869361651925142) (lf 134155384815696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553297944780) (lf 8117396146029278461990) (lf 138553297944780) (lf 138553297944780)) (lf 3178821)) (node (node (lf 10738606222) (lf 138552156323924) (lf 10738606222) (lf 10738606222)) (node (lf 97926681115941660810297348) (lf 7248101384) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1639378441399517284) (lf 97863783481394) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3539313)) (node (node (lf 6107389979) (lf 6375997452) (lf 6107389979) (lf 6107389979)) (node (lf 99740291233317385788735498) (lf 972868784883023884) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781943) (lf 1098989367538319434) (lf 16577781943) (lf 16577781943)) (lf 7896134284241535614992)) (node (node (lf 126455515504774) (lf 122607492726834) (lf 126455515504774) (lf 126455515504774)) (node (lf 51132995624981) (lf 747678909252026388) (lf 51132995624981) (lf 51132995624981)) (lf 17249050817) (lf 7084360458003596869660))) (node (node (node (lf 13355835527) (lf 113261912113206) (lf 13355835527) (lf 13355835527)) (node (lf 12953526453) (lf 122610042896472) (lf 12953526453) (lf 12953526453)) (node (lf 942183) (lf 909828284765110314) (lf 942183) (lf 942183)) (lf 3260747)) (node (node (lf 7748434236364146507923) (lf 138552290541646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 113812943986823) (lf 101162317971464) (lf 113812943986823) (lf 113812943986823)) (node (lf 8855513644349823500462) (lf 972878680488017976) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539327)) (node (node (lf 121506840682645) (lf 1004410478975811604) (lf 121506840682645) (lf 121506840682645)) (node (lf 120960038027460) (lf 972875381952888844) (lf 120960038027460) (lf 120960038027460)) (node (lf 8255135803) (lf 1098997064119713880) (lf 8255135803) (lf 8255135803)) (lf 900805692213133336)) (node (node (lf 1433745) (lf 107758515519556) (lf 1433745) (lf 1433745)) (node (lf 103366625961301253300994070) (lf 8117369114535909539860) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3260685) (lf 7379562406379015110684))) (node (node (node (lf 5033517067) (lf 117660227125306) (lf 5033517067) (lf 5033517067)) (node (lf 8389091357) (lf 91262015340552) (lf 8389091357) (lf 8389091357)) (node (lf 7852564549) (lf 111057922768938) (lf 7852564549) (lf 7852564549)) (lf 3408215)) (node (node (lf 810733704834072708) (lf 12818645087) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 48933703852103) (lf 111057922768904) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577880243) (lf 7969885260326791331908) (lf 16577880243) (lf 16577880243)) (lf 981863889643962384)) (node (node (lf 1826977) (lf 1099000914557960212) (lf 1826977) (lf 1826977)) (node (lf 1071978770998018190) (lf 107759119400972) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8389501021) (lf 100061195714584)) (node (node (lf 1089973376620331187) (lf 1004421477447696454) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1549287205854937160) (lf 882786898073387028) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3522841) (lf 119857237147676)))) (node (node (node (node (lf 548869) (lf 9297996781644673400884) (lf 548869) (lf 548869)) (node (lf 1098979476296319124) (lf 1099000918181838922) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51133398294557) (lf 81371109064724) (lf 51133398294557) (lf 51133398294557)) (lf 3424567)) (node (node (lf 11745222795) (lf 981894675970031688) (lf 11745222795) (lf 11745222795)) (node (lf 565315) (lf 972858889278226440) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 909824986633027634) (lf 1925227) (lf 1925227)) (lf 3309923)) (node (node (lf 31337759285257) (lf 7248535560) (lf 31337759285257) (lf 31337759285257)) (node (lf 13490503876) (lf 801722100888010764) (lf 13490503876) (lf 13490503876)) (node (lf 139104664461493) (lf 909835983628353606) (lf 139104664461493) (lf 139104664461493)) (lf 105562780467216)) (node (node (lf 319523) (lf 118753631862826) (lf 319523) (lf 319523)) (node (lf 133605361344659) (lf 118754504278028) (lf 133605361344659) (lf 133605361344659)) (lf 2056383) (lf 688152))) (node (node (node (lf 4630585349) (lf 117659824472116) (lf 4630585349) (lf 4630585349)) (node (lf 3825655861) (lf 1004423677276291154) (lf 3825655861) (lf 3825655861)) (node (lf 138553297830044) (lf 7969876236634862157862) (lf 138553297830044) (lf 138553297830044)) (lf 3293509)) (node (node (lf 3422724115) (lf 14631403610) (lf 3422724115) (lf 3422724115)) (node (lf 1026932878649893058) (lf 909824986230177800) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7584210991) (lf 882806687403638840) (lf 7584210991) (lf 7584210991)) (lf 3277173)) (node (node (lf 14698127515) (lf 122610042732556) (lf 14698127515) (lf 14698127515)) (node (lf 129207314784459) (lf 108856349114380) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577667257) (lf 120953259130960) (lf 16577667257) (lf 16577667257)) (lf 9664364560)) (node (node (lf 7046750217) (lf 882806688410271800) (lf 7046750217) (lf 7046750217)) (node (lf 51133264076869) (lf 909808493555695636) (lf 51133264076869) (lf 51133264076869)) (lf 3187075) (lf 98966515908636))) (node (node (node (lf 891803995751956615) (lf 138550679928886) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 3959840795) (lf 120953527591004) (lf 3959840795) (lf 3959840795)) (node (lf 1925349) (lf 101162317971498) (lf 1925349) (lf 1925349)) (lf 3490127)) (node (node (lf 46731190542357) (lf 16912449620) (lf 46731190542357) (lf 46731190542357)) (node (lf 118211393151111) (lf 107757508788232) (lf 118211393151111) (lf 118211393151111)) (node (lf 13577380161132323209296) (lf 1098979471933440056) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 13423370312)) (node (node (lf 120957017759898) (lf 81370236452884) (lf 120957017759898) (lf 120957017759898)) (node (lf 1695823) (lf 1098976173398310924) (lf 1695823) (lf 1695823)) (lf 16980598971) (lf 1134992876326060056)) (node (node (lf 1974417) (lf 1004421477313478724) (lf 1974417) (lf 1974417)) (node (lf 119311441748119) (lf 7231952420594004721684) (lf 119311441748119) (lf 119311441748119)) (lf 3440913) (lf 9298023790048298139676))) (node (node (node (lf 9887580933094851559428) (lf 9298059838636526469184) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8389042205) (lf 108856348868616) (lf 8389042205) (lf 8389042205)) (node (lf 1892455) (lf 6979977258) (lf 1892455) (lf 1892455)) (lf 3277145)) (node (node (lf 810733704834072708) (lf 122605478772744) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 48933166964745) (lf 6979977224) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224480056519836713138) (lf 972885277557784644) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 6862891436130552741904)) (node (node (lf 1826971) (lf 1004410480183771174) (lf 1826971) (lf 1826971)) (node (lf 62127843434513) (lf 108858631045132) (lf 62127843434513) (lf 62127843434513)) (lf 140754468946164) (lf 981886979388424216)) (node (node (lf 3825639475) (lf 122608834904134) (lf 3825639475) (lf 3825639475)) (node (lf 51133398278219) (lf 909808495569223700) (lf 51133398278219) (lf 51133398278219)) (lf 3522847) (lf 98967723868206)))) (node (node (node (node (lf 286739) (lf 105565196386356) (lf 286739) (lf 286739)) (node (lf 93696104730989123407757334) (lf 122610042732624) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1567303803656110108) (lf 882796790993469478) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3277117)) (node (node (lf 13892968591) (lf 131954818023496) (lf 13892968591) (lf 13892968591)) (node (lf 1614019) (lf 1098959680723648520) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 97863514849330) (lf 7181262891) (lf 7181262891)) (lf 3178861)) (node (node (lf 84628054144109948558278664) (lf 81370235961356) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1663051) (lf 945837291111350284) (lf 1663051) (lf 1663051)) (node (lf 7986667575) (lf 990900776921169990) (lf 7986667575) (lf 7986667575)) (lf 8043681215233716191248)) (node (node (lf 1876149) (lf 134155384815658) (lf 1876149) (lf 1876149)) (node (lf 1089990970752647314) (lf 7248609292) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 1958079) (lf 1135026961187029016))) (node (node (node (lf 1220741) (lf 7084387493895012302902) (lf 1220741) (lf 1220741)) (node (lf 3825655833) (lf 122609640243282) (lf 3825655833) (lf 3825655833)) (node (lf 778319) (lf 91266713518118) (lf 778319) (lf 778319)) (lf 3227975)) (node (node (lf 10403094675) (lf 1135039061183922288) (lf 10403094675) (lf 10403094675)) (node (lf 1630279) (lf 97863783038984) (lf 1630279) (lf 1630279)) (node (lf 16175194343) (lf 882806689014251576) (lf 16175194343) (lf 16175194343)) (lf 3449251)) (node (node (lf 14698111115) (lf 7248535564) (lf 14698111115) (lf 14698111115)) (node (lf 120410416439435) (lf 120952453414924) (lf 120410416439435) (lf 120410416439435)) (node (lf 17248755897) (lf 134148204101712) (lf 17248755897) (lf 17248755897)) (lf 8855419019271705673744)) (node (node (lf 10994736874783047434250) (lf 101161445752888) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 48933972254741) (lf 1098959680723828756) (lf 48933972254741) (lf 48933972254741)) (lf 3260675) (lf 819740899725983772))) (node (node (node (lf 40133852274697) (lf 105565599039546) (lf 40133852274697) (lf 40133852274697)) (node (lf 137451705688242) (lf 7248609375) (lf 137451705688242) (lf 137451705688242)) (node (lf 1990891) (lf 107757508788266) (lf 1990891) (lf 1990891)) (lf 3244369)) (node (node (lf 83417800140907063963435012) (lf 138552827412566) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8486430125394151096454) (lf 107759387836424) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852679251) (lf 972878681561825336) (lf 7852679251) (lf 7852679251)) (lf 688163)) (node (node (lf 270351) (lf 972858889748545556) (lf 270351) (lf 270351)) (node (lf 100949364644900102929432590) (lf 990893079265738764) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16846119099) (lf 837768490630152216)) (node (node (lf 92487031301390908245950482) (lf 107759387836479) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061571270) (lf 828743702276407316) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195157) (lf 13691486236))) (node (node (node (lf 1206980094170578948) (lf 113262583201856) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 532543) (lf 118753161478152) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 120953527566378) (lf 7047274535) (lf 7047274535)) (lf 3473755)) (node (node (lf 5838675991) (lf 107758515421192) (lf 5838675991) (lf 5838675991)) (node (lf 44535120437257) (lf 115455969345544) (lf 44535120437257) (lf 44535120437257)) (node (lf 13724936101522781798484) (lf 8117513256112264724548) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 8043483056850111528976)) (node (node (lf 1564815) (lf 1004418176765280294) (lf 1564815) (lf 1564815)) (node (lf 1513271052884049936) (lf 111057922768908) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 1007735) (lf 112163071459352)) (node (node (lf 3825639445) (lf 1099000917913403462) (lf 3825639445) (lf 3825639445)) (node (lf 138003542139091) (lf 81371108868116) (lf 138003542139091) (lf 138003542139091)) (lf 3260715) (lf 918844286823890990)))) (node (node (node (node (lf 1204357) (lf 9298059832039456702516) (lf 1204357) (lf 1204357)) (node (lf 101717107859607) (lf 14966128720) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053766861) (lf 801732000385220646) (lf 139103053766861) (lf 139103053766861)) (lf 3440961)) (node (node (lf 44531361882121) (lf 117661435084884) (lf 44531361882121) (lf 44531361882121)) (node (lf 1613893) (lf 101158828195848) (lf 1613893) (lf 1613893)) (node (lf 13429788193594314408036) (lf 9002956961756329164850) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3309933)) (node (node (lf 84628054252200188107194376) (lf 122608700391436) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12175328519692063694914) (lf 1098959680723648524) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2023607) (lf 111057654382666) (lf 2023607) (lf 2023607)) (lf 981896878617214992)) (node (node (lf 100617059360903) (lf 122607492530226) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327403610195) (lf 7231871355800711905300) (lf 64327403610195) (lf 64327403610195)) (lf 8658067521) (lf 6715398554930970476572))) (node (node (node (lf 2617319431) (lf 9298023804341949300790) (lf 2617319431) (lf 2617319431)) (node (lf 4362543129) (lf 1004423677678944344) (lf 4362543129) (lf 4362543129)) (node (lf 843877) (lf 882803388063301674) (lf 843877) (lf 843877)) (lf 3539273)) (node (node (lf 14161207443) (lf 1080977167783460942) (lf 14161207443) (lf 14161207443)) (node (lf 98531217785703672605851654) (lf 101160438923272) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943791) (lf 891813888269008952) (lf 16040943791) (lf 16040943791)) (lf 3359103)) (node (node (lf 51129237020685) (lf 1004393986301149204) (lf 51129237020685) (lf 51129237020685)) (node (lf 8634058123378647646346) (lf 882803388063301644) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140753998905528) (lf 1098993765584797778) (lf 140753998905528) (lf 140753998905528)) (lf 810733698323546136)) (node (node (lf 11745419407) (lf 122607895380024) (lf 11745419407) (lf 11745419407)) (node (lf 64327672045589) (lf 7453286327881157722132) (lf 64327672045589) (lf 64327672045589)) (lf 3326211) (lf 918836589034422300))) (node (node (node (lf 1138699) (lf 13691732026) (lf 1138699) (lf 1138699)) (node (lf 4362559517) (lf 134153237332076) (lf 4362559517) (lf 4362559517)) (node (lf 7852597349) (lf 107759119401002) (lf 7852597349) (lf 7852597349)) (lf 3162451)) (node (node (lf 83418980840616371454885892) (lf 105013293342740) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 44535120453701) (lf 108858631045128) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846332147) (lf 9003002001051137835064) (lf 16846332147) (lf 16846332147)) (lf 702640708586242064)) (node (node (lf 1319067) (lf 122605479460884) (lf 1319067) (lf 1319067)) (node (lf 131405532684431) (lf 107757508788236) (lf 131405532684431) (lf 131405532684431)) (lf 70926889558109) (lf 12080021528)) (node (node (lf 133602945179827) (lf 1099000917779185732) (lf 133602945179827) (lf 133602945179827)) (node (lf 9076798001593970114710) (lf 882786896194338836) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326229) (lf 10469670940))) (node (node (node (lf 5301739535) (lf 119859653066816) (lf 5301739535) (lf 5301739535)) (node (lf 1581247) (lf 134148203315208) (lf 1581247) (lf 1581247)) (node (lf 16577781959) (lf 828760193340211250) (lf 16577781959) (lf 16577781959)) (lf 3277149)) (node (node (lf 14429642899) (lf 122609103093768) (lf 14429642899) (lf 14429642899)) (node (lf 57730333810761) (lf 1098997064119549960) (lf 57730333810761) (lf 57730333810761)) (node (lf 112434676543674628493180980) (lf 972885278631592004) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 7379508356586416799760)) (node (node (lf 2214830097) (lf 122606687453222) (lf 2214830097) (lf 2214830097)) (node (lf 50033618214931) (lf 120952453726220) (lf 50033618214931) (lf 50033618214931)) (lf 2105595) (lf 112163608395800)) (node (node (lf 134702591025331) (lf 972888576562495562) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003407855819) (lf 945837292856688660) (lf 138003407855819) (lf 138003407855819)) (lf 3440943) (lf 7084369478396991160372))))) (node (node (node (node (node (lf 90117) (lf 918836590645035060) (lf 90117) (lf 90117)) (node (lf 16443187381) (lf 111057922941002) (lf 16443187381) (lf 16443187381)) (node (lf 9224371956382669815962) (lf 990873288862040084) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3277107)) (node (node (lf 9731956871) (lf 1135019269706186824) (lf 9731956871) (lf 9731956871)) (node (lf 11806492703664705568800) (lf 882786895388639240) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274569) (lf 882803390747803698) (lf 7047274569) (lf 7047274569)) (lf 3195235)) (node (node (lf 13745439023113) (lf 122610311200776) (lf 13745439023113) (lf 13745439023113)) (node (lf 119310502125765) (lf 134148204068872) (lf 119310502125765) (lf 119310502125765)) (node (lf 16980549861) (lf 107759388131396) (lf 16980549861) (lf 16980549861)) (lf 918836588229115920)) (node (node (lf 10805813393) (lf 6375997482) (lf 10805813393) (lf 10805813393)) (node (lf 133605361377491) (lf 1098993765584617484) (lf 133605361377491) (lf 133605361377491)) (lf 2056439) (lf 119860458373144))) (node (node (node (lf 1089541) (lf 12080283700) (lf 1089541) (lf 1089541)) (node (lf 9076653869361651826838) (lf 972892974609006674) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510666272924) (lf 828753598149492774) (lf 121510666272924) (lf 121510666272924)) (lf 3195205)) (node (node (lf 1204243) (lf 981902380201885782) (lf 1204243) (lf 1204243)) (node (lf 11953940565910645915652) (lf 134148203560968) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1639378441600868452) (lf 1098976173398753330) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3178869)) (node (node (lf 10537361555) (lf 115455096930316) (lf 10537361555) (lf 10537361555)) (node (lf 120410416455883) (lf 91266444738572) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577650871) (lf 115455700910160) (lf 16577650871) (lf 16577650871)) (lf 8043708236831480463376)) (node (node (lf 126456052375686) (lf 97863783145522) (lf 126456052375686) (lf 126456052375686)) (node (lf 64327135158341) (lf 9002758786880050085908) (lf 64327135158341) (lf 64327135158341)) (lf 2105585) (lf 7379508363183486566428))) (node (node (node (lf 11208417415) (lf 12214501430) (lf 11208417415) (lf 11208417415)) (node (lf 105565532897460) (lf 1098997064119607384) (lf 105565532897460) (lf 105565532897460)) (node (lf 942187) (lf 101160438923306) (lf 942187) (lf 942187)) (lf 3293515)) (node (node (lf 1220629) (lf 14362001492) (lf 1220629) (lf 1220629)) (node (lf 127008023060679) (lf 1098979471933243400) (lf 127008023060679) (lf 127008023060679)) (node (lf 1974385) (lf 990893079265935416) (lf 1974385) (lf 1974385)) (lf 107214463991860)) (node (node (lf 87971467575444) (lf 891794096455729172) (lf 87971467575444) (lf 87971467575444)) (node (lf 13758972100) (lf 990889780730806284) (lf 13758972100) (lf 13758972100)) (node (lf 16980599027) (lf 120953527664732) (lf 16980599027) (lf 16980599027)) (lf 112160655245336)) (node (node (lf 1974447) (lf 122608700489796) (lf 1974447) (lf 1974447)) (node (lf 103367511432038939215151126) (lf 801722104512135188) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293453) (lf 918839887569354780))) (node (node (node (lf 13624270987) (lf 131953878499386) (lf 13624270987) (lf 13624270987)) (node (lf 4362510365) (lf 97859890413576) (lf 4362510365) (lf 4362510365)) (node (lf 16443547845) (lf 1098989367538040874) (lf 16443547845) (lf 16443547845)) (lf 3424599)) (node (node (lf 85771907383428) (lf 6375440392) (lf 85771907383428) (lf 85771907383428)) (node (lf 57729796874311) (lf 1098989367538040840) (lf 57729796874311) (lf 57729796874311)) (node (lf 16846315731) (lf 891820485338775620) (lf 16846315731) (lf 16846315731)) (lf 9663873040)) (node (node (lf 1269911) (lf 122606686912550) (lf 1269911) (lf 1269911)) (node (lf 8781650092016033906830) (lf 107759387836428) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 139105067245789) (lf 12214255640)) (node (node (lf 1089971177462849682) (lf 990900776048754758) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14564384969) (lf 9002893894868871446548) (lf 14564384969) (lf 14564384969)) (lf 3359007) (lf 131951865233436)))) (node (node (node (node (lf 90119) (lf 7379562419573154644020) (lf 90119) (lf 90119)) (node (lf 31339772796967) (lf 115455096930384) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 1098959680724336660) (lf 68725718605853) (lf 68725718605853)) (lf 3506487)) (node (node (lf 13892706443) (lf 13422461000) (lf 13892706443) (lf 13892706443)) (node (lf 581699) (lf 990873288056143880) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 909824988243640370) (lf 7449976939) (lf 7449976939)) (lf 3342691)) (node (node (lf 48929945329673) (lf 14966161416) (lf 48929945329673) (lf 48929945329673)) (node (lf 118760746303684) (lf 828743699054886924) (lf 118760746303684) (lf 118760746303684)) (node (lf 1135041812513980596) (lf 108858631127110) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 9298023783451228373008)) (node (node (lf 352291) (lf 122610311200810) (lf 352291) (lf 352291)) (node (lf 1089990970954113218) (lf 120953259130892) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 2023663) (lf 138546787287064))) (node (node (node (lf 1409392645) (lf 119858847760436) (lf 1409392645) (lf 1409392645)) (node (lf 31339772813337) (lf 115455701016658) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826911) (lf 882796793678037030) (lf 1826911) (lf 1826911)) (lf 3342661)) (node (node (lf 5570207763) (lf 1080983771027472474) (lf 5570207763) (lf 5570207763)) (node (lf 918844288368394372) (lf 97861903990792) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449960527) (lf 7748515317645549535288) (lf 7449960527) (lf 7449960527)) (lf 3309941)) (node (node (lf 12550627475) (lf 122610311200780) (lf 12550627475) (lf 12550627475)) (node (lf 120410282221707) (lf 111055640805388) (lf 120410282221707) (lf 120410282221707)) (node (lf 17248985305) (lf 120953527566416) (lf 17248985305) (lf 17248985305)) (lf 1080943082922999824)) (node (node (lf 7046897673) (lf 1004410481391730744) (lf 7046897673) (lf 7046897673)) (node (lf 64327672078421) (lf 81369229508628) (lf 64327672078421) (lf 64327672078421)) (lf 3195139) (lf 8855247889082935050268))) (node (node (node (lf 13745036271623) (lf 7379562422871689527354) (lf 13745036271623) (lf 13745036271623)) (node (lf 8254873651) (lf 122610311331932) (lf 8254873651) (lf 8254873651)) (node (lf 1990885) (lf 1098979471933243434) (lf 1990885) (lf 1990885)) (lf 3539279)) (node (node (lf 46730922074117) (lf 1135039055815114836) (lf 46730922074117) (lf 46730922074117)) (node (lf 127008023044231) (lf 945863679390810120) (lf 127008023044231) (lf 127008023044231)) (node (lf 17181843694) (lf 8117513249515194957880) (lf 17181843694) (lf 17181843694)) (lf 13690896419)) (node (node (lf 120956816408724) (lf 122605479264276) (lf 120956816408724) (lf 120956816408724)) (node (lf 44535523139655) (lf 882806686598234124) (lf 44535523139655) (lf 44535523139655)) (lf 16846315739) (lf 810743593928343576)) (node (node (lf 131954281660560) (lf 1004423676336767044) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804250415303) (lf 828743700665794580) (lf 135804250415303) (lf 135804250415303)) (lf 3490065) (lf 900805693018800156))) (node (node (node (lf 9887580933094851559428) (lf 13691781184) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1423172670513905692) (lf 111055640559624) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 7449944167) (lf 7248412714) (lf 7449944167) (lf 7449944167)) (lf 3359067)) (node (node (lf 98966516703364) (lf 122606686879752) (lf 98966516703364) (lf 98966516703364)) (node (lf 57729259986953) (lf 7248412680) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007157) (lf 107759119499332) (lf 2007157) (lf 2007157)) (lf 7084252365015470014480)) (node (node (lf 1237135) (lf 1004411579695415334) (lf 1237135) (lf 1237135)) (node (lf 62127843385361) (lf 108858899480588) (lf 62127843385361) (lf 62127843385361)) (lf 140754468946140) (lf 12482723864)) (node (node (lf 3557187605) (lf 108858899685446) (lf 3557187605) (lf 3557187605)) (node (lf 104576584825608357357961290) (lf 909808495837659156) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3424553) (lf 100067235512366)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9298023803242437673012) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101717107957927) (lf 120952655151184) (lf 101717107957927) (lf 101717107957927)) (node (lf 1567320846287716380) (lf 91264834158630) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3326269)) (node (node (lf 7600842263877932630150) (lf 138551887888456) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1630403) (lf 91264834125832) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 97863783284786) (lf 16040943819) (lf 16040943819)) (lf 3195245)) (node (node (lf 84628054252200188107210772) (lf 122605478772748) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 58829979639883) (lf 972858889278226444) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023667) (lf 108858899759174) (lf 2023667) (lf 2023667)) (lf 109960827043856)) (node (node (lf 15302295684) (lf 1004410480989077554) (lf 15302295684) (lf 15302295684)) (node (lf 8929206034056095482002) (lf 134148204068876) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 9445859000902036996286) (lf 16107044888))) (node (node (node (lf 13221666949) (lf 102266795671606) (lf 13221666949) (lf 13221666949)) (node (lf 4362543157) (lf 1098993765584724050) (lf 4362543157) (lf 4362543157)) (node (lf 1827035) (lf 9002956955159259398182) (lf 1827035) (lf 1827035)) (lf 3260743)) (node (node (lf 12013707411) (lf 963883575726997582) (lf 12013707411) (lf 12013707411)) (node (lf 56630687948871) (lf 1098976173398310920) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175194319) (lf 882806689282687032) (lf 16175194319) (lf 16175194319)) (lf 3187075)) (node (node (lf 14698373275) (lf 14966161420) (lf 14698373275) (lf 14698373275)) (node (lf 129207314768011) (lf 6979665932) (lf 129207314768011) (lf 129207314768011)) (node (lf 140753999134936) (lf 972892975481421906) (lf 140753999134936) (lf 140753999134936)) (lf 131951059927056)) (node (node (lf 10994736881380117200906) (lf 1004418177973239864) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327403610133) (lf 6789203541226405904404) (lf 64327403610133) (lf 64327403610133)) (lf 3285391) (lf 100066027552796))) (node (node (node (lf 4899086345) (lf 9298023806540972556346) (lf 4899086345) (lf 4899086345)) (node (lf 1126004372998078618) (lf 14966161512) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1089999768121016514) (lf 945863679390810154) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3260753)) (node (node (lf 83418980732527781374738436) (lf 131956025983066) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8486466154191170060422) (lf 1098986069003108360) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852679219) (lf 972878681830260792) (lf 7852679219) (lf 7852679219)) (lf 1597524)) (node (node (lf 188431) (lf 990873288258060308) (lf 188431) (lf 188431)) (node (lf 100949364644899552838074382) (lf 101162049536012) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 9298289549712696230074) (lf 864790088797028376)) (node (node (lf 92487031319405306755432466) (lf 107759388057668) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8191327264458147414166) (lf 828743702544842772) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227925) (lf 1135019266753396764))) (node (node (node (lf 1206980094371930116) (lf 12885590080) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 516155) (lf 120952453169160) (lf 516155) (lf 516155)) (node (lf 6912794663) (lf 1098999263142838314) (lf 6912794663) (lf 6912794663)) (lf 3490139)) (node (node (lf 5838659603) (lf 122608700391432) (lf 5838659603) (lf 5838659603)) (node (lf 57730333745221) (lf 1098993765584617480) (lf 57730333745221) (lf 57730333745221)) (node (lf 13724936101522781798452) (lf 945863680867319876) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 85771570872336)) (node (node (lf 1826959) (lf 1004421475300212774) (lf 1826959) (lf 1826959)) (node (lf 1728595) (lf 1098989367538040844) (lf 1728595) (lf 1728595)) (lf 974959) (lf 981890277923356696)) (node (node (lf 7852204085) (lf 111057050402890) (lf 7852204085) (lf 7852204085)) (node (lf 138003542139083) (lf 1098959680724140052) (lf 138003542139083) (lf 138003542139083)) (lf 3309867) (lf 113261375242286)))) (node (node (node (node (lf 1138823) (lf 112162266316852) (lf 1138823) (lf 1138823)) (node (lf 135802102669479) (lf 7248535632) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733389981) (lf 7231952430489609371686) (lf 121510733389981) (lf 121510733389981)) (lf 3506497)) (node (node (lf 10035389073414974177288) (lf 119860458373204) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11953940565910847266882) (lf 107756703268872) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 13429788193594314408036) (lf 972875383295377458) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342701)) (node (node (lf 6107144219) (lf 108858027065356) (lf 6107144219) (lf 6107144219)) (node (lf 12175256455500754599946) (lf 828753594659684364) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577880279) (lf 111057922818122) (lf 16577880279) (lf 16577880279)) (lf 13691387920)) (node (node (lf 127005875364007) (lf 1004418177570586674) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933972369429) (lf 747678907372978196) (lf 48933972369429) (lf 48933972369429)) (lf 8657969217) (lf 95667980976156))) (node (node (node (lf 4764803079) (lf 918844287360761910) (lf 4764803079) (lf 4764803079)) (node (lf 106115288719541) (lf 118754235899992) (lf 106115288719541) (lf 106115288719541)) (node (lf 876645) (lf 97861903990826) (lf 876645) (lf 876645)) (lf 3162443)) (node (node (lf 12013756563) (lf 117661569302606) (lf 12013756563) (lf 12013756563)) (node (lf 98531217821732469624815622) (lf 972878680487821320) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911055) (lf 909828285167910968) (lf 16040911055) (lf 16040911055)) (lf 3383707)) (node (node (lf 6241361941) (lf 122605478952980) (lf 6241361941) (lf 6241361941)) (node (lf 8634058124478159274122) (lf 891810587452260364) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753864687800) (lf 1098993765584830546) (lf 140753864687800) (lf 140753864687800)) (lf 819740897712504856)) (node (node (lf 16040452263) (lf 891820484734795844) (lf 16040452263) (lf 16040452263)) (node (lf 64327135043605) (lf 801722102901522452) (lf 64327135043605) (lf 64327135043605)) (lf 3211529) (lf 837755298235498524))) (node (node (node (lf 1006739467) (lf 1135019268766662714) (lf 1006739467) (lf 1006739467)) (node (lf 8389140539) (lf 134148204101727) (lf 8389140539) (lf 8389140539)) (node (lf 7047258181) (lf 107759387836458) (lf 7047258181) (lf 7047258181)) (lf 3227987)) (node (node (lf 83418980840616371656237060) (lf 105015709261880) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 48933166964805) (lf 108858899480584) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443662547) (lf 101162318364728) (lf 16443662547) (lf 16443662547)) (lf 810727101253746704)) (node (node (lf 1319063) (lf 81371108990996) (lf 1319063) (lf 1319063)) (node (lf 1071978770998051014) (lf 945863679390810124) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 68727329366109) (lf 837769590141796376)) (node (node (lf 102816485367955) (lf 1004413780866187334) (lf 102816485367955) (lf 102816485367955)) (node (lf 1777753) (lf 7748515297854340235284) (lf 1777753) (lf 1777753)) (lf 3375385) (lf 1080949679992766492))) (node (node (node (lf 5301723147) (lf 131954281152576) (lf 5301723147) (lf 5301723147)) (node (lf 1564859) (lf 747678904554258440) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 9002839868166017318962) (lf 16577781927) (lf 16577781927)) (lf 3293533)) (node (node (lf 12282159239) (lf 6375997448) (lf 12282159239) (lf 12282159239)) (node (lf 48933703852041) (lf 120953259130888) (lf 48933703852041) (lf 48933703852041)) (node (lf 13724936101521842143284) (lf 972885278900027460) (lf 13724936101521842143284) (lf 13724936101521842143284)) (lf 810727103401459728)) (node (node (lf 4362346525) (lf 1099000915765919782) (lf 4362346525) (lf 4362346525)) (node (lf 102158438020456222141603906) (lf 6979977228) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 2105591) (lf 109956800512024)) (node (node (lf 12148170901) (lf 1004421477716131914) (lf 12148170901) (lf 12148170901)) (node (lf 9224371956933029675210) (lf 9002956945263654748180) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3457327) (lf 819754093865517108))))) (node (node (node (node (node (lf 155653) (lf 837768492375031860) (lf 155653) (lf 155653)) (node (lf 134702591025301) (lf 122609103372362) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810525) (lf 990873289130475540) (lf 1810525) (lf 1810525)) (lf 3309875)) (node (node (lf 11745239183) (lf 113263120072776) (lf 11745239183) (lf 11745239183)) (node (lf 12953526433) (lf 81369229328392) (lf 12953526433) (lf 12953526433)) (node (lf 7584161865) (lf 9002893911361545863218) (lf 7584161865) (lf 7584161865)) (lf 3228003)) (node (node (lf 18143619751945) (lf 6980100104) (lf 18143619751945) (lf 18143619751945)) (node (lf 118760746303684) (lf 134148204101640) (lf 118760746303684) (lf 118760746303684)) (node (lf 16980549813) (lf 1098986069003403332) (lf 16980549813) (lf 16980549813)) (lf 102264245534736)) (node (node (lf 12953329821) (lf 14965932074) (lf 12953329821) (lf 12953329821)) (node (lf 120410953375891) (lf 990910671452045324) (lf 120410953375891) (lf 120410953375891)) (lf 2056431) (lf 1671192))) (node (node (node (lf 872488965) (lf 1080962874132299828) (lf 872488965) (lf 872488965)) (node (lf 9076653868811560468630) (lf 1004421478253002834) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138553297944732) (lf 7453367402570055188518) (lf 138553297944732) (lf 138553297944732)) (lf 3227973)) (node (node (lf 1543675923) (lf 14362968150) (lf 1543675923) (lf 1543675923)) (node (lf 125907840344261) (lf 828760191729549320) (lf 125907840344261) (lf 125907840344261)) (node (lf 1957999) (lf 1098976173398786098) (lf 1957999) (lf 1957999)) (lf 3195253)) (node (node (lf 10537361547) (lf 122609640030220) (lf 10537361547) (lf 10537361547)) (node (lf 129206509478091) (lf 101158828195852) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577896665) (lf 118754235842640) (lf 16577896665) (lf 16577896665)) (lf 113259361976336)) (node (node (lf 3825524745) (lf 122607492759602) (lf 3825524745) (lf 3825524745)) (node (lf 46734814781461) (lf 801722100888190996) (lf 46734814781461) (lf 46734814781461)) (lf 2105537) (lf 918833290499489820))) (node (node (node (lf 13355901063) (lf 117659958689846) (lf 13355901063) (lf 13355901063)) (node (lf 1531963) (lf 120953259155548) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 972878680487821354) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3342667)) (node (node (lf 46730922074131) (lf 14630469716) (lf 46730922074131) (lf 46730922074131)) (node (lf 118210990497927) (lf 891820483057057800) (lf 118210990497927) (lf 118210990497927)) (node (lf 70926084186217) (lf 101162049732664) (lf 70926084186217) (lf 70926084186217)) (lf 12080021539)) (node (node (lf 990879889489084564) (lf 1004411578487455764) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14765629642) (lf 97863514603532) (lf 14765629642) (lf 14765629642)) (node (lf 16980599019) (lf 1098999263142969436) (lf 16980599019) (lf 16980599019)) (lf 927827290380009496)) (node (node (lf 1581201) (lf 1004418178778546244) (lf 1581201) (lf 1581201)) (node (lf 103367511432038939215052822) (lf 801722104780570644) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3326221) (lf 864776895999770652))) (node (node (node (lf 13624369291) (lf 138550948364346) (lf 13624369291) (lf 13624369291)) (node (lf 8389140533) (lf 101158827950088) (lf 8389140533) (lf 8389140533)) (node (lf 2007269) (lf 115454224498730) (lf 2007269) (lf 2007269)) (lf 3490135)) (node (node (lf 98966516703378) (lf 14965374984) (lf 98966516703378) (lf 98966516703378)) (node (lf 44535120453641) (lf 115454224498696) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846315699) (lf 891820485607211076) (lf 16846315699) (lf 16846315699)) (lf 1134986279256260624)) (node (node (lf 1269903) (lf 1004400584578973734) (lf 1269903) (lf 1269903)) (node (lf 62127843434569) (lf 1098986069003108364) (lf 62127843434569) (lf 62127843434569)) (lf 141304224719069) (lf 1135007169977434136)) (node (node (lf 1089973376486105234) (lf 1004423676470984774) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 14564376776) (lf 891794097328144404) (lf 14564376776) (lf 14564376776)) (lf 3440927) (lf 138548935098396)))) (node (node (node (node (lf 155659) (lf 918839889179967540) (lf 155659) (lf 155659)) (node (lf 65424633258007) (lf 122609640030288) (lf 65424633258007) (lf 65424633258007)) (node (lf 68725718556701) (lf 1098959680724369428) (lf 68725718556701) (lf 68725718556701)) (lf 3178813)) (node (node (lf 11745222791) (lf 117661166649416) (lf 11745222791) (lf 11745222791)) (node (lf 614467) (lf 81370839941128) (lf 614467) (lf 614467)) (node (lf 7315742795) (lf 909824988512075826) (lf 7315742795) (lf 7315742795)) (lf 3211625)) (node (node (lf 48932092846089) (lf 134148203995144) (lf 48932092846089) (lf 48932092846089)) (node (lf 14497161414) (lf 882786895388639244) (lf 14497161414) (lf 14497161414)) (node (lf 2023543) (lf 108858899562566) (lf 2023543) (lf 2023543)) (lf 918844284810625040)) (node (node (lf 417827) (lf 14966128682) (lf 417827) (lf 417827)) (node (lf 981902380672499858) (lf 120953527566348) (lf 981902380672499858) (lf 981902380672499858)) (lf 2023647) (lf 14362001432))) (node (node (node (lf 4630618117) (lf 131953475846196) (lf 4630618117) (lf 4630618117)) (node (lf 4362543159) (lf 122609640210514) (lf 4362543159) (lf 4362543159)) (node (lf 778331) (lf 9002893904764476096550) (lf 778331) (lf 778331)) (lf 3162439)) (node (node (lf 5570453523) (lf 16107798640) (lf 5570453523) (lf 5570453523)) (node (lf 1026930679425286276) (lf 990889780730806280) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449731119) (lf 7969876246530466807864) (lf 7449731119) (lf 7449731119)) (lf 3342709)) (node (node (lf 14698111123) (lf 6980100108) (lf 14698111123) (lf 14698111123)) (node (lf 129206375243915) (lf 5369053196) (lf 129206375243915) (lf 129206375243915)) (node (lf 17248985273) (lf 7248609360) (lf 17248985273) (lf 17248985273)) (lf 8855401004873196158992)) (node (node (lf 162731479318536) (lf 891813887665029176) (lf 162731479318536) (lf 162731479318536)) (node (lf 51133264076821) (lf 81370840121364) (lf 51133264076821) (lf 51133264076821)) (lf 3219847) (lf 9297969746852769595420))) (node (node (node (lf 1677795335) (lf 864793388674187322) (lf 1677795335) (lf 1677795335)) (node (lf 138001260109979) (lf 1098999263142862940) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925351) (lf 891820483057057834) (lf 1925351) (lf 1925351)) (lf 3178833)) (node (node (lf 46732801155093) (lf 119861129461846) (lf 46732801155093) (lf 46732801155093)) (node (lf 8486466157489772093634) (lf 972885277557686280) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990771) (lf 9002956965054864048184) (lf 1990771) (lf 1990771)) (lf 113255335444515)) (node (node (lf 120957017759892) (lf 945837291984273428) (lf 120957017759892) (lf 120957017759892)) (node (lf 44535523106831) (lf 101160438923276) (lf 44535523106831) (lf 44535523106831)) (lf 16846315707) (lf 11677319192)) (node (node (lf 1466419) (lf 107759119622212) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 7748461254658811691028) (lf 119311441649815) (lf 119311441649815)) (lf 3522833) (lf 109961632350236))) (node (node (node (lf 1206973497100812292) (lf 1080976073640771648) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1423205655862738972) (lf 5368807432) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 7986815079) (lf 134148203872298) (lf 7986815079) (lf 7986815079)) (lf 3391835)) (node (node (lf 1237015) (lf 122607492284424) (lf 1237015) (lf 1237015)) (node (lf 48933703852101) (lf 134148203872264) (lf 48933703852101) (lf 48933703852101)) (node (lf 68727329300565) (lf 107759387934788) (lf 68727329300565) (lf 68727329300565)) (lf 702640712344371216)) (node (node (lf 1564823) (lf 1004413778718703654) (lf 1564823) (lf 1564823)) (node (lf 1513271052884099144) (lf 111056043720716) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 139105000128732) (lf 1135009369000722456)) (node (node (lf 7852171315) (lf 122608834936902) (lf 7852171315) (lf 7852171315)) (node (lf 104576584825608357357961242) (lf 990873288056635412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162411) (lf 102266258800686)))) (node (node (node (node (lf 1106053) (lf 900818887158333492) (lf 1106053) (lf 1106053)) (node (lf 101717107957911) (lf 122610311200848) (lf 101717107957911) (lf 101717107957911)) (node (lf 12839492372788973043740) (lf 801731998506172454) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3350935)) (node (node (lf 1187857) (lf 113263388557390) (lf 1187857) (lf 1187857)) (node (lf 1663171) (lf 990883183660941320) (lf 1663171) (lf 1663171)) (node (lf 16846250187) (lf 1098976173398556722) (lf 16846250187) (lf 16846250187)) (lf 3244397)) (node (node (lf 84628054252196339615170568) (lf 122606686879756) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 50033081278475) (lf 81370839941132) (lf 50033081278475) (lf 50033081278475)) (node (lf 2023655) (lf 1098987168515063878) (lf 2023655) (lf 2023655)) (lf 9298059812248247402512)) (node (node (lf 1368103) (lf 1004411580500721714) (lf 1368103) (lf 1368103)) (node (lf 51133264076883) (lf 134148204101644) (lf 51133264076883) (lf 51133264076883)) (lf 2105473) (lf 16912449560))) (node (node (node (lf 1613957) (lf 918839889314185270) (lf 1613957) (lf 1613957)) (node (lf 35737953542169) (lf 1099000918718709842) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827031) (lf 990883184466690086) (lf 1827031) (lf 1827031)) (lf 3293511)) (node (node (lf 14161191059) (lf 981897974504915022) (lf 14161191059) (lf 14161191059)) (node (lf 47834057990151) (lf 882806686598234120) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175194287) (lf 9002893914660080746552) (lf 16175194287) (lf 16175194287)) (lf 3219847)) (node (node (lf 1286173) (lf 134148203995148) (lf 1286173) (lf 1286173)) (node (lf 8634058124478226456770) (lf 7248101388) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 140753999134904) (lf 990907373722501202) (lf 140753999134904) (lf 140753999134904)) (lf 138548129792016)) (node (node (lf 1433647) (lf 1004423675531460664) (lf 1433647) (lf 1433647)) (node (lf 64327672045637) (lf 7231925398996240449556) (lf 64327672045637) (lf 64327672045637)) (lf 3293443) (lf 7084387479601361141788))) (node (node (node (lf 4899151881) (lf 109963645616186) (lf 4899151881) (lf 4899151881)) (node (lf 137451705688218) (lf 134148204068959) (lf 137451705688218) (lf 137451705688218)) (node (lf 1876069) (lf 972885277557686314) (lf 1876069) (lf 1876069)) (lf 3293521)) (node (node (lf 83418980840616371656237074) (lf 138553095848026) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 8486466157489704943750) (lf 108857020432392) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7718199347) (lf 990893080071340088) (lf 7718199347) (lf 7718199347)) (lf 14362894422)) (node (node (lf 778263) (lf 1004423673115541524) (lf 778263) (lf 778263)) (node (lf 131405532717255) (lf 101162317971468) (lf 131405532717255) (lf 131405532717255)) (lf 2072701) (lf 900818886352863256)) (node (node (lf 102816619602099) (lf 122608700719172) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798002144061571222) (lf 9002839851673342902292) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3277077) (lf 113260167282716))) (node (node (node (lf 1140973579) (lf 1135012667535818816) (lf 1140973579) (lf 1140973579)) (node (lf 516151) (lf 6979420168) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 134148204068906) (lf 16040911047) (lf 16040911047)) (lf 3539291)) (node (node (lf 5838921751) (lf 108858027065352) (lf 5838921751) (lf 5838921751)) (node (lf 48933166948361) (lf 118754235842568) (lf 48933166948361) (lf 48933166948361)) (node (lf 13724936101522781667380) (lf 945863681135755332) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 9297861653864642740240)) (node (node (lf 8191210140627507527822) (lf 1004423674323501094) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033618231379) (lf 115454224498700) (lf 50033618231379) (lf 50033618231379)) (lf 974943) (lf 12885426200)) (node (node (lf 7852171285) (lf 122609103142986) (lf 7852171285) (lf 7852171285)) (node (lf 121510733373595) (lf 8117513229723985657876) (lf 121510733373595) (lf 121510733373595)) (lf 3326251) (lf 11677630510)))) (node (node (node (node (lf 1204359) (lf 13691682868) (lf 1204359) (lf 1204359)) (node (lf 100617327796375) (lf 14966161488) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766813) (lf 828753596270444582) (lf 139103053766813) (lf 139103053766813)) (lf 3522881)) (node (node (lf 10035389081661512728584) (lf 1671252) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11953868501719538221060) (lf 5369053192) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1639371844329750628) (lf 990889781536456754) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3285391)) (node (node (lf 6107127827) (lf 122608834625548) (lf 6107127827) (lf 6107127827)) (node (lf 12175328513094792527882) (lf 882796790993436684) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577880247) (lf 972888577434910794) (lf 16577880247) (lf 16577880247)) (lf 1080976070419546128)) (node (node (lf 100067236438150) (lf 972875382422962226) (lf 100067236438150) (lf 100067236438150)) (node (lf 51132995625029) (lf 7748380189865518874644) (lf 51132995625029) (lf 51132995625029)) (lf 2105597) (lf 9297942725255005323292))) (node (node (node (lf 4765048839) (lf 13691699254) (lf 4765048839) (lf 4765048839)) (node (lf 12416639157) (lf 122610042863704) (lf 12416639157) (lf 12416639157)) (node (lf 942181) (lf 1098976173398310954) (lf 942181) (lf 942181)) (lf 3195211)) (node (node (lf 14161240211) (lf 119860592590926) (lf 14161240211) (lf 14161240211)) (node (lf 118211393167559) (lf 990893079265738760) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911023) (lf 7969903268128231079992) (lf 16040911023) (lf 16040911023)) (lf 3441023)) (node (node (lf 6241361933) (lf 1004400583371014164) (lf 6241361933) (lf 6241361933)) (node (lf 121509793849541) (lf 909824986230177804) (lf 121509793849541) (lf 121509793849541)) (node (lf 8389615707) (lf 990910672525819992) (lf 8389615707) (lf 8389615707)) (lf 837755296490422296)) (node (node (lf 1071961176664227982) (lf 1004411581708681284) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 7748434233061047418900) (lf 1761367) (lf 1761367)) (lf 3178765) (lf 102265050841116))) (node (node (node (lf 2885787659) (lf 113262180548666) (lf 2885787659) (lf 2885787659)) (node (lf 3959857181) (lf 134155384815724) (lf 3959857181) (lf 3959857181)) (node (lf 7852630117) (lf 1098986069003108394) (lf 7852630117) (lf 7852630117)) (lf 3277139)) (node (node (lf 99516339626131) (lf 122608700391487) (lf 99516339626131) (lf 99516339626131)) (node (lf 57729259987013) (lf 111056043720712) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443662515) (lf 1098979471933669432) (lf 16443662515) (lf 16443662515)) (lf 112159849906192)) (node (node (lf 1319055) (lf 122605479493652) (lf 1319055) (lf 1319055)) (node (lf 999912930287337614) (lf 972885277557686284) (lf 999912930287337614) (lf 999912930287337614)) (lf 8389566573) (lf 864791188308672536)) (node (node (lf 133603213615283) (lf 108858027147334) (lf 133603213615283) (lf 133603213615283)) (node (lf 48934106603545) (lf 8117450179329202356244) (lf 48934106603545) (lf 48934106603545)) (lf 3424537) (lf 1134992876326518812))) (node (node (node (lf 5301723143) (lf 138551351017536) (lf 5301723143) (lf 5301723143)) (node (lf 1564855) (lf 81366679191560) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 882803388868755506) (lf 15503777959) (lf 15503777959)) (lf 3318163)) (node (node (lf 14429642887) (lf 14965932040) (lf 14429642887) (lf 14429642887)) (node (lf 57729796874249) (lf 120953527566344) (lf 57729796874249) (lf 57729796874249)) (node (lf 16980549875) (lf 990899677141106756) (lf 16980549875) (lf 16980549875)) (lf 98965710602256)) (node (node (lf 2214797329) (lf 122608700391466) (lf 2214797329) (lf 2214797329)) (node (lf 102157552558725185994768402) (lf 7248412684) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2105583) (lf 13422362648)) (node (node (lf 16443154611) (lf 1004423676739420234) (lf 16443154611) (lf 16443154611)) (node (lf 8191345281055680184474) (lf 8117540251321749930004) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3506479) (lf 100067638165556))))) (node (node (node (node (node (lf 286725) (lf 102266661453876) (lf 286725) (lf 286725)) (node (lf 16443154581) (lf 1098989367538212938) (lf 16443154581) (lf 16443154581)) (node (lf 68725718605909) (lf 9003001981259928535060) (lf 68725718605909) (lf 68725718605909)) (lf 3359031)) (node (node (lf 13892722831) (lf 963880277192114248) (lf 13892722831) (lf 13892722831)) (node (lf 1153027620231119008) (lf 945837291111350280) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282160193960349040712) (lf 891810590002561074) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3260771)) (node (node (lf 48930482233365) (lf 14966128648) (lf 48930482233365) (lf 48930482233365)) (node (lf 118760746303684) (lf 81366679191564) (lf 118760746303684) (lf 118760746303684)) (node (lf 16443547829) (lf 1098986069003436100) (lf 16443547829) (lf 16443547829)) (lf 9297996761853464100880)) (node (node (lf 105563922071696) (lf 122609640030250) (lf 105563922071696) (lf 105563922071696)) (node (lf 133605092909203) (lf 118754235842572) (lf 133605092909203) (lf 133605092909203)) (lf 2056415) (lf 13825064984))) (node (node (node (lf 1409359877) (lf 1135006070466052148) (lf 1409359877) (lf 1409359877)) (node (lf 1515577) (lf 990907373118521426) (lf 1515577) (lf 1515577)) (node (lf 1135028616763637916) (lf 7748515307749944885286) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3260741)) (node (node (lf 1812111379) (lf 1080981572004216918) (lf 1812111379) (lf 1812111379)) (node (lf 112713432342661) (lf 882803388063301640) (lf 112713432342661) (lf 112713432342661)) (node (lf 7584211023) (lf 7305793459875714990136) (lf 7584211023) (lf 7584211023)) (lf 3228021)) (node (node (lf 12550643867) (lf 118753631862796) (lf 12550643867) (lf 12550643867)) (node (lf 113813212455051) (lf 107756703268876) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577896633) (lf 118754504278096) (lf 16577896633) (lf 16577896633)) (lf 8855364976076177129488)) (node (node (lf 7046897703) (lf 1099000916571226162) (lf 7046897703) (lf 7046897703)) (node (lf 64327135158293) (lf 828743699055067156) (lf 64327135158293) (lf 64327135158293)) (lf 3162371) (lf 810733700471226396))) (node (node (node (lf 13356032135) (lf 119858981978166) (lf 13356032135) (lf 13356032135)) (node (lf 3959840811) (lf 122610311299164) (lf 3959840811) (lf 3959840811)) (node (lf 1892581) (lf 101162049536042) (lf 1892581) (lf 1892581)) (lf 3359055)) (node (node (lf 29139004497941) (lf 16107044948) (lf 29139004497941) (lf 29139004497941)) (node (lf 127008023109831) (lf 909834881834975240) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129722695761) (lf 101162318168120) (lf 62129722695761) (lf 62129722695761)) (lf 12080144436)) (node (node (lf 990879889489084564) (lf 1004413777510744084) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14765629636) (lf 97863783038988) (lf 14765629636) (lf 14765629636)) (node (lf 16980599003) (lf 134148204101736) (lf 16980599003) (lf 16980599003)) (lf 10469212184)) (node (node (lf 1974465) (lf 972885278027612228) (lf 1974465) (lf 1974465)) (node (lf 119311441748167) (lf 9002812830075578630164) (lf 119311441748167) (lf 119311441748167)) (lf 3375377) (lf 105563585773596))) (node (node (node (lf 111061010333835) (lf 109964048269376) (lf 111061010333835) (lf 111061010333835)) (node (lf 8389140509) (lf 107756703023112) (lf 8389140509) (lf 8389140509)) (node (lf 1876165) (lf 120952453726250) (lf 1876165) (lf 1876165)) (lf 3227993)) (node (node (lf 98966046916740) (lf 81370235961352) (lf 98966046916740) (lf 98966046916740)) (node (lf 57730333745223) (lf 118753162035208) (lf 57730333745223) (lf 57730333745223)) (node (lf 16309182643) (lf 909834884116725828) (lf 16309182643) (lf 16309182643)) (lf 6641530507245635469328)) (node (node (lf 1564827) (lf 1004403883113906214) (lf 1564827) (lf 1564827)) (node (lf 44535523123217) (lf 990900775847247884) (lf 44535523123217) (lf 44535523123217)) (lf 1153060609606975708) (lf 864793387331960856)) (node (node (lf 1482805) (lf 108858631249990) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 909808493958610964) (lf 1794139) (lf 1794139)) (lf 3490079) (lf 9298239962830412316700)))) (node (node (node (node (lf 548875) (lf 864790090139303988) (lf 548875) (lf 548875)) (node (lf 93696104730989123407855638) (lf 118753631862864) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567320846287716436) (lf 828753594659717158) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3244349)) (node (node (lf 13892706439) (lf 119860189937736) (lf 13892706439) (lf 13892706439)) (node (lf 680003) (lf 81371108376584) (lf 680003) (lf 680003)) (node (lf 7315742763) (lf 990889780731052082) (lf 7315742763) (lf 7315742763)) (lf 3309929)) (node (node (lf 84626873552489231146975240) (lf 134155384815624) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 14497161412) (lf 81369229328396) (lf 14497161412) (lf 14497161412)) (node (lf 7986798647) (lf 972886378143219782) (lf 7986798647) (lf 7986798647)) (lf 900799095949033488)) (node (node (lf 1482885) (lf 14966161450) (lf 1482885) (lf 1482885)) (node (lf 1089988771729391762) (lf 1098999263142838284) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1958111) (lf 14630469656))) (node (node (node (lf 4630683653) (lf 138550545711156) (lf 4630683653) (lf 4630683653)) (node (lf 35737953558553) (lf 115455969452114) (lf 35737953558553) (lf 35737953558553)) (node (lf 778327) (lf 91266445082662) (lf 778327) (lf 778327)) (lf 3211591)) (node (node (lf 10134659219) (lf 16913105020) (lf 10134659219) (lf 10134659219)) (node (lf 1026932878448541828) (lf 97863514603528) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175194347) (lf 8117450199120411656248) (lf 16175194347) (lf 16175194347)) (lf 3252619)) (node (node (lf 12550627467) (lf 14966128652) (lf 12550627467) (lf 12550627467)) (node (lf 129207314800843) (lf 118753161723916) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443449529) (lf 134148204068944) (lf 16443449529) (lf 16443449529)) (lf 119856431841296)) (node (node (lf 1333122668064718856) (lf 1004411580903374904) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 64327403610181) (lf 81371108556820) (lf 64327403610181) (lf 64327403610181)) (lf 3227907) (lf 7600878299267658596380))) (node (node (node (lf 1677860873) (lf 7896071256936496496698) (lf 1677860873) (lf 1677860873)) (node (lf 104466155454618) (lf 1099000919389798492) (lf 104466155454618) (lf 104466155454618)) (node (lf 1990887) (lf 909834881834975274) (lf 1990887) (lf 1990887)) (lf 3211601)) (node (node (lf 46732801187861) (lf 131955757547606) (lf 46732801187861) (lf 46732801187861)) (node (lf 7896134315035445444742) (lf 107759119400968) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7986913395) (lf 8117540271112959230008) (lf 7986913395) (lf 7986913395)) (lf 13826023502)) (node (node (lf 270359) (lf 1004418175557320724) (lf 270359) (lf 270359)) (node (lf 100949364644900102929465358) (lf 972878680487821324) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16846250203) (lf 819754091852234776)) (node (node (lf 92484965266054652776169490) (lf 122608700686404) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 135804116164807) (lf 8117396136133673811988) (lf 135804116164807) (lf 135804116164807)) (lf 3178773) (lf 9298059818845317169180))) (node (node (node (lf 1206980094371930122) (lf 1135019269169315904) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1423205656265392156) (lf 115454223941640) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 7047274567) (lf 120953259130922) (lf 7047274567) (lf 7047274567)) (lf 3440987)) (node (node (lf 3691192343) (lf 122607894986760) (lf 3691192343) (lf 3691192343)) (node (lf 57729796874309) (lf 990907372917112840) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727329169461) (lf 1098986069003206724) (lf 68727329169461) (lf 68727329169461)) (lf 7895909104260166680592)) (node (node (lf 1826967) (lf 122606687223846) (lf 1826967) (lf 1826967)) (node (lf 1513254010252492816) (lf 111057654333452) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 140754468896988) (lf 900825483422728216)) (node (node (lf 64324987412501) (lf 1098987168514957382) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733439179) (lf 81370840432660) (lf 121510733439179) (lf 121510733439179)) (lf 3244331) (lf 105564793733166)))) (node (node (node (node (lf 1138821) (lf 109963242962996) (lf 1138821) (lf 1138821)) (node (lf 135802102669491) (lf 6980100176) (lf 135802102669491) (lf 135802102669491)) (node (lf 1567320846287667228) (lf 7748434242956652068902) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 3375425)) (node (node (lf 18143082815497) (lf 13826097230) (lf 18143082815497) (lf 18143082815497)) (node (lf 1728707) (lf 97859890659336) (lf 1728707) (lf 1728707)) (node (lf 137454927306954) (lf 945853785531105330) (lf 137454927306954) (lf 137454927306954)) (lf 3260781)) (node (node (lf 84628054252200188107210760) (lf 14965620748) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 58829979607051) (lf 81371108376588) (lf 58829979607051) (lf 58829979607051)) (node (lf 2023639) (lf 972888576092667978) (lf 2023639) (lf 2023639)) (lf 963882480107700240)) (node (node (lf 3691372583) (lf 97862910869554) (lf 3691372583) (lf 3691372583)) (node (lf 48933972369477) (lf 6567788569145960087572) (lf 48933972369477) (lf 48933972369477)) (lf 8658067569) (lf 6641611578635998052380))) (node (node (node (lf 1105927) (lf 105565330604086) (lf 1105927) (lf 1105927)) (node (lf 3825639449) (lf 990910671653404760) (lf 3825639449) (lf 3825639449)) (node (lf 1827023) (lf 1098969576329019430) (lf 1827023) (lf 1827023)) (lf 3342663)) (node (node (lf 12013723795) (lf 13825114190) (lf 12013723795) (lf 12013723795)) (node (lf 98531217821735768226848834) (lf 909828284765110280) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943823) (lf 891813886658396216) (lf 16040943823) (lf 16040943823)) (lf 3416479)) (node (node (lf 1946329101) (lf 134155384815628) (lf 1946329101) (lf 1946329101)) (node (lf 8043708269824413548682) (lf 134148203560972) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135256306548920) (lf 9003002015344788996178) (lf 135256306548920) (lf 135256306548920)) (lf 783712100156669976)) (node (node (lf 11142328850567594819598) (lf 101162049855544) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995510293) (lf 7305712375291212873748) (lf 51132995510293) (lf 51132995510293)) (lf 3318163) (lf 7379535384781250838556))) (node (node (node (lf 79791760533807327459983364) (lf 9298059835337991585850) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4362559541) (lf 134155384815720) (lf 4362559541) (lf 4362559541)) (node (lf 7315726437) (lf 990899676335603754) (lf 7315726437) (lf 7315726437)) (lf 3342673)) (node (node (lf 83418980840614172431630340) (lf 138554572243056) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1646665) (lf 972886377069330440) (lf 1646665) (lf 1646665)) (node (lf 16577896691) (lf 990893080339775544) (lf 16577896691) (lf 16577896691)) (lf 14631329882)) (node (node (lf 86441664369572614215221262) (lf 81370840555540) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 113813078204559) (lf 891820483057057804) (lf 113813078204559) (lf 113813078204559)) (lf 68727732084829) (lf 112162266054680)) (node (node (lf 100617462112403) (lf 1098986069003329604) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798002144061472918) (lf 7453367392674450538516) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293461) (lf 9298086840443081441308))) (node (node (node (lf 3154255887) (lf 117660629778496) (lf 3154255887) (lf 3154255887)) (node (lf 516143) (lf 7247855624) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 134148204101674) (lf 16040911015) (lf 16040911015)) (lf 3244381)) (node (node (lf 12282159251) (lf 122608834625544) (lf 12282159251) (lf 12282159251)) (node (lf 57729259970569) (lf 118754504278024) (lf 57729259970569) (lf 57729259970569)) (node (lf 13724904574675183108148) (lf 9002956971651933814852) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 95667175669776)) (node (node (lf 2214830105) (lf 122606687420454) (lf 2214830105) (lf 2214830105)) (node (lf 63228026216531) (lf 118753162035212) (lf 63228026216531) (lf 63228026216531)) (lf 115457138689183988937637950) (lf 1135012667535654936)) (node (node (lf 12416622771) (lf 1004418179181199434) (lf 12416622771) (lf 12416622771)) (node (lf 138003542139035) (lf 945837292588253204) (lf 138003542139035) (lf 138003542139035)) (lf 3359023) (lf 138550143057966)))) (node (node (node (node (lf 1204363) (lf 1135019268364009524) (lf 1204363) (lf 1204363)) (node (lf 9076653869361651925158) (lf 134148203995216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053652125) (lf 7969822193439333613606) (lf 139103053652125) (lf 139103053652125)) (lf 3547567)) (node (node (lf 10035389081661512712200) (lf 131955086458964) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 11953940559313576148996) (lf 6979665928) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1639378441600868458) (lf 990889781804892210) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3482023)) (node (node (lf 6107127819) (lf 122609103093772) (lf 6107127819) (lf 6107127819)) (node (lf 12175328519691862294538) (lf 91264834125836) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577781975) (lf 111057923014730) (lf 16577781975) (lf 16577781975)) (lf 927820693713305616)) (node (node (lf 126456052433063) (lf 97863514972210) (lf 126456052433063) (lf 126456052433063)) (node (lf 64327672045651) (lf 7969741118750436147220) (lf 64327672045651) (lf 64327672045651)) (lf 17249050865) (lf 6862999529118679597084))) (node (node (node (lf 11208351879) (lf 927841584434233398) (lf 11208351879) (lf 11208351879)) (node (lf 12953526455) (lf 118754504335448) (lf 12953526455) (lf 12953526455)) (node (lf 876647) (lf 882806686598234154) (lf 876647) (lf 876647)) (lf 3244363)) (node (node (lf 14161436819) (lf 131955220676686) (lf 14161436819) (lf 14161436819)) (node (lf 127007486189767) (lf 101162049536008) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040714415) (lf 945857082321141816) (lf 16040714415) (lf 16040714415)) (lf 3506559)) (node (node (lf 121506572230805) (lf 828743701672427540) (lf 121506572230805) (lf 121506572230805)) (node (lf 120960038027460) (lf 97861903990796) (lf 120960038027460) (lf 120960038027460)) (node (lf 8389615675) (lf 118754504409176) (lf 8389615675) (lf 8389615675)) (lf 864776894657298456)) (node (node (lf 1581231) (lf 1004413780731969604) (lf 1581231) (lf 1581231)) (node (lf 48934106587207) (lf 7969795161945964691476) (lf 48934106587207) (lf 48934106587207)) (lf 3244301) (lf 9297996768450533867548))) (node (node (node (lf 5033271307) (lf 12482936890) (lf 5033271307) (lf 5033271307)) (node (lf 8389091381) (lf 81365202731016) (lf 8389091381) (lf 8389091381)) (node (lf 7315693637) (lf 972888576092618794) (lf 7315693637) (lf 7315693637)) (lf 3359063)) (node (node (lf 99516339626117) (lf 14966128703) (lf 99516339626117) (lf 99516339626117)) (node (lf 40136939708425) (lf 945866977925742600) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577880275) (lf 891820483728162884) (lf 16577880275) (lf 16577880275)) (lf 79170474541072)) (node (node (lf 1564833) (lf 1098959680724262932) (lf 1564833) (lf 1564833)) (node (lf 1071978770998050958) (lf 990899676335603724) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8389566557) (lf 112162400288792)) (node (node (lf 837769598330101906) (lf 1004418178912763974) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 48933972287513) (lf 882786897804951572) (lf 48933972287513) (lf 48933972287513)) (lf 3490073) (lf 117658213859356))) (node (node (node (lf 5301985295) (lf 112163608494152) (lf 5301985295) (lf 5301985295)) (node (lf 1564847) (lf 801722100888010760) (lf 1564847) (lf 1564847)) (node (lf 1108016365720617126) (lf 8117450195821876772914) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3514795)) (node (node (lf 14429905047) (lf 122609640030216) (lf 14429905047) (lf 14429905047)) (node (lf 57730333745161) (lf 1098999263142838280) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443662517) (lf 990899677409542212) (lf 16443662517) (lf 16443662517)) (lf 918834389205827600)) (node (node (lf 4362346521) (lf 122608834625578) (lf 4362346521) (lf 4362346521)) (node (lf 102158438020455122562727954) (lf 134148203872268) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 2105567) (lf 1135017065582231576)) (node (node (lf 134702322573461) (lf 111057654505546) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956933029675162) (lf 972858890352525332) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162419) (lf 7084387492795500675124))))))
set_option maxRecDepth 524288 in
private def p21163 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19f432a45c38cfa170a2fdc69f0bf5198e35886628cdb1adc33646878d761a1a2dcc6bb0b7119ae35d866a8cbf1aec32f46478d76191a303c6bb0c0d1a7634e86a88cf31a7433c46698d3a19a2308c69d0c2119de35786768ca31abc328463f8d5e18fa307c6af0c1d16fe35785be8c9f1ad432746818d661a022d3c6b30b4d196635986588aef1b042bb468b8d7e15da344c6bd0aed1a1e35c8576888b1a1c22246858d0a1112341c68308891a0634084448bd31a2c22245e78d1211120abc5e702ad17962f481568bc717940ab45b98bc6055a009c5b9002516d62da80128b6316c400945af8b5e004a2d5c5ab0025169e2d380129c2700cc31643ed885a0fb21e1c42f07850f0621783c0878b10bc1e2435388620d4a1a8c43106a10c6e146831a863f0a3418f4319851a0c621bfc28f06fd35261d88d489bf709ec6fd428784f20a1a6f9c2911be537a613d8de89be30a5c6f84dd1892237426d7c4e71b5d35ee1448d7a9aab10746aa41bd84fe06f21fdc43307f50aa614882a886770a5419d4337852a0cda19ac29506690d7621b835c86b710dc1ad4361886e0d8210fc27d043d088e13e8222844b09f4112438b852e0e2a708c27b04a1093e13d824e87270a5c1c9438d852e0e32169c29305a50f6621a83d887af10d41eb43d5886a0f52110c27d04410b5614982d485a30a4c16842cd85260b32167c293059d0ce614a833887230a5c1c843d1886a0f421e9c43507a5100e219840287ff10cc1ff43fd88660ff2200c43308010236149808c9bdf0a5c6f74dc788ca371a2eac4350ba935fe13e8d7e9c1f00cc6ae45dd8d621772706c02f0541382e06c8e0995fe0a822f5c6b10bd5381e30586658cfe1992304c6b10c11381609381429c0706740cf80151c03111c0c94dff89ee0a845d1c6290d552e665cc8ba2984f175c355408d808e11f416a4089811a022401042a185120a825cecdf909950e3e14b838e97332e645ce83bb184d2e661d383a3173137f61d38cf08a830eec1d38cf2824304842a0837507d937ee2a4825096432e7c09b8b209bf312c425784529a6f29d409b8a8c94bf34dc09d813d14bd34de545813714e534066038d01074a34da06bc289005e035c57f82a0871f139c1c74df7824a050a619c59f0ad130b621a851f05860f5a5d1cba318660e946164df592c228d41d289d8871f02fc1c7425384f6094a2fac6150be90abe19e82ae94f729ec09b8a609be700d41574df1816a0e426f7c433086a0e2a6f6c47b08ee164a0e8c18d03a137ae14b80b5071d37a62a482529bcf123c0c58d8e9b3b167c6ce42878b420a1a6f2c297071d378e03b81b684ab09ec12a4de184f6152412a44bd9bb6343a25cc4bd0972114a14ec2890539343e0c5805d036533866878cf905d63382687c2f705be343a6efc2f708b60a826eec48f031601746e181b31bb735ac2de4dd9806203826ebc5830af214e26b1c28d0922358c6e84dd5805a373a6e9c27b09b213741284dd1831601840d94dcf88be0a8a6e6c45f091e0a240c5805d005a06cc2f682a28c5319f43144dcb88ce372601a81928baf19f42eb4aff8c56176630a85d895df2bbc1dc83a115e52bbe57783a715fd154e226844f0aa5354e23e8d528b1316242c28583033608940b581bc9b8f081c6da4dc58512117c14f4dc380ba36526e0c45d0aba12826dfc5ff0b9d36f66d3859d0b2536ee1498437086a0b526dcc10b0766035a2ffc6b30bfd36de1008db58062064a6d9c087014136c66d88ced08c234c26d8c45d08be33ba6d7c0bf0725083e13a820e9b5b00a414f4dab8526010404882d49b530e1445a45f78d7617da0afc15f02e202826d3c5450a86114a6d2c4930981368e13c82869b43151c20e856a9b3f12a40cb81b686bf10dc048835e9b3b12bc2c94d9b886609ec2a88592829b139c05f81e28297052c0ac814c9b1f11146c784a0906b07bc1dd80a901b116ee11c8231106914ee35a85ba884f04d41f38555084d14de29d857b0a6d36662cf85669b2f156c2504d95804a02640364d938b5218826c8c4451b1f1a4435986809b1b156c1dc84f89b17131c6c4c48d0939361e247849c9b0b157421d4d83853e12846c0c6250d2b1abc34a4d7d8aba13e22f6cd7d0bd916ce2d986a909f135fe29180ff044118ee31d8d7d8d6618826bdc461005e0eec1514d79874e02ac06c45d58a4603fc1ea44a38d3a175224fc63b0d6616f2075c13900e50396075801901c910ee251843b093d35de6b980e09aeb12342504d73816202bc0ba456f8bfe1acc351435f897e0d7a1b1c437097e0d8a155c291055515b62b685790add359e00480031acd35c621b835e8c6b19f431a4d6f8d6618ea316c291055d16a62d4862c9adb0a4423382ae9abb0a446ae4d6b8d6617b26b2c62f0c791a362478d648cbb16cc32e40018012000423782b88b5b16b434646038b66180a6b4c02500522d62317c5ad0c5d359e246831c855b0a441564d658d2212826b1c31d1ac316dc2f94d5f894218ec35986909abb118c1574643816603a22dbc5b70c85180630085ef8d5e17ba6adc0b501d1356607c80fd0041355e07d80f7004135562a3812907fd354e02381a29aa3056c0b181489a9f353c63c81ed1991353e0f981e9192935360ae816502912b5e16e82f705e62b5a6a5c365112d35261cb83a917e9) (ReplayFast.packedGroup 6 0x1e4619e83368dc3026437645cf8aaa109203ecef902e60584219807d145a24bc50c80a1120e026437083750dbd01f649784331bde114421b8435071a007c19d8a01051a113c00e8dbb13d23bbc4ac84db14ae0e3c4d081ef031a028c77f807d0aaa109409a802b00be03442e785a70076241a3c5ceef14591e0e17a890680fb01f477f8ef90b0e15fc21984210f061e041ba8a2d1bde136c2b44337886610dc19b8335002e1124316407d9dfe163c2bf84370f1625643ca841f1432132c497807d026e1d1203ec17302c21e4c1b480a10dc501ee03d807d0b4d1e2e77c84331dde28b4784879106ea1e2a784ceff083e039428285870afe15a277fcf09148e10cc77f878e9e133c043ca4f07886a10cc7744f05886a10cc21b82cd059e113400d833a9e07309c27c4f018b0e15fc2b547738e8e1e3c20587948ed310cc78087730ed2096c3c84f018f2a3bfe20387889dfb13742854efb877e27a277cc4350f19034e57f80d29def0eec1d28a571dda28b277ac5bf0b5d3bce2bf858d0a653bc621a8433099a134449280b507253bbe21a84331dd537660598dd89ddb136c6f74eeb816a0e32774c2971b5d3b9e48e808d12293b962a8813304a91d9e13382610ecd3aa622f8ea885a7011c1694dbf9b7e074a6d6c1591b593a8e02f8ea29dc7074c3008e069dc3036425185c09dbf11747634edd9b223a1a76cc373080a3b6276dc1f5026e35e276cc3fb07d2226a76bc51707a101a62d184ca8097012c0344ed5813201ca005c00b00d13b4e02f806c9da3108409484289d9f04a42014ecd8a2e0f92764c05f1d913a0609a8e809d9711bc175803b05713b26246831c9acb11bc1758d649d8f07d46be81370d56175c6bc4ec58426068a761c21303c514262848568817b148c05e4ec1861e0b326afc05f091a357c18e4ebf825e093a75ec3ef1be13aee0e9832104c213e2006c00d03a53ae624784a09d6f1a7434b4eb583a63ace2ff860c9d63128c31382a29d573aac34c84a09d5f1a8c2794ead8d563aae3148d7a9d530a8c6c0849c9d4f123c25082611ba135f61d384d11af93a9624786ae9d470fa418f4d65807635926b3c30d055935961a582b880030d2c6b38d6500013a8634c85c31d1d160672f827f8be6170c73c415f8b221604265827f04f2057c0e54e9f8b5a121a74ec4db1bc918d631a85e68beb12442fa8dd09d37371c29a475b8ece08b43ad4e9985ee187a74bc3ef07153a562de80689d2700b414f8e411cf13a4600a801d01cd3a3e02e806c9d1b123c34046b39cfe309c3594e7f88b207bc73f4e8b8c5e16aa73fc4d31cfd3a2623782b69d0f131c24e4e8580c2124418f4e8380be3652740c05f00e139fe1d984f69cfb1a742794e7b8d2a126a404c259101139e602e80709cbf091c703c48f1a1d1eb67038e5e8f431e843cf825b0f5939de175846f04eb00ec13a4e75878e37aa739c0b501cd39c626984f69cdf00640c94e6d82ba05940a14e6b9cd6202c12d88009cd7097c132884a9cd3224444283690e250e1e1c383d889c313942704e6782c6100a712c07f1c4939960c181489cc7020404180209cc3172c1414e5f8a2203d410841d79aae00840eb82209cbb102c20488c8962704ec09e8b12817b03fc1ec40b9817a02e40ba4e37811e12cc71b4e5b824e095272cc1290652100272bc4bf01220d8272ac461053e2e8c2784d97824a022c6cb420f81ea083a729c1271bd1394602881169c9f03fc1eb420f8a22083a726c32b02621002724c3231c91392e2f2864a8c8f191c04e4e498af215f42008e4782ca35c2722c1650801390e0368e418b8a18aa71fcd4d014138f62cc86a1050538ee2ee8619050536762a38d9c9c7335cc0734e3785820d8271ac2bd060938ce1ba83ea9c6305f4027809c8247048c09280209c5f136c6f544c9890a014c2644e2d824e3782715c4a11c53171434d4e278296371c2b64e25895a0d3a270c4e10b25388e01680709c43162c0de4e1f88c60ab270ec0c3021d0f1634486630789386e028809c9c3304a46ce4e178bba172270ac5f70b8d1a8635081169bc7355c1114ddf8aa2100a6e7c51101ea0f126dcc0f1022d0b4e23e82d29b5b05940504d9d864610026cbc32700cd3636191835e8c370af41ae45cb8b96186a6c1c5a70c411a862ef861a87db0dd41f646478c8e171a264c09d0d4213226b1c65d0c4d20d631485e68beb17d42f446c1868e0d0c191842482af055c34546a18b9a1a8235fc4611bfd111634e84448d7b12cc26546bb857a0f5a35cc07901391ade05f84e703c91ad61448d828d67009c6dc40eb805603aa358c45d1b191abe22e8d96824310b409046a98052377a34fc5451b3919fe0308d62855f0a54157467d84ee378a128c27f04a119ce1448dce8c3f0a246d64321805e20d20e7c18d039d0a0e13882828367062c0d941b1831606c215dc28d06410ade14582b684eb0a2c15d421184ea08420dbc277036d0c76146831c83a706340e9429f85120a7a14dc28905350a8e14482a285730a2c15c437b851e0dea1c0c28f07010df6147837c869f10c41a743eb885a0faa2f2c61f0bc9187630f861c8bc3187c2f045cd8c3e17320abc67f02ad192633f86488c2b19fc33945cb8cfe172a2efc67f0bbd004e30a80128c27185430945c58c2a17122dac67d0b6919ee33e867a8cab)) (q (ReplayFast.packedGroup 6 0x244be45b7851e371c504898109a200262ae8de6800f00042ab8eef00f6163c0b9857f086a058421984cb0142001c00489f713ea131c04c831f8e561cc41ba872c8013115c2c3857f0866017c2468009063e128434c85c300e204d42128dcb040e15a218fc4670866155421281350aba2884103850b09ba26142c089988013017c22b8d8b1c523652003c457086a23e447f88fd00be12342638d8b0d2235bc18f88c706ea233a000c02511f200940168557091a0024003807b08ae3bbc00083c5138a371c4ec84d10aba363a000c02300f615fc2c684671b6e0ab447e800111ee0c0c29c45578aae16dc0168dcb13a916de48585b7140a155c02f828d0bce188431585c50062192c78480e88c97028c05985a7031a26922f3c5570062371c0c98dcb08aa11b44ea45578402155a2dbc435086e00ec01c855993da02344bc4557840e12ae2bf858d0a690006171800088e70a7c17b82ef11f911b62bf84350b1a0a7c29982d707c90fa6720829e806f251c01b807b08e6252c1a582e312ba115c2638ec91d3e18f2189c2f711d100de03d8437086a11b2008c07b086a10dc01b801112aa251c18983e908db25140468939035223a21f4c96112aa25041da8459005a0a8c3108d6f00be0fa418d834b12950fa61da8459005a0a8c313869d086a10cc1f4894f052e36bc236893c88e710d421b847108de24e4046894488db134c239431380f615fc2c685330626253c1f4817302c210cc4a5846d11d2028417e855688db252c0b98161086610dc181894511d2028478543138522017c1468435086636bc49e8def071a063422780a3003a36ec4748945129600941a5803b0b5618bc7654011806e05cc0b0843706260044777846d1de6179c18180a1095600dc189801108da3bcc2f38559073e16da2f3c43507c916de510817302c20c0c4f880a1121e0d2c04c87208ab300dc18986ef08d9155e04c871088db3bbc4fb8a09073e27d40b981610da10de621a843708e211bc4b6808d13b50046189803706f2004403d8eef08da27dc51a805f11fe3bbc2ab80991419155e1da802d08b60a8c31585c5027a01aa236c313006e0de43788010869f392c1a74011802226fa1e2c435086e11c423780f392d202344de401193b23bbc4e2807b07b611641cf83e909a20a3446e842b0c960dec1bf801101e61b2c75186410b6e1a742f384f108d611b423785570ab20f12365c48d13a9192e32c86a308e7157c2784379806e3bca1a9c435086e25cc04689e0868310d421b897b011a27c2189c3451dde28a403d858f0afe10d42198a4b142a132c26388ab114e0dd444f42b5886a10dc238846f12ea02344f2403780f611cc325871f0e46272c1a0802d00f6116c7768a2900be0a3421a8433086e1e0c44c889b112a1b2c151837706f20c4c31085a70d0200dc15a83528f073bb451484330f060dd44544783886a2292391c71f00be3bb42c383410e46116c0168783113a2834177829f0c5617140388433081222a23c1c39d1db11c8e7768433138a0fa4454471f9dda27dc4fe89bf0de30e741a0889c8ddf0fa478646d181421c8c47c464b868a383a255ca0d11fe277c04c834b0e4911ce776816102d225544a38145129e0fa409e84330fc10d4e2348dbb13c90c561238dd0820f137405981ff03c9032e73c8e410ce501ee0658dc700f501f6282842480f724bc03d8a3d01963bb4516816102d225640a1813707361f6203dc0cb00f6273c2318eed145a05cc21a8161086e0f94181807d120e28644f489590066041c52382af125e0284500809906961c8438f4107880a286406589071dda28b40b9843502c205a4219892f0292028404c813d0dde1bc41ba86ec80fb032c03e89070a5e04244dc407b819601ec77b89590062081c07380e5016604d44d0892f14a600b42c0898c80f7041c78c807a820f117c529407b80f61e0c15081070c410ace01e84730571041e06584350a5e26e47768a2d051e10cc21b88c5118622dc368837906ee041c4f4808d12ee06944834107886610dc15a82b30b4e1a0402c831509120cec500407b8f060a8431585c50c420a640658eed145a0a3c03e88df086a10ac2198437147a231446188b70da203c41bc8377077e01ec52b8959020e3b0422684690d020c4c2558a0106a60cec32580590bca24bc08d807094af16342bf85390c561714065820501ca04d478a4783886a0b5c3c183e514791e2e2688f031af1032e483892f0f16273c065817302c22864050872381321ca22d7c43508660e346f7801d089e36ea065c29114ae01f421a84330e46256406583a707660ee40628a2d147a291c6d78def071a0f944d0844b00320c0c529818d055e24bc50c89e9120e2804145803b00be0d2c2d7863f1d911c8e52b8173086a05847778a2d073e0e645238a3d07ca0c0c4978a19014227a448380990e420d2c3c88a008e4310d421984370e420dd4391478b94ae1e2c77d8f19805a24ba78bc1f509ed3c564c68e79125d3c4e059803101cd3bee52b8efb09a2118415186270d3a13c42ae8a529e2304d40724efb94ae118415186270d3a10d42198a2d052e36bc4d08efb09a611840f784f69e1f198c2f14f0d886623123c5c3bb07461e2c4ac45b38b66189a785c09906961c8a784c13500e13bee77789589d8310d421b8a3d1d823bea77fc4dd03c9) (q (ReplayFast.packedGroup 6 0x372c1018341074e179c6f78393889e1cb219bc2b501c2155c19b835305220e4c3c4810909e214bc1a08dcb090207d40fb84f70c960f14351435388ce00d46b34337856a03842ab80f305ee0cdc1a9830b08e7042c3bd43378aae0bdc07080270afe16342e783410a6a0cdc0f381f71bfe134c325433783ea37fc3618480856b038421a843708e60d0423282b5066e005401a82cf05ae16ba19bc0e108e60d0423282b50aae0cdc07982f70b5f173c2d746cb8406064a2e7c5cf0aad16be2ab835302160c3c3bd43378aae0ab4181835302161e2215ac5af0bce0ad41d28353066e03ca239c5af0bce155c07080270ab23b1c239468588ce0cde01a83368ab310d421b855881e710d421b80f28b9f14bc3884393815602a41c985e709ce192a15ac3b307360ad21c9c4350866028c05583930bcd120621a843309a2134c2f38daf0c950f162ff81d3048e25fa03ec47108de155c03e81e708d20f141ed868505fe03846e5810b090236ec185877a890315fc2c680150326119429944398426078c00e8ec4878b038423784710e3e0d0436583c505ee00a421c843f07760a843128695090212742e7404d809a169a325c435086e192a38fc46f08e20d4c297846f08e21c460d584f08d9701f42dbc1e71b9501f623784710aae0384013846f08e21c441a0846900fa0d4c36583c50e4625ac2db872d0bce1c7c34c85d71db611ca396cdcb086a10cc1c6801d0e5708f40d1471f8e221c7a391c435086e0c0c16647218276157c3c5471f88de11c41a0843f1b82173a388c46f08e201f41a9852f0b6d1bc61018dca8d9711bc23880e10d961bbe1dd83a5056b0ad41a046cb8b6e11bc238807d06a61b2c29783408d97038401784390882120c6ff407d8b1a0f6c2bf853308de11c403e82b59dda179a03ec2b500fa118c6e442b5840616da03ec3c505e61a1421c807d056a1b2c07046d19cf61892365c439088202ac01782a10c4218ac32c85d906fe036441185051cb901f621980e1015600bc150862b0bb2036409a807d10451a1623784710d961a141a046cb87660382342c46f08e23bb42f3839b000211ca325c995011a25922dbc47108de16dc27845e7886a10dc4b8808d13bd16de0d58557886a10dc47b808d11d513c621a8437135e02344b34473886a10dc773440b888e36da18fc2e705ba2722070c00112260c7c03d80e1123a11bc4998457126624dc2ae8ef11dde24941478de7122d0c7e2b3831e81c30c7c499807b01c210dc21a808d122a115c7778925051e00c4778840b08e61a8c278447388e20c4c48b440b87460e6448c892908ce0cde18182ac863f15fc2c68e9a8627062c22b8e8c81c3159c49b4009816607ec0f2844b03250006000807b066e038418f893b08ae1e444a0802d0626002414f431f81c224ec19b8955063e258475286990b86252c6e188e8863f01ec19b80e10b1e05cc2bf81611dda253c265894b11d202842638099063d041e20588c481c301ec19b80010aae038477785b7020e179c23989868bcf13446e384731321041e777858702d2271426884d513b2264c12a81068b6f3bbc22b85b712fa0f144e2818b091e0a3c76e89c28b6f16dc239c02d08ae11cc004c48f00ba00b400445b788ae179c777898705120e8c6ea86270d3a13c62ae84f081c3155c03d845701c2262c4be82891dde261c1ce8dd50c4e1a742f384d10b6d179e6e389908b6f156c27840e18aae01ec77785b701c2371c4ec40e180f6155c77785b70c96123c22b8289005a03842f384cd0d0a28d41ce84d51b9a269c12280b303f60792342c465040e3c04285464b80f611c42378dc70681179e0168289091e062c34286811b1e16fc3108e79081a3752070c18b006201ec2198437056a293c23282071e02142c26684510d0a0cec2df801f01c116de247818b08ae179c14485b7056a28a41d184d1106a37522f3c48f0316115c4e283c513960a3c2ad84d11b1d16de14483b51d4a36046ea456788ca36da2abcdc71dde01ec2c785870afe05a43c885670996372c0f381fb04aa16dc2ab818b091e179c4cd855d048e21922f3c457051e13446e0855d0d2e363c34e82b5073e13e22dbc991146a269c26a80ad0bcd155e4c3898b130a156c1cf84c711950cde03d895d066e1164365433780f600044ae8eef1462263c2ab85cf086610dc325833509120cdc4ea802d0b6e188415083a30d97371c52e45b7831616da325c00112ba192c01686ca8c9701ec000895d0aae192c14f86cb93aa0cf4525898f0b0e15fc0b48dc71b9629742b381fb04aa2694123855f10c9192e4ae8eef1462189c34e864b067a292c6e38dcb14ba079c268839f09ed192e4ae89d50c423bbc518828f131e062c2ab85cf086610dc6e38a5d09a20e8c34084890676007c32581e71bfd192e31585c5006203822e7c435086e11c423785588b6f0a3c6b586811a1e13542688245134a041c52e455785ae3c144f682e3143911b631585c51d1d038673c813501c10de609e8070863f10d4219831e806f0a8c008ce4100e1002621985ce800f0b5c2638486800300dc03d855708ae3bbc6e3800113ee0de42db4001802200dc2ab848d00be3bbc0038009000201ec22b843308da173e31586250b8a1a5403884a1026a173a004c07b08ae26fc1e289c5051a371c4ec84d10011179e1238ee28013) (ReplayFast.packedGroup 6 0x1f22374c07900ee1fca280c25b04ce1ba208cc5850a0204646fc4975817e0e424a7c1d5129e094a4b9c5850afa15a2278c4f10e1107660ec84e892e303740a149078b0a162c483496f84ba212a4b6c7c710a2098443e496b816a038a4b4c25b0f6d259e23a82d48107021c1ae4049810601224b2cae719d20bdc692496388ea0b324b0c1eb18f514062808c328f7f095c13182650f7d257602082d092b30b5418649558e8e033c3ac494f82c608824a5c2f714e1251e00f80e28983113c22884c0928b3acc136493d8442087c07d81a09277049c49cc1d504a50c4e25d8312925f0774129491597f20e5c5f0491387aa0f4407e82d092170a5c14983d0919f0f5c46783d0920f100c0b183d88f2f033406487969207331465b82dd195123fe00f801d012523f60ea8d7e91f331a417b8c50904b03fc11247db81ea0f0a3d5c8250fb61eaa412c0c7019220923edc0cd0fb523de2be858b048214d2475c23f0a69237e5368b7b05ee2d6246ec3750785233e07c83909197182410848b986120f8c04647fb99c21fea45acd73020122ae1b28870914f15842ae8cd8913f04cc09583908a1303fc111414f8746319208cc5850afa142208ac119029e045244ac043034520fe35b8224906b011c0d047fb95ea2b5c56647b197262c540f78b4480e702cc0f1406f80e6000c03747ad8306050a3cfc4d30152074a3c8c0a900f91e2e1d3878a8beb0a342fa46b588be1ad215ac3a105690de602e83788f0707d46be4773804a3b52255c4571d0d0e4e25583928ed300b4151476188be35d2399c4571b151cc613b8d9e870f146c1c3472d88363962393c4191b391c9620d8e188e470a246ea46a985121aa2390c0c301c11c7e2198d548e23116c74c46ef87de0ce2370c1831c7d1b36193808b06b91b2e2918e4e8bcf179c73446c382520ffa325c045059d179e2f3836706d622fa2f3c72506ca1cca2e7c493067516be23a82d08b1f01040ba45598e360d9c44b45578e360dac45644f190e20d9c43344738306020c0ba42eb89e2155c25582eb08e5155e278839315920b8c56744f18aae12ac27884728aaf0e4c56244f189560bf466f447388e633aa255c2f105ee0b7c685447385fa0b94671439387262ba416e8ad487270bbc16c8ad886ef13840f2411382fe044a1a8c29308fa369a19bc6770cb50c7e12b82590f510c4e25b845285cf01e41b484a706a1019603283f5067107462ce853282e7060c6d94147830a368a0a2c4671be501f626981d0800303cc0b0816900fa051c0b989290002030c19b82e7028a00042ac8a3885cf163c2bf84370f2227ec52084cb062628420b9c1471dda03cc2c7857f086e05cc1738925145200043c8833713ee28c42658a0d06270d2c26388b885cf03cc03e82e7077e0ac421a80e1066e0c34443417381e605cc1ca83bf086a230a0b9c4051dda05840b48925000204e40618337028a1f620a3c14701c105be05580a91335051e19b807d01e60c7c158830b111501f6189807d0b0e05840b480e11b8e0cdc0a388f3035626ac1018173028624644c98253026e07ac4be82470f3d051e6e380e10b0e05bc2bf816102d216346e586f103fa368c11082530a0a0e4c0a383770356240c3b4813b04621ec21bbc9b502761f6218bc4dd04aa0792189c0f3053213c2182c4650d9505ce0fc858702d21374109825503c101f607085af02e625a422d833701e60b7403e80d7062625ec182897302de16342978967044608a43b0407d88e625c403e84d512ca0c4c4bd8337060a25cc0b7858d062e14bc4b38223046207f43fd4317862625ec18289730a5e08dc4b3407d866e03cc0b9896905ba155c22d82a100fa1882189c33701e605cc4b482dd0aae116c15086270d3a11cc4b884d11e2d01f6079828b00fa258c189897882e711cc4b885af066e03cc475896f004e05cc4b6831708ae25e20b9c96f11d6030c0b9816102d21e444ba8145122a028409c86e0862f00ec145807d086a10cc21b834b0d9a22cc45a8ecb06ee18dc3178013062e1a0a239c337060a03cc0b784350b1a10cc21b829706e636bc112896f1dda37bc1c684ab08a2007c113833b12da0d2c459883f0a2203d43d683c2860b03cc173830501c20cdc23988ea8b5f10d421980ab015225c477489648aaf00bc0704305922a0c144b680f300020cdc2ab430581e60f6c15885af0f220c122d7c91500020cdc061897502c205a448a81450ab304e43ec4557886e25bc1a588b6866f0cdc2ab8559018610d421984ab0b9e0eec6fa85af12f5173e21a843312d227142d7c38d1bde006400e844f08961cac0c945598aae0cdc77689c50ab226cc0d588fe8ab33bb41d8852f1449155e19b80f3074a0e6c4e484f1856210d4240c30907c90cde19b8eed018605840b486f11b9614141c98147090226d40d58902890310cc1d0877311fe04244d9439382c20d060b484330286109219bc0f3066e0d041d38481145225d46f783930955120606185870afe05840b4843302860f162b484248683163c0b9857f02c210dc4878a4f0f2224dc0508a0914ba132c51080990696131c39343378afe16341dc83a112f628d46f7844f0e5a14d2079c0f308ae156215ac1f50e4103ce07082b5066e0d0437780f2868303844b585570afe1634219834109e2042477c85351dda179c1ba878e8683)))) (q (q (ReplayFast.packedGroup 6 0x22cc1c1889a997310bc4524cb7805a248c31d829e857710c4216806109220aea65ac431085a10bc46682bd1179329e22a82d705de0bf415488f098cb0bf44844c2f94760bec48242ab806a0aaa616c43106320db4327863c95b312cc0344a5b803a038a1f0c42f07c129561b78a27813224224aec35712b9278e21884c70d1f0db432786550d261a3c24e891b887e121a22ac46708a92446216841b111d24363488d748cd31a446e0445588aa274c075890d08622734263836d0c9e1a4c6c2445581d62434225845512362444334802f13c60ed449a829b0c4222cc32c837a93c7112c22a8a4912a6293449a864d0c9e28dc2d4862314660a6c4f183a31cea289a334c90d089611544af8669053e22ce31086230b52193c5198a4d149228bc4f583b5147e0f1c1c58431085e226419f83231165293621884c706d919a621783af0cd20a8244cc42f1131244648d80eb121a112c22a8431122200b449a895f053e188431185a91ade193c519892306da131c51789eb140628fc1f783c707152446075890d1222246a4f7c3c7118524d621783af0cd20a6a488c44b08aa10c449884c706da193432785a90c4628cc6bd829b075e0e8c4884923886210b44f7491b926a03aa488c9231222246c73a8926926b243422a8905149a29141da8935013224b2526c455121a00a44af8a2b0896290c6f889570776275a521c3ef13fe187c3108d6f140f0c6452849d7885a23123f9c42d0fe5257e1d182a11ac60dee216842f09a20dea49ac43106de2b6414d490d921a0bc41778904921b2734207c2fd11e10cde216842f09a20e7c207833706f5103e216855b073e103a32bc42d085e0e8c26886570ce51fce2ad840e8caf358c1bd40eb985e275c3f9895f086210b44868a430c9a195c6b785c5126a02640a280eb13de281a075c33d01d6293218cc431085a123418c4a4394aa30b4218836d098e296a519c431085e3a22334c6270cd20f82443c3c7110d27be02f831a86fb10b421780ab06f91fce52a87f3140e10c42168a5b091a0c646b786910e651fce61789d70fe620fe19e81448fe730bc4eb8033052210c42168a4d14b61fcc41f862d05ae112c52a84c706da19342d489ef1486319444d8df1072a28ca4f7c42f0606243473b89ee98cb29342188a43113a225c45683951c6e0cc451980b500411fce5268c2f13ae00cc1488431085e31941958329064622dc45d8d59194e290c1ca8a3307061fcc44282f914a91fce14882a50fe5329e52d8c2f13ae10c42178a55098e329c16b830306da24344f7864d0b5239da653c431110a30b6616890c98cb296c5268431085a22f452a84c711a612cc265859f0ac22352620c4d5070130be49a890d005a10c4616809906de193c3118dc514b530b617e8a548937107c2b640db8aba117424d407f80fe036a60ec36910412fe627e850306252fd613e85190b2511f62cd8a08808f011c23e4bcd8a2e14d237cc755009e1be223ec47d05a12f2602a80530db52b9e28f83d68ef313840f044df89c6137c2c9470d8ef2013c3864ad98ca2189256bc4d909ae164a565c4650a15297606e80df0111295e468825b10c1294e0cb867c949f14542898452948f0ac472b4a418b4a09040a34a2d830228b251ec51714730af435d816b06c1127e769849f1d9128c60c0804f145b398404e4a2982fa3942510c5470a86160c1f181d10a06233c1618da6943b0af472b4a19887638a40374a1189fa074233bc51707ad0e261c48402882b0ee46bd867708292836230832109a63c0a504c4a900ee1322502cd5107ad280623c85928893112419d41b79cd606da4fec467055912b67108224836f21a412b885681b712b471280db036d27ee67e83a119e5273e4e78d0492e305740b287ad12e2037c731483f80660aaa324c5850af2132a2fec0ff0d96175441a883e81b719242fe40d5800201ea002c0db000a03524f6c29313d925b611c822d0ec51c06380896c9303224c43382670f99240e481898119620b6465c478388ba1e0a4fbc02b1dbd27d60fd8dd88a13148c284483588fa20d21c3c0f9070d1cb62a7872c869f10c41a744c986d613224f8c41f1c4d27b623a845293d3360414d446d88da0a7a0d7c1af0bd6186219ac4930669279615e86ca93c3352c45649df881e19de33b862493b70e9c5ad49cf9a720e9460549cb8b8a1a6c21d49bd8b0a15f44de447788ee067a4e2c83704621dd24e1c0ef01e221124dfc1370b0126f62828568937312342478c40936b29d40d38a60878303c41e049b394ca0bdc5a549af97922f541d18bcc935702ac1d280d6934b11dc0d049a193420eec1d28ccc934332d41d38caa9337266c5418a8707462a424cdc99b07760e94579499b95a60e9c565499989a213e24cac88d07ba1df24c7c98f03560694617498f998a06a460e498d998a30740d48ab8930f32a455c82f7198925e65ef82f1151923e647c8a9b153e0bbc54e48f991f20bf44bc491388ae117c67c45af8b5e244c00e83908d7f00bc1dd86be92eb139c4ba4985891e0174715806c9303240c17782e3194d244e2c584751226258a4bfcbf507462f72455c867115621ea4bdc59b050525e61788c5892ef141429a470b82b605ac05047018e02096c13387bc8e03219412c87e48dd71c2c280c5010dd6098438047f3985a114a3e4c25d04be) (q (ReplayFast.packedGroup 6 0x22341c18899062623c41e782c70fe6114c1978d7102ca05c420085931102244439385a5130123c6189835b06c20cbc0b58ae708a52266041829b185d2236041829b147610bc44682fb05362412443c3231149194e32989c705e22402329c2fb05da23c2198c42f06620a6c22a80eb0ca6230a198c30701061b4c198858b0d1f16141aa8e6707a90cc6183888702d635c419880f901061b4c1648293053611540758a2b0ca60dec32e862711320a6c075868f139a118415080230041226619182a8910f020c366486382ca0d5c20146d387a60f440b5858b06c10c1e183808308aa03ac216842f119a231428b83d10f1e32d444783df14460e8c1d389c708222542366c51707a91a3e041829b14760bb44e6466787be2402276c3af13990c1e2168307111e020c14d878f118a0f7c51d4307885a020c22a88a9085a10c445e8cb5085e233414b86cd09da3564153830689db2b9c35d858b0a360d6c1b7c32508a5020e218842d085e0dbc27688cd117a1a3c1e3835b010612cc39788d306d6199a347c36f086210b427688bd085e2334369829b08aa03ac3288cb50ca728ac1d183a70ca519461ad835d0b1613be0b583d889db0dbc14d80eb110e1a3c276865106b60d742c28165080513b6443836f09de0d6c1b7888709de0a5c22a894709d913be34782d70da60a6c0758303139a241423083b514862912276c68f110e1b4c1b7829b01d610bc1f188d109de13b441488630606273447a83b51489218e259835f010623dc0e5468f910e0dbc22a842f10c6226414b89310d1e249c468468f910e0dbc431889912620a5c22a868f128f0ff420c892719711a3e44c86d305361154075842f078e229420c868e926310bc6b8835b02ca0f1c468872711492266431888706de115444c889b0526238c443836f10c60fec498889308322202498c36f0b0a100c767888710c60fec49a894706d6254c20c89310e69254e21487d110b226f412e881c928f0dbc44384b310c60fec46b8419115922661fd842f11a21064452486387ca0dbc44c8455110e226c14988e306de226449a85851d9e218c483c7cd04c22152431c88706de226449a85851d9e218c201836b1262241a431c4b310c609843f149078de60984382489988aa0dbc443829707ca0f1c1c1831306b50ff61ad835d0b0a39121fdc3fb07fa16147234887853611540758431085e22ec1f18887086210bc45d83e3110a0a6c44c83c705b210c421788bb0da61e1c1f1829b08aa0aa4156803308361f540648956913310c444c88c106de241c20d87d5126a098442e49358266377a483c431112d2266218829b08aa03ac44c8419112d22662178431113222ea369c42d118a10c445b845506de2424369835b0526238a369c4b30b0a11541b78909120e222c36988c706260dac1c18729080624c60ac8db2920f10c421688b7118a1b4c15e88e3120e249e1c18312921310bc46148f585ae0a6c0758651139a290c48248e386b635c41e382c702ca1fcc201489b920e0d6a3f9c54b0a9e114a1b7c7f306de0a6c0758a45113627341da889c91370dbc14d8a450fe61154075889d0c5a0ee401989568fe710bc21887f3064622ec3f9832306de0a6c22a80eb11330f8c443c4310d1e22da16cc9e705b227323f9c36f081e0a6c22a80eb085a0f8c462868f948a0ed41dc8653939a255c208c0330559103e216842f11990dbe216842f06de103c4668431085e1042328c2d7060624144e68a2b005211844af440f99720dbe207836f0ca20a6c19e89cc8ca3103c32883c7085a194c333c3e3111d194e16c82f111e91946207829b01d6194c4eb440f81d60a6c20783ef0ca2194e1d18a2a8ca303ac207889d07de10c420c8323116e23041d1855d145d103e0758431081e0cf420c832313a61574460464f802e251a207c0eb08aa0a6c1f7889d139a384c51583a712ad0dbe21688a886db0f1c1f786ef08a20e2a14dc0eb053611644f1836d01d60a6c1b7840e87c3070441a436d87c20db418184550c9b00d415643e187c20b8c17e88f487c303ac14d845913c50db6075829b098e1164218836d05f21a3a1b6c92706da2404075829b06de271c263845505fa0f84616865313f200d433c864d055e28da326c8a30fe50db6075829b06de271c2638455086200cc31682ad05ae30b41b689f90c9e0cf43498a370ab610ea1b7c45905de293432786231b8a187c01688e2853703ac22c889906de274c1778935147e0a6c1da83bb074629244ad8a2f0c9a0f1c4f58a330b52188414f802d1261193605a838d07de0d0a14dc45913a60bbc49a8a3f085e0a6c31085a90cb219341bd89eb13de28ba326c2e31465104619188ba87c310c432843ab8cf210421b7c93107c20eac51f80eb086210bc48482fd01320dbc32685a90cb239dc1bd89eb145e0c0c443465185fa226a1f0c93108aa0eac51f890905fa2264075843101320dbc32685a91ade28cc49189eb14060c0c19e82ad149200cc1dc895a87572264075843105f20f841d58a49067a24c450189230c7a193c52a43e185f210c41f086670ca20dbc51389309167254c1d98a3691470eac1dc8950913702641b74899828a329c0758459085a10bc4e98931005a24d465b895f053e28fc5018a2f0c4222642d48a4914660fbc4f583c71145226622c8935085a10141da829b1132) (ReplayFast.packedGroup 6 0xcc219fc5a302d90c1e154816d057603ac14b81710afa15e40418e4906461c942b28d710a16168c0b280870b4a0c1c44588c706d61ca2183c16d0af2020c18381ff04a61c02183c2a902da0aec075833f060e0b8a19fc7cd0fc60dac3794307855205b415d80eb019226044a882f912ad0b8e3be879306d61b8a15dc29702da15e4041842f1972392439285650fbe23442d2826710ed0a5e0b6840f02e215f4041842d0dae14ac2d18a3d11a6223c1eb836b11521cbc04382e306de35c20b8c2970106136c0b6857d0af610b421788cd02e20af444782a907aa1e3c15d842d0cce231215dc42d00a21c2c39742a982da14ac041429782da020c2bc857d09b60aa4191829719710aa61ad88631ae10a5e0b6808309b615f42bc857b02e20af44318d71064614ac04182a90ca622020b8c4ef06c105b6041816d079605c426c84db052e194415e89d710c635c4259888b0576231a14bc16d085a0f3c4624295818e208a0b8c3cb07f60a540b882970626238c197832308a6147c18382e2852f05b41fd82970646227214bc08308c60d0c44e4171879605b4041817108c60f5c71a888a82e30f2c1fd8295085605c214ac297052a0a4c44d4171862602d447887f308a60cbc6b88171067e164a1fdc16d13ad0f5e04184630ca50f3e191816d11390f2e0b68908875308fc0a34397857a1b4a1c0c4d909b61b0a115c133126a0e3c11543598fbe03243c6429b826608ae2a8825282db05b4217878d02da10b421788cd01060a6c3ef8359105203341c088d10e3e38bc46c822a870310bc0b6808306b220a414d87df085a233412f88610aa21c944524359885e0a6c3ef8505148221dc217842d119a3b9452b429b885e10b4466829b1052141446882611dca218214dc42f053621dc13c80c9026a079c072822b04d22342115c42f0daa10b4466842b0a8e2fe45fa8593108a149c115893e8537032409a842f0daa10b4466842b05020a6c468854717f2141441480e5046a236449f85270b250a6e13382611dca213a0b6c16d02d6021c14d842d0e5e0b24447836b0d7a234a164c51707c61aea14dc29b02da0b2428b8306867f160c1e78862860f021c0b8816b0856164c18382bd09960cc62ab8880860f0f641fc835a85930a6c191835b058e0a4c0b681650e4e05c4215808315ae05ac0ae85171b36164c2a7839705920f541f8833e85930c8c1e3852f07f6106c6d18700853705b40b581650106162c2c284bb096e0d641eb83d9052e136c1f1839705b22204392872708a61f34449850704d2205a0b6c16d07c60c1c0b6808306620f1c1e5829b1ae20c8c44082a90592273426589d3098e22b2164c42b05de28ac470839d0b260fcc522429b860e16140b68331078e0d54201812d026224d41fd8ecf096612dc164829305c6020c1c08419075200841a1839700660a6c27f82bb05fa1e4c3d588e68753241c449438197f210a2198c08306ba0c8c44082d90553118c154430786620c1c6b8838106b90e5e2318452870312dc041842d13da118c1a188a8860f05b41f1833105c605b4041842d060e0e041e382d9111d0e06198838102d90b8e25d82c706c10b6616c82ef05c626ea1c0c295010610b4297878f111e0e041b082c7060e22a419284530a0e20ac11b8385936e0bbc4d44381911e0a5425d835506260c1c05e85071206211c115882a866305b4041842d0856137419883e3111e13fc297882b1afe1e3c423822b11b626dc56b82e306aa26b2198c42d1ae20d7425982bd111e10b415d88d28537020c26d84dd099a0a6a15dc08309b61374266829b098e319214dc42d085e27fc4cf8a2b015a0e0432d863f140d05b6041842d085e0a6c0b68331099a137426d86d3057a0d54447878f07be27e4511899d015a0e0432d863f05762622198c58b1216020c232831282db0a6c041842d085635c41b0816d057a0b1c1838653111d0c1e14a846306de0aa214dc3071ae20d8419182bd06620a6a0b6cad709b605b214dc361058e35c41978295010610ac1c28453053605b626b816d07a90e1614a84db08a50cc6041846309960e1419889c7139a0be4263889086630cc4440438593a628fc1cb83a9145e0fbc52443078706020c18384db0b16242c189438388ca020a198c2ef05da28ea183c58b0d1e1b4a14dc7f30b2635c428d832f08a503ae2be857b147102d622782c711e1020e041829b01d602d42768385066210bc24f8307070a020c2178886860f0e14183808308aa10bc14b8383070a0cc4217849e8707230c1c188f0816b020c1c28331016a18b2443c6d3118518b6217830d093f0af446140b5914603ac22a8083060e0e1424f8331053602d451d83b312ad02d64438291006602d4316888d07fa0b0401087f31c992236019888c914703ac14d88f701060a6c51d4887864618b401988a311660fbc44383b3074e288a443c9510732253224fc291070a0cc4183808308aa10bc22782bf097623c4443835a870b10c414d8385120a27fc4968a510132009424f48f7873228aa1c2c431070a22da47ac12d00410e1647a84310d9e10bc45d8331060e020c14d845501d628ec1868399058a0b0c515838507060fbc2298333004200cc45188b291eb020c187833089db13b451d48998836225a446c41b12d50cc6218833111322212198c307010611542158331052e))) (q (ReplayFast.packedGroup 6 0x27646fa828f0156062c02e80f31b061aa249bc58702d209544a889371243079c232892092a307d4070494183d6038206ac07b03520352479c3a5144923a6479802f005223a2479c941004e23ca3b7c23704661dba4a7c9c905fe23ca277c02f09dd253601780d915fe0a724a4c099052d211e27c84431b811f6e0f78a0c8e7f1cfc3e74107820e101478041078fb6211c08388c8908f10cc2068847080e1f92423c433081a1f82083c7db0fb210cc08347db880a05840b481488ecf0da445b40f3807200ec079473f92d21f0239ec7670e7a096c39f472f8a221f6a11dc23b0e5e253c1108579108d251e2d2884706dd250e28384ff08a524fe05981ff01cd24e6269845d0aba123c27c86a31ad617fc006451b8a3603e41e9468d829a24d22c7cbfd1a922f722a8ce851ade1a32022c0450b1d04ce0998551127124c60478020822f054c08b492f89b6227c6f4492d906a0d7c023451b87a21b2c28d81e28c6b18d415c492b8a8e15a22bec58b0afa14d2493c0331ce524867378efe8cb711d45004087810e0a4a148c2910cb51fce14887f282630a4409841238522048a48ac29112e124361488a2092170a44527490985222972483c2911bc524161488bf882330a4408c431385220c4a481c2911cc5075e14881d689730a4425c4901852237e247dc2911b7923de1488da6916b0a446ab402185220082229c29108a51abe22186ae8e3f167c2654601916a0d0a0b3c1670c011b4e14086d28ab31564440447d830211f21f8c23d0e3d0e2627183f082a311840a8412d825a0e22041c083129123d604189c091e3020c47d48e78106285a471c0831425238604189b091b7020c49048d98106286a46ac08313e5234e0418a0a91a3020c50f48bf8106277245dc083141d022614880888beb062c2fa47c984ae1f2245ac34708360cea459c083130522a60418996825304a420d8e64914737446b5890c913700b473c4899830225ea090c2391461021e0438120911f05f4027810e8e5f160c2bd872f04a522361e382d2910f0a442d18b9c88ff1494295859285d30edc1d28cca85c3145423f40d3805e02ac06982a085b71fec17082e905da0b6c56a488584ca1f4a431c1a917310b861748ac505c22b22174c2e905f60bd466f485d8aba209e247881380521ad2206c409081a2352392c261102505ee0bd81790e111b26364826504c61f72364c82704ce1e9a148c2910e4a1b22429cdad0285209623082a085271444412429185220a4c184484f8b3a25da423c15b1b45211628c8222908305fc4bd480996b220245ba482586ea1f6a404c3a316fd1efe1cd8cf0872b0e545ed40ad89aa02b23dac04f013918060b4859283a7146410f40ad815a091c0e986011ba11b56093824e8da71b5436947ab88be187a3d0c5830ad10f661f28ecd07b11cbe0ac8da28e5b061414347279a6a0e94601472585260a44175436381220d8a38fc1d506dd1b5e271838a8dab099c24f46d3893e1efc40446cf8a8e0e421fcc59307f212da29cc59d07ca14e2361c5190d3f167429c468f87de1092336c6950875199e07c86cc8cc3136c1c8465b89fa140c22943fb8b4a0fea329c26910a519363268c01075e3032326c3b107763502323c465040e142a226c02d053d0b5616a844d067518b622181d28b9727a421d4565826e01ba2abc02f053d153e0da8834801b091c00681b28a3f12cc4b344ef9c120012276c523104913661f7897484ff09fc70344d7892a0fcc19c44b789be0e420a3c147039512ae26d83ef0721026e2e5809a893f1e843df87c90f6905461da8768813f06e40d0409b8136054404f42e780f2191c17344558a9a24ba215c447089e142a207c5a5028d0ea62d283a8813b065c03b84a90cfa385404e43fb847e146429c43f187e20e2a1f4c9a1135d0f5e4ba80bc822b04541e7c17f1c750f2e45a817486ff0bbc1bf43bf9c8201ba1c2c45f08b611846a34383805a37121bfc3e900dd0dbe28c8220867f00ac09b8070865f0cbc6008cfb074a34ca197c91507620e6c67a430782fe060437142e581c201ec50a8a4b131624ac09b848f005612ac16cce291cf10aee0c5805d0b4d0ab601a89fc8553189434a8d86852f390c30f4171877e39da0b6c4d106fd03ae0758bc707462ef2075c3bb074a326205ac407024101460288110810f19b4330408382e210bc218808711760f8c28b80eb0faa020c05a8a1109fe23041348820816b10c404388b702e210bc45d83e30a2e05b416180eb0faa0e0c367842d117a020c21584530f0e032405a88d912ae0a5c460869f117e131c4ad429784c23b9442e40b58faa03942828205118214e42d280b4826304c447a417182da021c0b88431110a194c023842f1176020c2978509070a1e1c118884082e30e0c326416d810e10c43c38087086205b444280eb0faa0e0c45b82d901920ab4019894305ca239a0b6c087061a10bc21883e3117503ae0438431085a22f444c8083010e10c421688bd085e22ec1c1816d01d605c41568033029505c636783810e5a114c28f82c307c628120b6c08708620d1c44b40eb8862021c44b40b584ce21c2043c2a9010e0f5c0b682bb01d60a5c05a8323110102d6154808707ae05b415d80eb0106118c1a18880810f0aa40b6857b0576242c075829702e215f405a8307067e114c1978d71010e) (q (ReplayFast.packedGroup 6 0x163c1d683948b1f35243df858e85c312e41704779868e0d0c1f98778937b099413187ce90cb214412f887c9033095c1328864836f39ac0db88188d1f180434749bb8e6a096c38248d790b2096c45741198232132a460c8d70e6a0da4460498187c61b2a4a9c7df07ba1d1a33bc3e30ced24ce2cc811485c30b840b84743819e03343a148858a3e132a3e1c93311391e963e1880d0f4a099c40f47c3910a21bc13487c2910b098c4424933914a0f743c249298b2e2322192c2bf064a114a0a1c163028504c60988402892f162c24b491d805e382a05bc0b7130111ce4948473077224ca170c19b05c11dc63b88757047220323aec0bb016e254c0f0449389260ce2114c237046608a43ae48158b3a14d23bdc77b102a031c3e54771846e08cc3b842e589820b92249c493123926de19e8d5c892b124c24a8916871b0fbc1c644bd891e12f24d9c9e11101261e4168c1d0df91dbe3b78987101526c62b18532935f0b544a049ad87ba20a24d4c5dd111d269e11b878893432de409b8bec933f08e41168764933b2e1409b8bfc883b10740a548ad8ac204f450c436586ca230244bc71b112e0da445645338b0615e4299468f8d1e0d1a425c2671095265e46387670e51251e189836088db00b4236414382b6050a270c2f109c1035622b80d4927307b449c40d3874a034a367c5430d9d12de01784b68fb70204050454d87761f6a065c02d01950026018800883bb15340ee454b847e251a096c54b02590a5e014829686ff116c1bf45fd8a4617f24c9c35f1069264609582548ebf3b9477445bb8b761d7a3f2c7e51307260c13282670f51262e4c48775046e20424c4c23304721d624c3c2390ea924ce1d0893319ed260e40882690f8d1f963f2887d04c620ba43ac87504d21f124c0c0bb02c11ef611c873d0f7907760ee8e1092f73b4c7148d888ebf1dc4116875e82df05bc3bb47bd847225ec3b6431f8f7a0c7c408825d10a10c7e18f8263100d1ef63e3831f0f79076e0ed824e8fff2044417825b100d1f26464885f04b621ca211c56d1256108a392c7250ffd194e3e4865292ff096442b49299a0224a46fe847292fb1e8c405826710310f1605c83c492f709643a444b5896a11da0d0c559034125de0778e3c92e320d4184496981ba037c010495f830602824adc70b1089255e7508d8686ff00b41bf4943895e12c44a1857c82eb067c0af81748803132c35e85ce858b306c0d48ab485870b0c16284009073058c03388b48247048c1bb47fb84aa04ac3fd8e108fe309f445a802102c202ec112416f846220e2071c16f01c51d2e3a587f092a709ec0b04107800225240834951975a31d41dc8c6e929f261c41dc83b05fa0bc4658483b956a0bbc55f479795a22c141d18af08e97065c41d47498e7a1d22290c7970e6e033c3a544978b06125c2904101803604024a5c3271ae110fe2d2843e84a715e4129494986120c3c1f18966909f146411e884e928305d40d1421b843605a228dc14d0a3524de48c8d4492670edc239492988e60eec680492590e61dd41ee887692430e941dd8b82923f2c3458c83a316211a3e214868f06851486290851d08a510063f981310801247624a81688a5b149c296816892330eec1dc8cfe8203007c08049178a5214c40b4490f9e060362485c90b0a6923ee5c3894b16b923ce4d98b528df71bec2c1884e91df152437dc5050ddb16742b446e78b0615e429a46df9aa60c2236dc0b300411b6636f86e70db6033c36c46e78192033437346df8dbe1bec06386ec897b12f474748ed816e0402475c6110b811a0e244868291d33a3c15d85bc91cb00ac770806e8ff70a3c0f141898312062c609436586ca235a3c8c81710420d944164779892a0cea390c56108751a866618561198d196e46083670e69164e246828d08ba13446c88d88865704c4195806681ef04ac01040c181ee03022c6c04f02fa08e435088988477075411d4587860622322bfc08903791566021803f02c11386014894889bf118470644c983de1e4225bc3bb06422bfc412447f803e039a239c47308fe2fec1da8bda88ff0e741cf8be288e725fc603443f8a3223aa21bc079094e1322022c1851c0900060008044886b000432d4433800211fa1fcc0010ef10f2e00083f8878b000425b437780020f2a1a0c0011c710c760008376862f000426f42e580022b5a16ac00117e90b3e0008d76853b0004239428f8002138205cc001017105d60008dec82e3000447d416f800235ca0b4c0010b2505860008174820f000402282d081e710fc18e40e1888613e206ac4c71b0d01ee0e48558800315fc06a858d0a6a01ec00081a901aa00040d388ee81ab0354390852f07890356390810711d2038403d857f0b1a14cc1018eed060a005400b801902c205a40b782cf01e6035421a8433086e0a744a6828f0c4204dc16a85a911ca2474494817112490b3e4c989d5123226fc4be428f81aa116c14e894d0c42189409b8d6b0d2a24cc48b8ea7123d05a62c38169062d058603d8435086e0b5c14782cf0ff5041e39085870afe1bc42b48161020e0d0417243c582c205a40a1810705ca161c2bf843307890a3e179894e81e70ec447940d59282254406a8eed1e0e269a06ac951128203cc4d380d511d903ce2c3816904aa25440f389371b960384015807b0e42248451a8991121e) (ReplayFast.packedGroup 6 0x107609a84891372123c54c82f7002201646e3841d13420ce22e5c45f05de131c2e5409b813622622bdc4af102914e602f87611c52388a265c4cb12c22f52111c47f1bed03ee07d86fb0e5a08a207dc59d0a3214d407d821d8ac6371c0a540fb8b3a146429a84fd0a063684361827d0df612c42b58169083e12e41898335044614e407d8e2d043a0dbc77f801d1349087610e81e30062050a07dc84501f62522111c3e307ae1db4111408b8116186a258c4b113420512258cdc709360512183c307050512be2bd87a085231c7c4b984af09620a42111c2230179112e73c8e291d71059e0b3875c8873112c223843887db131c177849c8237046c1f6490f89a602a448749b584720a0a4d6c53d1c651de63bc83431b4a05a24d4c785047221aa0d9c48f03651e7e0f7879e9343107c0a5499d8306052406e80df0f8123b644a8aab19220bdc63e4853962626721fcc59d12e60fe437646558306214a1b8c65506e1146e28d88ec920704dc5b148399ca620e23e0c9030e2d1a7e29b869f0a151ed61d68de90b1f163c3e082630f6926462a486ec87af0f5c6bf47f195c60e8c56f404980921fc24b7ccc712db2bac0d58d2c8823118c2084885995e0ba45e741a5910a2bec0d28c34843706ec10d494b870a252c682845d1a05252e22b84591a0d1f064b787c0926311747554895912a2abc1778aa6912b0bf41788c8090c70724431429788be0a5a2d9c4610b6521a65998b9312722d12431cdb31365105e09c84168e930c1c431817d0e1105de0bb874890c70c1c3ba486196fa04dc5f8485b8652114a365cc5b00ba2d8a28dc6cb0a351b2615e86c890ab1c2442d887a909b1ff46e78828903f07b40fa8b96903304dc53645419336218c2a043a1874232aa406c51903c50f566a883d4900721841ee876a81ef093c75f80f68f8b305455581a919211efe12d876a8e7f0b3402784ba802300442264635903221aa2c8c96d1389074e0cd81d2880f208c417840710550e561ed8394820f164408342c1851618d2010c02105821f1228fc13d02762c2a276c99b035615020d8c05d1cf2376c0d840ad988632ec65f80ad18f1077e39f89a080e702cc03987bf03bd078e28f822083c325d41c5839109da06e405c40bb83c6078405d8de08e0f207c406825b1005004601680108dd7299c53783a314f114060f1899103c10b3e01882ce816f02dc0ef44bb8dd6140438382590de902366d5808d03790afe2cd8283024218640a989a8824b0afc25d835a80cf049403346538ca6205a047c35f106a023a425c3131ae1202e00c88019d86113c76247d3826e2dea3e2c08b06c1194e416836b0df90086010808b12950bee17d865305de0bc458140b18162052a3dccbd917de0bdc542468d8d1a0782020c04101251cfe09d813d161d1c9642a87b88247037c09140b181ce02c40a4458f9002202c12c87a288e7203c426825d0f89023e1ae835b011e269217fc2ff177607d464a42ff83d607b45f942ed8b1e127c2718472849b11fc07388b50166089210bc89505da085c17982ff1591085e1768ceb05ea2ba20b3c215042e09340b381608da71cfc434884b048a098439f465395a60bf4682449f8e4a127c36986528e4b1b4c392849e8f731f4c12f87b890b70da443847878dc61e1c1b4879290ab09a412e885a8117022c49847b584ae1eda17dcd2f19de0bdc57642e584be215213cc279037e0b9217cc17d0f6904b609681de85db0bec17682f9159d1c6613e81b904321c5e0a0813f02c11c0e27689210ba911fe00b847e8dff1bfc3818719010e1c5a4cfc183132b2454050429780ba0a5a1bfc09906fd264e6758d23074634ba3dfc4e51cb509360b0824d0f7d25fe2a386d692fb04dc5c5457f8afe072a44fc3171bd521a64bf88688fff1ffc432c81910c9138e77289751c22093c271889e92cb152418f496381de16321fcc54907f1253e0278114924325d477286b6923f1f8c37983690fa91d763ae81e291f7395c6a9809091ef208c2cfc9ad0eb112762cf849c8a83273c2a08bf707462f7a453cb97034e2f0a442c1a703562a52201c7f308051dbe48f892113b62d922b4c8f70ad1053e628814f18d90aa647d82a914ea0bcc53342a985ea0bfc5b04001914e168c3bb884502b6368c07d81630a1209f4154888500020bac3b748a785521ddc0e382288553253c1544831914e33742af8cd68eb71d6c11c8231106120e614d84208eef250c034476d878e258a3a7ce7d0d2d0eb61d6897c8c97123c754406380c60ce22cfcd81053d0aa6261864b09f60b143a7845f0552113208cc59f0231147e0b58838899707b40fa8bb28003132c18480010a3d1d260bc86e28da3117c3688dc48e7b070c41a464b9582308c0d48cda88f3265444542cd8e7a1d243bb82590ed905be4cf816e8447011c28482cd0c9611e41114091897e024244ac965112a2bd41778acc912b0bf41788cf8812302440de44fb89f626d40d581a516451c6e027871a858b0b146584875802a296a3fcc45b08be336a3a7cc47153206a460744fb96a629940d48b1a89eb13ec21e84f488f7264c0464229845211ec3a9822d0e9d11ee11c82310ff10f4e16985d51aa60f441e9847b11291efe05b81e48ccf078c0a686668d930c4c1ad458f8d9221d440743ad937a21a413487c085c3146417043959a92))))) (q (q (q (ReplayFast.packedGroup 6 0x80c06a80a9005e079c070838505320bec2ab862b0b8a18842d4891d074a25840c68289040206cc25b8d310a3a2964423864d1a76174468a803b1aca3b2c2d38d21069201641f784950675174644681a9186d12de14c800704060e1417d85570c5617140d9800703ee080c06a802f0aae188c2d686211ad60bbc5bf8e5f18d90bbe263891b07d906ce0708203160634bc3b98b9280c3091c03081b281c30ab43b081e70402080c0fb8007005e252c2e887d305de155c310862b0c4e18942ff85d90d3a1a5409b80e101aa2e5405484c70876098431683ec81c30bbc01783bb096e228c263855d01c21b423e9c8190e22189c34e862b0bb218842ff813716fe23ac59f45d19a6e1f4c4a585d10c4218ac31385ff0bb21a7409b8b45172623ae1dd84b68cdb04ec09b8b8c89f3157426984f90cda1a9a458c0a90d651d8610188b116ca22c40fb8b3904020a3c45881e70ec1232e0c68d8e916304dc003404b8bb21714068804b0025228e09b8b4690df04ec4be486d9682042c53147b980561ee21dfc099077d211e49b894d19fd209657c855d15ed1fee5c6855d171d1fe675b84f48f73009c0178a668ec31ef4593457b88be15ea3a7c1bd03951c1e0be86f28d533ad4135469399ca31343fc8b568beb04dc5ac45b3827604dc5c7453b8aba1174423406d80da110c49844e1826e00ac05484d3048e36fc06c4037826e00da25bc4610152134c75d4441953623e455184b7152d0de62d98824800f08f4003820304021a340fb81e7178a302454784d308b211042708b17175e0094123814506f217d4602833d17d51386237847117ca354c5d0444184060804346800717c2302422c8a8f08822c5a1d7c459075d0de62af813d06f223ac1364441975e01742708bf0875f157c1da853a86cf1ee44bc87b905fa21b216fc74f087501b622e84f917461c8a003c0070406080434681f703ce1574036843b0d2e1a7416f870717590b7e34b869d0aba1ef43838bc280db01b43de8bc3098e2eea036cbab098e2eb2003c20304021a342ae845d03ce110c25086970d3a13d4221820304021a3422e855d03ee134c58484a10d32170c003806d176a00d423382af17822eec09e877314fd01b6221820304021a3422e855d03ee134c58484a10d3218a42688bbd099a001c0168151075e0a7c5e08bbf1d2e0f1c16f8bb6800f080c100868d0aba11740fb80070882110c26984a116122ee45da869900be357c01685c30c5201b414f836717750b7e16f8a7e88830804101868d03ee079c349844117711a4e349820104061a342ae845d03ce1d3c3b046938402080c346855d000e11745868bd717b235d434c85c31d062a0a003c20304021a342ae845d03ce001c3de8693091a29f458384a10d32170c7418baa8d27079c10182010d1a001c220c7bd1751001e10081f71772080c346845d0aba1234354820103ee080c346845d0aba128434985ad0d2e1a740f387fb08821174156800717751fee2ae845d09e51ef62ae845d091e3ae434885bf9ad617fc2df46a997862fa45d6861f848e228a2e8c2f10c3d16fe269800c8a7713e45d186a88a3b2a3c5588b05096e2b42204c8cb0bf1015e6e583088017009406885d30ba216fc29d800b00ad0b86085800483b7157427a411b8812046a0ecc51d03b1027e01f809e81f7089c07d412b8256076a083c475020d09f613e82e083c309f40f0449d88be127213dc27b0ff50cae00d832a85030a043de470788b213ca13cc1c704f118d631a8706909f00cc6ad439f873e2a1a28fc51f16a204dc5e745bb8ee2213c2dd436586ca224a436ca8d05de2a0a3aec24103951bc6378859b0b3222c2378c86d0b2e21ba346cc0d0de22f8c5f9845f0d1a2a4430f862b0b8a2c646e18bb08de32a446068c0b16321bc40d58bd48de31bc45d882470eb923f622f8956904338a46c3475d9bba2fca346c2ef181515ee2bd875c825b0534346893502590b4e01d8e8b1ced0ae637e8367104103ce6b785a900760d2c07982b8843f23f4169821e85470bdc57240038d221a646b586290366000c15142cf859e093a378cdcb0de207dc06a49b98836052a167c27b02b2059409382ce936b07ec7894037805a00da4b0c3b7120700bc75880d891e700146138e7080e7049c039824e913733d468383a717c121a623084f8902b00bc4348b37172620545bf4869805e15741dd882510d2189c312869d0d2a13e422184d301b6131c59f428f92062f820b3c28f02cd209e6e385368577017401580a9026e0aec74a4815891e0fb23fcc55d0d8506be02a817f0b3612140d789b48f43167421144df8776137a3b6c23d06dd1d7614f85ef0c4913be05180e881ab328c55980d5035631ea17ac10b07620bd427740d5994a328c22b80d5190a30f45a4848f005a0fb464a40d59946372c1008bc7169230f401581371cf2171434d80d5192917be02e85ef0b7e1a54703807104c23ae2361ce5f048e17c4308826c8af700bc0168b18883b12c407d841d19662d5401681350af618ac2e2889b189115ee07d84b1083a32cc3fc8cdb053e0bbc663441d883a03ec2588cb108ae155409a8b4b187e112c0128ab4883b03ec3fc8555026a10745a9802d0896311a20ec0fb0ff215ec2588555083a29944798827164910762aa8135005a107425086b50d320bdc2e1889b1531) (ReplayFast.packedGroup 6 0x1dcc54f404d88ba157426984f28097327419e8c8a801f346419e8d28800b038405282d7000e07dc0f3822708b20014015804b0aba0bbc02684b500e2063405484d3121e021c124824b076609cc053800f00b6055c04b8155041a036408184f30ade01f2106c1e701c2134c22c8e7d0c65055622c84c505bd040e2ae808704e6092426980a908b215d4287820d0b7213cc30b86ab0d5a1a942eb86130b5a03441378841090d025e08280970015036601580d902aa040c2bb80d10c3a174c307828304dd055e235848b1b1d03661a781571d9622ec18188be814f079c00380e10aba134c22c80a7067d01c6647833d19110136177855d0056116402684d300e213ca043c9450f3d01c635586ad0d4e170c309869500e201bc137843b00b6166c2638a2c809b2ab419e8aa88097001c01580e1014a07dc0f3804b15622bf4054833d15c2017c02685bd0b8216a42ff8d6f0d3a128c3cf84c901b2021c73f830315ed021e57582d7061a2b6c1ed846f06960adc043831a809b001c01580708097001c01580e108b202940fb81e7009a324c695818d0152134c19e8d1b051a017c02586ad1cfe349c1818d0d08de17a42488c6a809b001c01580e1014a0b5c0fb81e70132013464f833d191a017c03585bd0b8203cc2518c870606326c1d982e0809b0264003802b014a0b5c0f380a90016042c0268321067a34f41818d11051600ec4748c708643026468e83031a120a2c01d88e918c10136054818d00560a3402f806b009a16f2002c0e108b2029416b800703ee079c0028b4714ee2e345be818d09a60cf45b882c116d60c0c5c483b3021623ca160c03b08de0d2c1608491166900160fb8005067a2d0c5bc832114e50016070855d08b2001c0fb800514da29ac53184c7051a12340c684d309321a4434b86810d3a11c42378e7f0f0629845348a710b0e29ba002c0e10aba11640fb8005167e2db430f8b2c800b03842ae8459014a001c0fb81e7098e0c8459e848d09321a4434c85a90bae359459d8303168221b41d980048643001c07080a505ae079c190855d098e10ec1b88698857702644bd41b3800e1ee4101894b01c202940fb81e703662ce45b08a6716c62d7c2ae878b121e2d6c1d98b5d06860c241e3838d1d2e06a400e844f0e562c720d9c00701c2029416b81f7040608040f381b30a3a33fc641834301521ee44a5830f061233b404c833b0aaa0aec47243558bfe1e7a15dc15f11360fbc1e386d707160e34228801f05761a3a19dc15f0f1633d41f783c70dae0e2c1c68451003e0cec15dc355122d06ce07081f703ce0aec56781b319d50bbe246805f1b8238a419f42bb8406252c00387b901c2157422584cf1535038600381f704060354070802705760bbc68383c396ca04dc22042ef83ce080c00381f701aa063405480e10576252c05282d70aae18ac1e185c50512009c17781370096017463b877303b50bbe2ab86230b5a009c5ca82ef16fd0f0e2e28b93026e1dcc69742bb84060f0c5ca8203078634c40038203078604dc07081f701aa02a405282d703ce0264005810b1a820c0c68a828b00760aec63b43c3800e080c1e181370b662e4c19e820316e62dfc0fb80d50e661a446b58061166d0f0e1e1800701c2009c0fb820301aa13dc19e8b8f0b0231ca27bc5a709ee0f0c00380e1004e07dc10180d503b6174404c858118ea318c22b897a8ba32e4c59b87fb08ae361c19e869116e635ac03045a789ee001c070802703ee080c06a81e703b610ec34c869b0b86184c3b9826d048e2cda27bc00701c2009c0fb820301aa076c26384f717250f0e00380e1004e07dc10180d5015208040f384050ac215b42d3814b0fba0f0c2638b930b0225421e1c0270fce10ec0e486990dea175c1e145a78406001c070802703ee03540edcb7f0b0231b2070c203160a07dc06a800714f200ac09b85a6814b080c07081db014a29e41018b05000e07dc06a802b0b4f160455144f78b0231d2052c2ad03b602941018d07000e009c0fb80d501c22d94220c58118b9076e15681da864302a401383210787013c068432189a6157422c85d70d5613ca0edc3210aba001c22081db014a03841018201099e2d6417e83c30f9e195438a804f0efd133e01384590aba112c62884b5898e272c3b944418642076c05280e1000e07dc10182ad15922a9c2ae84c708761a442ff879f048e1102190c2ad014a2b440ed8ced05fa038410083210f961954387809916c50c860528ad103b633b417e83210aaa001c10182010766226c25a824109c61b4a25ac0a515a233b41008655048212d42f381cb047a23ea25accfb02be192411e8917096a06a4615432183b6116405280e1000e07dc10181e7055a33b45688c8305fa009c3c5832119e90f0e24d87cc8643316c27182470f6e126c42b41db814a076c1568d0283b702940ed82ad159d076e05280e103ee079c1568ceb16c206ce64084d30aba11743b980a79cfa1702052c0e1000e07dc0f381b3077635ec31586270bb21a7419080a503b63282052c1f7000e06cc0708d7b0c56176419088a90776079c01780d9014e02940028d790c4e1a7431085a904060e142d38c931562268c64b82f5020a326c0d48c19111a321c73b8ecb069a178c33183c3099e13da2d3c007036635ec25bc6250d2a189c34e83bb03ce14ea0d9c00703ee)) (q (ReplayFast.packedGroup 6 0xade3248d98856b161426b8d708553054c070429580f204820b8c789052a1f6207cc517097e1aec15e836301f205c476b42a189423ae42468c5e853b2bbc346839f1515057e26a86a881c7057c071428f82be1de2146c15f13390a2e0af83f882cf057c0b3427382be1f0210dc15f043502de0af80b68343057c0d0426f82be227a091c15f0245092e0af87168493057c249420d82be1252101c15f135d08060af83c483ff057c4a041f782be14b20edc15f0ab106ce0af8434831b057c219417182be0f2a0b6c15f06ed05a60af834082c3057c18e415782be0a7205cc15f017105560af81708227057c0b4410582be0582081c1ff0c8503ce0af84c1062d03860be8e1a817702ec6fd40db83d607b4346407b80f626ca068c13501a21e043a1875681a3031c064881a81570c94425406d83ea157403640a7800a10e40c940a5800a0822043c02d11f901f66088dd1184901c60c2824280d70f3c089404d8152034201dc3e3061900e60028dca803f001418280191dfd003e386805300aa1b72005c5bf1d5d001e2ae80a6800b002c0708007001e080c0f3807d1296007c0268087000a138462d4005803e079c00380050016003c070807d0406252c0438d03116233ec0268137004e02a40c682011232226c365803b19ca01c41e38ce7051a33b423d8099185601ac01c8ef48077079c4a5804d010e1b2c1d38d031162274c4e88137004e02a40c6828b00760b4c2da85ab0b62181431784a309921e7c76580d119da1cbc07a8249069a04147874087809a04dc052404d89a6009c0548b9116c60eec17b891d054203cc310826106a9007e101807d1296002c07084d3001e001c0f3855d003e013415480ab16ba22c45b0404d8aba04dc02686c30a9a0ecc62a401f81c2157403e800f0016001c0f3801f010e04dc361854d18b1021e2ae84d316c202ac17888de803f03842ae820300fa252c00584d3001e001400381e7003e03cc5938247091e16fc043869101b6131c2fa40f385ee02aa00fc55d004e02a409b89f7009a1b0c2a683b918a6315c00f82ef189d007e269818d07de01c434980f3077a0e341c5801f08a20ce2079c46f05160b4c73b80590c5e1a0c19c4071878e01c2070c007001e001410180e1028a351c5ca81371a0e0dfc69840e180fa001c00780270016080c1e18203000e003c013800b01c204dc0ed82f1077e3712070c1f70406001c00781e708be2dfc178881481b31eac2f68060814b02a41dd8902801f080c00380050016029406c80e105562b4c551800f005e160453c400f801e038615581e709a6157407083bb1d5a21a2070c4d301522a6c1238ee314cd03665508203160a001c00280a505562b441dd84610016079c123879f0bfe1a8c73840a580160014003820305ae02945828aa1048e1e7c302862909be051456840a585ae002c002800703ce0294269855d0156051453381370d862a6a055c02f07760de2053c247010d029616b80050406080453c814515a615ec551405b828a266a026c02b026e243a007c13714f1002e0fb820301aa001400381e7001e15b4005804d028a035463f83b90abe2282026c45d009a016a005cca11562324c64f8459004e0bf42af813b056a325c0a28c830016220a007c1f7000a003c05281451905029600781f704060354002814519022a9c63e84c7028a30e424780db0d32170c6e18b38812f25cc38f407d806a00146b6404d853222540268c90801f003c0fb820301aa001c1dd800500fa21fc026c299009901f66488aaf05e221fa026c2f7112a2aaa007c1f70406035400383bb070a00bc00281e705ae137c310862b0c4e19642ec869d001e02ac4cc816d084e35e2007c00703ee080c06a82d709be18842d4829906120c3c002800f19422ac464b804d00e211ec0d48c1880e30e3400f836c801f001c0fb820301aa0b5c25b84de800b079c00380a505ae03840028203070a003c02dc3bb0aae189c34e86250d2a14ea007c0a505ae080c0028385000e155c313869d0c56176431085ff01c207dc0f388eb1562228c16b85570c4e1a7431585d90c4217fc47583bb005e253417a8d790146326c64b800f0d7d01361de83c71cee321a007c4cd07c63792005c3bb05ae2534051855f075e002c20a400584060014202856d01c2001c1dc82010abe04ec0a587dc80170f9c2668390800b0014005800710de03840fb813716c22d140078b908017001407080a5000e07dc10081e708b2002c09b855d009a016c19e8071167e298c59e84c7091a126434886970b521a746b28b3b06062d041d984f480e3001c09b80e108b202940f3807106061ef45968b2f0766131c27c4071800e0384269855d026e11640f387bd16520a2c23788cb091a2caa02dc55d026e11645bc8b43098e134c27c83b310a61a145b3828b08de379c598404d800e04dc53380a503520c2458e823d1aa5012e26382ba801703840fb80071146134c054818d0cda116405282d70402079c1478137067a2df453b8b7105822dac18186b3171100160d980e103ee00140058b4517222e2c007c45d0aba0cf45b7861f1665002e05282d7000e07dc0f3802b001e2c046968d431942026419e80a90016347c085805f1a7e01ac18185bd01e6344a007c00701c207dc0f382ef001e012c02d85c10d3a013202dc0e10aba1174003802b0896) (q (ReplayFast.packedGroup 6 0x12a452942b7911e176c2fb8607036e0aae0df87f483c3072c4d2871e83130a140c341778eb208c43fe40bd82ee1c1a04bc097056e01c42ce8da112e61bb42b6849b0a8614cc37380050556072c0c483e5017a090a0c4c00502ba05040de80a705fe207205ec22303c2135c05e892d001e22040c48aeb15da2ba456e8ae5090a120c2c942ab80e21bb4373800509360aac2b682b7026a1554142822309ae003c5758a6d159214e456e409780e2025a15bc07105960c5c20f82b6862f01ec259871e8597126c198403f833a00fc165430b88321f4213ac14d0d6e14243af426d88ca07f477e420b8a2613a20f1c0150036066448340f38e8e1dac1308794817f16945e6400d88ce2ccc5c8848f001a2e4c178845d0aba37045a286910d2e16a434e8dcb061603cc5c38b150f062e043428145055a139c05f8de512ea2da416b8a75077a0f9c13a855108d2216c5b7400d9b962e44599848f0072119c01a81e7040e07f458a8b450152091c0f18b8b10de1584136860d0c2235ac2ff8697001a10f425041e396662d141238b53055e2dbc0f18b7b062a19fc2f8834b0c062da40e78d5304162c8a185c0f3162a0ecc0f38b331722123c2ae87f91b8103ce5998b91040e07ec5c982f11689029e00280a7002a202a055c0ab128d02e605c80f28237046c2b8817485fb158c21242b780e20ada17ac57d00d10bce179868d03da2f0a179c1eb03ea0352178c1ed0f790afe11c82be82eb0f740ba41af847206ba177c04b09950ba600b832a85c306fc41a42dd9cb6049c272824e85b7116c1f642bf82fe0afa10fc1d5043d0a3614687ac85b30b646018bdf073a2fda16cc9fb076e1c9a124cbc90df103463e880e501a207ba080c19705a50196032824900c6040408240f381e60e4205cc8ff01710b2e41a847706c10b1e37280550e29078e24b81e2858726c437642b9923e03243c342a180620014739421d8296297c3e840e382b605ac6a880e2842b2114114421181ca07bc0a8c1510ef5012e0f981f10d19009655d8cd1043a084466984570352307c660830f061a131c5a780250132012c65e82150e7a1c7210ec21d055a32b210eccd308ae00a43888625169e17bc6224215867a22b466742119576334418681c1106a06a460f4201910a0ba41d040c184260302074c66501d107e616c8d8683df2f2c5408bd103f22f4c22b81ef10422e9a0fcc4c717a507be5858dc3174d06de0cb867d0ae608420aac4d303de1afa0a8c15102aa1d020bac0f111b9055606480cf0ea9054606480cd0f4504e629a86e70a3205d2097c2b9102d01f64ba892e809307140fc85031cde07e449084dd0a06149c12182130a5e1c0c10a81390b3a01c42aa8eff048a152412a8ee5022605640b2812f0626012424480e503260054011830f12ce0b6c23c888b065e1ad456681511851012618985cf0e0615544f6830b05b60124011847905b60c2c072888b065e244c15086910d3235ac314829f159a01f40a8c1a919f104e60fc8dca80e338b420e8dc7096201c4297859d1b4213f42818555026a052c4d0856303ee241448083350caa225c6938b771a2e14e46744071843a1674038856b083e1f0a038c52f0a4e16746d084fd00e2241446785af09620c3a038c52f09fa16746d08527119e1414281813900e2090c08981550ac60b1c16581c5037e088c049820107a904e646780ff0bfa175425c897502260d44112408381061a22081c0830bc903a6041868a8147020c343408b836e1b541d640838116020c6e381508117236c045802d085a236405188e3076e0bc433940a38116236422f81510146234c26d88db086210b447380e9117e040c45d83b105e60bbc46a84ab1d2e0fbc6d482bd1111040e46c88e701d222fc0a880a311a6022c26d8299085e0f1c74b8343114903a646d808b005a0b7417040a391b6022c1d2837d0cba189c39188d88117022c16b82ad11e9022e05188db11ea020c04580e911b6238c09c814502a2118c218842d085e1f3415387d50fc21f7c19182c307f903a60a282ad010610c407481370fa903a619e815108c603a415e835b0ca2136c18940e9810610bc1ac88c28117052c0a2815108c610c4216842f12220cf420d82a7117a233465a808b070e1b22051c8db01d223d447880a302a2081c0728151082212c465a83810c8d028e01281510066118c15788d911aa0c6432286410b8a19741038e81014503a645f815111ea383c47382f51465028e0198151085a10bc427810301d2234c45480a318810bd631986310cf218fc49188d911aa0cf4471842d027a1584209415191b6234446c82f511c6156c0a888f508ce0bf404188e711e206ac6db88e085fb07d41dc855b082e19e434b867b0d561abc35842f591a2236417a88d308ba10c42ae8d5f11aa136445481ed0f7a22ca17ac2f511ea0bf446a8337107e238a17ec2f511ea10c476486410c7a1974317837b073222ec15688e705ae0c0c51988be85eb00b432b42e185c23712178c62702720eaa0a8c42d02a20ed44ef42ef924618ec3b442e19b2628ca16fc1bf1c050b4e204867c85831464483409f8306027c0e289950451027e0e2899f0ee2267c28c82c1038220d40c1822702521954050870b08fe3a4404f83d704421b6c223844f0066120434f42c1844e256a15dcadf15e62bc454382ef14dd) (ReplayFast.packedGroup 6 0x5400f805d1b0e123c34c849d0b860cfc1b3401f800a31a447c8a9d0352304c053897103c2022a004c0030072001c0ce802d000a130c004801f11f231b414f8d811b09007e0168f1103f100260018039000e00b42618009091e192c021849c80132eac0368c6c8007060400e80030012007c5bf83bb05422c3a00fc01d1b8e14bc58783b116ed002600e829916ea20241d2810a80072cb40048ee5001209145be848f003a2dec22d801f16fe000c6e0401f803a0a645be8b7b08b600a46e3830514da237c5878019102619845ba89ab04d2034a004c01d16f6116c014829900122dfc6e3801f11be2c3c59f80a903d6035a004cb7d091e062c002801d16f6116c1448939167e029c35b8009163e2dd4587847109a211143c14029803a29b4014829901d62dfc0c08b7d16f6237c0848b0f05422dd440484d10aba3952084c01d02aa2cfc0d480a7163d03ae53680eb169a0424085cdc7161d03ae075852f16ed03ae0758b7f021a2d34536810b0ace2c3a086c10d14d903ae00e84eb07b60a645be8a6d009e0c3c01785330dda157416340ad8726007204ac65b1125021e31a86d50f4900fe72b803e80df036c075810080870bec1dd8366805f00bc1568087038a00bc04a8007033a02b46b4870b1b5a0a7c31586250b8a1a540d0814700de2cb42478eb91b8215545bf8dc70caa0eb4002804280df0254236806f004e04d409b813d000a2eac63380b30f69051e5bd846d18d102b66b4800705ee23e446f8d2d097a26141238555015a09b44764087803a02545368a9d15d60674574846d090a021a017c01d005e051a059c03113ea02cc1394147833a0b5c04a81711b8e051c2368b7d14da21745bf4147833a0b5c04a8c6b165a31b41c1802d0aba18ac31386b50b8a1a74221806f026a27d461d81ed09e500be0ce802f000a030c32a8146834302545be8e8f18d5067622f845b1a5900be00e82d7012a155c31585c5005e1594596402f803a0b5c2ab862b0b8a00bc04a8e8f0303010c5bd417185ae02545f88b0f17560a5c542416f81ca07bc0a3c0c702e103060b7825b0eb502b62ae8d2e813f090c3858224803b0074003807f807201366e5820703f6009c026807f12da0bc469781ab15d901366638cc905e231e200ec007003a00e404f804d12dd027e5428bef035607ba026c039004e123c02681b5005604dc0d8404d80720034021cb4d035629b2013c1a1188500760038181028a009c0d68043033a007423b803f1b9607f40f38835032a00d42318e1f061a1ddc0c6852b0df60f8c74e804d055e02b403f81a1013e0bf41f380c11a3206ac56e409f813e051a0d0cc6903562a72060ce851ac20c5203fcaab03563242026c14b03be0d14188804d034201fc3d780c10fad06863cc879d018308c435040439b9607f441a803506a635743b6816302b605ac02188b5049e06844d282e90df6154c0c6404d8e6e01fc3a2402792de06bc0e68457035607bc6218cc9169a0304013804c839b2fbc6348d2f001a009c09b845d009906be5748a85153a2bb45368457005604dc02641ad931e263454981a715d1060601c8006801715f45e6826e800f2d646768c5100162f6401585f5000e33bc6d8804d8aba112a003c00718fa07f426e846500162f642fa8b5900563144676827f048a39bc0f2400780162f642fa8b590056314467681eb1cbe091c00380a90d8617cc2f88cef1dc615542eb86030c221194266850b009a073c1358005045e32a2005cdc719de00c46768c51091e2d640058ca9000a060463e8009048a381c6b58668830315740f6824709a61b0c771813509dd002e6768dc719de15746d88c51091e06040d68c7d09a6002a0d6cdc7044e00c40fd80090dce396c321418183e607c46778dc717b101b61dd806c82bb08e4418410181b603540fa8bb481fb1e540278734818f255406480cd0f51030609b8b4c817b08040f740a38156231c3948873017a030405188230f121074038823d0ada0b0c42183db12c5028e051885f0156095c43940c1814602ac3e440bd815621cc051885f04b21f62051c0ab014602f406088ef1191030643982670fb102f60518e5b0daa160c2bc800503fa14d2051c0ab0396231c05588730b361ca43c481010f1202ac43980a3017a03c4463872901820f6c2c640c18f1202ac4398823046a028c05e80f1118e166c39483070c3217740488199111e030c06387d9024e396c271824f1bae030440040bd8f1202f4461815d01f30f8c4f240a3817a028c46183e30f12057416480f9057a058c07e851b04a5057646380ab10e6166c3948101932e0a5445b40a38f12210c46380ab10e6166c4118235060e186430486170a22083c05182630fb1028e0e688730b3609c472988c901463b9446240a38a7a028c25388fb116d02f644588c7015621cc2cd8729030211f421b87f5116e02440ca81af0f1102ae15581ad0fb20adc3948789017a231c18b892911922274504888b0156098442f40ab895204042d282411b4605740ac823b08aa210c17c85350ece141c0554317856e090437d41018a1a146428b8843138608c408042b7835a039439487890fb2208c0638317018e089c11f884301de0ada18bc9a703dd06b60d68728858701c416141ad94821e244638823037e0ea43fa804f134e210c03b81970e6217e42f581ac8597)))) (q (q (ReplayFast.packedGroup 6 0x7b45d24025855a005c012843f0516025c14880e5087e02ac01a81730362001c5558a8515da010c0aa4035839e0b7c0a880db14fe2f0c0d48b96804b005c376809712c9005e28185050326167400b84fd003200d401880250a5e07942b58547072202f416c803b0356087201dc017006a0d1a012c01703ca01c42ce856b0d9e0e5442983470fa1005e01d8025002e141403880e500fa07940668237009e07bc2978a8880fb00ec038807d005e098c014407d80e200ec03e808704ba00ba03ec4fd0a0a02ec6f0823f02b20a1a012c04900e21d1c27e8503004a24043c984fd0a06009425c874d09fa140c012803b04c605e44808313029209743ba85630ed601f404e8763047e0a1c0ac825480fb079401280170076098c12e87750ed6033c029877d0a0a01c407284fd0a0612e40f2878508321e3c03e80b917fe2fdc1f183750f1902e60d481ab03de14bc11f8477164100ee28287590a0a01c43d48505011613f428180251202141441680250a0613f418985051202042c0f280c90972129401d82bf102100ee3f486e905f238c43fe85c7047e17dc143867d02b60654422401789fa140c012890109720c4c0f2850500e20f6c00b810b0076022c063882d0fd20afc17c881107f61ff201dc0170a0a1d6200bc01709fa140c01289010205005e27e8503004a240401d831300e20f6c25c85050b161a7c2ce8285002e0c2c05c401789fa140c01284b90a0a162c1ed869f12020fec23b8071007607944a98667062603942b1859d07a206cc00b81eb019a0e6c290873b032e305a01dc3db0a0a01c407281130a0a13f41fd866703ca033c01285030972162c34f847712020c4c2ce803b002f36942c583050072005c147810d042e2f9c5d587c5150a001c06c8bf0807713f41fd85030972162c23b8901062611d44678419021a007401d83930e962e6a089c25d03ca0f6c1fd84fd0a0a02ec40140258ac6079428280710b3a044c0fb818d0a2e03940cf802503de167c0678952833f1414038820101ca16742b181130a2e14540c682d509fa08340f881e90a0206fc0cf88a6841b141403880e503ca06fc0cf859f018e2ffc0d38b9e8403158c2ce8505041a1414038831e83cb1414038859d03fe080410a821b03ca083423941e5841a079210dc4fd0a06240405142158a0a208a106c2d504f508060ff850500e2152410087a7100a096440742018a9207fc282807103e507fe0e380aa83e711cc0f2c25704c61eea0f0c73904b21d42054c0310151077e11c894e83af26d416741cf85f607d41b341cd800e0bec4c983a30545034e6cb80d283970dac01441c9847207ba0cdc19b0141071647d80b2807f354c01f41038972028203bc27700ee040a031c3ef1d7a3bac22883c90dde018c125864e837706ec05041c3843607fa013c02705c5025601380948383009c15c40fd804e03f2020c027008106c601382488157009c05540a3804e028a0c4c0270311025e01380968173009c05c41af804e1c6a097c027025d068e01384f08343009c3a7418b804e1d720c3c0270afd060e01387488303009c39f417b804e21520b9c0270ca505c6013833082af009c37f4149804e1e1a0a3c0271375003e013800e827b009c25d4129804e2302086c027112d042e01389868213009c4cb40d7804e1b62068c02702f502ce01385e68127009c04940a1804e072a04fc027030d022e01386fc810f009c3824081804e1bda03dc0270e25012601386e2805f009c37940298e12009e01381c500f600bc0e4804902e622ac4f88365005209943c84049804e01ec0c18863005d009e040807b02e6060c3ed8027010e18041a1820d0091021e01c8026810b14641264081810e01ec0c1870b1b5a02840ab8081010a012432a807b12d2249c70986cd088e2562042c07b0306028404080850e1636b40ab80270a52022c4b480391a9a02cc4b881c5013d022e32a807a810f05cc03dc027000a01ec0e287e480930c3c10b804880f70714014831f1b5a021c0134049804e0724017808b00920d94002802f0392071406b88aa809300bc03d89f10091022e0b980499b5a00a401381c5075a1ed4024858e810f37a4024c049132100a60028027838a009c01482d7055900a60e28027010e00a42c84087838a009c41d802e804f009c084870b011626a440e8785113a03340f780d10166021a068c109011626a437080d08117070438581090116042c10a8dcb12e1042e0848dcb0686042c084810d030619540948223089236d2086c10902dd042e084802702e6372c3604109804e04244af8dad00ba1c02084cdad00ba245438040eb957a30840d48cd4804f022c07586fb0452009c02b40eb883a1bec0b740d784ca205a045cdad011610746f086fb0b1d022e6d6870b01161b4c02e83ac8117060c32a828d029202cc04540d38346148c0eb40a9840e039a036c3470606395a02ec255049e07f4373402985d6009e1f0895a803f04e40d6401580121af403d4009803e00240e184c3000600546e58007000200b441a82eb093a123c013401f801225ba00ac7770013000c0048c6b00ba192400a8c33038e34b401c8007033a001457582f7002206a409a8c31093e029c7084015801234b401c8007033a000c6e3886115d631ac17b8e92801300e4003819d000600b40e181c9098600246e38305038e) (q (ReplayFast.packedGroup 6 0x21c435c82e70b920ac42ee89811b7221da010c0290eea05f4027800f006a008404388710d720b9c2e482b10bba044407680f10cee21da010c05b0f8e037c06e8005015215f4010886a80b71dd4014804f013e01d402d8005005901d601a80290eea013c1f18a88806b1f1c3ba8029009e027c0be800f018601d40a182c90cee021c01a887080eb030c43b80750c161dd40f387c7002200a40be804f018a016c6dc802d0bb608f432f866b106e01dc107815f0e5d016e43b87c700521dd4027859102861db41c7818f032207f414e899b055e016c20d82bb06ea21e203ac7c7002221f4014877502fa013c2ef86151b7216440a183f110a201d404f407790fa030c03ac0b510f226e4435406190ce072c007403d886e21c45048e570fdd00ee07880c907ba044201bc17d055200ea00dc2ef0035008e21f81fd0a95006e0528012802f005c2144019824e017200ac0310161004e00c8013044e005200cc01302ee00442a5826d087d004e045801b002600740ce8019004620443ac859b009e0afc05c812101360ec403a80368047006c04580130eb206fc3f482f9047e1ff200ac811002a1d6200cc75902de103c408801581162624027802c8027207403e806100260d7c05e87e904ee12a401183db002220bc2cb803d003204b403b87fd10520494397884d06e60ac41ae830902ca0a9400a407780fa018400980bd06be1fa413b84a900460f6c008882f0b2e00f400c88290ffa144433180830a7e0a6c403401990521ff4288882b003214f4074403d80260044067823f0a3210fc03e8061024a0d7c136893c8047033c1fd808b00c2004c1af87e9095201f405e88290ffa144407a819702ee0b4a009c0cf00c22074045836906d60c9c19180cd0cde19c433a86630bf6004c011808b06d60da4067881d00c20c9c19180cd0cea19bc33186710bf6004c03e8a1d13ca1fa416587fc804723dc1fd8018802720ac36286c700c201f41ed83e3003220a43ac81ff047e03c40ba817d06ea15cc06382b11cae1fa433e8077032a0acc01e811f023a0b0431b802300250336030881d064620ac18880cf00fa033400883e3105e20a40ff840713590336030881d064600442038061103a0c8c415831100fa0044417853d07d6033441140cf819e022c3ac881100c201f405e882911ee035a067c08b102201f43ac80cf07b60f8c41480d781e21632067c07d0116027c030881d064620ac008882f0a7a101c1888811019a0fac33a861d13122262066c37306ea0e5c41440c790521d6447b83c0817b0b240b5861a81431684396842280bf028402f40bb836a002205cc17f050618642ee81171459000600081ba816700040cd40ab80020712051c0011121009e0008026814300040e0409f8002028a04ec0010341025600086f0812700040c5408d8002061a043c00102f501f6000817280e300040b8406980020522032c00102510186000810a80bf00040844059800202ca028c0010fc5006e000882c801f000443d40098142000600881c70002002400d83470686003c56c8069084a027c1fa81070611006e0008009054a0a9c00d888709fe064a00dc03905e900563f983ff067a100a007c0010012005400782a5054e1ddc0c940158072003e0008009068e106c1a18ad90b4601a4200801b129100260e38069001200144a1400980222b64004812f0346099404a40018b46000401c800f07b60c3c00a400f838e1e140d7886b0f0a0004113800f113a004440e88af019a24ca007c05110d6003c3e88649023224ec46b4051800221ac0c18785044e004441e8977115d003e0008005026a071c00887a48003003c0a28001061e2b6445c400f8012071c007886b0f0a08e40154033838606f2016cab90057014455e802d156a2b0401581ef0066299455f84c70e421a446b58059158624fc5528e5f1531016656089b5154a0bc454c402b957e014455e813b1582115c2638a65005607e454c405194ca00b455a8ac100a22afa016cac10532299455a802d1532123c55f82db157101460a2833d156e017c39986910d3235ac2e1833f03de26d455280611531010e170830880770f7c0284001828a000201ac2b105cd00962e685e101c2054c514401990461ff441582931051004600886fb000a004600b80110dda00e437340118022071c01280ab002e1bb43738285087e24344bf84af0a8a15b42ce892b0032019424d80e50dbe150200cc01700320d0c3d040198032005c24d881c8033009400b894b002210fc14581c701561bb43738285121a25fc25781d107b615b420285490b3a24ac2aa806f01ca3a4423f813f02da126c26b81bf0f0a055c0498349009e1bac3cb8d5f0fe22b1a008c0170dda192400b80250dda1b9c121890d12fe15b44b985550032126c25880350612111c4a5813501420b5c6d5808d03420ad421c871900b2207417f8101002200ea01ac01701421bb437382430a9225cc2ce85690b1239bc0b040198142005c01286ed0dce12bc0e882430a861e8400c8303054a09f200cc017004a1bb43738189014224342a489730b3a0c2401a816702c236ac00c8e00806b009400b86ed01ca24344bf854905ae155401a88230116266c02781e10ea500d64a582ff020200ec016844d0c56171401a899b03e500ee080876f0f62036c2e58b46806b026406b8e8f0d1a) (ReplayFast.packedGroup 6 0x4a01cc0dd002500d60c78012806703f412d8020804b08cc007400d8532009400e4005801a00e400280330a5e085a019c1e7042e000c0e7400d802200140f380010066003411f804105ca224a006c011000a00040068892806700140f38035000600cc01c852f039d00d60198039042d00ce0028001006a025c449802f84ca003a000c03b0a5e00fc017800503ce00ec0018001050a39b40228033075202da01fc03f00010026008850a800300140f3803b000600bc01c8e6d0286052c1f18009048614bc298809f000212b41c785408003002401c8001014e0664101838900dd00be01d852f007200d400281e70076000c0178033047e07fc0a68540806b00140f3803480871e54134874680670bcc06d80d503ea207c0d48a7e805f0014017803b007e06240f380010012090c0dc8219033204140088531084a0fdc019402f805e00fe01c8042805f00e400281e70076000c297801105d90016002801280570604140802c804f07541f88163049d008e0df8030803f1df403d804f047200b2006c2690f99002e0ff8011081e06fc2d28da302b2017400f80230056002c0298049004e01a4023800d007e29ec0d38d368017081c005853702721b9c00383ff081a0694075402b8e8e00bc027802b04621eca00fc0310046007c3a38051005e0be43d9401f83fe169401180f300a6081c00f4053819207bc118884904c220ca006c099035613ec0df8835001a0c22023c5a5005a02640df84fb0272013c41a8dc700d20c2428f808f028a0a9c4db403180221fdc3a680090102013c023802d0482004c11f80110062097c02087ec808f08c411b80130fd6008c00440318062004a020c073008900f61208012807700e418740318fee09a43cd402580d2017c0e4401780ca01a4157815c802b1d94133873a800f001c00a8227004a00c407d8017014100c60128015044e001c2078428804b0054003800f0b76108477280c1000e005411380030b7610a40a08ed10012242408280df084222d40338dc7136a0644031833307e607640e98452802b000c002800700060f6c061802d002210a42078009001e242412580fd01da16640358784800f000c0c889b51b8e00c400a800707b6030c43a896b01ee004421286e702620ca448585950b4a009200ac0050005001e0018005002a001c20d813f0282000c0c889b51b8e037406f800901120f8c2be86e71dd6027410581db024625a40e9880d065a114a00aca410005001e01d8009002a000c003890904960f9407f83cd072602ac00e40078076002400a8011000e10a42128d8d00b202b402381ac8077000c003803a802b001c001801500770f9410380be802b0f6c06180a3002a003a003c00307b6030c120800f000e028c00ac77d00f6166c0ef40078006027c11e809307ca081447d805900fe02b41e381cc800700540728141000600c40b4400380060054072847f00aa00f40098007008206fc0dc81d70062014c01d400780260d5c15e83430022108411588af04be2162001c01501ca00f41f283cd04960f1c748805500ae14bc001840b05a1000e4a5813506ae0d0c038889d000e000c0e68e93029d015e00a80e5007a0f941e6824b012e015420789b50026015c1ab895d00b210ac6a74057868620e431a401581ca01541a383db0186004402b81850029015e3c2886b012a1dc40d7811480ab1a1401e4053810a090a01ec0311ce6015c07380af07b100ee20e8864806f081c009402980a601540244025801e04f40ef82cc80431dac0278146801f0094433809f001e0f7c3ba400f804200940078867090a00a402980d1002221f42cb843710e228243f7809f006e00ec412403790ce018452383db00520c0431c85cd0bc21dd40648036807700ec0108029004a219c008887d01a2003c2cb843710e228243f7813500b614bc292803d0e02024410f8d52807b0084014802510ce004443e80d1001e165c01e405b804200a40128867002221f400780d10b2e28243f7843710e2395c0108029004a219c008887d001e03442cb8a090fde10dc43881350e02024427183d280770084008887d026a260a012c025002221f2012c00f00420094043802910e201e402d80d10eea013c71882e70b920ac42ee809f0076098443b88510cee3b5c772816312ea093a02dc0d100520f8c3ba809f10ee013c7188e17007500960108135004a00d600887e4804b00a4012804f0ee9009601080d10052027c3ba80c9004a20dc2c880ef021e176c2fb8607036e23ec3f74025802221f401280f910ed0096068803b0bb6197c335811b04c221e40998850804300a43ba804f00420f6c01a8075004a00b402d8590804b001401240758f8e00d4010800f00521dd40be804f010e21c435c82e70b920ac42ee8925130219dc2c880ed1c3a050a012c0350042003c014877502fa013c4c5802d04860094043887105ce0ac44c08924804b1dd4014804f131600b412187c700220094004405b93ca249201ac0210eea219c1ef809e804b1ffc093805a8043003c3e3801110fa165c014877502fa013c010806110ce121421b8a0910e21fbc01282270b22262c57a851903c621ac1f285090166063c0694025890a013c0128639148e0c02010c7c7002200a43ba804f0042262c01682430ffe049c01a800900b7093c1098090806b00a40be800f010e))) (q (ReplayFast.packedGroup 4 0x8b411c800300321efc3ca400380220b3401380148003001c00680030002209a004c03d0015001e0038001081e003400380130b6e005c23280091ba6169400882790d821c9200bc00109f616dc00d804b00b207bc16283e9026e07d466e80cb1895004e00380230a9e00342db8308801b001c000800a800f0014003800d0006209a006c00700220014006801305ba396c02386e68027001c0088864801b001c008800500a2016c0258dd3008d001e0088005007600d400780bb001a00dc01f85370afa001c071836f002600e40468d530612001c0a2804d0062005c1a240138176003401f8005006e1b9c022800f002200aa006c0bb001e00d401d80050022003400c814300260c3c1f1801d047203043c480210a3201041104021809e0e3c276401d806600b2009c14b000a0a64157801d00be01a4032823904b60084016400d8176003c01a803b000a0044006802b0092014c01380550dbe0232006c0bb001e0014008802b004e015c006400983ce0022005c00b002500c603680308007079c001405f86be00c2013c0270025006600c801280bb079c108405b83ce05ba02cc1e704e9015e47d803080ab12e401840538256004a028c1e7093d013e104801280930774009404783ce2b2a022c251006101060fe8012807f07ec009403b8322) (q (ReplayFast.packedGroup 1 0xc0168001005200440038893005e103c02e400780020014001802d0052002400f800e800700140088003004a08dc2078042800700240088005001e) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21163 : (runProg 6 (evenMask 217) (s21163,get4 s21163 0) p21163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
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
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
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
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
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
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h38 h48 h68 h76 h82 h84 h86 h88 h94 h104 h106 h112 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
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
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s21163 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5522,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z1328 82),(R Z6620 u116 116),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2345,(R Z7165 u118 118),Z2345,Z2345⟩,Z3557⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5757 u38 38) u48 48) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1606,(R Z6736 u68 68),Z1606,Z1606⟩,⟨(R u20 Z2654 20),(R Z7594 u116 116),(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3765⟩,⟨⟨(R Z562 u76 76),(R Z6011 u68 68),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1843,(R (R (R Z6881 u68 68) u116 116) u118 118),Z1843,Z1843⟩,⟨Z2998,Z7765,Z2998,Z2998⟩,Z4838⟩,⟨⟨(R u15 Z766 15),(R Z6320 u85 85),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2109,(R (R Z7024 u70 70) u116 116),Z2109,Z2109⟩,(R u127 Z3252 127),(R (R (R Z5022 u38 38) u76 76) u106 106)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z5562 u48 48) u112 112),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1390,(R Z6652 u104 104),Z1390,Z1390⟩,⟨(R (R Z2395 u106 106) u112 112),Z7339,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3632⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),(R (R Z5801 u38 38) u106 106),(R (R (R Z401 u68 68) u70 70) u104 104),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨Z1736,(R (R (R Z6791 u68 68) u85 85) u118 118),Z1736,Z1736⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7630 u116 116) u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3832⟩,⟨⟨(R u15 Z634 15),(R (R Z6075 u70 70) u104 104),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1897,(R Z6927 u70 70),Z1897,Z1897⟩,⟨(R u127 Z3062 127),(R Z7817 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4877⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z6440 u116 116),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2143,(R Z7066 u118 118),Z2143,Z2143⟩,(R u127 Z3294 127),Z5104⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5628 u48 48) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u124 Z1433 124),(R Z6684 u118 118),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u49 Z2515 49),(R Z7426 u85 85),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3666⟩,⟨⟨Z455,(R (R Z5834 u48 48) u112 112),Z455,Z455⟩,⟨Z1798,(R (R Z6827 u68 68) u118 118),Z1798,Z1798⟩,⟨Z2855,(R Z7668 u104 104),Z2855,Z2855⟩,Z3886⟩,⟨⟨Z710,Z6132,Z710,Z710⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6966 u70 70),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u63 Z3140 63),(R Z7848 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4911 u76 76)⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R Z6543 u104 104),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2211,Z7103,Z2211,Z2211⟩,Z3376,Z5138⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5694 u48 48) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u30 Z1510 30),(R (R Z6715 u68 68) u70 70),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u49 Z2549 49),(R (R Z7466 u85 85) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3718⟩,⟨⟨(R Z506 u76 76),(R Z5943 u116 116),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1823,(R (R Z6861 u68 68) u118 118),Z1823,Z1823⟩,⟨(R u113 Z2953 113),Z7736,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4746 u76 76)⟩,⟨⟨(R u79 Z746 79),Z6168,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2028 u104 104),(R (R Z6998 u70 70) u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u30 Z3197 30),(R (R Z4984 u76 76) u106 106)⟩,⟨⟨(R Z1283 u81 81),Z6584,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R (R Z2263 u48 48) u60 60),(R Z7135 u118 118),(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,Z3439,(R (R Z5183 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z5531,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1337 u94 94),Z6628,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2355,(R (R Z7170 u116 116) u118 118),Z2355,Z2355⟩,Z3575⟩,⟨⟨(R u79 Z340 79),(R Z5769 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6743 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2700,(R Z7605 u104 104),Z2700,Z2700⟩,Z3773⟩,⟨⟨Z579,(R (R Z6023 u68 68) u118 118),Z579,Z579⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z6888 u70 70),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z3009,(R Z7774 u118 118),Z3009,Z3009⟩,(R (R Z4855 u48 48) u112 112)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6331 u85 85),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2128,(R (R Z7029 u70 70) u118 118),Z2128,Z2128⟩,(R u127 Z3256 127),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5573 u48 48) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1396 20),Z6660,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R (R Z2400 u106 106) u112 112),Z7357,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3639⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5807 u38 38) u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1759 u106 106),(R Z6810 u68 68),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u63 Z2815 63),(R Z7645 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3847⟩,⟨⟨(R u79 Z648 79),(R Z6084 u70 70),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1905,(R (R Z6937 u70 70) u85 85),Z1905,Z1905⟩,⟨(R u124 Z3107 124),(R (R Z7827 u104 104) u116 116),(R u124 Z3107 124),(R u124 Z3107 124)⟩,(R (R (R Z4885 u48 48) u106 106) u112 112)⟩,⟨⟨(R u20 Z980 20),Z6455,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2147,(R Z7074 u85 85),Z2147,Z2147⟩,Z3318,(R (R Z5111 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z5649 u48 48) u112 112),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u30 Z1453 30),(R Z6695 u118 118),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R u113 Z2526 113),(R (R Z7432 u85 85) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3686⟩,⟨⟨Z472,(R (R (R Z5849 u48 48) u106 106) u112 112),Z472,Z472⟩,⟨Z1809,(R (R Z6841 u68 68) u104 104),Z1809,Z1809⟩,⟨(R Z2884 u24 24),(R Z7672 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,(R (R Z4576 u48 48) u112 112)⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z6143 u104 104),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1977,(R Z6970 u70 70),Z1977,Z1977⟩,(R u127 Z3154 127),(R Z4920 u76 76)⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),Z6552,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2219,Z7108,Z2219,Z2219⟩,Z3394,Z5147⟩⟩,⟨⟨⟨(R Z268 u22 22),Z5716,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u30 Z1519 30),(R (R Z6722 u68 68) u70 70),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2594,(R (R (R Z7471 u85 85) u104 104) u116 116),Z2594,Z2594⟩,Z3729⟩,⟨⟨(R Z510 u106 106),(R Z5960 u68 68),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1827,(R (R (R Z6866 u68 68) u104 104) u116 116),Z1827,Z1827⟩,⟨Z2961,(R Z7749 u104 104),Z2961,Z2961⟩,Z4756⟩,⟨⟨(R u79 Z750 79),Z6256,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2040,(R (R Z7006 u70 70) u116 116),Z2040,Z2040⟩,(R (R Z3225 u94 94) u118 118),(R Z4997 u76 76)⟩,⟨⟨(R u30 Z1289 30),(R Z6592 u116 116),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2300,(R Z7149 u116 116),Z2300,Z2300⟩,Z3467,(R (R Z5427 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5538 u48 48) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1366,(R Z6636 u104 104),Z1366,Z1366⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z7297 u85 85),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,Z3602⟩,⟨⟨(R u79 Z346 79),(R (R Z5783 u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6747 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2719 49),(R (R Z7615 u104 104) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3810⟩,⟨⟨Z587,(R Z6031 u70 70),Z587,Z587⟩,⟨Z1871,(R Z6895 u70 70),Z1871,Z1871⟩,⟨(R u63 Z3037 63),(R Z7792 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4863⟩,⟨⟨(R u86 (R u82 Z908 82) 86),(R Z6348 u85 85),(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨(R Z2134 u106 106),(R (R (R Z7034 u70 70) u116 116) u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3261 127),(R Z5050 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z5587,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u20 Z1402 20),(R Z6668 u118 118),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7381 u104 104) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3645⟩,⟨⟨(R u65 Z437 65),(R Z5815 u38 38),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1765,(R (R Z6816 u68 68) u118 118),Z1765,Z1765⟩,⟨(R u127 Z2837 127),(R Z7649 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3861⟩,⟨⟨(R u79 Z659 79),(R (R Z6095 u70 70) u118 118),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1912,(R (R Z6942 u70 70) u85 85),Z1912,Z1912⟩,⟨(R u124 Z3116 124),(R (R Z7832 u104 104) u118 118),(R u124 Z3116 124),(R u124 Z3116 124)⟩,Z4895⟩,⟨⟨(R Z1046 u22 22),(R Z6467 u104 104),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2151,(R Z7081 u85 85),Z2151,Z2151⟩,Z3323,(R Z5120 u106 106)⟩⟩,⟨⟨⟨Z159,(R (R Z5659 u48 48) u112 112),Z159,Z159⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z6703 u116 116) u118 118),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u113 Z2534 113),(R (R Z7446 u85 85) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3691⟩,⟨⟨Z480,(R (R Z5859 u48 48) u112 112),Z480,Z480⟩,⟨Z1814,(R (R Z6846 u68 68) u118 118),Z1814,Z1814⟩,⟨(R u49 Z2920 49),(R Z7679 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R (R Z4657 u48 48) u106 106) u112 112)⟩,⟨⟨(R u15 Z728 15),Z6151,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2002,(R Z6978 u70 70),Z2002,Z2002⟩,(R u127 Z3166 127),(R Z4967 u76 76)⟩,⟨⟨Z1259,(R Z6561 u118 118),Z1259,Z1259⟩,⟨Z2236,(R Z7115 u116 116),Z2236,Z2236⟩,Z3413,(R (R (R Z5161 u38 38) u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5728 u48 48) u112 112),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6726 u68 68) u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2598 49),(R (R Z7484 u85 85) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3738⟩,⟨⟨(R u15 Z519 15),(R Z5991 u68 68),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1831,(R (R Z6872 u68 68) u118 118),Z1831,Z1831⟩,⟨(R Z2986 u60 60),Z7755,(R Z2986 u60 60),(R Z2986 u60 60)⟩,Z4763⟩,⟨⟨(R u79 Z754 79),Z6272,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z2056 u38 38) u48 48),(R (R Z7014 u70 70) u118 118),(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,(R u63 Z3237 63),(R (R Z5003 u38 38) u76 76)⟩,⟨⟨(R u30 Z1300 30),Z6600,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2327,(R (R Z7156 u104 104) u118 118),Z2327,Z2327⟩,Z3522,(R Z5464 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5550,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1375,(R (R Z6644 u104 104) u116 116),Z1375,Z1375⟩,⟨Z2382,(R Z7330 u118 118),Z2382,Z2382⟩,Z3616⟩,⟨⟨Z366,(R (R Z5796 u38 38) u106 106),Z366,Z366⟩,⟨Z1712,(R (R Z6781 u68 68) u85 85),Z1712,Z1712⟩,⟨(R Z2774 u38 38),Z7622,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3816⟩,⟨⟨Z591,(R Z6064 u70 70),Z591,Z591⟩,⟨(R Z1892 u38 38),(R Z6900 u70 70),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z7800 u104 104) u116 116),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,(R Z4871 u38 38)⟩,⟨⟨Z960,(R Z6424 u104 104),Z960,Z960⟩,⟨Z2139,Z7058,Z2139,Z2139⟩,(R u63 Z3268 63),Z5089⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5607,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z1411 20),Z6676,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u49 Z2509 49),(R Z7413 u85 85),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3660⟩,⟨⟨(R u65 Z447 65),(R Z5820 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1788,(R (R Z6822 u68 68) u104 104),Z1788,Z1788⟩,⟨(R u127 Z2847 127),(R Z7657 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3880⟩,⟨⟨Z689,Z6108,Z689,Z689⟩,⟨Z1922,(R Z6961 u70 70),Z1922,Z1922⟩,⟨(R u124 (R Z3122 u116 116) 124),(R Z7841 u116 116),(R u124 (R Z3122 u116 116) 124),(R u124 (R Z3122 u116 116) 124)⟩,(R Z4907 u76 76)⟩,⟨⟨(R u88 Z1161 88),(R Z6484 u116 116),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2155,Z7099,Z2155,Z2155⟩,Z3327,(R Z5129 u38 38)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5676 u38 38) u48 48) u112 112),Z194,Z194⟩,⟨(R u30 Z1503 30),(R Z6710 u118 118),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u49 Z2543 49),(R (R Z7450 u85 85) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3697⟩,⟨⟨Z484,Z5883,Z484,Z484⟩,⟨Z1819,(R (R Z6853 u68 68) u116 116),Z1819,Z1819⟩,⟨(R u113 Z2943 113),Z7684,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4733 u76 76)⟩,⟨⟨(R u79 Z742 79),(R Z6160 u116 116),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2022,(R (R Z6994 u70 70) u104 104),Z2022,Z2022⟩,Z3189,(R (R (R Z4975 u48 48) u76 76) u112 112)⟩,⟨⟨Z1265,Z6568,Z1265,Z1265⟩,⟨Z2241,(R Z7130 u104 104),Z2241,Z2241⟩,Z3420,(R (R (R Z5174 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z5743 u48 48) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6730 u68 68) u70 70),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2634 113),(R Z7571 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3746⟩,⟨⟨(R u79 Z551 79),(R Z6000 u68 68),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1835,(R Z6877 u68 68),Z1835,Z1835⟩,⟨Z2990,(R Z7760 u116 116),Z2990,Z2990⟩,Z4816⟩,⟨⟨(R u15 Z760 15),(R Z6288 u118 118),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2096,(R (R Z7018 u70 70) u104 104),Z2096,Z2096⟩,(R u127 Z3248 127),(R (R Z5012 u38 38) u76 76)⟩,⟨⟨Z1318,Z6611,Z1318,Z1318⟩,⟨Z2338,(R Z7161 u118 118),Z2338,Z2338⟩,Z3539,Z5510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5523 u38 38),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 Z1329 82),(R Z6623 u118 118),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2347,(R Z7167 u116 116),Z2347,Z2347⟩,Z3559⟩,⟨⟨(R u79 Z331 79),(R Z5760 u38 38),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1631 u24 24),(R Z6738 u68 68),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u20 Z2657 20),(R Z7595 u118 118),(R u20 Z2657 20),(R u20 Z2657 20)⟩,Z3767⟩,⟨⟨Z567,(R Z6016 u68 68),Z567,Z567⟩,⟨Z1846,(R (R Z6882 u68 68) u116 116),Z1846,Z1846⟩,⟨(R u124 Z3002 124),(R (R Z7766 u116 116) u118 118),(R u124 Z3002 124),(R u124 Z3002 124)⟩,(R Z4840 u38 38)⟩,⟨⟨(R u79 Z786 79),(R (R Z6323 u85 85) u104 104),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2121,(R Z7026 u70 70),Z2121,Z2121⟩,(R u127 Z3253 127),(R (R Z5024 u38 38) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5568 u48 48) u106 106) u112 112),Z35,Z35⟩,⟨Z1392,Z6655,Z1392,Z1392⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z7341 u118 118),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3633⟩,⟨⟨Z406,(R Z5802 u38 38),Z406,Z406⟩,⟨(R Z1737 u38 38),(R (R Z6792 u68 68) u85 85),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7631 u116 116),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3842⟩,⟨⟨(R u79 Z645 79),(R Z6079 u70 70),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1899,(R (R Z6929 u70 70) u116 116),Z1899,Z1899⟩,⟨(R u127 Z3063 127),(R (R Z7820 u104 104) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4878⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z6441 u118 118),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2144,Z7067,Z2144,Z2144⟩,(R u127 (R u124 Z3295 124) 127),Z5105⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6687,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2518 49),(R (R Z7427 u85 85) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3668⟩,⟨⟨Z459,(R (R (R Z5839 u48 48) u106 106) u112 112),Z459,Z459⟩,⟨Z1799,(R Z6828 u68 68),Z1799,Z1799⟩,⟨Z2859,(R Z7669 u104 104),Z2859,Z2859⟩,(R Z4396 u106 106)⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z6135,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z6967 u70 70),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z3151 127),(R (R Z7849 u116 116) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4912 u38 38) u76 76)⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R Z6544 u104 104),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2212,(R Z7104 u116 116),Z2212,Z2212⟩,Z3378,(R Z5139 u38 38)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5702 u48 48) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u30 Z1512 30),(R (R Z6718 u68 68) u70 70),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u113 Z2575 113),(R Z7467 u85 85),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3719⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5955 u68 68) u70 70),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1824,(R Z6862 u68 68),Z1824,Z1824⟩,⟨(R u113 Z2955 113),(R Z7738 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R (R Z4747 u48 48) u76 76) u112 112)⟩,⟨⟨(R u79 Z747 79),(R Z6236 u85 85),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2029,(R (R Z6999 u70 70) u118 118),Z2029,Z2029⟩,Z3209,(R (R (R Z4987 u48 48) u76 76) u112 112)⟩,⟨⟨(R Z1285 u81 81),Z6587,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u124 Z2276 124),Z7136,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3460,(R (R Z5187 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z5532,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1343,(R Z6631 u104 104),Z1343,Z1343⟩,⟨Z2358,(R Z7171 u116 116),Z2358,Z2358⟩,Z3578⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5770 u48 48) u106 106) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6744 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2701 49),(R Z7609 u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3774⟩,⟨⟨Z580,(R (R Z6024 u68 68) u118 118),Z580,Z580⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z6889 u70 70),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R Z3016 u106 106),(R (R Z7779 u104 104) u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z4858⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6336 u85 85),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2130 u106 106),(R (R Z7031 u70 70) u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3257 127),(R (R Z5041 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5577 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1397,(R Z6663 u116 116),Z1397,Z1397⟩,⟨Z2401,(R Z7360 u118 118),Z2401,Z2401⟩,Z3641⟩,⟨⟨(R u1 Z415 1),(R Z5808 u38 38),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1760 u106 106),(R (R Z6811 u68 68) u104 104),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u63 Z2820 63),Z7646,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3848⟩,⟨⟨(R u79 Z656 79),(R Z6088 u70 70),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1906,(R (R Z6938 u70 70) u85 85),Z1906,Z1906⟩,⟨(R u124 Z3109 124),(R (R Z7828 u104 104) u118 118),(R u124 Z3109 124),(R u124 Z3109 124)⟩,(R Z4886 u106 106)⟩,⟨⟨(R u20 Z990 20),Z6456,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2148,(R (R Z7075 u85 85) u104 104),Z2148,Z2148⟩,Z3319,Z5112⟩⟩,⟨⟨⟨Z146,Z5653,Z146,Z146⟩,⟨(R u30 Z1454 30),(R Z6696 u118 118),(R u30 Z1454 30),(R u30 Z1454 30)⟩,⟨(R u113 Z2527 113),(R Z7433 u85 85),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3688⟩,⟨⟨Z474,(R Z5851 u106 106),Z474,Z474⟩,⟨Z1811,(R Z6842 u68 68),Z1811,Z1811⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),Z7674,(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,(R (R Z4593 u38 38) u106 106)⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z6144 u104 104),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1978,(R Z6972 u70 70),Z1978,Z1978⟩,(R u127 Z3162 127),(R Z4952 u76 76)⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),Z6556,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2223,(R Z7111 u104 104),Z2223,Z2223⟩,Z3397,(R Z5150 u106 106)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R (R Z5721 u38 38) u48 48) u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u30 (R Z1521 u22 22) 30),(R (R Z6723 u68 68) u70 70),(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨(R u49 Z2595 49),(R (R (R Z7472 u85 85) u104 104) u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3733⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5968 u68 68),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1828,(R (R (R Z6867 u68 68) u104 104) u118 118),Z1828,Z1828⟩,⟨Z2965,(R (R Z7751 u104 104) u116 116),Z2965,Z2965⟩,Z4757⟩,⟨⟨(R u79 Z751 79),Z6260,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2049,(R (R Z7007 u70 70) u118 118),Z2049,Z2049⟩,(R (R Z3227 u94 94) u118 118),(R (R (R Z4998 u48 48) u76 76) u112 112)⟩,⟨⟨(R u30 Z1294 30),(R Z6595 u118 118),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2316,(R Z7150 u118 118),Z2316,Z2316⟩,Z3510,(R (R Z5439 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5541,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1369,(R Z6639 u104 104),Z1369,Z1369⟩,⟨(R (R Z2372 u38 38) u48 48),(R (R Z7300 u85 85) u104 104),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,Z3604⟩,⟨⟨Z349,(R (R Z5785 u48 48) u112 112),Z349,Z349⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6772 u68 68) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2738 113),(R (R Z7616 u104 104) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3811⟩,⟨⟨Z588,(R Z6032 u70 70),Z588,Z588⟩,⟨Z1885,(R Z6896 u70 70),Z1885,Z1885⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z7794 u116 116) u118 118),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,(R (R Z4864 u48 48) u112 112)⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z6412,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z2135,(R (R Z7035 u70 70) u116 116),Z2135,Z2135⟩,(R u127 Z3263 127),(R (R (R Z5051 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5594 u48 48) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1405 20),Z6671,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7387,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3647⟩,⟨⟨(R u65 Z440 65),(R Z5817 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1782,(R Z6817 u68 68),Z1782,Z1782⟩,⟨(R u127 Z2840 127),(R Z7650 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3866⟩,⟨⟨(R u79 Z660 79),(R (R Z6096 u70 70) u118 118),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1917,(R (R (R Z6943 u70 70) u85 85) u116 116),Z1917,Z1917⟩,⟨(R u124 (R Z3118 u116 116) 124),(R Z7835 u118 118),(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩,(R (R Z4898 u48 48) u112 112)⟩,⟨⟨(R Z1048 u22 22),Z6472,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2152,Z7095,Z2152,Z2152⟩,Z3324,(R (R Z5123 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5662,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1496 u94 94),(R (R Z6704 u116 116) u118 118),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7447 u85 85),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3692⟩,⟨⟨Z481,(R (R Z5863 u48 48) u112 112),Z481,Z481⟩,⟨Z1815,(R Z6847 u68 68),Z1815,Z1815⟩,⟨(R u49 Z2921 49),(R Z7680 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R (R (R Z4660 u48 48) u106 106) u112 112)⟩,⟨⟨(R u15 Z735 15),Z6155,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2003,(R (R Z6979 u70 70) u116 116),Z2003,Z2003⟩,Z3175,(R Z4968 u76 76)⟩,⟨⟨Z1260,(R Z6563 u118 118),Z1260,Z1260⟩,⟨Z2237,(R Z7116 u118 118),Z2237,Z2237⟩,Z3415,(R Z5164 u38 38)⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),(R (R (R Z5734 u48 48) u106 106) u112 112),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6727 u68 68) u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2610 49),(R Z7485 u85 85),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3739⟩,⟨⟨(R u15 Z525 15),(R Z5992 u68 68),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1832,(R Z6873 u68 68),Z1832,Z1832⟩,⟨(R Z2987 u60 60),(R Z7756 u116 116),(R Z2987 u60 60),(R Z2987 u60 60)⟩,(R (R Z4764 u48 48) u112 112)⟩,⟨⟨(R u79 Z755 79),Z6276,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2083,(R Z7015 u70 70),Z2083,Z2083⟩,(R u63 Z3241 63),(R Z5007 u76 76)⟩,⟨⟨(R u30 Z1301 30),(R Z6603 u104 104),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2329,(R Z7157 u104 104),Z2329,Z2329⟩,Z3524,(R (R Z5484 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5552 u38 38) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1376,(R (R Z6647 u104 104) u118 118),Z1376,Z1376⟩,⟨Z2383,Z7333,Z2383,Z2383⟩,Z3618⟩,⟨⟨(R Z376 u24 24),(R (R Z5797 u38 38) u106 106),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1733 u38 38),(R (R Z6783 u68 68) u85 85),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2775 u22 22),(R Z7625 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3817⟩,⟨⟨(R u15 Z622 15),(R Z6067 u70 70),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1893 u38 38),(R Z6920 u70 70),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3056 127),(R (R Z7801 u104 104) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R (R Z4872 u38 38) u48 48) u112 112)⟩,⟨⟨Z961,Z6428,Z961,Z961⟩,⟨Z2140,(R Z7061 u104 104),Z2140,Z2140⟩,(R u63 Z3273 63),(R (R Z5098 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5608 u38 38),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1421,(R Z6679 u116 116),Z1421,Z1421⟩,⟨(R u49 Z2510 49),(R (R Z7416 u85 85) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3661⟩,⟨⟨(R u65 Z449 65),(R (R Z5824 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1789,(R Z6824 u68 68),Z1789,Z1789⟩,⟨(R u127 Z2849 127),(R Z7660 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3881⟩,⟨⟨(R u30 Z690 30),(R Z6112 u85 85),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1923,(R Z6962 u70 70),Z1923,Z1923⟩,⟨(R u124 (R Z3123 u116 116) 124),(R Z7842 u118 118),(R u124 (R Z3123 u116 116) 124),(R u124 (R Z3123 u116 116) 124)⟩,(R Z4908 u76 76)⟩,⟨⟨(R u88 Z1162 88),Z6535,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2156,(R Z7100 u104 104),Z2156,Z2156⟩,Z3352,(R Z5131 u106 106)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5679 u38 38),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u30 Z1504 30),(R Z6711 u118 118),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u49 Z2544 49),(R (R Z7451 u85 85) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3701⟩,⟨⟨Z485,Z5907,Z485,Z485⟩,⟨Z1820,(R (R Z6854 u68 68) u118 118),Z1820,Z1820⟩,⟨(R u113 Z2946 113),(R (R Z7685 u116 116) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4737 u76 76)⟩,⟨⟨(R u79 Z743 79),(R Z6163 u118 118),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2024 u104 104),(R Z6995 u70 70),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3194,(R Z4979 u76 76)⟩,⟨⟨Z1267,Z6572,Z1267,Z1267⟩,⟨Z2242,Z7131,Z2242,Z2242⟩,Z3432,(R Z5175 u106 106)⟩⟩,⟨⟨⟨(R u15 Z315 15),(R (R Z5747 u48 48) u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6732 u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),Z7577,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3747⟩,⟨⟨(R u79 Z555 79),(R (R Z6003 u68 68) u104 104),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1836,(R (R Z6878 u68 68) u116 116),Z1836,Z1836⟩,⟨(R Z2991 u60 60),(R Z7761 u118 118),(R Z2991 u60 60),(R Z2991 u60 60)⟩,(R Z4819 u106 106)⟩,⟨⟨(R u15 Z761 15),Z6292,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2104,(R (R (R Z7019 u70 70) u104 104) u116 116),Z2104,Z2104⟩,(R u127 Z3249 127),(R (R Z5014 u76 76) u106 106)⟩,⟨⟨(R u82 Z1322 82),Z6612,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2342,Z7162,Z2342,Z2342⟩,Z3540,(R Z5514 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5525 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1330,(R Z6624 u118 118),Z1330,Z1330⟩,⟨Z2348,(R Z7168 u118 118),Z2348,Z2348⟩,Z3560⟩,⟨⟨(R u79 Z334 79),(R (R Z5764 u48 48) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u88 Z1649 88),(R (R Z6741 u68 68) u104 104),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u20 Z2666 20),Z7596,(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3769⟩,⟨⟨Z576,(R (R Z6019 u68 68) u116 116),Z576,Z576⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z6883 u68 68) u118 118),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u124 Z3004 124),(R Z7767 u116 116),(R u124 Z3004 124),(R u124 Z3004 124)⟩,(R (R Z4845 u48 48) u112 112)⟩,⟨⟨(R u79 Z787 79),(R (R Z6324 u85 85) u104 104),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2122,(R Z7027 u70 70),Z2122,Z2122⟩,(R u127 Z3254 127),(R (R (R (R Z5025 u38 38) u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5569 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1393,Z6656,Z1393,Z1393⟩,⟨(R (R Z2397 u106 106) u112 112),Z7354,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3635⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5803 u38 38) u48 48) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1750,(R Z6806 u68 68),Z1750,Z1750⟩,⟨Z2806,(R Z7632 u118 118),Z2806,Z2806⟩,Z3843⟩,⟨⟨(R u79 Z646 79),(R Z6080 u70 70),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1900,(R (R Z6934 u70 70) u85 85),Z1900,Z1900⟩,⟨(R u124 Z3100 124),(R (R Z7824 u104 104) u116 116),(R u124 Z3100 124),(R u124 Z3100 124)⟩,(R (R Z4879 u48 48) u112 112)⟩,⟨⟨(R u20 Z978 20),(R Z6444 u118 118),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2145,(R Z7069 u85 85),Z2145,Z2145⟩,(R u127 (R u124 Z3297 124) 127),(R Z5106 u38 38)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5639 u48 48) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1447,(R Z6691 u116 116),Z1447,Z1447⟩,⟨(R u49 Z2524 49),(R Z7429 u85 85),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3670⟩,⟨⟨Z463,(R (R (R Z5843 u48 48) u106 106) u112 112),Z463,Z463⟩,⟨Z1800,(R Z6839 u68 68),Z1800,Z1800⟩,⟨Z2870,(R (R Z7670 u104 104) u116 116),Z2870,Z2870⟩,(R (R Z4405 u48 48) u112 112)⟩,⟨⟨(R Z719 u70 70),Z6136,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R Z6968 u70 70) u116 116),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z3152 127),(R Z7851 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4913 u76 76)⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),Z6548,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2214,(R Z7105 u118 118),Z2214,Z2214⟩,Z3380,(R Z5141 u106 106)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5704 u48 48) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u30 Z1513 30),(R (R Z6719 u68 68) u70 70),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z7468 u85 85) u104 104),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3722⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5956 u68 68) u70 70),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1825,(R (R Z6863 u68 68) u104 104),Z1825,Z1825⟩,⟨(R u113 Z2956 113),(R Z7739 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4750 u76 76)⟩,⟨⟨(R u79 Z748 79),Z6244,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2036,(R Z7000 u70 70),Z2036,Z2036⟩,Z3215,(R Z4990 u76 76)⟩,⟨⟨(R Z1286 u81 81),Z6588,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z7143 u118 118),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,Z3463,(R (R Z5189 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5533 u38 38),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1357,(R Z6632 u104 104),Z1357,Z1357⟩,⟨Z2367,(R Z7172 u118 118),Z2367,Z2367⟩,Z3598⟩,⟨⟨(R u79 Z343 79),(R (R Z5775 u48 48) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6745 u68 68) u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2706 49),(R Z7610 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3794⟩,⟨⟨Z585,(R Z6027 u68 68),Z585,Z585⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z6891 u70 70),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z3018,(R (R Z7780 u104 104) u118 118),Z3018,Z3018⟩,(R Z4859 u38 38)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6340 u85 85) u116 116),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2131 u106 106),(R (R Z7032 u70 70) u118 118),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3258 127),(R (R (R Z5043 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5581 u48 48) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1399 20),(R Z6664 u116 116),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7361,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3642⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5811 u38 38) u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1762 u106 106),(R Z6814 u68 68),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u63 Z2826 63),Z7647,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3849⟩,⟨⟨(R u79 Z657 79),(R (R Z6091 u70 70) u116 116),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1907,(R (R (R Z6939 u70 70) u85 85) u104 104),Z1907,Z1907⟩,⟨(R u124 Z3110 124),(R (R (R Z7830 u104 104) u116 116) u118 118),(R u124 Z3110 124),(R u124 Z3110 124)⟩,Z4891⟩,⟨⟨(R (R u20 (R Z991 u18 18) 20) u24 24),Z6459,(R (R u20 (R Z991 u18 18) 20) u24 24),(R (R u20 (R Z991 u18 18) 20) u24 24)⟩,⟨Z2149,(R (R Z7079 u85 85) u116 116),Z2149,Z2149⟩,Z3320,Z5114⟩⟩,⟨⟨⟨(R u20 Z149 20),(R Z5656 u106 106),(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1492,Z6699,Z1492,Z1492⟩,⟨(R u113 Z2530 113),(R Z7444 u85 85),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3689⟩,⟨⟨Z475,(R (R Z5853 u48 48) u112 112),Z475,Z475⟩,⟨Z1812,(R Z6843 u68 68),Z1812,Z1812⟩,⟨Z2912,Z7677,Z2912,Z2912⟩,(R Z4621 u106 106)⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z6147,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1984,(R (R Z6975 u70 70) u104 104),Z1984,Z1984⟩,(R u127 Z3163 127),(R (R (R Z4962 u48 48) u76 76) u112 112)⟩,⟨⟨Z1235,(R Z6559 u116 116),Z1235,Z1235⟩,⟨Z2224,Z7112,Z2224,Z2224⟩,Z3399,(R (R Z5153 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z5722 u38 38),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u30 (R Z1525 u22 22) 30),(R (R (R Z6724 u68 68) u70 70) u104 104),(R u30 (R Z1525 u22 22) 30),(R u30 (R Z1525 u22 22) 30)⟩,⟨(R u49 Z2596 49),(R (R Z7473 u85 85) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3735⟩,⟨⟨Z512,(R Z5980 u68 68),Z512,Z512⟩,⟨Z1829,(R (R Z6868 u68 68) u104 104),Z1829,Z1829⟩,⟨Z2982,(R (R Z7752 u104 104) u118 118),Z2982,Z2982⟩,(R Z4761 u106 106)⟩,⟨⟨(R u79 Z752 79),Z6264,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z2051 u38 38) u48 48),(R (R Z7009 u70 70) u104 104),(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,(R (R Z3228 u94 94) u118 118),(R Z5001 u76 76)⟩,⟨⟨(R u30 Z1295 30),(R Z6596 u118 118),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2318,(R Z7154 u104 104),Z2318,Z2318⟩,Z3517,(R (R Z5450 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5544 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1370,(R Z6640 u104 104),Z1370,Z1370⟩,⟨(R Z2373 u38 38),(R Z7325 u104 104),(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3613⟩,⟨⟨Z353,(R (R Z5789 u38 38) u106 106),Z353,Z353⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6775 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2743 113),(R Z7617 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3813⟩,⟨⟨Z589,(R Z6040 u70 70),Z589,Z589⟩,⟨Z1886,(R (R Z6898 u70 70) u116 116),Z1886,Z1886⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7796 u118 118),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,Z4867⟩,⟨⟨Z917,Z6416,Z917,Z917⟩,⟨Z2137,(R (R Z7036 u70 70) u118 118),Z2137,Z2137⟩,Z3264,(R (R (R Z5053 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z5599 u38 38),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1406,Z6672,Z1406,Z1406⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7392 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3649⟩,⟨⟨(R u65 Z441 65),(R Z5818 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1783,(R Z6819 u68 68),Z1783,Z1783⟩,⟨(R u127 Z2841 127),Z7651,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3868⟩,⟨⟨Z671,(R Z6099 u70 70),Z671,Z671⟩,⟨Z1918,(R (R (R Z6944 u70 70) u85 85) u118 118),Z1918,Z1918⟩,⟨(R u124 (R Z3119 u116 116) 124),(R Z7837 u116 116),(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩,(R (R Z4900 u48 48) u112 112)⟩,⟨⟨Z1129,Z6480,Z1129,Z1129⟩,⟨Z2153,Z7097,Z2153,Z2153⟩,Z3325,Z5127⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z5668 u48 48) u112 112),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z6707 u116 116),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2541,(R Z7448 u85 85),Z2541,Z2541⟩,Z3694⟩,⟨⟨Z482,(R (R Z5865 u48 48) u112 112),Z482,Z482⟩,⟨Z1817,(R (R Z6849 u68 68) u104 104),Z1817,Z1817⟩,⟨(R u49 Z2932 49),(R Z7682 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z4680 u48 48) u112 112)⟩,⟨⟨(R u15 Z737 15),Z6156,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2015,(R (R Z6980 u70 70) u118 118),Z2015,Z2015⟩,Z3177,(R Z4969 u76 76)⟩,⟨⟨Z1262,(R Z6564 u118 118),Z1262,Z1262⟩,⟨Z2238,Z7117,Z2238,Z2238⟩,Z3417,(R (R Z5168 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z5737 u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z6728 u68 68) u70 70) u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),(R (R Z7487 u85 85) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3741⟩,⟨⟨(R u15 Z531 15),(R Z5995 u68 68),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1833,(R (R Z6875 u68 68) u116 116),Z1833,Z1833⟩,⟨(R Z2988 u60 60),(R Z7757 u118 118),(R Z2988 u60 60),(R Z2988 u60 60)⟩,Z4767⟩,⟨⟨(R u79 Z757 79),Z6280,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2084,(R (R Z7016 u70 70) u104 104),Z2084,Z2084⟩,(R u63 Z3242 63),(R (R (R Z5008 u48 48) u76 76) u112 112)⟩,⟨⟨(R u30 Z1307 30),(R Z6604 u104 104),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2330,Z7159,Z2330,Z2330⟩,Z3525,(R (R (R Z5490 u48 48) u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5555 u38 38) u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1381,(R (R Z6648 u104 104) u118 118),Z1381,Z1381⟩,⟨Z2384,(R Z7336 u104 104),Z2384,Z2384⟩,Z3619⟩,⟨⟨(R Z378 u24 24),(R (R (R (R Z5798 u38 38) u48 48) u106 106) u112 112),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1734 u38 38),(R (R (R Z6786 u68 68) u85 85) u104 104),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7627 u116 116),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3823⟩,⟨⟨(R u15 Z631 15),(R Z6068 u70 70),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1894 u38 38),(R Z6922 u70 70),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3057 127),(R Z7810 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4873 u38 38)⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z6431,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2141,Z7062,Z2141,Z2141⟩,(R u127 (R u124 Z3291 124) 127),Z5101⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5621 u38 38) u48 48) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u124 Z1424 124),(R Z6680 u116 116),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u49 Z2511 49),(R Z7422 u85 85),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3663⟩,⟨⟨(R u65 Z450 65),(R (R Z5828 u48 48) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1796,(R Z6825 u68 68),Z1796,Z1796⟩,⟨(R u127 Z2850 127),Z7662,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3883⟩,⟨⟨(R u30 Z691 30),Z6120,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1955,(R Z6963 u70 70),Z1955,Z1955⟩,⟨(R u63 Z3127 63),(R Z7844 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4909 u76 76)⟩,⟨⟨(R Z1181 u85 85),Z6536,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2189,Z7101,Z2189,Z2189⟩,Z3372,(R (R Z5134 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5683 u48 48) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u30 Z1506 30),(R Z6712 u118 118),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u49 Z2546 49),(R Z7452 u85 85),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3703⟩,⟨⟨Z491,Z5914,Z491,Z491⟩,⟨Z1821,(R (R Z6856 u68 68) u104 104),Z1821,Z1821⟩,⟨(R u113 Z2947 113),(R Z7687 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R (R Z4742 u38 38) u76 76)⟩,⟨⟨(R u79 Z744 79),(R Z6164 u118 118),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2025 u104 104),(R Z6996 u70 70),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u30 Z3195 30),(R Z4980 u76 76)⟩,⟨⟨Z1268,(R Z6575 u104 104),Z1268,Z1268⟩,⟨Z2246,Z7133,Z2246,Z2246⟩,Z3434,(R Z5177 u106 106)⟩⟩,⟨⟨⟨(R u15 Z318 15),(R (R Z5749 u48 48) u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6733 u68 68) u85 85),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),(R Z7590 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3756⟩,⟨⟨(R u79 Z556 79),(R (R Z6004 u68 68) u104 104),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1837,(R (R Z6879 u68 68) u118 118),Z1837,Z1837⟩,⟨(R u124 Z2992 124),(R Z7763 u116 116),(R u124 Z2992 124),(R u124 Z2992 124)⟩,(R (R Z4822 u48 48) u112 112)⟩,⟨⟨(R u15 Z763 15),(R Z6312 u85 85),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2105,(R (R (R Z7020 u70 70) u104 104) u118 118),Z2105,Z2105⟩,(R u127 Z3250 127),(R (R (R Z5017 u48 48) u76 76) u112 112)⟩,⟨⟨(R u82 Z1323 82),Z6616,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2343,Z7163,Z2343,Z2343⟩,Z3542,(R (R Z5517 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5528 u48 48) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z1334 82),Z6627,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2354,Z7169,Z2354,Z2354⟩,Z3572⟩,⟨⟨(R u79 Z335 79),(R Z5768 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1655 u94 94),(R Z6742 u68 68),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2668 u60 60),(R Z7603 u118 118),(R Z2668 u60 60),(R Z2668 u60 60)⟩,Z3771⟩,⟨⟨Z578,(R (R Z6020 u68 68) u116 116),Z578,Z578⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z6886 u70 70) u85 85),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u124 Z3006 124),(R Z7768 u118 118),(R u124 Z3006 124),(R u124 Z3006 124)⟩,Z4848⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z6328 u85 85),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2125,(R (R Z7028 u70 70) u116 116),Z2125,Z2125⟩,(R u127 Z3255 127),(R (R (R Z5032 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5571 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1394,Z6659,Z1394,Z1394⟩,⟨(R Z2399 u106 106),Z7356,(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3637⟩,⟨⟨(R u1 Z411 1),(R Z5804 u38 38),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1751,(R Z6808 u68 68),Z1751,Z1751⟩,⟨(R u63 Z2814 63),Z7643,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3845⟩,⟨⟨(R u79 Z647 79),(R Z6083 u70 70),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1901,(R (R Z6936 u70 70) u85 85),Z1901,Z1901⟩,⟨(R u124 Z3101 124),(R (R Z7825 u104 104) u118 118),(R u124 Z3101 124),(R u124 Z3101 124)⟩,Z4880⟩,⟨⟨(R u20 Z979 20),Z6448,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2146,(R Z7070 u85 85),Z2146,Z2146⟩,Z3317,(R Z5108 u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5643 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u30 Z1452 30),(R Z6692 u116 116),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u113 Z2525 113),(R (R Z7431 u85 85) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3680⟩,⟨⟨Z471,(R (R (R Z5847 u48 48) u106 106) u112 112),Z471,Z471⟩,⟨Z1808,(R Z6840 u68 68),Z1808,Z1808⟩,⟨Z2871,(R (R Z7671 u104 104) u118 118),Z2871,Z2871⟩,(R (R Z4407 u48 48) u112 112)⟩,⟨⟨(R Z720 u94 94),Z6140,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R Z6969 u70 70) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z3153 127),(R (R Z7852 u116 116) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R (R Z4917 u48 48) u76 76) u112 112)⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),Z6551,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2217,Z7106,Z2217,Z2217⟩,Z3392,(R (R Z5144 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z5713 u48 48) u112 112),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u30 Z1516 30),(R (R Z6721 u68 68) u70 70),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z7470 u85 85) u104 104),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3727⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5959 u68 68),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1826,(R (R Z6864 u68 68) u104 104),Z1826,Z1826⟩,⟨(R u113 Z2958 113),(R Z7746 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4754⟩,⟨⟨(R u79 Z749 79),Z6248,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2037,(R Z7005 u70 70),Z2037,Z2037⟩,(R Z3224 u118 118),(R Z4991 u76 76)⟩,⟨⟨Z1288,(R Z6591 u116 116),Z1288,Z1288⟩,⟨Z2295,(R Z7145 u104 104),Z2295,Z2295⟩,Z3465,Z5191⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5535 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1364,(R Z6635 u104 104),Z1364,Z1364⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z7295 u85 85),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,Z3601⟩,⟨⟨(R u79 Z344 79),(R (R Z5779 u48 48) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6746 u68 68) u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2707 49),(R Z7614 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3799⟩,⟨⟨Z586,(R Z6028 u68 68),Z586,Z586⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R Z6894 u70 70) u104 104),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u63 Z3036 63),(R Z7788 u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4861 u106 106)⟩,⟨⟨(R u86 (R u82 Z907 82) 86),(R (R Z6344 u85 85) u118 118),(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨(R Z2133 u106 106),(R Z7033 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3260 127),(R (R (R Z5047 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5583 u48 48) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1400,(R Z6667 u118 118),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7380 u104 104) u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3644⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5813 u38 38) u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1763 u106 106),(R (R Z6815 u68 68) u116 116),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u127 Z2834 127),Z7648,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3854⟩,⟨⟨(R u79 Z658 79),(R (R Z6092 u70 70) u116 116),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1911,(R (R Z6941 u70 70) u85 85),Z1911,Z1911⟩,⟨(R u124 Z3113 124),(R (R Z7831 u104 104) u116 116),(R u124 Z3113 124),(R u124 Z3113 124)⟩,(R (R Z4894 u48 48) u112 112)⟩,⟨⟨(R (R u20 Z995 20) u24 24),Z6460,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2150,(R (R Z7080 u85 85) u118 118),Z2150,Z2150⟩,Z3321,Z5119⟩⟩,⟨⟨⟨(R u20 Z158 20),Z5657,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R (R Z1494 u85 85) u94 94),Z6700,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u113 Z2531 113),(R Z7445 u85 85),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3690⟩,⟨⟨Z478,(R (R Z5857 u48 48) u112 112),Z478,Z478⟩,⟨Z1813,(R (R Z6845 u68 68) u116 116),Z1813,Z1813⟩,⟨(R u49 Z2914 49),Z7678,(R u49 Z2914 49),(R u49 Z2914 49)⟩,(R (R Z4636 u48 48) u112 112)⟩,⟨⟨(R u15 Z727 15),Z6148,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2001,(R Z6977 u70 70),Z2001,Z2001⟩,(R u127 Z3164 127),(R Z4966 u76 76)⟩,⟨⟨Z1256,(R Z6560 u116 116),Z1256,Z1256⟩,⟨Z2229,Z7114,Z2229,Z2229⟩,Z3412,Z5156⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R Z5724 u38 38),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u30 (R Z1526 u22 22) 30),(R (R Z6725 u68 68) u70 70),(R u30 (R Z1526 u22 22) 30),(R u30 (R Z1526 u22 22) 30)⟩,⟨(R u49 Z2597 49),(R (R Z7483 u85 85) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3737⟩,⟨⟨(R u15 Z518 15),(R Z5984 u68 68),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1830,(R Z6870 u68 68),Z1830,Z1830⟩,⟨Z2984,(R Z7753 u104 104),Z2984,Z2984⟩,Z4762⟩,⟨⟨(R u79 Z753 79),(R Z6268 u104 104),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R Z7013 u70 70) u116 116),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,(R (R Z3229 u94 94) u118 118),(R Z5002 u76 76)⟩,⟨⟨Z1298,Z6599,Z1298,Z1298⟩,⟨Z2326,(R (R Z7155 u104 104) u116 116),Z2326,Z2326⟩,Z3521,(R (R Z5460 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5547 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1371,(R (R Z6643 u104 104) u116 116),Z1371,Z1371⟩,⟨(R (R Z2374 u38 38) u48 48),Z7326,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,Z3614⟩,⟨⟨Z364,(R (R (R Z5792 u38 38) u48 48) u112 112),Z364,Z364⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6780 u68 68) u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z7621 u118 118),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3814⟩,⟨⟨Z590,(R (R Z6044 u70 70) u85 85),Z590,Z590⟩,⟨Z1891,(R (R Z6899 u70 70) u118 118),Z1891,Z1891⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7798 u104 104),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,(R Z4870 u38 38)⟩,⟨⟨(R u20 Z922 20),(R Z6423 u104 104),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2138,Z7055,Z2138,Z2138⟩,(R u63 Z3266 63),Z5088⟩⟩,⟨⟨⟨Z88,(R (R Z5604 u48 48) u112 112),Z88,Z88⟩,⟨(R u20 Z1408 20),Z6675,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7397 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3651⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5819 u48 48) u106 106) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1786,(R Z6821 u68 68),Z1786,Z1786⟩,⟨(R u127 Z2846 127),(R Z7653 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3875⟩,⟨⟨(R u30 Z688 30),(R Z6100 u70 70),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1919,(R (R Z6945 u70 70) u85 85),Z1919,Z1919⟩,⟨(R u124 (R Z3121 u116 116) 124),Z7839,(R u124 (R Z3121 u116 116) 124),(R u124 (R Z3121 u116 116) 124)⟩,(R Z4906 u76 76)⟩,⟨⟨(R Z1154 u24 24),(R Z6483 u116 116),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2154,Z7098,Z2154,Z2154⟩,Z3326,Z5128⟩⟩,⟨⟨⟨Z163,Z5671,Z163,Z163⟩,⟨(R u30 Z1501 30),(R Z6708 u116 116),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u49 Z2542 49),(R Z7449 u85 85),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3696⟩,⟨⟨Z483,(R (R Z5870 u48 48) u112 112),Z483,Z483⟩,⟨Z1818,(R Z6851 u68 68),Z1818,Z1818⟩,⟨(R u113 Z2940 113),(R Z7683 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R (R Z4696 u48 48) u112 112)⟩,⟨⟨(R u15 Z741 15),(R Z6159 u116 116),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2016,(R Z6992 u70 70),Z2016,Z2016⟩,Z3183,(R (R Z4970 u38 38) u76 76)⟩,⟨⟨Z1264,Z6567,Z1264,Z1264⟩,⟨Z2240,Z7129,Z2240,Z2240⟩,Z3418,Z5171⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z5739 u48 48) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z6729 u68 68) u70 70) u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),(R (R Z7488 u85 85) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3745⟩,⟨⟨(R u79 Z550 79),(R Z5996 u68 68),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1834,(R (R Z6876 u68 68) u118 118),Z1834,Z1834⟩,⟨(R Z2989 u60 60),Z7758,(R Z2989 u60 60),(R Z2989 u60 60)⟩,(R (R Z4809 u48 48) u112 112)⟩,⟨⟨(R u15 Z759 15),(R Z6284 u116 116),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2095,(R (R Z7017 u70 70) u104 104),Z2095,Z2095⟩,(R u63 Z3247 63),(R Z5011 u76 76)⟩,⟨⟨(R u82 Z1316 82),Z6608,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2331,(R Z7160 u116 116),Z2331,Z2331⟩,Z3536,(R (R Z5505 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5558 u38 38),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1389,(R Z6651 u104 104),Z1389,Z1389⟩,⟨Z2394,Z7338,Z2394,Z2394⟩,Z3620⟩,⟨⟨(R Z379 u24 24),(R (R Z5799 u38 38) u106 106),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1735 u38 38),(R (R (R Z6790 u68 68) u85 85) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7628 u118 118),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3830⟩,⟨⟨(R u15 Z633 15),(R Z6072 u70 70),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1896 u38 38),(R (R Z6925 u70 70) u104 104),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3061 127),(R (R Z7815 u116 116) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4876 u106 106)⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z6439 u116 116),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2142,Z7063,Z2142,Z2142⟩,(R u127 Z3292 127),Z5103⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5625 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u124 Z1427 124),(R Z6683 u118 118),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u49 Z2514 49),(R Z7424 u85 85),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3665⟩,⟨⟨(R u65 Z452 65),(R (R Z5832 u48 48) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1797,(R (R Z6826 u68 68) u116 116),Z1797,Z1797⟩,⟨(R u127 Z2852 127),(R Z7667 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3885⟩,⟨⟨Z704,Z6123,Z704,Z704⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z6964 u70 70) u104 104),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u63 Z3128 63),(R (R Z7846 u116 116) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4910 u76 76)⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),Z6540,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2191,Z7102,Z2191,Z2191⟩,Z3375,Z5137⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z5689 u48 48) u106 106) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u30 Z1507 30),(R (R Z6713 u68 68) u70 70),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u49 Z2547 49),(R Z7463 u85 85),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3716⟩,⟨⟨Z502,(R Z5942 u116 116),Z502,Z502⟩,⟨Z1822,(R Z6857 u68 68),Z1822,Z1822⟩,⟨(R u113 Z2952 113),(R Z7734 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z4744 u76 76) u106 106)⟩,⟨⟨(R u79 Z745 79),Z6167,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2027 u104 104),(R Z6997 u70 70),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u30 Z3196 30),(R (R Z4982 u38 38) u76 76)⟩,⟨⟨(R Z1282 u81 81),Z6580,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2257,(R Z7134 u116 116),Z2257,Z2257⟩,Z3437,(R (R Z5179 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z5754 u38 38) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6735 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2645 u116 116),Z7593,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3763⟩,⟨⟨(R u79 Z557 79),(R Z6008 u68 68),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1838,(R Z6880 u68 68),Z1838,Z1838⟩,⟨(R u124 Z2995 124),(R Z7764 u118 118),(R u124 Z2995 124),(R u124 Z2995 124)⟩,(R Z4829 u38 38)⟩,⟨⟨(R u15 Z764 15),(R Z6316 u85 85),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2108,(R (R Z7021 u70 70) u104 104),Z2108,Z2108⟩,(R u127 Z3251 127),(R Z5020 u76 76)⟩,⟨⟨Z1324,(R Z6619 u116 116),Z1324,Z1324⟩,⟨Z2344,(R Z7164 u116 116),Z2344,Z2344⟩,Z3553,Z5521⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21163 ok21163)
