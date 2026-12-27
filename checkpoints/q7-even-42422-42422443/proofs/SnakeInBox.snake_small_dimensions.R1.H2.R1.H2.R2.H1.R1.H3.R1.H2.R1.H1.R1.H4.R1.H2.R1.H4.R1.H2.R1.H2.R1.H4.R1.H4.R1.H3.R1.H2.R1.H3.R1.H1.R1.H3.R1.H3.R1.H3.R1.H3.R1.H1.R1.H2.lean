import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s19375 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 900805692213133336) (lf 90117) (lf 90117)) (node (lf 10994736881380318601250) (lf 105015306682418) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 64327135043605) (lf 9002920916466635718676) (lf 64327135043605) (lf 64327135043605)) (lf 3350935)) (node (node (lf 79174032212100) (lf 7896134290838605381660) (lf 79174032212100) (lf 79174032212100)) (node (lf 101717107957911) (lf 972852292208590856) (lf 101717107957911) (lf 101717107957911)) (node (lf 942183) (lf 7231889380094826070054) (lf 942183) (lf 942183)) (lf 3408215)) (node (node (lf 99516339626117) (lf 900822192135667770) (lf 99516339626117) (lf 99516339626117)) (node (lf 1613893) (lf 9003074032256896827400) (lf 1613893) (lf 1613893)) (node (lf 15772246187) (lf 972885277557686332) (lf 15772246187) (lf 15772246187)) (lf 819744752848519196)) (node (node (lf 1319067) (lf 105012487553032) (lf 1319067) (lf 1319067)) (node (lf 614469) (lf 945866977925742604) (lf 614469) (lf 614469)) (lf 16577880279) (lf 119857706909780))) (node (node (node (lf 1204363) (lf 131953475846168) (lf 1204363) (lf 1204363)) (node (lf 11745452175) (lf 1062957277017636932) (lf 11745452175) (lf 11745452175)) (node (lf 48934106603545) (lf 882796790993436708) (lf 48934106603545) (lf 48934106603545)) (lf 3440925)) (node (node (lf 13624369291) (lf 119858847760424) (lf 13624369291) (lf 13624369291)) (node (lf 12416639157) (lf 765686710423339016) (lf 12416639157) (lf 12416639157)) (node (lf 1990819) (lf 1098969576328626214) (lf 1990819) (lf 1990819)) (lf 3539307)) (node (node (lf 963870385950048390) (lf 1135017069340753992) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 127008023060679) (lf 4026826764) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194347) (lf 129749620686908) (lf 16175194347) (lf 16175194347)) (lf 10939433000)) (node (node (lf 4362346513) (lf 12818087948) (lf 4362346513) (lf 4362346513)) (node (lf 6241689613) (lf 747678904554389524) (lf 6241689613) (lf 6241689613)) (lf 8389615675) (lf 1134986279256260624))) (node (node (node (lf 10000343173) (lf 963880277192015896) (lf 10000343173) (lf 10000343173)) (node (lf 11289668611578869858322) (lf 828737101985054728) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 138003407855771) (lf 107756703416356) (lf 138003407855771) (lf 138003407855771)) (lf 3260715)) (node (node (lf 13892706443) (lf 963875879145439272) (lf 13892706443) (lf 13892706443)) (node (lf 68723839311931) (lf 972852292208787464) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443547845) (lf 1098969576328986662) (lf 16443547845) (lf 16443547845)) (lf 3539325)) (node (node (lf 10537361555) (lf 8855301948771138011194) (lf 10537361555) (lf 10537361555)) (node (lf 57729259986953) (lf 91266444738572) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852679251) (lf 8707836088069808390212) (lf 7852679251) (lf 7852679251)) (lf 100067639058486)) (node (node (lf 10773348921001831055364) (lf 860278798225293332) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7583948817) (lf 7969741118750436147220) (lf 7583948817) (lf 7583948817)) (lf 68727329366077) (lf 1134986279256391696))) (node (node (node (lf 13356032135) (lf 900818891990171676) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025331) (lf 7231790284410349322248) (lf 134702591025331) (lf 134702591025331)) (node (lf 16980353243) (lf 108858631045156) (lf 16980353243) (lf 16980353243)) (lf 3522881)) (node (node (lf 5570453523) (lf 837768498414829614) (lf 5570453523) (lf 5570453523)) (node (lf 35738222010401) (lf 9002902895471056437256) (lf 35738222010401) (lf 35738222010401)) (node (lf 13282128667113555558440) (lf 8117450199120411656248) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 1134996725959720976)) (node (node (lf 85837127663781805736280084) (lf 927851480038883400) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 972888033719779464) (lf 108856349261836) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1675403390463279188) (lf 1098989367538286666) (lf 1675403390463279188) (lf 1675403390463279188)) (lf 927848738507571264)) (node (node (lf 1035927981061849222) (lf 134153237332004) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933972369477) (lf 972858889278554132) (lf 48933972369477) (lf 48933972369477)) (lf 115457138689183988937637950) (lf 7896071233846752313360)))) (node (node (node (node (lf 155655) (lf 109955994943512) (lf 155655) (lf 155655)) (node (lf 12550758539) (lf 891817741928415288) (lf 12550758539) (lf 12550758539)) (node (lf 103367511432038939215151126) (lf 9002956945263654748180) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244301)) (node (node (lf 109960827576454) (lf 9298140883638609985564) (lf 109960827576454) (lf 109960827576454)) (node (lf 7010591510958326464662) (lf 1098953083654012936) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925349) (lf 828753594928267302) (lf 1925349) (lf 1925349)) (lf 3391835)) (node (node (lf 98966046916740) (lf 1135009372759359546) (lf 98966046916740) (lf 98966046916740)) (node (lf 125357748953282) (lf 81367887151116) (lf 125357748953282) (lf 125357748953282)) (node (lf 139104396091627) (lf 1098986069003108412) (lf 139104396091627) (lf 139104396091627)) (lf 900809546141335580)) (node (node (lf 1269911) (lf 860288693024784392) (lf 1269911) (lf 1269911)) (node (lf 6241738821) (lf 1062960569982205964) (lf 6241738821) (lf 6241738821)) (lf 16577650871) (lf 702640708586242064))) (node (node (node (lf 7158066364012550996100) (lf 981884780365135896) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218744414351) (lf 108864469794886) (lf 96218744414351) (lf 96218744414351)) (node (lf 1777879) (lf 91266444738596) (lf 1777879) (lf 1777879)) (lf 3440927)) (node (node (lf 1946263563) (lf 900819985864507432) (lf 1946263563) (lf 1946263563)) (node (lf 1531963) (lf 9002812823478508863496) (lf 1531963) (lf 1531963)) (node (lf 7315726437) (lf 882796793409601574) (lf 7315726437) (lf 7315726437)) (lf 3539313)) (node (node (lf 48932092846101) (lf 138550545711188) (lf 48932092846101) (lf 48932092846101)) (node (lf 8486430125394151096454) (lf 120952453365772) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943823) (lf 9002902928456405270596) (lf 16040943823) (lf 16040943823)) (lf 131954482479144)) (node (node (lf 12953329809) (lf 105015708942348) (lf 12953329809) (lf 12953329809)) (node (lf 131405532717255) (lf 81367887282196) (lf 131405532717255) (lf 131405532717255)) (lf 16980599019) (lf 7084252365015470014480))) (node (node (node (lf 1105927) (lf 138546787287064) (lf 1105927) (lf 1105927)) (node (lf 102816619602099) (lf 909801896485683208) (lf 102816619602099) (lf 102816619602099)) (node (lf 1126020317460381850) (lf 120952453562404) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3162419)) (node (node (lf 7600842263877932630150) (lf 109956800512040) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1423205656265465914) (lf 1098953083654209544) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7047274535) (lf 9002839868166017318962) (lf 7047274535) (lf 7047274535)) (lf 734172510832263184)) (node (node (lf 12550627475) (lf 9298059835337991585850) (lf 12550627475) (lf 12550627475)) (node (lf 57730333745221) (lf 97860561813516) (lf 57730333745221) (lf 57730333745221)) (node (lf 16846332147) (lf 9003002007648207601732) (lf 16846332147) (lf 16846332147)) (lf 109964250480712)) (node (node (lf 30239724216359) (lf 105014769303588) (lf 30239724216359) (lf 30239724216359)) (node (lf 7583899665) (lf 9002776801278559600660) (lf 7583899665) (lf 7583899665)) (lf 114852675792889672121417788) (lf 927840488949137424))) (node (node (node (lf 22541666164743) (lf 1135006072613863452) (lf 22541666164743) (lf 22541666164743)) (node (lf 134152768102578) (lf 7969660047360073564168) (lf 134152768102578) (lf 134152768102578)) (node (lf 778331) (lf 111057654333476) (lf 778331) (lf 778331)) (lf 3260741)) (node (node (lf 14161191059) (lf 864786791604420654) (lf 14161191059) (lf 14161191059)) (node (lf 96718788228421268288241696) (lf 8707773004689676255240) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742763) (lf 891813888269008952) (lf 7315742763) (lf 7315742763)) (lf 95668450738200)) (node (node (lf 121506572230805) (lf 981894675970031688) (lf 121506572230805) (lf 121506572230805)) (node (lf 118760746287240) (lf 6979813388) (lf 118760746287240) (lf 118760746287240)) (node (lf 16443662517) (lf 9003002015344788996178) (lf 16443662517) (lf 16443662517)) (lf 981891934036115520)) (node (node (lf 57727112241189) (lf 882810541465698342) (lf 57727112241189) (lf 57727112241189)) (node (lf 64327672045651) (lf 1098959680723976212) (lf 64327672045651) (lf 64327672045651)) (lf 2023663) (lf 900799095949033488)))) (node (node (node (node (lf 1138821) (lf 131948911853592) (lf 1138821) (lf 1138821)) (node (lf 1933482) (lf 118760074313788) (lf 1933482) (lf 1933482)) (node (lf 119311441649815) (lf 990873288862040084) (lf 119311441649815) (lf 119311441649815)) (lf 3277077)) (node (node (lf 1812045835) (lf 95663149137960) (lf 1812045835) (lf 1812045835)) (node (lf 9076653868811560468630) (lf 747672308961034248) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925351) (lf 8707691956389057855526) (lf 1925351) (lf 1925351)) (lf 3318163)) (node (node (lf 5838675991) (lf 963875885453852736) (lf 5838675991) (lf 5838675991)) (node (lf 125357547602052) (lf 945837291111350284) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175177957) (lf 1098987168514752572) (lf 16175177957) (lf 16175177957)) (lf 1080953531236483100)) (node (node (lf 1564823) (lf 909832137216704520) (lf 1564823) (lf 1564823)) (node (lf 7315480589) (lf 1098993765584617484) (lf 7315480589) (lf 7315480589)) (lf 16443449529) (lf 819734300642705424))) (node (node (node (lf 2483101701) (lf 102260219002904) (lf 2483101701) (lf 2483101701)) (node (lf 1974447) (lf 115461539561554) (lf 1974447) (lf 1974447)) (node (lf 104576584825608357357895706) (lf 1098976173398310948) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3227941)) (node (node (lf 3154255887) (lf 864793387331960872) (lf 3154255887) (lf 3154255887)) (node (lf 138001260109979) (lf 7453313342881852227592) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852630117) (lf 7748542329347709157414) (lf 7852630117) (lf 7852630117)) (lf 3342709)) (node (node (lf 84628054252200188107210772) (lf 7379562420672666271798) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4899528773) (lf 765703198936973324) (lf 4899528773) (lf 4899528773)) (node (lf 16040714415) (lf 909834883848290372) (lf 16040714415) (lf 16040714415)) (lf 837765199141748782)) (node (node (lf 319523) (lf 111063492804620) (lf 319523) (lf 319523)) (node (lf 130855776895118) (lf 972858889278357524) (lf 130855776895118) (lf 130855776895118)) (lf 16846315707) (lf 819734300642836496))) (node (node (node (lf 9597689991) (lf 900805692213231644) (lf 9597689991) (lf 9597689991)) (node (lf 133603213615283) (lf 74773770108936) (lf 133603213615283) (lf 133603213615283)) (node (lf 51133398294557) (lf 909834881834975268) (lf 51133398294557) (lf 51133398294557)) (lf 3277113)) (node (node (lf 9731956873) (lf 1135017065582231592) (lf 9731956873) (lf 9731956873)) (node (lf 532543) (lf 7969876220142187741192) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 9002902918560800620594) (lf 16577781959) (lf 16577781959)) (lf 98966986424336)) (node (node (lf 14698373275) (lf 7600959383852160712768) (lf 14698373275) (lf 14698373275)) (node (lf 5973286921) (lf 882806686598234124) (lf 5973286921) (lf 5973286921)) (node (lf 16577880243) (lf 945864780378947654) (lf 16577880243) (lf 16577880243)) (lf 864791194952532022)) (node (node (lf 88859811120682653817520134) (lf 107764957872164) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102158438020455122562727954) (lf 8117396136133673811988) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 139104664527069) (lf 1135006071808557072))) (node (node (node (lf 40134926016521) (lf 7379562406379015110684) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339772796967) (lf 9002677715489687502856) (lf 31339772796967) (lf 31339772796967)) (node (lf 14765719712) (lf 118754235842596) (lf 14765719712) (lf 14765719712)) (lf 3211591)) (node (node (lf 14161240211) (lf 927837186387722286) (lf 14161240211) (lf 14161240211)) (node (lf 106115624272032) (lf 972852293282758664) (lf 106115624272032) (lf 106115624272032)) (node (lf 109412288176133265261412394) (lf 8707836081472738623544) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 113262784528408)) (node (node (lf 120956816408724) (lf 8855419050058031251528) (lf 120956816408724) (lf 120956816408724)) (node (lf 6107521035) (lf 945863679390810124) (lf 6107521035) (lf 6107521035)) (node (lf 16443547829) (lf 9003074076237361938520) (lf 16443547829) (lf 16443547829)) (lf 927851487487967304)) (node (node (lf 31338833158153) (lf 105014501376038) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327135158293) (lf 882786897804951572) (lf 64327135158293) (lf 64327135158293)) (lf 8658067569) (lf 927820693713305616)))) (node (node (node (node (lf 1138823) (lf 102266661453848) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594852390) (lf 909834889686761540) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1108004270018969750) (lf 9003074038853966594068) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3424537)) (node (node (lf 80396297311661228071944203) (lf 109963242962984) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 31339772715033) (lf 8117315064743311228936) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990891) (lf 909818389160493094) (lf 1990891) (lf 1990891)) (lf 3342691)) (node (node (lf 14429642899) (lf 109963243061320) (lf 14429642899) (lf 14429642899)) (node (lf 98531217821732469624815622) (lf 1098959680723648524) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584210991) (lf 118754235842620) (lf 7584210991) (lf 7584210991)) (lf 102265520603176)) (node (node (lf 2214830097) (lf 105012488110088) (lf 2214830097) (lf 2214830097)) (node (lf 893021) (lf 1062970465587003404) (lf 893021) (lf 893021)) (lf 16510550200) (lf 927820693310210064))) (node (node (node (lf 4630618117) (lf 1080969471201902616) (lf 4630618117) (lf 4630618117)) (node (lf 1974417) (lf 134148204068959) (lf 1974417) (lf 1974417)) (node (lf 121510733439131) (lf 990893079265738788) (lf 121510733439131) (lf 121510733439131)) (lf 3162407)) (node (node (lf 9731956871) (lf 1135009369000722472) (lf 9731956871) (lf 9731956871)) (node (lf 1126004372998078618) (lf 8707691939896383438856) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852564517) (lf 8707836071577133973542) (lf 7852564517) (lf 7852564517)) (lf 3219847)) (node (node (lf 1269787) (lf 7896107283534492270646) (lf 1269787) (lf 1269787)) (node (lf 7047028807) (lf 882796790993436684) (lf 7047028807) (lf 7047028807)) (node (lf 13577380161132323242088) (lf 945863680867319876) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 95668451049518)) (node (node (lf 1400995) (lf 12818645004) (lf 1400995) (lf 1400995)) (node (lf 925775) (lf 6789149498030877360148) (lf 925775) (lf 925775)) (lf 9298289549712696230074) (lf 927820693310341136))) (node (node (node (lf 11208351879) (lf 1134992876326158364) (lf 11208351879) (lf 11208351879)) (node (lf 8929043885775664726162) (lf 6124985639985762959368) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8389369941) (lf 107759119400996) (lf 8389369941) (lf 8389369941)) (lf 3408193)) (node (node (lf 3422724115) (lf 1080981565829988392) (lf 3422724115) (lf 3422724115)) (node (lf 1564859) (lf 9002893888271801679880) (lf 1564859) (lf 1564859)) (node (lf 62129453998121) (lf 7305793459875714990136) (lf 62129453998121) (lf 62129453998121)) (lf 927831143100301328)) (node (node (lf 33537050976269) (lf 1080969471202066496) (lf 33537050976269) (lf 33537050976269)) (node (lf 110514274869385) (lf 990893079265738764) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224480056519836713138) (lf 8707809069770579001418) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1135007172595253302)) (node (node (lf 127005875298439) (lf 118760074313764) (lf 127005875298439) (lf 127005875298439)) (node (lf 981902380672499858) (lf 882786895388966932) (lf 981902380672499858) (lf 981902380672499858)) (lf 139104597410012) (lf 9297996761853464100880))) (node (node (node (lf 79791760605869319544422404) (lf 900805693018800156) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 93694038668630720082395158) (lf 882780298319003656) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 843877) (lf 1098999263142838308) (lf 843877) (lf 843877)) (lf 3293523)) (node (node (lf 10182728842672787832836) (lf 864791196093382710) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1614019) (lf 8707854069482969071624) (lf 1614019) (lf 1614019)) (node (lf 16040943819) (lf 1098979471933636664) (lf 16040943819) (lf 16040943819)) (lf 131954482479128)) (node (node (lf 221207) (lf 1080983764853276756) (lf 221207) (lf 221207)) (node (lf 981897982089117834) (lf 1062957271447273484) (lf 981897982089117834) (lf 981897982089117834)) (lf 2023667) (lf 1080973874818842696)) (node (node (lf 1400875) (lf 891817740988891178) (lf 1400875) (lf 1400875)) (node (lf 64327403610133) (lf 8707754996888236507156) (lf 64327403610133) (lf 64327403610133)) (lf 3187075) (lf 98966515712024))))) (node (node (node (node (node (lf 155653) (lf 1134992876326060056) (lf 155653) (lf 155653)) (node (lf 10994736874783047434250) (lf 1062954527366152242) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102762974726248130400518164) (lf 7969939277134040809492) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3211529)) (node (node (lf 900799099506311300) (lf 8855364982673246896156) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 135802102669491) (lf 990866690986508296) (lf 135802102669491) (lf 135802102669491)) (node (lf 942187) (lf 7453250308979743342630) (lf 942187) (lf 942187)) (lf 3424599)) (node (node (lf 810733704834072708) (lf 102266661666874) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 5704851525) (lf 81366276538380) (lf 5704851525) (lf 5704851525)) (node (lf 1941613) (lf 990899676335603772) (lf 1941613) (lf 1941613)) (lf 837759151358033948)) (node (node (lf 1319063) (lf 860278797419986952) (lf 1319063) (lf 1319063)) (node (lf 761931) (lf 972888576092618764) (lf 761931) (lf 761931)) (lf 16577880247) (lf 1080981571400237142))) (node (node (node (lf 1335435) (lf 837769590141796376) (lf 1335435) (lf 1335435)) (node (lf 11745419407) (lf 1098986074036666436) (lf 11745419407) (lf 11745419407)) (node (lf 48934106505241) (lf 909818389160312868) (lf 48934106505241) (lf 48934106505241)) (lf 3473693)) (node (node (lf 13624500363) (lf 131953475846184) (lf 13624500363) (lf 13624500363)) (node (lf 12953526455) (lf 9002776794681489833992) (lf 12953526455) (lf 12953526455)) (node (lf 1597603) (lf 7453367402570055188518) (lf 1597603) (lf 1597603)) (lf 3244397)) (node (node (lf 13745439023113) (lf 1080977172347093070) (lf 13745439023113) (lf 13745439023113)) (node (lf 118210990497927) (lf 107756703219724) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175194343) (lf 134148204068924) (lf 16175194343) (lf 16175194343)) (lf 117660831105064)) (node (node (lf 10805813393) (lf 105014500835340) (lf 10805813393) (lf 10805813393)) (node (lf 7315431437) (lf 765693303332306964) (lf 7315431437) (lf 7315431437)) (lf 8255266875) (lf 702640709391581200))) (node (node (node (lf 13221568645) (lf 1080973869248479256) (lf 13221568645) (lf 13221568645)) (node (lf 11289920815357227327522) (lf 74770817318920) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1126020867820241098) (lf 111055640952868) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3359023)) (node (node (lf 11745222791) (lf 1080969471201902632) (lf 11745222791) (lf 11745222791)) (node (lf 68723570860061) (lf 990866690986704904) (lf 68723570860061) (lf 68723570860061)) (node (lf 134156258156740) (lf 9002812842170206535722) (lf 134156258156740) (lf 134156258156740)) (lf 3383707)) (node (node (lf 10537361547) (lf 7600959380553625829434) (lf 10537361547) (lf 10537361547)) (node (lf 5973286981) (lf 1062940778772611084) (lf 5973286981) (lf 5973286981)) (node (lf 7852679219) (lf 9002983993249698086980) (lf 7852679219) (lf 7852679219)) (lf 102266662314042)) (node (node (lf 10773348921001831055364) (lf 882810540257738772) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 925769) (lf 747678908983590932) (lf 925769) (lf 925769)) (lf 68726792364093) (lf 783705505637187600))) (node (node (node (lf 7305658333200028598407) (lf 98966516170780) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702322573461) (lf 7305577260705321746440) (lf 134702322573461) (lf 134702322573461)) (node (lf 14832853149) (lf 1062958370958917668) (lf 14832853149) (lf 14832853149)) (lf 3547567)) (node (node (lf 10134659219) (lf 864790096179101742) (lf 10134659219) (lf 10134659219)) (node (lf 70922862567481) (lf 7748542312855034740744) (lf 70922862567481) (lf 70922862567481)) (node (lf 13282160193960348811304) (lf 882806689014251576) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 89620666875928)) (node (node (lf 85837127663781805736280076) (lf 8043708267617806041160) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 110514207752328) (lf 115454224334860) (lf 110514207752328) (lf 110514207752328)) (node (lf 13724936101522781798484) (lf 9002984000946279481426) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 105564055699520)) (node (node (lf 8486322024707295297670) (lf 860285396503117862) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327403610195) (lf 990873288056471572) (lf 64327403610195) (lf 64327403610195)) (lf 2056439) (lf 8855301925681393827856)))) (node (node (node (node (lf 155659) (lf 113254932480024) (lf 155659) (lf 155659)) (node (lf 15772115115) (lf 105015709335608) (lf 15772115115) (lf 15772115115)) (node (lf 103367511432038939215052822) (lf 972858890352525332) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3293453)) (node (node (lf 109960827576452) (lf 9298239962830412316700) (lf 109960827576452) (lf 109960827576452)) (node (lf 9076653869361651925158) (lf 6272640657369000624136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990885) (lf 7231952430489609371686) (lf 1990885) (lf 1990885)) (lf 3440987)) (node (node (lf 98966516703364) (lf 900825490670551104) (lf 98966516703364) (lf 98966516703364)) (node (lf 109964384813188) (lf 882786895388639244) (lf 109964384813188) (lf 109964384813188)) (node (lf 16175177963) (lf 972886377069330492) (lf 16175177963) (lf 16175177963)) (lf 900827138327379996)) (node (node (lf 1269903) (lf 105012487749640) (lf 1269903) (lf 1269903)) (node (lf 7315480645) (lf 1098989367538040844) (lf 7315480645) (lf 7315480645)) (lf 16577896665) (lf 79167521751056))) (node (node (node (lf 1089541) (lf 1135007169977434136) (lf 1089541) (lf 1089541)) (node (lf 8781505959233624260750) (lf 1062958376529264710) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1777865) (lf 1062940778772611108) (lf 1777865) (lf 1777865)) (lf 3490079)) (node (node (lf 1946296333) (lf 927841584031383592) (lf 1946296333) (lf 1946296333)) (node (lf 33539064487979) (lf 828737102253850632) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852597349) (lf 8707745999584586399782) (lf 7852597349) (lf 7852597349)) (lf 3178869)) (node (node (lf 48932092846089) (lf 1135039059573309552) (lf 48932092846089) (lf 48932092846089)) (node (lf 8486466154191170060422) (lf 6979616780) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943791) (lf 7748542345840383574084) (lf 16040943791) (lf 16040943791)) (lf 138549404860456)) (node (node (lf 1319057) (lf 12818284556) (lf 1319057) (lf 1319057)) (node (lf 131405532684431) (lf 882786895388770324) (lf 131405532684431) (lf 131405532684431)) (lf 16980599003) (lf 7379400270195359711248))) (node (node (node (lf 2617319431) (lf 98966515810332) (lf 2617319431) (lf 2617319431)) (node (lf 100617462112403) (lf 945830694041518088) (lf 100617462112403) (lf 100617462112403)) (node (lf 1810525) (lf 6979813412) (lf 1810525) (lf 1810525)) (lf 3227955)) (node (node (lf 1187857) (lf 963880277192015912) (lf 1187857) (lf 1187857)) (node (lf 1423205656064114716) (lf 7305793433487435923464) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 6912794663) (lf 1098976173398392882) (lf 6912794663) (lf 6912794663)) (lf 89619861667856)) (node (node (lf 14698111123) (lf 1080966172667183162) (lf 14698111123) (lf 14698111123)) (node (lf 48933166948361) (lf 97863514603532) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443662547) (lf 1062957271447568452) (lf 16443662547) (lf 16443662547)) (lf 131953476264048)) (node (node (lf 30239724199943) (lf 105015306240036) (lf 30239724199943) (lf 30239724199943)) (node (lf 50033618231379) (lf 7231952420594004721684) (lf 50033618231379) (lf 50033618231379)) (lf 139105067245805) (lf 98965710864400))) (node (node (node (lf 40133852209159) (lf 7379535384781250838556) (lf 40133852209159) (lf 40133852209159)) (node (lf 134152566751380) (lf 8117233999950018412552) (lf 134152566751380) (lf 134152566751380)) (node (lf 778327) (lf 1062960569982205988) (lf 778327) (lf 778327)) (lf 3293509)) (node (node (lf 12013723795) (lf 9298023799943902789678) (lf 12013723795) (lf 12013723795)) (node (lf 11806492703664705601568) (lf 8117513223126915891208) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449960491) (lf 7969903268128231079992) (lf 7449960491) (lf 7449960491)) (lf 12080930840)) (node (node (lf 121506840682645) (lf 1080973869248577608) (lf 121506840682645) (lf 121506840682645)) (node (lf 1663051) (lf 129749620326412) (lf 1663051) (lf 1663051)) (node (lf 139104664576181) (lf 1098993765584797778) (lf 139104664576181) (lf 139104664576181)) (lf 1080971125838446656)) (node (node (lf 31338833174537) (lf 891817740720455718) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132995624981) (lf 7748515297854340235284) (lf 51132995624981) (lf 51132995624981)) (lf 2023615) (lf 8043681215233716191248)))) (node (node (node (node (lf 1204357) (lf 138546786926616) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 120959097602108) (lf 1433647) (lf 1433647)) (node (lf 1108004270019068102) (lf 9003001981259928535060) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3293461)) (node (node (lf 2885787659) (lf 100067638165544) (lf 2885787659) (lf 2885787659)) (node (lf 1515577) (lf 7231871349203642138632) (lf 1515577) (lf 1515577)) (node (lf 1990887) (lf 9002839861568947552294) (lf 1990887) (lf 1990887)) (lf 3514795)) (node (node (lf 3691175955) (lf 1080969475765698624) (lf 3691175955) (lf 3691175955)) (node (lf 1630279) (lf 972858889278226444) (lf 1630279) (lf 1630279)) (node (lf 16980517101) (lf 111057654333500) (lf 16980517101) (lf 16980517101)) (lf 1134996726765027356)) (node (node (lf 1564815) (lf 945860934235734024) (lf 1564815) (lf 1564815)) (node (lf 761925) (lf 118754235842572) (lf 761925) (lf 761925)) (lf 16510779608) (lf 837748699420622864))) (node (node (node (lf 4630585349) (lf 1135009369000722456) (lf 4630585349) (lf 4630585349)) (node (lf 16174669969) (lf 118760074444888) (lf 16174669969) (lf 16174669969)) (node (lf 104576584825607806998102042) (lf 101159096746020) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3260709)) (node (node (lf 5301739535) (lf 900822184887795752) (lf 5301739535) (lf 5301739535)) (node (lf 138001260044443) (lf 7969822176946659196936) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315693637) (lf 909818391173873702) (lf 7315693637) (lf 7315693637)) (lf 3252619)) (node (node (lf 84628054252196339615170568) (lf 9298023804341949300790) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 57729259987013) (lf 801731996492808204) (lf 57729259987013) (lf 57729259987013)) (node (lf 8855513644349823500462) (lf 8707773037675025088580) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 864786796906020910)) (node (node (lf 352291) (lf 115461539381260) (lf 352291) (lf 352291)) (node (lf 130855776862350) (lf 81370840072212) (lf 130855776862350) (lf 130855776862350)) (lf 16846250203) (lf 837748699420753936))) (node (node (node (lf 10134560903) (lf 85767544438812) (lf 10134560903) (lf 10134560903)) (node (lf 102816619585683) (lf 1062924286097981448) (lf 102816619585683) (lf 102816619585683)) (node (lf 8389369947) (lf 945863679390810148) (lf 8389369947) (lf 8389369947)) (lf 3277117)) (node (node (lf 10805715081) (lf 1080977167783411752) (lf 10805715081) (lf 10805715081)) (node (lf 516151) (lf 8117450172732132589576) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 1098976173398753330) (lf 16577781927) (lf 16577781927)) (lf 864780748316999696)) (node (node (lf 8043618171440365453450) (lf 900825484228100160) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7047028745) (lf 909828284765110284) (lf 7047028745) (lf 7047028745)) (node (lf 16846315731) (lf 972886378143219782) (lf 16846315731) (lf 16846315731)) (lf 900827140072210486)) (node (node (lf 100617059360903) (lf 108864469516324) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438020456222074355730) (lf 828743702276407316) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 139105000128748) (lf 7084369458605781860368))) (node (node (node (lf 40134926082057) (lf 864776895999770652) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339772698647) (lf 747672307484622856) (lf 31339772698647) (lf 31339772698647)) (node (lf 14765719712) (lf 1062968266563715108) (lf 14765719712) (lf 14765719712)) (lf 3293511)) (node (node (lf 14161436819) (lf 963865983540953134) (lf 14161436819) (lf 14161436819)) (node (lf 565315) (lf 8707836055084459556872) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 990893080071340088) (lf 16040960235) (lf 16040960235)) (lf 13086916632)) (node (node (lf 120957017759892) (lf 9298239987019668127816) (lf 120957017759892) (lf 120957017759892)) (node (lf 58829174300683) (lf 972885277557686284) (lf 58829174300683) (lf 58829174300683)) (node (lf 139104664461493) (lf 1098999263142936668) (lf 139104664461493) (lf 139104664461493)) (lf 109964249694280)) (node (node (lf 57728185999397) (lf 1062954526560845862) (lf 57728185999397) (lf 57728185999397)) (node (lf 51133264076869) (lf 8707745989688981749780) (lf 51133264076869) (lf 51133264076869)) (lf 8658067521) (lf 8855364976076177129488)))) (node (node (node (node (lf 1204359) (lf 105565196386328) (lf 1204359) (lf 1204359)) (node (lf 11142328850567594852366) (lf 945863686705791044) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1108003719927611542) (lf 765703198936973348) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3490073)) (node (node (lf 11476787339) (lf 113261777895464) (lf 11476787339) (lf 11476787339)) (node (lf 35737953443865) (lf 747672311913824264) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925315) (lf 972868784883204134) (lf 1925315) (lf 1925315)) (lf 3178857)) (node (node (lf 12282159239) (lf 963880283500363848) (lf 12282159239) (lf 12282159239)) (node (lf 118211393167559) (lf 91262015537164) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449960527) (lf 1098997064119550012) (lf 7449960527) (lf 7449960527)) (lf 105564055535656)) (node (node (lf 4362346525) (lf 1062954524547579912) (lf 4362346525) (lf 4362346525)) (node (lf 761869) (lf 129749620686860) (lf 761869) (lf 761869)) (lf 16376332472) (lf 79170474541072))) (node (node (node (lf 2483200005) (lf 1135012667535654936) (lf 2483200005) (lf 2483200005)) (node (lf 131954281660560) (lf 666607512983797768) (lf 131954281660560) (lf 131954281660560)) (node (lf 138003542139083) (lf 101162049536036) (lf 138003542139083) (lf 138003542139083)) (lf 3326247)) (node (node (lf 11745239183) (lf 900825483422728232) (lf 11745239183) (lf 11745239183)) (node (lf 1126004372998013082) (lf 882780298319200264) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6778560549) (lf 9002983976757023670310) (lf 6778560549) (lf 6778560549)) (lf 3391869)) (node (node (lf 3959660571) (lf 8855337975369133785142) (lf 3959660571) (lf 3959660571)) (node (lf 4899528713) (lf 909818389160312844) (lf 4899528713) (lf 4899528713)) (node (lf 16175194349) (lf 8707809066472044118084) (lf 16175194349) (lf 16175194349)) (lf 981880387217866798)) (node (node (lf 1466531) (lf 129755190755340) (lf 1466531) (lf 1466531)) (node (lf 647185) (lf 747678906030800916) (lf 647185) (lf 647185)) (lf 2072701) (lf 79170474672144))) (node (node (node (lf 13355835527) (lf 819754098697355292) (lf 13355835527) (lf 13355835527)) (node (lf 8929061900174174208146) (lf 6272559592575707807752) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6241820701) (lf 1062957271447273508) (lf 6241820701) (lf 6241820701)) (lf 3440961)) (node (node (lf 5570207763) (lf 1135024762163740712) (lf 5570207763) (lf 5570207763)) (node (lf 1564855) (lf 7748524298456525225992) (lf 1564855) (lf 1564855)) (node (lf 13282160193960349040712) (lf 7453367412465659838520) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 927848735286345744)) (node (node (lf 51129237020685) (lf 1135012667535818816) (lf 51129237020685) (lf 51129237020685)) (node (lf 119310502125705) (lf 101162049536012) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007157) (lf 972888577166475338) (lf 2007157) (lf 2007157)) (lf 864793393975787578)) (node (node (lf 819750800901554310) (lf 120959097602084) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1089988771729391762) (lf 891794094777925652) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1056891) (lf 7379562399781945344016))) (node (node (node (lf 79791760605869320014209028) (lf 8043681221830785957916) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 93696104730989123407855638) (lf 891787497707962376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 876645) (lf 129749620686884) (lf 876645) (lf 876645)) (lf 3342675)) (node (node (lf 10182981044251920580612) (lf 900819993112412214) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1630403) (lf 9003001974662858768392) (lf 1630403) (lf 1630403)) (node (lf 16040943787) (lf 891820483057057852) (lf 16040943787) (lf 16040943787)) (lf 89620666974236)) (node (node (lf 221199) (lf 1135039055815114836) (lf 221199) (lf 221199)) (node (lf 1053955576127045770) (lf 1098986069003108364) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 2023655) (lf 1080977171206242382)) (node (node (lf 58827831894059) (lf 105014769811498) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327672045637) (lf 9002902902068126203924) (lf 64327672045637) (lf 64327672045637)) (lf 3219847) (lf 819740897712504856))))) (node (node (node (node (node (lf 286725) (lf 12079923224) (lf 286725) (lf 286725)) (node (lf 10994736881380117200906) (lf 105015708975160) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1761367) (lf 8117513229723985657876) (lf 1761367) (lf 1761367)) (lf 3293449)) (node (node (lf 900799099506311300) (lf 1080949679992766492) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101717107859607) (lf 74773770305544) (lf 101717107859607) (lf 101717107859607)) (node (lf 106994141370981130044981282) (lf 7453286337776762372134) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3539287)) (node (node (lf 85771907383428) (lf 963872586918969402) (lf 85771907383428) (lf 85771907383428)) (node (lf 97926681115941660810297348) (lf 747678904554258444) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389533805) (lf 107759119401020) (lf 8389533805) (lf 8389533805)) (lf 864780749122306076)) (node (node (lf 1319055) (lf 860280996443275272) (lf 1319055) (lf 1319055)) (node (lf 893003) (lf 990902974870536204) (lf 893003) (lf 893003)) (lf 16577781975) (lf 1135024764781297750))) (node (node (node (lf 1335443) (lf 900819985864507416) (lf 1335443) (lf 1335443)) (node (lf 16040452263) (lf 909835989198389318) (lf 16040452263) (lf 16040452263)) (node (lf 48933972287513) (lf 972868784883023908) (lf 48933972287513) (lf 48933972287513)) (lf 3490077)) (node (node (lf 909820593553129611) (lf 138550545711144) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 12953526453) (lf 801715504489578504) (lf 12953526453) (lf 12953526453)) (node (lf 8929278100447367282850) (lf 7748515307749944885286) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3285391)) (node (node (lf 31337759285257) (lf 119858847760468) (lf 31337759285257) (lf 31337759285257)) (node (lf 8486466157489772093634) (lf 111055640756236) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175194319) (lf 7969885260326791331908) (lf 16175194319) (lf 16175194319)) (lf 119857706909736)) (node (node (lf 12953329821) (lf 105014769303564) (lf 12953329821) (lf 12953329821)) (node (lf 1695823) (lf 801722100888141844) (lf 1695823) (lf 1695823)) (lf 8255135803) (lf 810733704497561616))) (node (node (node (lf 13221666949) (lf 1080977167783411736) (lf 13221666949) (lf 13221666949)) (node (lf 11289920813158002606098) (lf 882780298318807048) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 990912328639266970) (lf 115454224334884) (lf 990912328639266970) (lf 990912328639266970)) (lf 3440943)) (node (node (lf 13892706439) (lf 1135012667535654952) (lf 13892706439) (lf 13892706439)) (node (lf 68723839311901) (lf 74773770502152) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892455) (lf 882798992432857130) (lf 1892455) (lf 1892455)) (lf 3506559)) (node (node (lf 12550643867) (lf 900822185693216826) (lf 12550643867) (lf 12550643867)) (node (lf 7047028805) (lf 1098969576328445964) (lf 7047028805) (lf 7047028805)) (node (lf 7718199347) (lf 990899677141106756) (lf 7718199347) (lf 7718199347)) (lf 105565197197376)) (node (node (lf 1315106069256880132) (lf 105013293416468) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 598033) (lf 8707610881700160389140) (lf 598033) (lf 598033)) (lf 114852675792889672658419772) (lf 864790094165835792))) (node (node (node (lf 1122313) (lf 963869286773473308) (lf 1122313) (lf 1122313)) (node (lf 134702591025301) (lf 7453151213295266594824) (lf 134702591025301) (lf 134702591025301)) (node (lf 16980353181) (lf 945866977925742628) (lf 16980353181) (lf 16980353181)) (lf 3178821)) (node (node (lf 10403094675) (lf 98967724130350) (lf 10403094675) (lf 10403094675)) (node (lf 11806208975238779568160) (lf 7969903241739952013320) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282160193960214593576) (lf 8707746009480191049784) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 10939072536)) (node (node (lf 85837127663780156267462668) (lf 8855365006862502707272) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 972888033719779464) (lf 118753161871372) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1675407238955302996) (lf 990907373722501202) (lf 1675407238955302996) (lf 1675407238955302996)) (lf 107215269298240)) (node (node (lf 31338833174565) (lf 860288695038050342) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933972369429) (lf 81370840268820) (lf 48933972369429) (lf 48933972369429)) (lf 2056431) (lf 9298023783451228373008)))) (node (node (node (node (lf 77978150488493595035746308) (lf 5637472280) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633913991695749628042) (lf 107764957872188) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119311441748167) (lf 8707836061681529323540) (lf 119311441748167) (lf 119311441748167)) (lf 3457297)) (node (node (lf 1138699) (lf 98967723819048) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651925142) (lf 6567788562548890320904) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876163) (lf 7969822193439333613606) (lf 1876163) (lf 1876163)) (lf 3490139)) (node (node (lf 1237015) (lf 927847088434823232) (lf 1237015) (lf 1237015)) (node (lf 1026930679425286276) (lf 891794094777597964) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16980484331) (lf 990900775847247932) (lf 16980484331) (lf 16980484331)) (lf 89620667334684)) (node (node (lf 1564827) (lf 882810539452432392) (lf 1564827) (lf 1564827)) (node (lf 5033730061) (lf 115455700910092) (lf 5033730061) (lf 5033730061)) (lf 16577896633) (lf 783705503086870544))) (node (node (node (lf 872488965) (lf 864793387331960856) (lf 872488965) (lf 872488965)) (node (lf 1581231) (lf 1098987173548294214) (lf 1581231) (lf 1581231)) (node (lf 1794139) (lf 1098969576328445988) (lf 1794139) (lf 1794139)) (lf 3178789)) (node (node (lf 9887580933094851559428) (lf 1080963973643681832) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33539064487963) (lf 7231952413996934955016) (lf 33539064487963) (lf 33539064487963)) (node (lf 7047258181) (lf 9002893904764476096550) (lf 7047258181) (lf 7047258181)) (lf 3277173)) (node (node (lf 84626873552489231146975240) (lf 7084387493895012302902) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8486466157489704943750) (lf 129749620129804) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911055) (lf 7969903274725300846660) (lf 16040911055) (lf 16040911055)) (lf 98967724777518)) (node (node (lf 1581217) (lf 107764957872140) (lf 1581217) (lf 1581217)) (node (lf 130855776895174) (lf 909808493555646484) (lf 130855776895174) (lf 130855776895174)) (lf 16980598971) (lf 702640712344371216))) (node (node (node (lf 4764803079) (lf 837755296490520604) (lf 4764803079) (lf 4764803079)) (node (lf 133602945179827) (lf 972852292208394248) (lf 133602945179827) (lf 133602945179827)) (node (lf 6241869909) (lf 134148203708452) (lf 6241869909) (lf 6241869909)) (lf 3277107)) (node (node (lf 1140957193) (lf 981894675969933352) (lf 1140957193) (lf 1140957193)) (node (lf 1423205656265465884) (lf 7453367386077380771848) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 16040911047) (lf 882803390479368242) (lf 16040911047) (lf 16040911047)) (lf 107212047712272)) (node (node (lf 12550627467) (lf 1135009369000935482) (lf 12550627467) (lf 12550627467)) (node (lf 57729259970569) (lf 1098976173398310924) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443662515) (lf 1098986069003403332) (lf 16443662515) (lf 16443662515)) (lf 131954483036272)) (node (node (lf 56628540203047) (lf 105015708942372) (lf 56628540203047) (lf 56628540203047)) (node (lf 102158438020456222141603906) (lf 7305739396888977145876) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 139105067245789) (lf 963869285968166928))) (node (node (node (lf 22541666230281) (lf 837755298235498524) (lf 22541666230281) (lf 22541666230281)) (node (lf 134152768102548) (lf 666607518621007880) (lf 134152768102548) (lf 134152768102548)) (node (lf 14832836769) (lf 990907372917112868) (lf 14832836769) (lf 14832836769)) (lf 3342661)) (node (node (lf 14161207443) (lf 900815588623450158) (lf 14161207443) (lf 14161207443)) (node (lf 11806492703664705568800) (lf 945830695518486536) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8255266859) (lf 8117513249515194957880) (lf 8255266859) (lf 8255266859)) (lf 107215269134360)) (node (node (lf 87971467575444) (lf 1135017065582329928) (lf 87971467575444) (lf 87971467575444)) (node (lf 6107553867) (lf 134148203708428) (lf 6107553867) (lf 6107553867)) (node (lf 16980549861) (lf 1062968266563846232) (lf 16980549861) (lf 16980549861)) (lf 1135012670153392192)) (node (node (lf 57728185999399) (lf 945860936248999974) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327135158341) (lf 7969876226739257507860) (lf 64327135158341) (lf 64327135158341)) (lf 1958079) (lf 8855337954478412857360)))) (node (node (node (node (lf 1335429) (lf 95663149137944) (lf 1335429) (lf 1335429)) (node (lf 25841409253391) (lf 12818645052) (lf 25841409253391) (lf 25841409253391)) (node (lf 972895731106496662) (lf 1062930883168501780) (lf 972895731106496662) (lf 972895731106496662)) (lf 3326229)) (node (node (lf 5033271307) (lf 102266661453864) (lf 5033271307) (lf 5033271307)) (node (lf 35737953558569) (lf 7453232278088559411208) (lf 35737953558569) (lf 35737953558569)) (node (lf 1892547) (lf 882796790993616934) (lf 1892547) (lf 1892547)) (lf 3162467)) (node (node (lf 5838921751) (lf 1135012671294242880) (lf 5838921751) (lf 5838921751)) (node (lf 47834058006599) (lf 81370839941132) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980484325) (lf 990907372917112892) (lf 16980484325) (lf 16980484325)) (lf 95668450738216)) (node (node (lf 855771900466610318) (lf 972882532000006152) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 892997) (lf 1062968266563715084) (lf 892997) (lf 892997)) (lf 16510779576) (lf 864770297587499024))) (node (node (node (lf 1409392645) (lf 900825483422728216) (lf 1409392645) (lf 1409392645)) (node (lf 1581201) (lf 129755190755432) (lf 1581201) (lf 1581201)) (node (lf 121510733439179) (lf 882806686598234148) (lf 121510733439179) (lf 121510733439179)) (lf 3309861)) (node (node (lf 5301985295) (lf 102260219002920) (lf 5301985295) (lf 5301985295)) (node (lf 855786745484361882) (lf 8117396129536604045320) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315693605) (lf 9002956955159259398182) (lf 7315693605) (lf 7315693605)) (lf 3449251)) (node (node (lf 84628054252200188107210760) (lf 7600959378354602573878) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 40136939708425) (lf 828753594659684364) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974385) (lf 7969939303522319876164) (lf 1974385) (lf 1974385)) (lf 900815593925050414)) (node (node (lf 417827) (lf 118760074313740) (lf 417827) (lf 417827)) (node (lf 1071970524325265550) (lf 1062930883167944724) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16846250171) (lf 864770297587630096))) (node (node (node (lf 11208302727) (lf 963856087935942684) (lf 11208302727) (lf 11208302727)) (node (lf 6863008549520194945170) (lf 1098953083653816328) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6241869853) (lf 972885277557686308) (lf 6241869853) (lf 6241869853)) (lf 3350935)) (node (node (lf 87970662170760) (lf 131948912214056) (lf 87970662170760) (lf 87970662170760)) (node (lf 516143) (lf 882780300735184904) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 9003074055346641010738) (lf 15503777959) (lf 15503777959)) (lf 878307490117713936)) (node (node (lf 1286173) (lf 8855337980866691924032) (lf 1286173) (lf 1286173)) (node (lf 57730333745161) (lf 945857082320945164) (lf 57730333745161) (lf 57730333745161)) (node (lf 16846315699) (lf 1062958370959196230) (lf 16846315699) (lf 16846315699)) (lf 981884785264377910)) (node (node (lf 127005875364007) (lf 111063492804644) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605361377491) (lf 8707691946493453205524) (lf 133605361377491) (lf 133605361377491)) (lf 139105000128732) (lf 7084387473004291375120))) (node (node (node (lf 79790579942186610048679940) (lf 8855301932278463594524) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 65424767508519) (lf 828737101985251336) (lf 65424767508519) (lf 65424767508519)) (node (lf 1802400) (lf 1098997064119549988) (lf 1802400) (lf 1802400)) (lf 3162451)) (node (node (lf 1220629) (lf 1080959575597416494) (lf 1220629) (lf 1220629)) (node (lf 581699) (lf 9002983960264349253640) (lf 581699) (lf 581699)) (node (lf 16846266603) (lf 9003002001051137835064) (lf 16846266603) (lf 16846266603)) (lf 117658683621400)) (node (node (lf 270363) (lf 1080977167783460942) (lf 270363) (lf 270363)) (node (lf 120410416439435) (lf 990899676335603724) (lf 120410416439435) (lf 120410416439435)) (node (lf 1135041812513980596) (lf 1099008059235991656) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 963880284506996808)) (node (node (lf 57727112224777) (lf 1098983323579875366) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327403610181) (lf 9002893894868871446548) (lf 64327403610181) (lf 64327403610181)) (lf 8657969217) (lf 1080943082922999824)))) (node (node (node (node (lf 1335431) (lf 109963242962968) (lf 1335431) (lf 1335431)) (node (lf 11142328850567594819598) (lf 972885284470063172) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1777753) (lf 828753594659684388) (lf 1777753) (lf 1777753)) (lf 3522841)) (node (node (lf 13624270987) (lf 12080283688) (lf 13624270987) (lf 13624270987)) (node (lf 1405158271937331240) (lf 8707610875103090622472) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1925283) (lf 990883183661121574) (lf 1925283) (lf 1925283)) (lf 3211625)) (node (node (lf 14429642887) (lf 981894682009878600) (lf 14429642887) (lf 14429642887)) (node (lf 127007486189767) (lf 97859890610188) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449960495) (lf 120953259130940) (lf 7449960495) (lf 7449960495)) (lf 109964249595944)) (node (node (lf 2214797329) (lf 1098983321566609416) (lf 2214797329) (lf 2214797329)) (node (lf 892941) (lf 134148204068876) (lf 892941) (lf 892941)) (lf 2056315) (lf 981863889643962384))) (node (node (node (lf 4630683653) (lf 927851479636181016) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 74769206706184) (lf 1466419) (lf 1466419)) (node (lf 121510733373595) (lf 1062950674377408548) (lf 121510733373595) (lf 121510733373595)) (lf 3162411)) (node (node (lf 13892722831) (lf 927847081589604392) (lf 13892722831) (lf 13892722831)) (node (lf 9224227823600260169882) (lf 891787497708158984) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443613413) (lf 990883184466690086) (lf 16443613413) (lf 16443613413)) (lf 3416479)) (node (node (lf 6107144219) (lf 7379562422871689527354) (lf 6107144219) (lf 6107144219)) (node (lf 57730333745223) (lf 972868784883023884) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175186156) (lf 9002956971651933814852) (lf 16175186156) (lf 16175186156)) (lf 1080959579020197934)) (node (node (lf 1315073083908046852) (lf 134153237331980) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 7583948873) (lf 7231871355800711905300) (lf 7583948873) (lf 7583948873)) (lf 70926889558077) (lf 981863889644093456))) (node (node (node (lf 11208417415) (lf 837768497206870044) (lf 11208417415) (lf 11208417415)) (node (lf 8929061901273685835922) (lf 6789068426640514777096) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718556701) (lf 1098986069003108388) (lf 68725718556701) (lf 68725718556701)) (lf 3473729)) (node (node (lf 3422773267) (lf 1080983764853276712) (lf 3422773267) (lf 3422773267)) (node (lf 1564847) (lf 7969885227341442498568) (lf 1564847) (lf 1564847)) (node (lf 13282160193960349040680) (lf 7748515317645549535288) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 1080953530431176720)) (node (node (lf 51131384569877) (lf 8855401031261475225664) (lf 51131384569877) (lf 51131384569877)) (node (lf 119310502109321) (lf 1062950674377408524) (lf 119310502109321) (lf 119310502109321)) (node (lf 1675407238955417700) (lf 8707836091368343273546) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 1135009371618508858)) (node (node (lf 1035927981531652258) (lf 12818645028) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1089990970752647314) (lf 909808493555843092) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 1056887) (lf 7600923328666862616592))) (node (node (node (lf 110510650499207) (lf 8855337961075482624028) (lf 110510650499207) (lf 110510650499207)) (node (lf 93696104730989123407757334) (lf 909801896485879816) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942181) (lf 134148204068900) (lf 942181) (lf 942181)) (lf 3539285)) (node (node (lf 10182981046450943836164) (lf 100067638411318) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1663171) (lf 1062924286098735112) (lf 1663171) (lf 1663171)) (node (lf 16846250187) (lf 909834881834975292) (lf 16846250187) (lf 16846250187)) (lf 783715955829489692)) (node (node (lf 188431) (lf 107764958093380) (lf 188431) (lf 188431)) (node (lf 1053962173196812426) (lf 108858631045132) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 2023639) (lf 1080977173353726030)) (node (node (lf 58827831861259) (lf 882810542271004722) (lf 58827831861259) (lf 58827831861259)) (node (lf 51132995510293) (lf 7748542319452104507412) (lf 51132995510293) (lf 51132995510293)) (lf 3285391) (lf 837755296490422296))))) (node (node (node (node (node (lf 90119) (lf 102258474024984) (lf 90119) (lf 90119)) (node (lf 12550791339) (lf 882810542673657912) (lf 12550791339) (lf 12550791339)) (node (lf 48934106587207) (lf 945837292588253204) (lf 48934106587207) (lf 48934106587207)) (lf 3522827)) (node (node (lf 109960357789828) (lf 1134992876326518812) (lf 109960357789828) (lf 109960357789828)) (node (lf 135802102669479) (lf 1062924286098178056) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892581) (lf 9002812839971183280166) (lf 1892581) (lf 1892581)) (lf 3359067)) (node (node (lf 98966516703378) (lf 1080966177230815290) (lf 98966516703378) (lf 98966516703378)) (node (lf 125907571875973) (lf 828743699054886924) (lf 125907571875973) (lf 125907571875973)) (node (lf 13429788193594314408036) (lf 1062957271447273532) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 878307490923020316)) (node (node (lf 1564833) (lf 860285394489851912) (lf 1564833) (lf 1564833)) (node (lf 614413) (lf 111057654333452) (lf 614413) (lf 614413)) (lf 16577781943) (lf 1135026963804553306))) (node (node (node (lf 1597587) (lf 100061195714584) (lf 1597587) (lf 1597587)) (node (lf 16040452239) (lf 972886383981690950) (lf 16040452239) (lf 16040452239)) (node (lf 14564384969) (lf 990883183660941348) (lf 14564384969) (lf 14564384969)) (lf 3522845)) (node (node (lf 1140957195) (lf 837769590141796392) (lf 1140957195) (lf 1140957195)) (node (lf 105565532897460) (lf 801715507442368520) (lf 105565532897460) (lf 105565532897460)) (node (lf 1876069) (lf 7969876236634862157862) (lf 1876069) (lf 1876069)) (lf 3482023)) (node (node (lf 48929945329673) (lf 131953475846228) (lf 48929945329673) (lf 48929945329673)) (node (lf 7896134315035445444742) (lf 115454224138252) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194287) (lf 891820485338775620) (lf 16175194287) (lf 16175194287)) (lf 131952334995496)) (node (node (lf 1319069) (lf 105015306240012) (lf 1319069) (lf 1319069)) (node (lf 5302214727) (lf 828743699055018004) (lf 5302214727) (lf 5302214727)) (lf 16980599027) (lf 6862891436130552741904))) (node (node (node (lf 107762072748165) (lf 131948912214040) (lf 107762072748165) (lf 107762072748165)) (node (lf 11289920815357025861650) (lf 891787497707765768) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1126020867820241050) (lf 118753161871396) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3522863)) (node (node (lf 13892968591) (lf 927851479636181032) (lf 13892968591) (lf 13892968591)) (node (lf 1423172670715281436) (lf 1062924286098374664) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 7047274567) (lf 1098971775352242218) (lf 7047274567) (lf 7047274567)) (lf 107212047581200)) (node (node (lf 14698127515) (lf 8855337977568157040698) (lf 14698127515) (lf 14698127515)) (node (lf 4899512329) (lf 93465468026892) (lf 4899512329) (lf 4899512329)) (node (lf 16577896691) (lf 8707854102468317904964) (lf 16577896691) (lf 16577896691)) (lf 109963243708488)) (node (node (lf 1368103) (lf 105014500835364) (lf 1368103) (lf 1368103)) (node (lf 925713) (lf 9002758786880050085908) (lf 925713) (lf 925713)) (lf 114852675792889672658288700) (lf 900818891184865296))) (node (node (node (lf 13745036271623) (lf 1080962877085319196) (lf 13745036271623) (lf 13745036271623)) (node (lf 101167217918100) (lf 7748299118475156291592) (lf 101167217918100) (lf 101167217918100)) (node (lf 138553297944732) (lf 990902974870536228) (lf 138553297944732) (lf 138553297944732)) (lf 3195205)) (node (node (lf 12013707411) (lf 7379562416274619760686) (lf 12013707411) (lf 12013707411)) (node (lf 11806492703664705601592) (lf 909801898499457032) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925227) (lf 7969885253729721565240) (lf 1925227) (lf 1925227)) (lf 13086556184)) (node (node (lf 85837127663781805736230924) (lf 9298086864632337252424) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 118760746303624) (lf 120952453562380) (lf 118760746303624) (lf 118760746303624)) (node (lf 16980549875) (lf 8707854110164899299410) (lf 16980549875) (lf 16980549875)) (lf 963877535526600768)) (node (node (lf 22542605918217) (lf 105014501015590) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132995625029) (lf 1062930883168141332) (lf 51132995625029) (lf 51132995625029)) (lf 2056383) (lf 7600959357463881646096)))) (node (node (node (node (lf 1106053) (lf 117653515862040) (lf 1106053) (lf 1106053)) (node (lf 1941675) (lf 108864469516348) (lf 1941675) (lf 1941675)) (node (lf 135804250415303) (lf 9002983966861419020308) (lf 135804250415303) (lf 135804250415303)) (lf 3490065)) (node (node (lf 1006739467) (lf 864786790262095912) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651826838) (lf 6789149491433807593480) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876131) (lf 828753597881057318) (lf 1876131) (lf 1876131)) (lf 3539291)) (node (node (lf 3691192343) (lf 105565196550208) (lf 3691192343) (lf 3691192343)) (node (lf 1026930679425286276) (lf 909808493555515404) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 139104396091621) (lf 108858631045180) (lf 139104396091621) (lf 139104396091621)) (lf 981874339434151964)) (node (node (lf 1237135) (lf 891817738707189768) (lf 1237135) (lf 1237135)) (node (lf 6241738765) (lf 1062964968028782604) (lf 6241738765) (lf 6241738765)) (lf 16577667257) (lf 98965710372880))) (node (node (node (lf 1409359877) (lf 900822184887795736) (lf 1409359877) (lf 1409359877)) (node (lf 1433745) (lf 111063493050442) (lf 1433745) (lf 1433745)) (node (lf 104576584825608357357961242) (lf 909824986230177828) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195173)) (node (node (lf 1171471) (lf 1135007169977434152) (lf 1171471) (lf 1171471)) (node (lf 102816351084699) (lf 7305739390291907379208) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258149) (lf 891803992664358950) (lf 7047258149) (lf 7047258149)) (lf 3309941)) (node (node (lf 84628054144109948558278664) (lf 837769591886659638) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1646665) (lf 134148203511820) (lf 1646665) (lf 1646665)) (node (lf 16040911023) (lf 8117477227315245695044) (lf 16040911023) (lf 16040911023)) (lf 819750800632234030)) (node (node (lf 303139) (lf 108864469516300) (lf 303139) (lf 303139)) (node (lf 113813011087502) (lf 945837291111481364) (lf 113813011087502) (lf 113813011087502)) (lf 16846315739) (lf 9297861653864642740240))) (node (node (node (lf 4765048839) (lf 864776894657396764) (lf 4765048839) (lf 4765048839)) (node (lf 102816485367955) (lf 990866690986311688) (lf 102816485367955) (lf 102816485367955)) (node (lf 68725718605909) (lf 891820483057057828) (lf 68725718605909) (lf 68725718605909)) (lf 3424567)) (node (node (lf 10035172900632860393480) (lf 1080973869248479272) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1564735) (lf 7748515291257270468616) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 9002893911361545863218) (lf 16040911015) (lf 16040911015)) (lf 783715955024183312)) (node (node (lf 14698111115) (lf 9298239979323086733370) (lf 14698111115) (lf 14698111115)) (node (lf 7047159881) (lf 101159096745996) (lf 7047159881) (lf 7047159881)) (node (lf 16577880275) (lf 9003074065242245660740) (lf 16577880275) (lf 16577880275)) (lf 138550546030716)) (node (node (lf 88859811084653856798556166) (lf 12818284580) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102158438002440724053245970) (lf 7453313349478921994260) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 139105067180253) (lf 1080962876280012816))) (node (node (node (lf 40133852274697) (lf 8855274910680699322396) (lf 40133852274697) (lf 40133852274697)) (node (lf 1499191) (lf 8707529810309797806088) (lf 1499191) (lf 1499191)) (node (lf 1802456) (lf 1098993765584617508) (lf 1802456) (lf 1802456)) (lf 3162439)) (node (node (lf 12013756563) (lf 8855337970971087274030) (lf 12013756563) (lf 12013756563)) (node (lf 12953526433) (lf 9002956938666584981512) (lf 12953526433) (lf 12953526433)) (node (lf 7181262891) (lf 972878681561825336) (lf 7181262891) (lf 7181262891)) (lf 109964249595928)) (node (node (lf 120957017759898) (lf 8855401035659521736776) (lf 120957017759898) (lf 120957017759898)) (node (lf 7181295691) (lf 909834881834975244) (lf 7181295691) (lf 7181295691)) (node (lf 16980549813) (lf 1098997064119681112) (lf 16980549813) (lf 16980549813)) (lf 1135014321366990912)) (node (node (lf 57727112241161) (lf 972882534013272102) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734814781461) (lf 8117450179329202356244) (lf 46734814781461) (lf 46734814781461)) (lf 137455464202430) (lf 9298059812248247402512)))) (node (node (node (node (lf 1597573) (lf 100067638165528) (lf 1597573) (lf 1597573)) (node (lf 61026049810471) (lf 891820491177246788) (lf 61026049810471) (lf 61026049810471)) (node (lf 1108004270019068054) (lf 1098959680724336660) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3375385)) (node (node (lf 5033517067) (lf 105565196386344) (lf 5033517067) (lf 5033517067)) (node (lf 35737953558553) (lf 7969741112153366380552) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892515) (lf 891803990382575654) (lf 1892515) (lf 1892515)) (lf 3195235)) (node (node (lf 12282159251) (lf 927851486481334344) (lf 12282159251) (lf 12282159251)) (node (lf 98531217785703672605851654) (lf 1062930883167813644) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1135039063399416036) (lf 115455700910140) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 12080930856)) (node (node (lf 2214830105) (lf 990896930509520904) (lf 2214830105) (lf 2214830105)) (node (lf 565261) (lf 120953259130892) (lf 565261) (lf 565261)) (lf 135256306548920) (lf 900799095143333904))) (node (node (node (lf 2483134469) (lf 105558753935384) (lf 2483134469) (lf 2483134469)) (node (lf 1974465) (lf 134148204068927) (lf 1974465) (lf 1974465)) (node (lf 138003542139091) (lf 972878680487821348) (lf 138003542139091) (lf 138003542139091)) (lf 3326245)) (node (node (lf 9731956875) (lf 1080966172666970152) (lf 9731956875) (lf 9731956875)) (node (lf 1126004372998078634) (lf 828737105206640648) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852564549) (lf 972868785957175334) (lf 7852564549) (lf 7852564549)) (lf 3187075)) (node (node (lf 84628054252200188107194376) (lf 900819986669961270) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 5973286983) (lf 91263491948556) (lf 5973286983) (lf 5973286983)) (node (lf 7584194665) (lf 8117513256112264724548) (lf 7584194665) (lf 7584194665)) (lf 900827139535339566)) (node (node (lf 1368227) (lf 120959097602060) (lf 1368227) (lf 1368227)) (node (lf 647241) (lf 1098959680723779604) (lf 647241) (lf 647241)) (lf 16846119099) (lf 900799095143464976))) (node (node (node (lf 13355786375) (lf 1080949679992406044) (lf 13355786375) (lf 13355786375)) (node (lf 8929061901273753084066) (lf 666607514057605128) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 68725718605853) (lf 990899676335603748) (lf 68725718605853) (lf 68725718605853)) (lf 3375425)) (node (node (lf 1204243) (lf 138546787287080) (lf 1204243) (lf 1204243)) (node (lf 1581247) (lf 8707745983091911983112) (lf 1581247) (lf 1581247)) (node (lf 1108016365720617126) (lf 101162049568824) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 900827137522073616)) (node (node (lf 33537319477261) (lf 9298059838636526469184) (lf 33537319477261) (lf 33537319477261)) (node (lf 119310502125765) (lf 972878680487821324) (lf 119310502125765) (lf 119310502125765)) (node (lf 16309182643) (lf 1098987168515031110) (lf 16309182643) (lf 16309182643)) (lf 1080971125167358006)) (node (node (lf 127005338427527) (lf 115461539381284) (lf 127005338427527) (lf 127005338427527)) (node (lf 1089990970954113218) (lf 9002839851673342902292) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 139105000063196) (lf 7379535378184181071888))) (node (node (node (lf 79791760605864921497911300) (lf 7600959364060951412764) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 65424633258023) (lf 74770817515528) (lf 65424633258023) (lf 65424633258023)) (node (lf 1769632) (lf 120953259130916) (lf 1769632) (lf 1769632)) (lf 3277139)) (node (node (lf 46731190542357) (lf 837769598329110582) (lf 46731190542357) (lf 46731190542357)) (node (lf 680003) (lf 990866691792273416) (lf 680003) (lf 680003)) (node (lf 15906726091) (lf 1062950674377801784) (lf 15906726091) (lf 15906726091)) (lf 117660831105048)) (node (node (lf 270359) (lf 1080981565829988436) (lf 270359) (lf 270359)) (node (lf 1053962173398212802) (lf 107759119400972) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 7986667575) (lf 981894683016511560)) (node (node (lf 57728185999369) (lf 882810541734133802) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933972254741) (lf 891794097059708948) (lf 48933972254741) (lf 48933972254741)) (lf 3162371) (lf 9298239956233342550032)))) (node (node (node (node (lf 1597575) (lf 12080283672) (lf 1597575) (lf 1597575)) (node (lf 11745452199) (lf 107764958167108) (lf 11745452199) (lf 11745452199)) (node (lf 48934106603593) (lf 91263491948580) (lf 48934106603593) (lf 48934106603593)) (lf 3391773)) (node (node (lf 11476885643) (lf 117659824472104) (lf 11476885643) (lf 11476885643)) (node (lf 106115288719541) (lf 7231889363602151653384) (lf 106115288719541) (lf 106115288719541)) (node (lf 1990851) (lf 91266444918822) (lf 1990851) (lf 1990851)) (lf 3309929)) (node (node (lf 14429905047) (lf 1080973873812209736) (lf 14429905047) (lf 14429905047)) (node (lf 113812943986823) (lf 101158828146700) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449731119) (lf 1098999263142838332) (lf 7449731119) (lf 7449731119)) (lf 113262784528424)) (node (node (lf 4362346521) (lf 105013292728332) (lf 4362346521) (lf 4362346521)) (node (lf 7315628101) (lf 1099008059235991564) (lf 7315628101) (lf 7315628101)) (lf 8389615707) (lf 1080943082922508304))) (node (node (node (lf 4630814725) (lf 109956800512024) (lf 4630814725) (lf 4630814725)) (node (lf 63225878470707) (lf 747672307484426248) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003542139035) (lf 1098979471933243428) (lf 138003542139035) (lf 138003542139035)) (lf 3244331)) (node (node (lf 11745222795) (lf 105558753935400) (lf 11745222795) (lf 11745222795)) (node (lf 35738222026781) (lf 909801896486076424) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906676933) (lf 1062940778773151782) (lf 15906676933) (lf 15906676933)) (lf 3506557)) (node (node (lf 6107389979) (lf 864793388674187322) (lf 6107389979) (lf 6107389979)) (node (lf 48933166964745) (lf 990883183660941324) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990771) (lf 972885278631592004) (lf 1990771) (lf 1990771)) (lf 1135002774548742190)) (node (node (lf 1315106069458231330) (lf 105013292859412) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 5302198289) (lf 7748380189865518874644) (lf 5302198289) (lf 5302198289)) (lf 70926889492541) (lf 1080943082922639376))) (node (node (node (lf 13355901063) (lf 864790094971142172) (lf 13355901063) (lf 13355901063)) (node (lf 101716973740181) (lf 666607515668217864) (lf 101716973740181) (lf 101716973740181)) (node (lf 8389369885) (lf 972886377069330468) (lf 8389369885) (lf 8389369885)) (lf 3506497)) (node (node (lf 5570256915) (lf 1135039055815114792) (lf 5570256915) (lf 5570256915)) (node (lf 1581121) (lf 891787499989942280) (lf 1581121) (lf 1581121)) (node (lf 108807456308923179341512744) (lf 7969876246530466807864) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 1080971122617221136)) (node (node (lf 51131384569869) (lf 9298239982621621616704) (lf 51131384569869) (lf 51131384569869)) (node (lf 118760746303684) (lf 107756703416332) (lf 118760746303684) (lf 118760746303684)) (node (lf 1675407238955417684) (lf 1062960569982451786) (lf 1675407238955417684) (lf 1675407238955417684)) (lf 900827140743299136)) (node (node (lf 1035923583015338118) (lf 129755190755364) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8929206034056095482002) (lf 945837291111677972) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1007735) (lf 864770298930003984))) (node (node (node (lf 110510650499205) (lf 9298059818845317169180) (lf 110510650499205) (lf 110510650499205)) (node (lf 101717107957927) (lf 945830694041714696) (lf 101717107957927) (lf 101717107957927)) (node (lf 876647) (lf 1099008059235991588) (lf 876647) (lf 876647)) (lf 3359063)) (node (node (lf 99516339626131) (lf 864793395116638266) (lf 99516339626131) (lf 99516339626131)) (node (lf 1728707) (lf 1098953083654569992) (lf 1728707) (lf 1728707)) (node (lf 16846250155) (lf 945863679390810172) (lf 16846250155) (lf 16846250155)) (lf 98966986522652)) (node (node (lf 86441664369572614215221262) (lf 860268901815189512) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 1098987168514752524) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2023607) (lf 117660831105108)) (node (node (lf 10994520702000933650442) (lf 891817741525762098) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 64327672045589) (lf 8707773011286746021908) (lf 64327672045589) (lf 64327672045589)) (lf 3293443) (lf 864776894657298456))))))
set_option maxRecDepth 524288 in
private def p19375 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbb616882ec84370b5410d420183660802102c1b30409080e0d9820285a70bd418c427d85a609f20e8c1b103a1073e0d881ce843b0b5410e427985a609e210cc2d5043107fe0d981fe848f06d41234243836a090a174c2d105d10b9e16882e685cb0b4417243cf85ee0f3a18bc2f5062d0f3617b83cc87a70bdc1e9443188d210c204cc6630131198633186608c8f198c323461d8cc618720bfc69302fd189634986248cab1a4c346460f8d26183a30dc6930c3518de32a8636801b1a44006460b8d22182a33cc6910cf11a0e35a86828d2b1af435d46898d7a1a22343c6c30d0d19fe361867e8ceb1a9435646538d4a194a328c6a50ca1182635986088c531adc31445f78d6e17da315c6b70ce9178636285e089e31a8427844858d2e1212314c6950909181e34c848482ff18ac0bf45ff8c5205fa04cc607013100362ff800c8bef17dc006446b808a19ba219c469086510be234842e881311ac204440b88d6102a1e8c2f707a10c4617c83109bdb0b646fa430f85f20c3a6f3c1b91bd9376e16c8dda9b4b0bfc6f34afb89aa36920ebc4ef15f5030e06181d69bd712d40e24d89837636220b9c2f902e508ae16e822a86130be4184437f85fa0dfa1bcc2fd06f10dde17e837685170b6c145428f85b60a3a148c2db05210f5e17f83d6857b0b6415e42b785b20ada15ac2d9056907860db81e083bb06dc0ee41e3836e078a110c1b9044109560dd825484b306ec12c43df85fe0f7a1ecc2ff07b1076e0db81da86570bec195428985b60a22146c2db051909760dd825c84af06ec12b425b8376096a106c1b904190cb617d832c86530bec194432585f60c92193c2fb064d0dee17e837a86fb0bf41be43dd85fe0f726bdc2fd1af5128e2518dea9b1b0b6c6c64e01808a192a30cc6b50c3132ee61a8401187d077e26a81de97832f045e38cbb07ee32b2327c6b50c9d37fe10382b49bfb05140b64cb58ac20c1433586ae977f2efc65a4dd789a61652188c4bf062134d6284850f0949329e02a806106c902fe06180bf00510c161798304994b125400f8da0980737cc29e4bed97da0f8c1fc83f517d52fb660183f107da2fb2601cc03080234d241ac835194a202414b88a8994b0a6c6eb47fb85360a543fd4835906a24c414c88ba87b70bfc1ed4bc1994a329c2008bc0994b0fe41fa8bbc977f37f45df8401194937f61f883ed177937ee0cd82bf0276058269bc3f11a6d37e620083f11a71189e33186269bef04fc2d283cb085d37d62d682b6861f010c1874df38a4614842524a4f9be6293c0ae815f1475293e5358159149d37ce52f8a4302b62b0a6b4c0410101350e5fa8d4307ca34f26a4cc131a920fbc6b44df185e600f407d8aeb06090f6e2ab83da9bdf050c0b64cb5978e32d41f78cac87b703cc1ed4ded85fa14042524deb892a007c0f042b985b20ae26f4c0550101379e07483dc9bcb005c00f80809bc701040828de1803602026efc4d3099e17ba122c1b50489377617f80e907b5376e2d682b89bb30bfc1ed4dd7904a0a5441a4dd5898e013427080791ba71a7c302c6910c09374638f86f105361d826e7c041010d3736058821c85770b6415d4dcb828a05ba6e4c4ad09c1371e297852b094937160d9809304092c4e5898d3f06823492589c34d066a354a095cb130256049c5834b1396ae04945894dc3869a12b41824d2f87360e5c1c38d2e9b83178c2cc4afb8366025c102466b8d2219aa309c6910c252bae33686158caa1852569caeb15f60fb45694dbf8922124c2dc4dbd8912122c2dc4d8189aa36026ddc5e70bca178c0ea8291031e08aa0ebc5e70bca075c1154db9817a0ec2178c2d7035a0bc26dbc5f305d136d625880311b1536ce25a84e90366024c0e282030c7a18b26d8cda30bdd36be04b82028c931adc3244dad835a11da6d5c0bd01a936a625285670a2d09ee169827a9b4f0bec02d80c70659077e0db8061044a077a6d2c27f1b01190e36186428327061c0c980d48c3f1af430f4da38b52169c2524da1836e077a6c0c1b71b01367e16b82f08cef14640e4821c861b031c33b4173808a0c320b8c171030205ca6cec40101b203f20e1c4af0385366e0f381c10d7301dc301c62f0d72180a6ccc155085a16ec2334d978d3613826cac67f0d86185a6c9c1f5038133c61ce8cf099bf0e5c66f41bf835e06fa0e2c1af006e0712351c6b30d4536462e085629b1f14dc26f4d8d8b12047c1464d8b835e07126c4c5550b6e096a6c3c3f101b603f26bfc4b9038918462c4811f082d042e07e8633020f1a94308408b8216004c08340898116003c04440e585fa0392081c0e30205039628080a306f5038e07280e3032919de29883b086170be4185463b8376098c6bf46018c0218ea339c6910ce519be17c83108bf317e43374005800a000c6c3464b85f2192a31ec6b70c7917f62fe86768d3b131c18b45fb8bf61a726c3c2ab0a86091a326c5fd0c9919c62fd86709b0b0be4187464b89820c4231cc6b70c7118fe32586b30c7d1a9e26484e08c1b1a9c306411d823204740144d838236045c0144d8180c20782175c2d105d5088604d8221041935fe073854d04b135f60c1818902dd35ee0a1814706f935e60db801f092a078a6bbc185031605ba0e0c1af038100be0178d77005a00c45814d77805e295c01b8a3a805f00bc01a803b1479) (ReplayFast.packedGroup 6 0x28264d18a09141e206616c82db05ae0aac47f88f7052e20626cbce79144b26bc1c68a249323268c51a89911d4928d673b89989323156c516848513460b6416d82dd0666264c0f9899103b6077473b8989003212442c8820d06ca2614480c2ab120128b64d1839f942e287c1cf8a13898e27ae0fa803113d5284626381f513d70d044f54a05897a268c4e98e771302013401989dd0666131c0c885eb0b2210644ec899b0ba2276c1f983050cca17e416984071c66275a4cdc2db05ba266c2ba4a03801e006c084466d807e268c2e88a15141e281450983330b2228441f983050cda39dc4c549919cee28540fa898a890b26444d184851402264c0fa8e77130d27fe71784dc93bf38e40e0499785b20b6c16e89df03b5264e01f81c10c5e17ec74942f585b20b6c16e82f51326265c4efc01b04ba266e24981dc932f0b6c16e81da932727f41ca8a0293230b6416d82dd04ae0954249801b03c519c616c82db14463a5c4fe448585b20b6c4ff8e9714590bd617a8a1f146a0e8c4dc42f593be0bd41cfce7713190bd617a8e7713350bd61c584851cf20bd42748d9685eb0e2c24282f50a8a0e7a242ce7713210e7e16d82dd03b6077473b80190922264c1be8435073e265a17ac38b05e63a9c0da84850ce201264d182db05ba076c0ee8e7700920064248898f13220dec19983a505e93a9e4d182db05ba131426381e300aa263a752ce77131d365e73b8984945739dc4c049df945607d44ef4a2b9346365c50b83951455365e6cb89df93a20e544ef4ea385ea01dc1e084de8cdb00c43364d9780620d040268d970bf20bd40e086350c0a0eec03b4d97898e0d046cb4e7985b20b744fac501014608324e3c98305b60b744e3848703b927ce01881c293e3003c6c249ef89220dea4e3c9c7130527b625789eb9c62070a054c62d0c6a17dc30980a901f927a633c863493c7151431449c785b60b74337800f03b52706006863493470b6c16e84d500c2078a4c1c98313d20e5c4d14983930627040228311138d260e75389e313ea10044f48983097e271e4f9839d1345260e75389e313ea10044f48ea50c6a27c430283f913de271c01d8e8d1346260c0fa8309065e0d5c4f5804d019a01da4f3c40d13cb015c19549e393c627944e3803b1d4a18d430989e701f1279675389e513de0fdc09389e91d46260a4f2c5911d4e03d473c89e5024a04a44c189ef1d1e27a41f789ed1d3e099a753c9e31d4a271c01d86350c26279c07e494d857e0b144a64ea5938e00ec75284af13e13a966c589c69d471304750c0430cdd279e4d1815913cd278e06d80d913da278c74fc2d905b63a76079855704b93a6e27b85169d331a8c28340018002000c102863f048d3a5e2a6825692130afc4844869855613a46e246098c1218c242fce8b0381217642f885d058221a274ac4c1061d3a4e19984c71b913a462068ddc9d1f1304746c35d061d23ee16d82d711f6207414b890a9d171584741c6750c6539e64e38e8305b60b5c44989f103e639e2744c2450c923a1e35585609d070b6c16b82a71d053a162b086b10c6e362a741c2d713ca3a0674082950532206a740c805052e225a73fc2db1cfb0b5c1534e7b85b617ac16b82a70b2939e615389e49cef0b6c16e805503b539d648582c1120139ce430892105862402336c66d038115462aa85509ce316842e44e6f86923722736c0790c07180c0e0444782a216dc2234e6b816e02e4014460f8c1e0bb2734c1ad08e9399e0d384729ccb06ac23b427d8aee045413e40f1823e106a076c0f101da0652731cd5d172a0e346a04e618be6167c2298e249cbf0b640a281949cbb051415d4e5b80de38da72cc531018e0eca13dc11504f5395e10382ba8bff17fc30c812c9cab012c0e84e538b3e17226c4c25b1b12155c2234e5181ce0952222c2ff05fa111213dc57704f5393e09e842e9c9b010408445b58b6a082c15d4d1b80821b140144be19a362f842008d009c971b140404e4980860c2a723c6190cb60bb2722c5130a79390e02080e30211390632a84309c7f0bac0b18e3d8c4a197a71dc535047538e63368304828705040a180289c6f043c09a4e35828e05ba719c54b1bb915462a885ee8437147c10d4e3189c238be2fd862e9c5b16d415d45d78b5611842eb4e2b82760afc0b14e07858a381a714c4c11b09389e2f98e2585d6388e2e48e218d2a1962336c6370cd916962d2836d0861387e1748e1d8c3604d270dcd83051d38662db84489c2f14442524e158aee384e08a840a8c4f189c3604e11827e10c2707c0551b413836293853c9c1712fc1844e09822204d2703c5f305d5381626a832a9c07062c06a4dff827a115c6fbc59f086137d632a86be9bab03dc0b04dcd8bd210626e1c19b1b6f17d4175460f8c1e197a6d7c4651b351aa633086a89b5306ac23a4d9d85360b926cdc1a708e9186e30d865e9aff0f2c2174669846a02222fec5fd0cd1350e2cf842e996b069c23b46c580a2014c0ca46c382fe178235ec52507651aee25b8cb48d6f149429e46b581e6155c12d46b3897a36a2356c3411ba91a960188d9a8d432fb46a1469d8972364234cc2d91bfd11a62348df68d2f00cc6e1469385aa3732168c2d11b6d1a462778dae85eb0bd434e468d807635fa331c4b91b15070e0d781c2863300f46ce4241836a09020dec1af0379)) (q (ReplayFast.packedGroup 6 0x363a1b8cb2f03ea02a61a988c880d7036c253802b05ee0e7463f8b0103ea31fc0d78b01038218d430980fb015201ac46440698c0e01a46ba839d173901a624484a7090e00ac008800f00d231ec57e8b9b035e15cc2a080db0056004400783cf07a21014216832b06fa35546af804d012a2392034c54101b612242538487073a2cac528806911ca18dc1e8842d06fa0dc45c34637835e15ca034c0db009a2df41958405079e19ec30a863701f601a40e048e5835e150406d82f70bee3a1a42dc541035e3a2c3464607982a0e7458a457393d21a321b2c5e30ae6174a078c58901e1082601b803114890536104814d05690bce070824711ca362a000c00108fa06fc316863d0c920bca000c2430002193431981bc848b00ec15580d9040a190431e864d0c5a091c23e8d8a81fb03f44d341d1897600fc0e040fd935612ec01f8d8b0c5a18f432480fd11ee0d940e882650b2226d41f983e1136e26cc2a5860710b5074601f84bb1b1618b43248639009217ac4d4827103ca23f412284810a7e15140e889b3009e26bc748859891fb012400481d1099226e247bc0490556075c4d882f304e226a42c889b507e60f844db89b30a9610d46d242f384860904241800b040903f601f84bb1b1618b4179804905b20b6c47b82ab01fa24bc1328271135123de4d283650716083c4dd48eb897600fc6c548e58c9218b2471c35b010523860cd8e3e8c7703842a283d0811b02344d546078ba208fe25e857481fb01240d882d905b60b7447e890311ca08fc31d408d934206d40248187031a26b44d3899f02da00fc25d80d91b1618b431a862f0c6e192430985fb0c0e099c135808d048e12042c889b5137207a4737408d81b2023407e83f711ed216e1c589ba811b0aac1b289a501b20bcc16d82dd05ae057416182bf136e0e2c4dd85d1126623ac11f804903620b6416e808c8c0f0364179804910b609c44d4890111c20aac30389a491c3012416c88e08c0f01240d882d905ba0b5c11f82bf11c602360e681cb0c0e17dc273808d04192406431831907ee26f447bc5911369238616e88e10392225242dc2d905b60b5c47b88f9057e216a47dc2c3127d06d60da89a0903318e40e741b5813206d44dc46ad85b20b6c2a6826104ad19ae1f885411b211576160855c8c7707340fd8628836b3a7c02482db03d226b401f866b0c7606d429f81c30c6619d44d989bd07da1582335c99f135a00fc02481e9038618d43358e9f13660fbc1a283048d3f0b7416b823a8d370d4c263804d1d45168e02685a28d2f131c29b833909bd19b603b8dd309bd168e1d383168a3704a407d44f1855600021b2c9a51cf226c217ac4c709bd0b4e16e82d7032608ea156c54b1bb107f624c820c8323024c04a89f71cf22862024c9c70092026604c84af095a274204cca1f09762772024c9c7130602640248e77134628a450f8999066a013401f82db05ba076c0ee8997003212442628a0105b20b7410689fb1b16285431682ab0c7a17e40eb8317145e0e941bd40499306271c04c819105ea268c16d85eb05ba01242ca84bd0ade15a41b282d3142e07f415683410922263402a81e285a70d944d182db05ba35e40db803f0382264c31785fb09e2019416984c5094a13dc51244f193460b6c16e8ea7131e137402a853503c61216248851686cb07cc0fa8e77131101264c189c70092268c16c82db05ba39dc0ed81dd132e006424884c5041a121416981f5133a263c4c389850b220994199899506ca25fc4c583f705562512169c03f05a512164c18e77138e268c50b898d03ea0d040fe404993460b6c16e8e7703ba13140248a1713d626321b9ce3113e501264d1803f00920b4e0e089930c5e263c2fd834d1b91012601f82f3035e0b6416d82dd03ea076c0ee8e77132e3a9c00c8491130e08342a189851b1618b42fc862909de0122156c9a3142e131c0df85170c5e14d42fd84dc83fb260c4d189c7142e131c71881be836b0b6416d80a781ce097204cc2f5032227444d189d313ba0b6c16e80991cee26040ed81dd132e006400d84910926272c16c82dd041a27240da804d0666131c17980a70cca17e418b82d3074a10141bd8dd913aa275c27789e2814f0bcc34b80a713c209942c889bf07ee2762053c3fb07da276c4eb83dd086a27541c689a08133268c4e989dd0a0617ac4e685950ad228ac19984c705e600cc02681f70d5a3a4c092869b0d3e26fc2fc86490c0a098c18b82d300ee272c4e780b3080a06d46ee89d70a8a038431482470bee146c0fe83730b460ab4053809909e1064617a819113a239ec4d189d313ba0ccc2428e77140a16444c089bf13b20d94093881c890b06444d18e7713a627444ee8333139a0d8c47d439f9d02224a0c8ce7b13460e7c0c8803b0ab6268c17984850cda28a440c81f5038218d433586971b2e0fdc4fc8a270b22282240cc9a31d4919b63368333066a28d2336c55b090a19b451a899303e639dc73f89888cdb03640268901080e282c40c8df107ee19b240cc1270cdb16445194407807604940f88e6c8323156c17a89a3145a12144c880650cda0cd448089c5032216445058819041e27ea0c8c1910bd610641b28a331236101c7198a309033206450a4901807e2842336c0650ab6121425e89a305b228a40fa834d1b2e27e450482930b22266c33683651201) (q (ReplayFast.packedGroup 6 0x264a4cec05f08220caa4cdcbf10d7e305a4ccc0110032021a4cbc5910985265602a80530521264e14281e093230c94301440b8aee0c54205498f81ce096203bcdd300ed262e0a282b8931326246288391164526261d1838b1649261e1ca839d164526160d1816c8d77150c35d46018916121c13f86010036097203ac03100e919ae2f9866a85e7151417940fd836a03f2004c0370011260e0ce8e5a8d6303bc3584981806e07022d2c03b038102a601a80a8827f04fc2d24677833a367216ac2d50ced082601f82088d23066c70341b383661a423aec0bd0d791d6e3ad89810eba0afc389498185820b14381475b8eb61db4161870492ff0ce41a28c4e927f10d41be492f80ae0d6c6e74901840e09ba47ec4631b3523de47b835306722b6a47bcd5106762bb2472c05f064d21965898add06622b4242fc4cd0651216e02d81948d7f0fec2008c108c071afc42d860306722b5242dc85b0d7f0d1c35f485b8c062b2a37bc2a103b91bd619883451aad1afe1a9833b1a4d180e1a2833115bd01d60f3860300e903f607e89ac8d630634357c55104b51aae0cf81308d4b06dc17d84d51b451a7637a86f709491a5e0cd81a1033e1e22346c2bf10c919ee29484a48cf306b42394673814210f41be466b88a6167c7298e610d7e05d47204667834a367a30ac19b1c55181e13082588bfb0ee426f45018062140228dc0db07ca146a07dc03b01f516fe01f89de8b4709fc12b457380961a922b0c6490485132e2658666839f132402581ef039d14062578d9289cf010426dc055010d071625781c4899717ec26d42638a9a039c131825a888717f431d4405897e11aa1e9c01307b10f3e2a6825a843702d410d43cd8bea0b9a1d2ce210b8d03a607483d886df13dc1bb430780ae0c9a137c5b702a20aea091c2c5058620b2085c5f30b3e3892083c0611c0901a60c08e0280cf010c022806700d229c206fc593011f17a429e406980d20e74537406980860114003830900d2023c1078a5a811f011402183e314d20d5c5318a6d098e150452b84b9035e00ac17b808f0c5218b4331408f80860114015832f14ae0f8c5348a6d06ae298c26383e914d625fc008800f09ce13bc532837b06fa10ec1d28e590cc618b42fc8317009e29646ef8da080d31504021804514ae12e40158e8480cf010c015801100ce01a404780de81f310ac23b40df81be0e1c53e40df87e2150406d84f706fa10b41e8867b0c2a29dc054c1591b0d02462d58442811f00ac0d7808f0122010c0228a4e812306bc015868d09720fc42a080db015101a6033800706120cbc021802b15122bfc257806907ca2bd41ab80910c6a18bc30585fb1592056406f820f1545037e57084c7012602b41e384da80d3010c57f8a89005601a2048c4af1b1501a625780db159205640858d8a80cf010c015806700d2010c137406989720fc42a080db00d2024457c8095015318b431a86330c56184c33a83d11b0e36642b14095835e1a32048c1af02b6023e6c381070c661a3203dc50106f901a625c83f10a823a2c6f5406780860e74580400989521a5c71781c0800f010c022802b0022003c26084bf060e01a400483f1000e2c041ce8a54800f003c008802b00120fc40478007173e0fc42538b2f03ea12240e0862f0bf6121c03384810ae5019e0fa81c10c5a17e431a86050c5e17ec34d8b7f0656101431580db07a610b41be83851715001e0078011005600241f88007073a31fa003c00f002200ac00483f1011e129c0fa81c10c6a18143058353019a01ec03b800701ee019c056408f8912121c6ba8c7d173a2bfc00780a91bd618cc32986350c2618b43158639035e036c015801105ee0244660804b00d617dc0498095011e331c6b0837d085a037c10981cf0902132c1e98d57080a0caa06fca39146e00ac008820d0552348c0ac82c701f20b2c0cf8123024a16fc0bf865f05d9024600780908153079c66080919b42084c10f8db3198d0026004860680d70bdc06f80910bed00260048a6f073a28ea004c489094e121c0358387073a30645da8bff0a8207d46c9837d06f618b431a842d074a17e43158605079e2fe4195840507a60d4c066800900ed01ae2538b171606158431785fb03ea0d4c29b84e480d31224243802b0022003c034806b01520dbc58b8b03163215042b0862d0bf218ac1e68385161d0f361be837b085a0e941e683cf080a0cac586456183ea129c0e0436f8912129c24382f7073a30645da8541035e07d42b08bf906de18b40e0436f898e17e431483cf06de0e941bd8bfe8ac307d42a0832b080a07041c3862d17fe18ac1be842d079902a65378a5714e228ec2a08deb0c6619d434e8a5e80d7129c01580130022003c03580a910b628f4137c39d150d05762dd815508cd02a62a0848b094e121c054826f0912129c243839d02b90f3e2638341009a0c5a0aec54102ba1abc2b0415d8a82036c3398679079e0f44202842d06560df46318c6b098e0d042d140a98a8202a40ae826f83ea217a0aecb2d04de05740fb81ef163e2c6c300c27f03c109be358866b16410576596854101b618543008d8701f605540928b1f04de0974590866b02ba1aac594862b07a210b423383718b5a174a137c26f04fe2c6c2648e548153150406d80a903de07d458d8b1d03c209bc744406b80d60dc452a457386a6) (ReplayFast.packedGroup 6 0x231416188b091170b044454a5595f2338c1988ce8896712ec25949df833a29524d9c58313bd09462d882508b1316244d9499f89aa267a5aecb5d072a324e1ce8b5096bb33941cb8b5c987f324c0f48c3e817708e405d4d238026006c04340bb8bca02ec54e4b89944e0842514ca2917120e1c1cb8d3297132de41c08b8897ef005400e808693c707a46b040bb817617a456544658d422fb41fb83e1181102ee2b784f3017610ac4cc85e50baa11841be84650356365c1178d51085236641838d2301a2278c46988831b2a35e4198834516fa05645fb4d238bca175423280bb1b322c4c2308a0907ae06ac6a880d113c62cbc4b583b912c12cbe5df8d23072e32845974d998a5a27945154d9780860c426cacd931abe234a4f1c04113c5364e19883451a1d364674185649b1f12fc1874d5180aa314a441c8831aa135e642f8159177935d61f88b709ad70e045924d619ad60fbc60b4ca187da100465081e9180d348e5df8bef1a032ef40f48df91a9930166508c05176d32861f68401175d31366268bbf19420fb42008bde994334045f74c4d9a4632840f48c4c9abf32546208d0183d23412656cd4d03d232b25decbab177a07a45f84b2f968a2cbc0f48b9c90bf2ce459181e916ed02ee11c8e651a0206ac1178d29142208d42f280690176035405c8c5308560c2442f8603153a083c15d8a911aa2250c15f8955077225424a1c9430772251a6a8c877077221f2680ce651a5217946808a9c9a5306ac6d54d01885613cc1178533099a14541848603162530ee07b836d07962ff254cca99187607d40f38cbc99b3133c0ee4c7399e22d5a579c2491bd92a762b785d2952f2dfc4614a8795e22a5c0f48a80945b2bcc65c81e718e528a61c2839d072a2dba500c39d070a2e0a35dc6bb197e31ec0f38afc8d771aec54381e915391aee0fa86ba93d72acc1a98cee8177068c551806901aa36ac4c2816f0176280451689ea86930d245144cc781760352647c07302692c5e00a8b1695df0fec1f38aee95332a6454181e915ed31ae59581e7168128fe51f81e914a1313e59581ef163530ee63b81ef184d2fe65df81e717f130a647584bb007e38e254dc4b718f929d663481ef18451aee61581ef18f500ce01986ba94e709b456d826883d707ac54d8a8514e607b453a4a9b985207cc0f28a9a9853313c55b41eb987607dc0f581f1185130ee6358c1d03de30ea635c1f503ce323a259c4b3095a31ea631c4af096a12ec6a54c53899e3682627c1e9151d304626481e913d9299e6088a6114ce0fb45384c11982210041f78aee98232b641f88ace980b0fbc6374bff98b230840f78a788ac715042b14a9197fe2b1453b81e915212ffe5ff8c4b03de307a5ffc1e703ea327a5fccbbf03de31f46fc8bb297df314c5d583f118b92dfe45b82bf10ad2cb62578572962f00940dd810504d52c4e46783b9118d2c3e5598c3703ce3232469c3c3076e234a565c56f0b252a7e5658a9f068a2a82565c35315952c365868ac5068a2aea586c353068e3412079c55701e5220e1e183b7110527ae07f89ea95f30d1419c8cd887b303b41ec4aed833e066c4004adf980a0fb45f743a7874e1dc22acc5e50bd2156256ec5f505d92b6e073810495970d1c66246a98ade165229cc5f50a721aa46db4aa38306063c06a4a6b85f60be41b0413f88a604fa313c5a10276189c2e44a6584ba09aa531c7d50fc904fe2f982c1027e37d47384a5b88ba37523eac7a70f520b0c3ea4a598a0a39c23d3c2c1058a1e9a52ac19f032e1ea251cc4f30a2d28de0828266946b145425240f381e60f724d5c9ab08ed28ce3e882c50f4928c62f285d2945f03fc0b6414d849205322b5c56b049a09a2516c497093a14ca13cc10f04f121ae160886a945702f41d74907920e244a1a5c34b06a60ce456e434b95e20cec6a9434986960d241aa8aba869734141a58ac494533464680834d1581289e27d820c944b13341924a1f835611ca508c487142125064af88750586250249cc111021e24e24eec9e113b928563af83b70ec128462448532920f219c15f8906940312545004a0f89f20dea505c2491bb60624146498b80420412128c251131515662b585589413124c24c853282f303dc0cf82c508ba0b4432d865f0c3218940bc4a058306105a08dc28d0516046c6d04a01893614ca4fdc42b1cc927e612482b893e706dc0dd828a82f305e409849eb8bda05a40808e6b03291ae601886b90a0119ee296867a93d3094415c49e38bda038c08249e185fe0bec20949df849a0a324eec11d0831046620c81190825276e6ec84488c4f189c0b046f58dea353419c8d2893b303dc0b249d7849236324eac1150811274e43380f7124d273e2f489c8939b0cc462c49cb879610224e4c42b0b25271e6ca8134823304641ee49c583120a424dfc0f70d55131e26389ec80ef013403b82f4937b038c09049bb81de06524dbc15102920f724dac0310a020d0402686b89367047c14749b18852166240cc8190c5926be74c86309357060c20c427b9abe2e6c1c68d4a847b066c0bbc2c505a105d66b68b93074634fa0b3c6890cb105960b2817502cd04de11e827a826704dc0bb813282f305e40b049a980ba07824d3c81111860a5c45649a5833e387a4d1cc5b165a0e346354987930e316c1cb8b2c933f01846d0499380ba)))) (q (q (ReplayFast.packedGroup 6 0x26b43b0876b07821b524d6c53105f60bf406383b493470bec17e8525076911160a38444931b14941d6400b8492002a4c4c55307ad25f6162885c9213242442e494f8b9e17ba4a0c2c11ce1238e268857d13c913ce27984f50bdd23862a585749117274c41044c38ae2130a437c941111621bc162894e91170afc445488f9312268a434c5770222271c70944b38bd21662254cc630966316c2548c58906f159c2b684a48f372f843cd8bd907ea2fa23cdc3f707f234223bdc77b181a0fd460c477b87ee10046b846dd8bf62e62361c39d16711ab636e83bb0ef506460c88b9b03220e545bb467197e20fe46a640b7817a02dc1bd4651872e2d6a324c397163d18a61c083971705182e12188368b7f12ec2df46098ba23a9a2ffc9fb0101001e1858007061117de2148e648bc310d407945bd89fa10ec1be455d8a9e0f722a1c43507b9150668f84011a0513b615f8dc282c704ec161816289d7122424c857489070a5c71b42f783ea26d2171c0cb04750b3e434863d0c5a37aa165c55104b90b1e2458516853b088c6d0427783120ae2139c5f3027a115c470424384e6090a13ac42b1b5909ce11a879b079236b4215883e84e316c44f442638be22962121c237108d090624384930ae9085e2bf8598842b10dc1eb42058a5a27920d7c1af173e0e545bd420386ba3922099c13303f7067c72341cd87360e645bc41cb870e344a0dac387072e31420d8ca11147106be1cb839d1a9d06461cb839d1a9505fe27b837c82af341419c8cfa81fb03f44d04117937a0652089c11316a20e045a94113872e0e1c66d40dd872a284a06cc3a31879035e2568a9a815b00dc6c58609015902a65008b95070e357204cc49b091a145a03ac07b145101ae0dc8dc8801b0b6c08b89bb001715fc1464003828605b2000ca0d05b20b7400089f713ea083c50c8a21072226b2000c9d1009206c416c82db00020aac4fe8e9d036a286c0c8803705ee000c51186ad04c6153450389c304ba07940ac80db0026006c0de81af0c5a18d44c685f70c26182c027851b015a285c4718a1c8007000415589fd036a274401b82db05b23a7450d8671009212e433185410c6a18cc30986750ca202a44e1825f140e0794001855d0539000e4e88001055627f40da82db05b23a7450d80370cc618d430980a9138619c412f8a070092079431986750c5a18f42a084b905ee06440d8855d000618a40e6820280070b7416b81fb111d000633889d105b20b6c00089fd1d3a06d450d80370016097c35680031386288c31a86130151002e16d82d9000227f474e8a1b05ee27440da8037032201240d8897d059e281c0f281bd0c5a18d4319863d0c16194c0ff8205042e0854276800b039609d4139800d00d6035c12e854d144601d40ab817f0bc20b8c2de82c880eb0b2c05682c70b7a0684361400b93a2012450381e505b20b6c45340018002274400180371359000e4e880991b1500064e880490c5a18f43248001140e036403a8483048e090c00581c903fd000613880010006090203ac62d01b211ec03a40d98c9218f43388dc5040a023400582650a86091a03ac2930c5a192431e897d00920b6416782d7090613ac27682470486002c08980d901ba09dc0ff8215116201d4403819f0bfd01d616b82d9116226b44e8897d00920b3c03a88b7047203343d940758bea17840bf819f00e919c633889d100920b6c73f8a0703ca09c4449467193a20b6416d89fd0ce23a740da8e5104ae286c01b89c30a7e0fc47034b998992137a2a1c5431445284e1cb83931731158600c856087a3036c1f8854107a1206625f8e9a8d1312bc50945db90320702217c4511c9d10262ee85db0796102421786818d121a02733c2a51b3d14be16e852f0bdd053e2318e668297053c0a54ea986ae3a22753c4bd0a2d3a960c380f89d470a7c1784e9f82a216dc15c4e998d8219841754e9786be3a841b34e93885211da748c18302d93a2e0b481049d1313041844e4185fa12f472047f1878e1fc20a5c14b00513a0623b81a71d01281623b857d14093a1e0c184769c47388c1744e859c7a0ba2011c0230949105e2be84169d03119c2374e7b830a11da70cc1511c3116be2d785b3094939de29283b09cdf16ac2ea4e6d817a0eca72dc0a106f9395600a80250209262e008898a9ca708bc4cf48e38196238a720c4f7094938fe29d85ee93cf0d6c4f34e398afa164a719c01b020938c61ac830a9c57097c045456180220202283cd23020901d60f38031038218d4302804b00f20f2403a44b18b8212c4283400183ca09c40de80010c5a120c2b04e2585b615fc2f74e178a16385a03dc0a300f5387e0308e1e9c43149423a81850765387e26a83288833161420c4e0789723a122c0c85100da20022a7c5530a9e17ba20dc5810bde154c20d4c6d87da31b22a3c5490a8e17ba702c0ff020202fa701c1610c3f187c32c82e49beb15ec2bc84a49307068414b8e47130528d62868a349be30a943334d359a6a15e42b385948c37186c56e402380460df26edc5670b253756215846e86ff13dc1bf4a25864a28946e9c4d10bdd37260db822a9b4b06841754d9d8a960f5a6b0cd611a9936662a6825c9b2b02140288057076534ce0c2818b130a28bc0808e6a99d3011418549c18bca14f20d7c1af03ce012c4e081bc909b0b044264af9909e) (ReplayFast.packedGroup 6 0xafc135826901ea0a4c174865f0c4a37ec2258177048e1154737873a82ef1cb439f84450e660e9c37e82c50336091c0dd83cd02ee197c312826b01ea102c39881330e76115c4be440b888a1ccc22f8dfa879b091c0dd829304d10e9e12381bb074e0a4c20543a78e7e127c39885a1088a1ccc160873d0bea14143748739033e0b4432c869508b21722123c4450e66126c39f8247058a0b0437e849f0e61091e39e849b0e7e156c22287330bea0e9c37e849f0e6214142d085c50d8219841e684450e6606ec0db82930dd20a5c123872e874f126c39f855b088a1ccc1d3873b096e128a1d3c4450e661cf424d873f0ab617d409987310b420e9c3bf44b78d82198434844a388ae18fa24fc1bb0372242224dc56f0e59125638a80811521123615181bb036e1dac14444458e5a0a94222446595420aac553444583761cb413386671ca9102e134872c825b0674036812c8267054409943bf837606e46f643a788ba1ce21d2c52b04550d862c9859b0afe0a9a19ac40d020d0c5600b8c0285ff162c2f742fd87fa0fbc67642fb8bd2164a17cc57b09ad0af65f686a108ca1bb2119c5f3074a0b9a10ec2c3122906a664c8387166d04ce0dd81b90b6e0af2082c19b03321b4a048c929058a218a041c3c707721e6200fc01f15760d04682401f866a0ccc5624017820a024400f8361002e020c4fb89b503561dd437787730222067c56e865b0c3204c409a80f501ee0194385806902d9041600b801f020a26b409986d707821dc2099c105135a005c09983bd0db504ce1e48016820b024416f8e3b002d024604889d3003e123205ac5f5026502660cf861b0d55021625b8304804f2fe45334017802e007e4fd8a12802f007c00b81a905fa1c7c04182fb0ea61b5c3ae82330ee21cdc05a851f03920874322864f04fa26d43ba401f803e1de400b86df05fa1d5c18a808306c21be408780270122067c09a89b50132185c3c1877d0cfe102a013c017046a1b7a00fc01713f61b7a00bc0cb1bca2854065801f05fa005c0428027142e1d4a013c017003e032c04281a9062a0bf424a81e101060e9c3bc8027151e07241188736804f0d8400b801f019602142518591004e02441528748804f0d8400b801f01960214041802705f20bfc0d089b50dde1dd43b98939026a15dc5338617020a19fc22289c70eed0e9e00b801f0196021450b41a98e520e9c366849b0e3a0efc0d4449b94260e9e4fd82fb003e0be400b89c30e390c560328a15062a1d940328a16862b0e9c373849b0ddd0bf617e82a1062a123600b801f010e0be417d86030e910e9e1d386d700da1c721d3c07300de1b3218ac31505f20bec1b182391bc90c5617e82a10e990bf63b482fd08561ca437c8083003e0be400b82fb0ef2021c03983a685fb08e418a8a0d194a26b46f282fb05fe03c4509870705fa1234039849b80e21b1a246c08305f20bec1d3ca1b15590bf617e86ee862b379417d82ff01e2020c24f848d093612540c789a314261c1c17e869d0d8e1bc4377807106290bf617e807300da1b5a17ec08305f20bec17e8aad155e2ac419883a68e0f379404182fb0dce1b3438e870700de2aba18ac315155d286e5578333156d28662bb89c68107020c4fbc32f0e3f007c17c801705f6270a0d4c9f70e3d020e0d480830dde284e17c82fb1bca0d8a0d4c08313f61bba041c293010627ec509871d053606a2509ca13142f0be417d8602835302440d48d9e942b0be417d83629427007c00b808713f6020e6f28361094610ac041476b8306367a041c76b194a007c00b8083052607ac00f801701060be417d8a128ed726b43b582df0536374436683bf0e39284e301871c941b15fc1474a07872e0fb45c54a019a060fb468a49fd830211d24eac19f15b9271e1e589d49387021c301477f874a1a423b4c3610ed109ce162827281c3151407046f3869e349a1b0c77f06c2270c377841f0de5270e21084230ee50d8620e83608eff1dfc20e89c28eff1dfc20e849f091a126c24a869d084a1dd41b0c9fb05f20bec6f2836092fb066c09e81608c7f167c2f985c6848f15fc14540e181c20aac123863f03ad24260a282b490cb0cc41a28d528ed30be417e86291a5a0e1c5b9476192fa2422391ce630e461d84696472387161c8a3b0c39116e51c8e1d18b828e0f1c8c18a871e89470be417d8865094509de124828b0512178c13b44a394d61c1c25187610ed21c743b7ccb703ce31c23b4c71d0ecf07d40f78c248ec329ac543871c8e0f1c1c3b082a114d61d9c38e82fb05fa33ac6738b0f194a26b41d347678e3a07c40fb8c708ecb08e43bc476194d61d223afc3ed0b7d1c1e17c82fd15a22b941c68a4c8ddb303c1f78d628dab178c2e9409985f60bf451540918daa02643b78027002e0bec17e82ff01221da44e3875f1cca109c3b28a2b1b5e1bb408287670ec230ec38349c78daa0bec17e832f1456285236ac76b0daa08ea232c41d08c91b564fb89c70ec102662dd89fd013227dc50086d513f62852500c5bb13fa02644fb83bb0ec127f617c82fd145127de17d82fd13191dae117876a8123118404849e9850e07824f0cc4f03ea31aa3b5c22d0ed5274e15282f081230bf417f809093a301b452749c787761b524e1c57d13c11dae118876a937b345c68e83e71a0911162318444936b15f421489e08ed7)) (q (ReplayFast.packedGroup 6 0x6a659a81e916b5058e0c685ee82c30b7c3b0400b8542002a0afc5530429035e25d80d6828310a450241398af2376a05fc017042601ac05f41338586189a082c19714b502b60fa86b8804705045174005804636bc002409780da033a011c023036e025c08286fb015a2a42082c0970046058a04bc0230dfe025c0dd81b9000a37b4011870304721c4437d80ad0dc604144fd8708820b13640398464815b007400a89fb010d025e0358213015a025c11d40ad80461b240dd81b9000a37b4381806b036e3a8c22287010dc604e437d4023815a008c082806b0046025c0e2410589361b42011c023047208d40dd81b9000a37b408287190e361c9c0cd84ed0cbe189409d8da908961c840b080f70dc904160118235000a06ec0dc8ded0e320afc38d4023800a36a423080170372084411a8005037637b4250848f093a125c011810502be36a400285d1162d04160db8015026606a418881cb03d206d2056c1050196127c05682370a5502b604b80ac820b06e400282e90196041403581c5842608ea0afc743057e1d12082c06b01620bc4149849b046e057c3a58717091a1d0416a86450c9e01ac38b81c90196007400a80810dd60414155827882bf126c00281bb037237b43a14139839201b408282ab1519041603581b7037207240368a8a815b01ac10982e2812f06e41748005812e001428f810502be1c6c3958725027202b436581a1070a39820afc15f012d041600281050a3e1c6c05688fd0eb6127a082c48f093a06e42518005012e08e4082815f891e06dc00a8387070219bc42f4133836e04cc0d4410583721cac38c86cb0be6102c32c86950422140c1c18940812f001428f8105012e1c6c38280ad02bd025e04b851f0eb602b409c815f888a005c250848f093a125c00a88fd004612541cb866f159a31440fa8d30812f025c0af87190e0602b400b84a1091e12740db8497088a23f40118c991886079c55f415f815a057c0b1c49f0df5057e00b84450b4217cc250848f093a06dc24b88fd004632646218abf03ce1c943658da508a6197c32a8e1082731cac16087188267091c59041058266001425b851f02aa1d6c08287190472127a082c51f027204140b1815f08ba1d8a0afc15f0e35058e28f81b90d3a0842082c51f047204120afc1630c46183403581b704721b4c05880cf166e079c590413988be1a4432c86950be606e42bb89408267147c00281550eb6025e04b80ad847212da04bc49f0e55001628f806b037606e409982b7056a186c2ce8139030202b43b6872b0eb21e1c14a81c9000a057c04b843082bf1a2c327827d1d261e12002c1b9000a084204bc44b08e90016056872b0c361d640dd81b9056a0514389806b039206dc00281c5166d0016056872b0c361d640dd81b9056a0514389806b039206dc00281c516610016056851f0eda06ec0dc82b5028a1c4c3a7872b0c361d6403581c9052a06dc2778097000a057c0e28b33166a2d14122826516090716247849d0a2e08e405586e082bf06dc58d8c1d185a05641328ba0800b0aa40eb863d0c5a190432680ad037606e415a81450e261cac30d875900d6072409981b7000a2c6c0af84670ccd00160dd81b70cc6001401b8b32815b147c0dd81b9056a0514173844f0c3617243508705052a01ac09981c902720adc2ce82a90422151437f81bb036e06e40568b1b16662cc459d8681166a13bc04b86410c7a0914326862d160a09945a280050cc502b6035870f037606dc0dc81c50d8e00dc3568c83190a024c6e2847b0a3a0bcc05684330d26191c34746ad836e06e40eb86ad071a3202363c1b70372306c0eb8c22838b1ab431e862d036e1b1c47581c519511b1e0db8c23071a3082356c01506211a86035851f037606e415a814505ce113c30d85c9039204cc15481b7058a08442a286a10d3a2c6a350c1bb036e06e43508b3316622cec34084ef012e18f4122862d160a23ac2028b388d430b1434ec48f093a145c05582390da51a060db81b91662075c59d4667836e309c59f81c51979151600b84a1091e127424b802289e3151427882f28b931d441628700889f1c6c16286fa85cf147c035844f05ce07242e4444f837606e415a8145056e167430d81330ea21d54227870085cf147c17385c9837606e415a8145056e1674099871b0e4a1bec227c19b08ae15dc71342e78a3e04cc0dd81b9056e167415a8145036e04e424786670e0a1bfc38785f3052a0b9c32f86590caa1a5422782330b9237dc2ad838b04d611ac64a444f889e1c32333c1330cce117422b87808ccf06dc64e8133037606e415a814508cd147e11a851e8c3706ec0db81b9056e0ad42f189c48b8b069471a45778a06084224fc445093d14ae1e387268a3f08dc24d86d10e960f2413a8746896f123c24e81b90947145c1084465837606e4232449b9be2126a24fc1b71521126e0dd82a51caa099a1e6cc9119ee07a461e417783422b72035c177046208bc03583cd0d5912560db846993c228fc51e4445803a0054040440b858236921e6c3b9078e1b62035c0c70a6201aa1d3c68108d1091e0f48b6882ef091c37e84450e660e9c39f82c502ee00740db8015047212521d3c17703720ba62898210848f05dc11c86cf034e0f1407c873482ef05dc1238daf0df9091e0bb83bf0e62091c22287330e7a17d40dd819b0e5a) (q (ReplayFast.packedGroup 6 0xb1442944ad858a24f2221c86d110e0b0443943a185aa0eca144c24905110e3e6a683ff1a8904ce0cb80f708ba04ca1c6cdbf0e590b1e24c82c68713004c6f0430587ee0f84588838d17f902166148389071d00966148085004a0c141c7c3a1071a2caa182c4ad071e0c141c68665163a2c9c315863a874334c46148c68871312b41c4438f98a2319461784ad08860c121c4c4cb06090216042838918ae0e3c591438987120e345944085964a31441d08c66800700140014077868201da01ec03d01091d562a684968c0f1534303460b8aaa182a1eec43509120df4010848b07b91cb60e3872c8ea7134c2f747518536380a3a7c381140d1d2e6518387167119463288ce28dcf265438e428d85362072144c28d036e0a221c9c39b07262d7a1c1c3830dcd1b3e1f586cf1a7919263248c348aaf155c4db86b485cf27cc17347058e0a1d2c1cd8b508e530a6c09187288e9b0a6c14a882684fb001413e474990a2234416288ba8e8f1d243a3474b8e0a338238cc71910751ca614d872910651b4e36988128e932be416282bf11711d1e42c884d109d1d160cd85f31c451d0e71e8164843b087447f455d8aba2b0a3a0c9f504e2379a39fc49d058a1cf615f89488e7722ec47381c912611ce639c8a490716294a39cc3a3071a2ba2366cd490d9a34dc28e473790c2242c16289208abb347462486891a1903b6076855c8e530afc37646e78e5234bc3734445848a17ba0e8c4451c5e074239ac2f30dd2172c2f740a181420de20c6c14703191cce07f810100511b9654387670edd06360c68163028a1b92398c7310e66312c0f88ac48e6707cc0fb8a768e63335c61981f515551c963928c33183e07b462547258e4a07cc0f28c9e8db30e541ce8b5e8a47151c11f45218a42148c36c45078082141a397c5210a46126c227472d8092377a395c1f503ce32ca394cd2f16e91c9e0d580d48e4b32240f48cd68e43312456181f51a391c7e0c480a503891c4e2c687128c170ac4077825c82930aec0a4860b056d03f607e808c8e3b0b6c0e28029032a03bc148470791c616520dac1b50e0e2c8a38dc381170d1c66462829912651c5e55a8cf303ea30e238ac9ff03851c4e279849a8e232a641cd839310bd0cb603481931b560cb21c1c39b07060e4c5b746678d8a199a379c9e11491106e5768e26866f0cdc4328d25067234fa19bc343066e1bca20cc41b083206ea387c03d160516160218e3082571614095470d991630d40f48ce28e1707b40f98c208e1307946604707836a35aa382c393072e2d620d4c1a9163d1c0e16c81948e0317b429e4645895e191237fc6ff06a60d1c67146ff955a0d1455b4385870a2e1a37ec35d0b2501de257803100ed19160f786448df729d453e407783ea01da37cc2db03761b1c2a8811a8de3164c2f586f08c8f11ec32381948de3164c71c85e314491bbe24389f08ddb048c40146c98a8e1544135428d8d8e0a32094c1290d911bae36382908dd30bcc2c946e787022e120f1cdd70b2a15fc0f146e589e616e2371c97f139a3182196c47b06591b8623d832a8dbf01740ed46db8d8e17ba36cc2fb0966126c15346d78f160a5c3d846d3852e22ba368cddf03c104fe09f87ea8d9f0ff428e46cd8a3a10046a445b189ea16c40dd412b8642135a094c12b147604a452643ef87de10045c846cb96162c641f68b108d9304ac52046c78b0e160c0dd46b98a5e005a359c4fd0bdd1ab6325859a8d531dec6a0415182a20652353c58d0bdd1a861aa833d148d1a762c785ee82af364c0ab466385e6165200fc01f0cc633ea349c0e514511a3e54e85e30d511a2e2bf85948d03134c4f4467b8bc61652336c66d14f20d4c62c466d868a0d1c542466782420652331cd0f069a2af2326c5470375191e20883268c8b012c264866c8c8316642cd84bd05e5189e26088e08c371f2c3c780f70f490abe15782108c17154412c44418882058a159c2b30419172613780f282ef01b40ce829b1c3a05da2d7ce6d1b291516190835e8a5702fc115405d80ba01640ca431989561a9a042c40106322bac042451f80420422081c0410205147628e851f18120fec5f5451f87ce0fa45fa451d95be304a278c09f032906960d28dfc89df066c15f8e851bf513b62148e3889cb182c42482c11061138e31785fb05e912ee10f8210896f1f6c3d387ee80f300c402581e700f1129665381e089470aac27844a1806e381a24ec49d10fd0ca61858309001e121c194449f88c236a224ec86b10e1048e09187fd05821ffa24dc5710ad206ea24bc26f04b9115e2be8596847b115c11e449587620eb40c28477085610a4195448d815609ca23dc05f10b50816694820514560d6c7324205817a34a46dc8205075d11e60a885b713f1111e0a885b7088e0f6c15c4465818a00a21b2c43104160d940dd423d827a350c0b3823c889f17a42ca444589ca11e42714433899a374a1d3c3a71431005e00b88368863005c51a440b802e16ba0a5c0170295000e00b80028287005c0a143df802e34ca188c0171a690bce00b8df485d3005c70242e7802e386a171c0171c2d0b5600b867a84fb005c7354279802e371a123c0171a35091600b8df2842b005c6d841d7802e1aca0e5c0171b45071600b8d82823b005c08e4029802e00a20ddc017094900962a9843707bd005601280150211) (ReplayFast.packedGroup 6 0x3ac12d425d9af2357a0fec2cb04ba122c51c41cd8e7e1cea048c3971a0d0236048890e804b009416d82a7039a15c41328ea1011a0e5c00041cd804a07f41088787004a0b6416e82af00860732157ce79145107f601285eb03fa1bf46c741fd804a075e00081d7072e0d144dc41d780020e5c02489a1007e30444dc41cd86ba266428e8d8481c715fc13c80e282a3181c22188fb12b5037e46888bb058222ca012c0250112037c2c88e6481e31ec419540df81be0094044822f01a60344691899917ee03c4153857f02a2010408184e7038a397c373825b03fa08420a8c0df004a0224117899902a208442e984ff0ee9054601280891cca009406f80f1054e15fc0e68997054e0094044822f01a60344691899917ee36a4157846702a2119c1088e9f144e083424884cc82a30a040a881d6855f00940448da9054e08bc69189990efe118c0eb89950d9e0a440c4898483af2e2435741cd8112034c0688d2313322fdc021830f0052136c373848b0d8a0abc12d40f1804a03c40128e490542037c04480d301a2348c0e681d701ba10a410284fd0ccd075e2148306839b037c012808901a6034469181d7039a10a43cc866683af392406e41cd804a39242c780df13321d7451440df804a073406f8bf7011208e42c684f30b2212f41828ea6839b037c2c684f3004a02242c884bd01a208e44cc8bf7061e0ff40eb860909260be41d08a0f0705037e01280891cca009406f80891332015c6d484290efa0cac2de843281bf00946c780de81e3399404440ed9cea248206fc0df054215fc0128089045e034c0688239133203b46d48e4301e216ec24f894f02fe0f646a88a2b039a1bd437184b9100611046c841cd811228ac11c8157923e0ee448b40f1804a0224068822f01be0a840698da91c8603c4076876f041e08e4691846704de145c242848b1c1e376424b81570dc61d1c0b081cd121d125e48c8e73189a2262220c1cd11360ef4451423d923a2484485891b10c20f2c11e40f19b521dbc11c89850efe36bc47e87990a2e28446de8e2481db15fc08f80f1032a155c0768d510521037e012808901be39921bfc37f0705037e21480de86c305fc1c140df854e083c0128089045e034c0688d231332199c6d480df04d605a428340df8472182c34e87630916284424b817f075d009606f80250b220d7c2608e9686b715842bd8a28839b2efc1ad844081bf037c215836081bb03740e64607929a110a0e6c1cd1a8e0e745ba457b8a7a1adc5074545980a2fba29fc3b90fe1148e0728210899b1b3423344419a022efa06fc42b088200142c980df0af215ec171444193f60a8411d842b08ee06041c489cf0eae395c165876d04d5105e020816b02d2392a1e7c5e504550d6e65089e283ab2c241c38bdc81c7075410a40818d260842012c0e3071202042c6802506b616142208417054e084410f8207079e3a1c14844418476084435b869281c708bc4cf841701a2034c153807f004a161402b80e2882f02042b480250b0a130c00282110ee6204a040c35b01021dc20d7c1e91955038e00282110f921c72040c02500ae0a840718d6906b6037c02b8081005608ec1c48585042209ac1038e9d04ba0af429f81af1c0e261a071c0d301a21614012807f00ae001410887fd01c603ac13543058eca133439a402593f60d6c012830504760a9c00284410ee10c16012835b0a76144c2918360810b0e5c38d4025841e015c040802b1ad20e242b0800506b616141508d81004a08ec042856f055b1214389408584d60bec3ab822b0316063c72b8e9d04ba105c2498da6804b0a846c0820f000a14ec289850b0a22151436482f30dd206ec71f8607055a131418e8379004a11dc65a8181056a02141828628810b209c40540258a6a0cbc0128477196a060415a8085104f1d1c3d3c74b0f4e06d2012c46f196a119c216802510150f861fb83e117bd06360c6816c8a8b15143898e38902706ec18e8692901f2c841cb8c40901733f41c38b5e90071d646c547fd80521f260518a288f6336fc21947a790be07a41c38d308f4b06247484799875e39b4294867289fb13f4339471d8afe1c723c3c5eb0b251c0e2338e688d9f1a047078d511b7e17ba075c0eb13751b3620585ee8a3b122410643ff8d9a14741ff86ce883f109420f880e8d670a9c2a1c57f0b25133e1d18b3c88830b7425e876f027213aa0eac1d505f1095e49f84990a8503b622080ec81df03bc075870304ad0df627c837c87fb12f428b81d7099e1cd21c7c99b07fa0e3a27cc4f90d651e166a88e6c8f070b5473644fd89f213f434e47818f020f1c1dc87c88f031f3c1dd89228eff068c6fe428d91320a34485477d860e27942968db889d713ac75347799c4a1b4209cc13904f21cd23bbc56d04291dd62d6820c8ee713fc27d86a68ee3273c2cd87571c4a0a9a3b7c2db0afe13ca242c487090910666e684188edb32d46f1476b8a2a198a3acc03f0eb11afe2d0874487fb266c35f83fd1ae51da6363894e8db70b6c36d476785360a544154765827210c21bcca0f06f60de42d986a68ec702ec51c47618176253a3aeca0f0eb716f42f746d38da61c62387cd3f181610046b7403980721c3a3acc03700762c2a3abc5e30b25199603d8e9f13e918ee40588ab052e22f20adc15b1a0518ae45a88bf0582235a265c8bf11ae))))) (q (q (q (ReplayFast.packedGroup 6 0x4e411d82dd083a0a842c7869d085205dc2978531132104e600f86d70b1e1502074c26f02a102de00f8005041e0a8405b82bd027203fc08080e904760b7408e84d7090a0bec4c9852a8273083c15080b7057a157400f86d7000a03a411d82dd023a119c3ab82fb04de17bc2be8192823b0b7428a850d027103a673280b7816e03a42c782a1003e1b5c10782c7036208ec10982dd09e6145c253811d005e09ac2e4854514ce13c46c5862d0c72073c5df822508da063208ec0e9041e1b5c00f82a10aba02dc1638485036208ec16e844b000a097c0b480ff020212dc26b890913262674063852b0bca180c08e88fd06dd047620e8005014a04746ee89db12861b141e787a68363001406ac1a307be035205bc01f01d2163c2ae82a10dae083c233842908da09bc05b823b05ba13cc28b819304d618041fd4193890a0c3c0f0832b06c2180c441831912860b0c37a40b7841e09bc242822f032603541968d2903ba13cc05b8603036217bc21b83cf0e96073440540e98b1e0a8400f86d7041e03a426c802f04d617245df8a670a8a13c4597804b071a3044264834d0bb600041098761047503a62e785150b1e001412f854104760b74297821508621564214846101d1157636b86cc8aab2b8c0f38cb08893121474d84488a83064c3b04233858208ca15ec26b0b920af226bc16b09ad13660e380490ec2253c112823a89af05a425b8194868f0d141a38ae687f709ac1fd85c914ce0d4c27844b99b02077c36d44b787be0ba411d43fb805e09ac2e48545177e304427843e99a620e1c5bb43cf87020e5c3a78b808563155472e40eb832a0ac407543a78b5626221c7c88507921eb21c6c0d7097212bc6a643198fde0f1c4b9424f9126225444f88a1089a0e9a0e5c38d1b41007e6cd846f1cd20c6400f86d7049e072c04682a704fe2a4444e41cb800a083c28a85d50bc617942f385a7039616b435785a309ae006c1b08383885610a419343619a52031c11d424f8632007c36b820f04be011c1b0841d054210ac23a8da9030208ec0bb8b0d0c06054457d824f079e0aea0bbc93712d6254c464883f02ee1fa21b0c31904be007c36b820f0baa179423a8da9030a08ec1158afb06c6180c464883f10f227443f443199cd2083c1f38319003e054400f86d7161a0e4c3908c490b7e340a18cc01f0dae083c2ea8ded0b560c64487889d10c6240c49282bf08aa1c8218cc5d50b56179c2f1826b13160df41c1401f9cd2083c00f86ed07f61ad200fc3610dae083c00f831908e6287c045818104761e6c34c857b10ba048c4e886068633022c1ff8553071e10ac18c8541161a248422e88608633241c2bd84d901d9007e2378361096e007c18c43e793fa0ad218cc45908b61134444401f896e09ac18783610dae083c13782a1085610a41638ddd07d215744de83e70a0207d4344862f0bf612140f0832b192e007c18c8d108abb048c3a380730ab91bd654883c08abb127422e85078e7a255a25bc26b06c21b5c25b842b085203a456985070aba1bd40fa83530e91157663c8c6d18ad12de135830f06c21b5c107826f054210ac214855d092637746d48ad3096e141a2aec1e106562a643a3855c8deb35cc6a283ed1ac9141e5008d1e896f048c3a3807300da12da1b0c5d50b560d840798e2b07fd0d862ea85ab0a2a00140e5820f06c2179c2f282a7011636ec1ff823b0a0e10a450f43e995de2b3c1f48ad886c317542d5826b13160d8220cc1c71b02012420c455384de03cc2a946ed85421bb22a9c2b7056a154c4db45418a822f8a0bbc10f02ed1bb612f85c907fd1ad604583fe87f703cc13786b487cf31041fd83e718dd1b9e2c88dac879f02fc1e746d7804a36b4369c42b0c8d069616b81fd034a1b2e13784668c8f19a40124629854a009212cc4f71cb503be07782588b93172474e41f7947a07dc595461183e207dc63b457b912a212c15f889689e335846fc8c0707da2fc2224c40b08910fbe36583ef1aea2dea1bac36f0705026e04d84f085f318a428580050c82144433186cd0a2615ec29d8237046207ac30882db141a389437c85470312060c0c782f9047e11d43238277076216e41ba85bc8c2308e441a83c50c211b3e2be89b08187030c19346cd88560da2314c57b08fa10a4366842b000a08dc314828c8d9b0cbc4e086b70e02289430146c59152232c1d388cc8af71bfc2bd42998d8a0a6c14c892c8d8b20b414a88228ca31f043da82c10f65192600286298e5e14f2308c6d70f69182e534840115e9181e51987c48af707ac29a86510c9212bc2bd8209038117ae0c7871e8af718bc2fd84df0992322c1cb8b34813b02740ca45658a1619022afcce3155a07d461a45578462267a28ec8090842232211ec23d1231141e2a783d6814f09a4053826c873f003c19542af855e0e7a27ec9af0381048e09186ed10760afc4194129815604a226dc7190ece1b4a1e0c7b7118e0f0446744cd8356331a147ce1f051d125e083827688fb12cc29e444394822d6c0fa8b1e8883267c646428f8b120c9447284d1051d031e29880c6882b1054578834515a110561a983471a7d104e06687b687fb2a041a08c5e818f031c115430f801e38ca183c18507490c160c5822a8597159423e855e855f0abc40d8295102d0abe14d829911f1096e3088d810826105426989a881d7) (ReplayFast.packedGroup 6 0x223a1a8c46906a21aea13ecd57067e2bfa090c1a302de03fc080827c80bf017c09042b79ada0adc5c94365867e318208ac93910820454412427d84fa07321b0c4c10ee619321a8c39100cd0d3e219832a856f0e446ad42ad8e720ab2159c1f303e22b520b1c5d1056d027e04f816309fe0aca192c3270dde0c921a6ca5503ca1b8a1a4cce105fa2f42187c30f0e2d0d1e0f28ca8814310f4050434389d2128a196c87d08be25ca18ec3fd06aa0cf453d43078f7e14143e0417d82fa033a048c6d901222daa174c38b0df50b5e60a83a316290b265e283a316090ab656b8acd0722291212cc25916410a4634b87fe84bb0fac66e423f831e26ca0fec85511821d1446d41bd8a4e314a00bc01705e614ba07cc1a10c1e033a074c1dd19b236fc3a940e18b6216e203cca5f17ca07d45d4402f84ea097421581fd041e0a4411885130a1612f474b899f0a760cbc002802506d21014337802f0022004c11f8261093615a4262812b063a37641bd80f9196a11bc0c082b500f211a454886e5024603a411e8421077602ac44040798e8e0ab403c80e114ee31141f28127101901e60de89ed0c6a2b145f28c9f0c0a049c03c42ad9936311c6088d18847f0a9c11f85491c490a462c6800504760b5c16e8acb055909760fe801f0a2210ac113c50b044d085e215859883fb00140fe842b0ac9021604283e883fb0ba4164856f097a083c75384f5065a0d0c16e82c303fa0974337800f08e6085c368830684bb083c17482c9065a0d0c0fe856f05ba0b0c753848508e6085c0c284a5074907f62b782dd0586099c7538485097a001412e866f0026085c0fe87550522119a12ec267090a0014367821707b612941d2818b02a609721a1c2f104750cb617882e9059215bc700823b05ba0b0c140430f8c222bdc0f98a8285f710ac2cb42e988560b2425e80050aca13ac28682f30b310b5e00284eb047614342e586b885970c741d042c98856166a163c895114a0b0444b42c39d4e162c27942bd808a29ca15bc50d0ed5069600281a48413016410442b183361d42155c3bf06c90a462d88e5c83a70c7c0e9425581ce263c15882548507118473742598b7e2d7a04ec259013a05fa08dc4930b06046a140c35f06d2015c6b4425d8892119a127c3871631019e02186fb0aaa1cac033417781561fd200fc177003e12fc1848243885632d211eca630faa1f6415f87ae82ef05dc114ce0b003d05de0bb842b003e08a410784bf0a2e08f400f84bf04520b1c150866f00260114532423d84de38b4233818108e108a6215801f097e1434113c0050dd1088e2158e7b07610316186899f0189087605b82d507610856482868d1221082611481da81af0e3406b8c5d095631620ffc3c3076e0f143f941d3816e0eca0e7c47b0705072e695838716e1071629f87f5077625d20d2c2e902a5064e0c9896908aa21e20c9c44d08b621ea0bbc42b0d6505b615581fe81c32e945d48baf174603845d64161839a0c3a0abc2c7090a12f47208a39076903161d783ad018a314a060c05d0395023604680c10aa60ffa0a9c18b030a05b2084c15102120714073829081d70a0414180eb02c6065208ec49d0a0e0474256414b8902128208ec2a905861272061c95512e60b1443e40c182c2087442e40b78182119202dce830595009e1d980c102fd007e36b801f004e163475382d309e5009e00f85910ba211ba00fc6d7003e04e40bb401f8aba030c05b801f0dae083c2c7814b02a6055c16b82ef046a13cc21481b30c06267c30182d7083a1214163832506561b84007801b00b619cc74581a51bb20ec42f282b7004e118c06a824f1139009e013811c82ef157405b8157046a06ca0a9c0c3016e39f400f85cf0a1a16ec05b80c30b1e157436b869d02ae0b7c177823519b205dc0c98433075626740ca84291b5e118419583d90116006400d802f02a60aa40d98b0d0cda009c1c681c10c66194c16441778c0606ca0abc0b701860a9a0a5c22d054d030e05b80c3029608b4359414b8546030c732823a827310541a88343069e2b52061c55d05b61b5c1078157085204e43018107018e0c940618a24827302dc0ab8429003e11b4117855d0dae052c2318daf058e05dc1eb858f039e04e4112818c839f05440bf830d039e03541e041cf85b6088c14281cc829702dc0ab822d0852007c236822f0aba0b6c36b820f0116011c2c781cf0e6e052c06386f482970b6c00282930446074c1428195029608f20e7c461129e089411383d9027224620e6c16b02d206520abc2a30dae157411d8d290e4e02e41c18603016e055a013cb0d08d2009c1c7824304ba0564039834514d906ce48f83c70f8d064e2e7894f086614ca09ccb2f02710546008851e82732efc2788a670a8a13241c68372816f0a9405b411d87860f143df40d58f4e0e5c1c086f2816f007c06a813902a202dc36b820f023a064c65a80e883270d240bb411d82a208ec00280d50239054606a8e648273035436b836881d303a423340d5885602dc00f86d7000a083c0a88139090a035411d821305ba11b423181770c0619b45868a9f133a08241c68d8b09ae18b41358def1bfa18f457d817f0c5606cc1a387a682ef25ac1e387e882a310ac05b801f08961b5c1078503052604e4233826f02a22c3443c895312da1afc4a241398dae007c05b842b0b9e)) (q (ReplayFast.packedGroup 6 0x14d447e8477013a10a406083af140603241b280c5092a03c424984c504820ad412a8253043a035c01580d5010903060e188fd030a11dc214841d031e062c0b980f5000a03bc07f80b70182073c36f8603106a04540efc0d50369075611c82f4836b234445d88090be6075a042c0850e2a06d2060c1c30076002c0604199847200bc288830882cb1444113400987ea0fdc00440a380f2028c5f340799612059425f81c317ca2ea40cc8a5f0a0218bc2fd86350c0a18b42fc8079095e2c2401b80050d360e6c0ea803117b62f8c27b8bbb1b02077c2ab87691d3506660cc8d9717b106661cb8b0882fb02ac4284165872e2f62097c19902ca188431186190c1a05f409741fb91a62c4a0e9c16f1a95070e0e181d283af07ec35541d39d4a0c2c0eb41c38386075c75285ed1c1614f20e1c1d700860b4a056c0ad13be0a420dbc5cd0e59068e25e8641048a0bfa0cbc70d072e06a20aec99f0f09049e02a84e700fa35a2092c239102103ee518853c807b2b2455d803d1549039e3db83bb118d00ce5af8b6d1692100401940db8b021eaa051c39d161101ee6d78882809b0a1436f404583f209ba01dc2a1141900a61ce8b2b02de0e645cb8029171a0f7433780110026095a014c029162a01145ce864b008601345c983e514a200ec05180da809b192c0218a51096a3aa45be804d040201ea06dc4b51b15028e06d86350c2603ec0938125172601ee2c88b5a808b00a458a803b07322e5c25a819707e210b404a86350c66184c33a8d8702ba158a014c399172e05bc0228e0119d211ac5ce83dd171a00a45a584b516d2170403d8b470cca039472c835706b22e4c52881a31d0636d203dc4b5068500a6247816f0a06039c2918577014601ec014801d0a62289c18d80dd15b5068e1f18562832f18dc1e8416f873a0e120a3c4510745007600e814682db016414e4039860200e2071c2db01c505ae0db84b8821306dc20c4015802a04220a4c2d90291055e16f8728828f003c0e940e1878e0eec4b240dd88c6111a056c1970332066c3ca4093876a2292027c02f0d6d012e1a38c58801302b458c804b14e2010c1858c17009629c46cb8c19176e0d641ae8bfb0012303a025cc17176e03840db8b19009630640278293097e093c60084f70cc5013e5db8bd701c2083c2808be9179218b4049863d009e1a245fd404f933e2bec109816d009d02b65fa839716310026189841d00120d9c5e3807d008637a2025c39d163100c61a984af006207bc02580ad01ba070a070c353178e012c1548b1881bb18bc1e386dc809312f40db82ff0092151c27980e08003378c0a38001011200bc1084001841e000470080dc828f0004700823901ba0004020807d010e015c6bb80051b5e055c000807d034605bc0a389991c020dfa000ce01000a05a40b582dd074a01f469189990002091a16ec005047202242b0841705ba0b640178211041a122424c8314862f01f40174255828a095415a42c79a76353c1f88bf2850f09046eb42638e161c32075c55101d500260f48008849b261c0f9819083fb1164131411b88be098a03fc24d023501f603f807d0bfd06fe1a98412830f178c3968286828300bc347413988ee061c65a8dad000a1444289850b0dd20bcc23381bf028204e20dfc0050a9610dc22241398a26119c70580050a22142c1798641089638fc14985130a220014281859d081616dc32382410272099408e81bf00f207f44b6841b12a507f61f083e519fd06fe28e81fc804f009c1b7404f986206fc6438cd3009e2aa41a9804b169a0aa606680ac809f013c1994269897e3a32027c1bf190e334c2648c3103d212bc1348cd1009e0ce415481c30c5a18bc2fc85fb0bfa0c5a154cc31006e2d32134c269199e334c15483530b0a2aa2154c5851862032c0df8c8719a62cb45544269872e2d32100c33b080d06fe669839f18620efc55481f5037e08bc1a9820119aa00bc134889884030efc55481bf043e330c1098c310a0218b431e822d073e07d427482010552332c13482c71b5e15ea1cfcc31077e2aa40fa8031037e087c6618213046208b4280801f0c5a335431e84e90402332c29b88c305820e7a1dfc1bf045e0cce1e78cd505eb00bc04441bf99a60bd41ed8aa900aa383c4cf84c519a206fc29b8cd4837f30c425783bf199209a40f981bf0c5e17ec1f580871132010c1998cce87d70cbc27043db99a630c434483da85eb334c61883eb199207cc257899f169a33444c0862f0bf60ce417a43eb99a630c44cf8cd106822aa41df83cf19a90d0625781f50a020d0427143e9895e138c2d243db933e33421e7c39d16990efe3238381005d0ed642582c5112d0ebe0a88dee802f143428a80050cc6172c00b823a82c700140b143ab80260c2a1d2c69f082d01d603a8210819f0684067422180f608841d8439f896a13f21c7c3090616121c1cf40ef8202011a075c0eb01dd0c6e1c7831a874704f46bf4049838e01240db8776874304442118c8e8637109c18d8e7b07650e3e18d85e9084e26aa151c2a300490e361c08b5c81fb1b0c655400180020e5c07e428b93e60a2c2a681ba80731d6401c4381846a00921bdc4cf19710d961d683b3031e027202fc41100bd04fe3f387d70fb604fc3f7433d805e08a2143c28703b909f613e833d06aa2b8218ec31d06ca2a121b9c2ad03ea) (q (ReplayFast.packedGroup 6 0xb2a04ec18d0631014604e80510802012a04ec1df04d607cc0e74051805a01440f981ed174101465d981e5178500fe1348317011208bc3238117007e055402a81e2807f0c5c3238117089e0224117823504722664032841d0a06014401f826d01ea01044978127048a16bc04e8a550c760ef44d3409d9012233c45d8835016900fe33d85d5011203440698999007e373c04e812702a6372c076403f8cf61754044823902e2225c44c8805111a228c4258093033e146401f80a30a720d140ad4051862e191c08b867b089e022411a899900a209b444c815304f238941574279913219ec52a816902a1054e007805700aa09141578a5480a301446e7411782a6075408b4153800a172c25e85910ace02140a982d500d635440aa831703f509ae3848c7c84cb2bcc2c38583055501be40887bf00de233a082c691058a38f40824263828a092434c425d80d6314a12bc02f07ee00b212ac56b0861094e4eb8496839b0a640e688b0849f1aa43bd8bf307f2353a076c89901da1c9201ac759164600d45d542479cae081c18242458afe0b9a0e8c5f31d3218fa048c3550e4501e602a8086807f2da45a78b2103e62d7c01f809100f22db42df84c713da0fb45b084c513ce2d8a048cb5f068a2da203cce8f16be2da45a78b2103e60d14048858b00f20e4c5b386090a6a07420b2c051010f17fc04340cb82ca2462017cb5701962acc639802f1b1e337a065c06516ae032c66f402f848a00ba065cb57019633c40178e0a819708bc55980cb186e33bc4f582f7095e339c2b98440848b33bc61b807d15660cbc06584af05ee15cc6738e5319190906551803a844f0d2417e825c831b0f141e187f6820725441dd87da819b03343f387eb0fde1eac139836d058a0e7433540cd877621dc4b1848d12cd020e1ab80cd01060634185800f00220c2400383291c16121c195840f171e0e1c6ac83a9020506361ab8e0b019a020c0c6822707362e3a113c357000d0636066808306ae001c6b340cd86ae10341c7408386ae3aa4184830b000e080c24384a7001e0cac20680cd044e06340414227873a2c9a041c227010614dc1ce8b910a0218c431786a30bf6137c23f84b116c5089e1ce8b8c831b00a40fa8082819b0d5c00382030616003c184848706561034014835301070e74525407793f600ba023c083108a0eec3cf4031831a180c0bf830b06120f7421c80130916276a016cb07005a29741208030805b00b45e94031873a2f52016c03106a603340168ba703ea01dc3228bcd1772267c2ab822f0f7d00c61138bcb019a14d429b8bd5097e2e9c1c38bcf103213dc01882f71772011c5e64241862e363c5e58227872e2c1a09bc13704d506de22f87430d2105960b281b71001089619b8d8f0695087608889ca8403173402f415386221424287849302a6198a0efcc3f19f1073e0f68c2c836f03dc40e416581ee218208ac6e3009607cc198816480a706dc120405180a2014c08a41cd900e0a5c45341c385d22ffa0dac6a116fa0cfc52841a99762100463a41a3800a0912035c21300d609e20a9c5cb02a505a6214845681fb05a407e419582de09ea0c7cab9073a29020c6c60302fe0f4c185417f8c06001c47b41738bca16f41d8409b81360c9a0b5c6611b49013e02788ed02d60f143e1404f82d61f0c1e383bb11ea013c478416b847205ac0b9822f102a23d40cf829b13aa196c30c89fb11da0e842fb88f282e708bc448416b846a08bc474410d821a01720b2c34d195d0556369816504d2012c1cb81550351012e025870c82d30e5c1ca8b4282cb1b4c0b281690406012e131804a82d3059436982030e1905963698165072a0f320b2c39502c305840f281f3197d05560aa81e503e62d020b0cc7b03da30aa0aacb2b03da2c6a026c1c30099054e0e181a28243070c090415183860d3a09fc1c306c1045e0e182c2822b070c0b0410383861d6a07fc1c306f903c60e1877281d7070c27c40e983861d7206bc1c306f103560e187788193070c33340c183861a9a052c1c30dbd02760e181028137070c23d408583860bfa03cc1c309e5018e0e183d880bf070c2f7405d83860652024c2251aa1011e352816a807b37640e18a090a9d00ce0e1809b041900ae0cf8482802b267c6298e6c8007070c2898239005e1444002853b03aa005401586c905c600cc0a987a50612069c0238003031a134403140338386001400a853b00561b24171851309a6069c0c6402b838600540a987a503aa14ec1188513047200bc288850b0a06001411b815500ba0ecc47e8309034e32d4023802b0c0606546fe800301d204fc07686b103b21b1c03c8049007a0334019405d933e0c24015c1c302a61e9400282f9054e1bac0d380ea802b070c0ea853b0462083c2898239005e14442858005046e05cc01582f31c7e017473b83b3133e0be402f82a71af6054400a817f0b7a004c1378d891afa1baa02fc1c3047200bc288817303aa08c4015853b046e142c289820f00ba0ecc4cf82f901fe0994150816500be07346cd405d838600140b980f511fa366c0d3847708520ddc0b481cd083a073c052810d0c06021407787330bd6017441a81de810b070c086817301ea280c1468117036a021414280d4810b001417c82870df100ae0e1818f030a062c11c802f0a2205cc0ea853b0462083c2898005046e) (ReplayFast.packedGroup 6 0x79c3698ad4819f0154028801f019e0e5412740cf803e079c36980cf08020e5453740cf872a2c02028c1c700a10336004860a80ab033405b86d300aa07bc62c801f019e0e5463f40cf803e10041ca8bb4819b32ec01640b7816e06a462a4055839e29e200ac0551b4200544f740cb804a34a2064c4db0582073201ec3ab007902fe1b98194817b02fc0a1805c80f3010c03c40b780122eac1fc8c5c816b0c3c1cd80b382ce110a058c0190022021a057c2270059025e1e48918806b06b40118e67078e1f2a011c927001a00d4423802313a6256201ac9fb12d600d44bd8097046a25640068847033e17cc176865b0c320e842fb8976812f02d411a8958806b211c11a8959011a00d2027c26500bd00d649380bb12d608d41db8e6512ea39b40418d29004a00fc5ae4023812e00d444287f500da0a6c0d08daf12f617cc176865b0cbe186432a8135077610744ba802302f602c40278daf12f6069c0a78471061a25e4225836b1bed008e14d87f5006a22146d7897b0be601b401180f8812f1fd40888977078a071418d896a806b1fd4055803480471fd40bb83bb12ea0a6c0d088851b5e25ec2f982ed0cb618640d3800511fa25e404b82c11296249c6fe8145004603d408080b7021a04b204bc1a1073a398201ac29b0fea068401a860d0cba1a44172897b057e252c493856f0b5a0dc400f815a806b1fd401a83c512d500d63fa81a1012e013c03680cf016625d472c8927015e001401a831f1baa10ac2258477030602f44a582bf0c2a38f433b40bd8016078403f40978162025a05ac00d0536211a046c29b0019007e05e823700ee02d404680c9007e144c00182310a76267c0c3805f031a028400f80cb1c420e4c39080e68197033404580cb014503362368467087e0a84052401f841e144c00f826f08ce38841ba40c98a26023429a8077016a0094118846f08ee32d44cf820f0272061435e822501262b046238d190682342a049c11d020609bc066408d80ee02d40468513004a11bc23b8cb5041e04e40c086e5012603243a382b5057609843ab40c996ca2b040df8d18812701dc0498e0b01910236001803f083a01dc05a82930a26083c046819901c22a4458687b71176202442888d1015605e412c40e1803e09bc2c8855308ce0f9c12f83ff0e22132a046c077007e083c28980b50b22382c04580c9003e1b2c04640c995222c3444c406788d20e1c033405780ae054200fc237003d02f619e80b580ee08e4114401785e2005a04dc08b0c3600b203fc207018d01be21586490a7a0a84290401f847a0f1408e400d9146204404d88ad021e02d403f88571be2230c4d3800d083a32d2006c01f102200342f989a5048601ba04dc0b5003e00343df8ea3118617cc05e88b70b42054c06482930afe026c2ad80e0813700343df82fb0135032600f85a11d46230c2f9800d0f7e20440ce82d10cb21a542e3855b05421a2a05ecea300fe215c00680c8816b01fc42b801f001a02d446182c1116e02f4064c263047502f603f8857016a007c46182c1116e05142da82511022235400280bd083a1094210814f119e23642be84ed02320c8424d40bd80fe215c1218811115a02d400f88c30be600343df8983119d02d603f8df110ad01fe03f881111aa007c00688c3016a22dc082813d11ba240411d40b5803e204446a81151185007e45188df001a1efc00f814101370f14467401f91be36bc42b88d50ade0a0c46e8451052601fc461881111aa237c6d7885701ee00343df819d003e0dc445b8a970c3e37ea03fc9d31145003600682351185003673280b513f606e473289fb085206ac467800d031602f404d80a0801b39944fd8429024a02d406488a305be269c2bf80e910ae233c46a8303035611d446c800d045e01fc6ec80fd08f2118445b88df022b04ec08240fd91aa237423383cb14162dfc67f40e9919e235418181ab11b2001447e83df11ba1c9c03183cb133203fc0e540c9835611d409288d911aa233c20e80050192215c47e88dd06060f2c45183df0372018c66e40c98222067c07b81790262237c30b84610cfe1a1c09f88dc816b02d42fb88d8816b0a4c092811101921a1405a89fb119e108c70a88ad0542228a05ac0b513f6233a05ac293016a196c30c8125033e108c19d8e08816b049408880c90cfa1a140cf82ed0bba17cc46f89fb1b5e233c46a8857084a054c18180f7016a100c46e855b05050326092819f0cc2187417685f311be27ec6d788cf11aa215c21289be81430cbc3018089009303f41978603070201244cc8d2301a603443678da9145203a4050857f019103f6301803f066d01263018337007e180c1978bf71a4639b4294852d009217a452a8235089e126c72682af0516007425386e3022a070431785fb032203f426483c309b9073e52b8401151106e611783090616080c243800f1b4205c20c6c0771c1505c611c81eb02d734a40fd416783ee07cc0f88a5082c31684119415b8ba6058c2ea4155885611c20a9c1530896366a0a9c44b1b52054c22d81550f760f144644155889637520a9c44b1baa21446d483c50f45051e34881671bfd04fe0a385df016903862e3816b0d8102d6210821c809b06240264039878a038201ac4870169007601c80348037006c00e412782c20f32090c1211309045e20e831c81db06e409f40b58926)))) (q (q (ReplayFast.packedGroup 6 0x14179410d800a2772085c0150475041e00a879e820700543e54101802a1f4207ec0150f8903ee00a87c681f300543e640f5802a1e3a077c0150f4503ae00a87b481d300543eb40e1802a1eca06fc0150f25037600a87dc81a700543d040d1802a1f6a065c0150f2d031e00a87e6818b00543dd40c3802a1f7a05ec0150fc502ee00a87ce817300543c540b5802a1e32058c0150f21028600a87c0813300543e9407b802a1ea2030c0150f11016600a8794809f00543f0403f802a1f9201ec0150f7900c600a879c804300c40af817e802b00542668d291cca08e401f808313f617dc010803d02fd00fe01f80150e4e02e469483831cc900fe00a80a106c60086010823900c200fc0278021046a032c04c403f807e016401082350772399447e841d019600841498239107a25840bc8882807f013c03d809900b208e41dc896308a6015c441803f122d02661dc896680f7008411a80ca80b3008411a83b901962542027c021046a032c1dc823900f6127c6d781931cca107401082350526258441e895101ee17d404c84ef122e043c4a180bb126a16b4027405380ee084201fc0150361008601f81ab002a11d4117872700b205b40f1802100a5029e2158e88814b0304100843708cd022600a80888103020455d839714850206040818d158d023600f8211004f087c0c3823b053e0bbc1048cd9004d02061ce8a4280fb000c4e04069800603ea022c91f00fa25cc03082f112aa210c011800508b201140d380810ab615a42b8806902c2251c0a285b50376023449d8277029a07643998dfc811b210c0cf807d12e617cc176865b0d06008c65a841d085225bc06e8a1912e101a6421806105e201a2040c84300c20bc44aa807d12e617cc011816912de1084088808d03ae03d4136407d908601840118daf10fa03dc03e8955123e15bc0b4896f022210841418971032604f4204808d03ad01f64e9891e80d302344aa406180c225cc6d7887d003e175c4b8813d0046114442180f7123e274c2b785d312aa00342d682b1057e251a030c91f00c2274c4aa406190860114149819f0be60bb432d864f0c3232d4421891f054224ec0878293083a164421486ab12de03d409b4057833609cc0a382c50722042a022c19f0be616ec16f80c305d6197c312887d008a008c02ac45d13b1011643e804512e204f40828022808b067c2f985bb05be030c17586590d2a195c321887d073a0cb40558e710fda251c00a822f1a5223bc4b28045043500ce0108033000608ec00f82f0806701dc010822d00aa0224019405580ee000c0fd40339cb201dc00f800500c213546c0810704a6047c12a8d8d049600cc25f84bd0b360cd402a8057161a1edc0be80e080af03bc0d380bc80ab000c00680df07921942019c0031d360312015c021003e07ac03b820f0006003400f82f10476031c02a4021802a01a411780210056007c10880331ca6015c03e8487091205b40ee8da104fe006410682b90bca0ecc349407d9ca6007c00287830101015e015822f0066015c337800f0542076a02bc033005608bc24386f6806700ac00f80150066012635d839d08d100ae015803f802a07ac019c9fb007d00ae0248211005612442438015045e2a8c03481ab00660a240524049802a08bc11a8aa300d2048403b820f0092394c0c680a100ae1cc403e8163016901f608e81ab056a0924052405780ee00fa024c077002a05c2015c015009200ac03b8170805700540028049048200841178aa300d204841088057005606ec27f807c805715c4015407d800a06ec2da84fb014e02147324057802a01a426187411451012600a816d0e4d00fe00a823902d500ae15e826c804336a400a822f093201a41388021003e084455181ab0065008624584990472008410881630a2d008600a822f00d209c424c8aa3024208340088021146e1534539401580fa015c1c080d1002a1c1c024401580fa19a41c0805700ca08e40698015001a202445d85f5033e0bb432d8619007e22a4015841d0b3500fe00a807d00ae0e0433480d301a208bc11c81fb16ba03a40ae803f090a162407e401580fa015c1c0866901a60344058822f01d6005408940eb80fa015c1c0866901a603440cb40d38d1620d2068c07d1c91015e73280f9007e0404126810100fa2fdc058866901a6034473280f9047207ec2c58475085205cc102808500ae03ac29680a109360a32080ce65007e03e41c640fd80fa27942598e6c81f301f474a40e98e0a058c5ae40cf819e34840c68d05072e2da2067c39d16d103361578dc11c49027e001847c811f000c0474093800614f202ec05d000608e41ad405d8006023c1018598809b000c108404180820592013c04d013e0172001c1d50006033c0c6836280070334067818d0142144c11c823701d2083c0018093023a09bc01340e9846e033c0c680a10a2608e429a801f007e000c39888bb11a21edc428880f015606dc5b483e916c103865af8b6316da1d7c5904027819e1494013898c819f033401f8557003e066417c40cd8a16007c0028640816f12bc38a405587820ef41e487b880a31f6c3db829b0f2d002602880b700aa07d40044055819a2b6453083f915a1014602886d3178201541518d8080ab1b4c1af864680131c3c004867080a3071c02a80cf00a232b407081e917e20fe438740e183d2) (q (ReplayFast.packedGroup 6 0xfc42174015802a0122007c00f008d0066038807300610046159855e801f366402a4003800600440074013800a087c1098db3198900461e18038801f000c02283c50109002600480468007000c121801708ce3752001c00309da003c2b88032801f000c00b805d085613b42be8217001e004412d83d504ba15d406a80a5054216cc0aa818302110046001831b002600442be821709da035c012807700b21aec03a8005006615a4108806b025603b2009c003002610ac007808706d1004e32584ec801f000c215800f00320c8c086400380ba005c02c801b010a00dc02f8013005a01b4055845f004603dc210812f0006024200dc01700360f1c01f401b80c210ac03b80590a0a00141e3804f00ce01941dc80dd0a6211bc00d82230876035406184211459019e030805d0a0a17c4215806707720372033c07b000a02b402c85311cb211bc00d8223062610ec06180d51c4a1084099824701320a644344061878e00c202ec1a708c6055202cc0eb00af0f1c006405584ce00d2023c26d006900c60238055002e034c381804700620154030805700b1011e01a8021002e034c02a8061008e016434886570c86019c06f826f08f207e402e4067802e034c02a806100b21a4432c8695058a046c047405d8162023c05a85190172072410c404780ba023c02383c30195011e02a8061011e011c282845f0a62006c1168059015a0b14713859d0b42035403f80de80bb005c0694055811e0f0c12180ca809b069c0a28e5704c6081c2f281a51cbe08ac4d480d1042100d601a8021006500d601a805d00d2019c00b804d011a0b14037865f0c4a02ac02a802280df005c0268069011a0b142f98da500cd017601a805c80d3090c01a809f0089019e01a806680c710ac044404180d200bc0444035878e040c01a8017020100d601a80770856090c07a81110116024c282831b181a108407c4035813e03ea010c2f104ea0a940448dad1cd210a401a80830042026a01acdad0b1e005c15285911cd200d400f81ad008204d451483af01fd010600f808b08ce28a421a8040808703cc6c68063047e0f5a020c3ef072e0e74163402f80ca010c020832f005e30a2020cb1f00ca010c03b80d8805f0194021842b005e01f41fa83f300de010467a406f80ca10ac000807c8007000c037409f8006049200ac0030029009e0018026808b000c0224035800600d2011c00300450036001800c808f000c023409d8006048204dc0030239025e001809c8127000c08a4091800621ba047c003020d02360018866810b000c05e4067800602ea02fc00310e901760018820809b000c4954037800620e2016c00312b9004e001895e800b042c001c085005a000c15280c7000a004c0738013005a02141528003000a031c3148067083a013429a805f1d1238e4378841f04fa045c04681b5006e052c05b401380ce10740168085054a000c002804d0c5202fc74485930af238e4185800f00261a046ec8350805b08dc098808f010a0a9c02e8067083a150c016804d0c4e3864033841d1d010176033841d010a0a9c2a18003042203c410680110122192c0428067083a0172048c08500ce10741538543004a01340018e29017e017c44c408f809a000c5144067809a000c033842b0151019e0478089018e021402680030b2210a4514832506160c24009848b1bb20244007804d012606f4033409181120244073408f809a000c0544085809a000c514809f011e029c2ca404d818e0394026407d84ae010a03ac1c302de07d40f48a9507162a4a037c9010215010e034804301120c5c6498ce4808701a4101806900861ab2034c069155a06340c74069872e290202fc06f03290176012836880130a4c00440338066244c1e380fc806703f406383bb1219005e016801700ee1b544e44017805a005c2e98757006600b4141801700e900ce0168309097e0c2c04185d30bb228c400885bd00d20eb4019402d80ba017c016867880bf01742c882f080bb00b4237856d00be00b4094809700ba159c2b78591085610a418483a7015e01f408582af051e038a03ec5a90b56172c2d685e50442084202fc0970ace15b4096846f005b159c2b6807d005a15bc6d7808b0146222c04580a3078e0442016c56d0ace00b40d1806b02161b9c178402d805a173406082f0805b15b42e6856f021e15bc2e6805f0afa36bc10a8129010a030402e84611b3a0334017802d013610841f287f901562d52094c56f1b5e022a087ce2500be0524105810e812f159c2b6807d8346391202ec56f00ba008c1e3810280bb15bc40f8daf0116040c431807d0ace15b40d180c1010a0174094407d8ade1734081807d0046375404b405788aa015a09ac4630b8904c60018e0c81a3000c2424021865e0082048c32f02fd01be04882ac80730f1c068403380de00e402240178006007c00b402b806600aa086c57d021904b6042806b0215031e00186b6807300e41dc80c6824b0f141e180ba811b05bc57e8d55067e0ada00ac0150119009e00a8026800300540004051802a014201ac015006901be00a81fe800b0014037409b802a026a00bc015002d011e00a8046815b005405640e7802a039a06dc01501b5048600a8306823f0054140411d802a06ca04ec0150139046600a865081c700140714115802a1e02089c0150711044600a861a821f) (ReplayFast.packedGroup 4 0xa610f8022801300246194027801229e2012c207004500560048a7e8023003401a8629002a00d2004c035004a007c0c68009005600441cb80b2804b00340128009000b07ac25d8004804b00341088035004e0024024400585e20012008c009002100763d2803a80130024006401389761c92004c065011201dc004807900260094020812703e600a2009c0631b590026004808900c6047a004c0350112004c136803900c6022403b8033002600246568d5f177a00c42e0805b0129004e0198035002618a402540138112018c03b84a90066007401a8065100618d431986130ca600dc0678bf11a9634fc5bb801302b20b7c16685c31a8a00f402080550a3634e42f081d2807b09840138ccd059e331201bc0350112019401e4033806a02240318077065e019401b8033007b07cc0208039804e014a01bcc29006607a416483f706f500ce61482d707ee05d2018c1af1a950036010800c805b0134011400d80ae005c050802d0006067c00680c5000a00c46db86590d2a00cc0fe80e080670284480809d1cc200f2018c017006200140198118806300140168003002e0284077819f018a041400d813b006100ce0268034806300f448080e0801709240058189056900b602b803080470084002401b8d22197c32a8625058a11742cf81d112fa))) (q (ReplayFast.packedGroup 2 0xc0c013400b80060b84006829b052a005c09180250056002c41484db0ff6006c3a64005803e0042000c02100ee0044002842b0b3600bc00b800d0006014c0008113004a00a4009800f003a055a002c0770022001400640138026008a005c00b0069007600e80348063010c01a402d805a00d2015c9010045) (q (ReplayFast.packedGroup 1 0xb1406d802d105e01b4074400b800e000402883c70089001e0068003000a0064020829b000202240408017001600b40d384e5019223f40188015000e) (ReplayFast.packedGroup 0 0xa0bc400b800d000a00040018007012e002c02080090582))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19375 : (runProg 6 (evenMask 217) (s19375,get4 s19375 0) p19375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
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
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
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
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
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
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h40 h70 h76 h82 h84 h86 h88 h94 h104 h106 h112 h116 h124
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u124 (R u112 Z3296 112) 124) 127)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s19375 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4911 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1045 u22 22),(R Z6438 u116 116),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2156,Z7151,Z2156,Z2156⟩,Z3328⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z5166,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1370,(R Z6759 u82 82),Z1370,Z1370⟩,⟨(R u49 Z2515 49),Z7297,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3718⟩,⟨⟨Z502,(R Z5522 u26 26),Z502,Z502⟩,⟨Z1712,Z6883,Z1712,Z1712⟩,⟨(R u113 Z2745 113),(R Z7692 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z4138⟩,⟨⟨(R u79 Z742 79),(R Z5962 u82 82),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z7010 u70 70),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,(R u127 Z3056 127),(R Z4654 u106 106)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4976 u26 26) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1158 88),Z6562,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2246,(R Z7178 u82 82),Z2246,Z2246⟩,Z3454⟩,⟨⟨(R u65 Z238 65),(R (R Z5230 u26 26) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u124 Z1424 124),(R Z6790 u116 116),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u113 Z2538 113),(R Z7352 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3809⟩,⟨⟨(R Z562 u76 76),(R Z5550 u26 26),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1799,(R (R (R Z6906 u70 70) u82 82) u94 94),Z1799,Z1799⟩,⟨(R u127 Z2834 127),(R (R Z7730 u94 94) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R (R Z4226 u84 84) u106 106)⟩,⟨⟨(R u15 Z766 15),(R (R Z6034 u70 70) u82 82),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1942 38),(R Z7037 u82 82),(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R u63 Z3128 63),(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5015 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1256 u26 26),(R Z6719 u70 70),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2340,(R (R Z7238 u82 82) u94 94),Z2340,Z2340⟩,Z3522⟩,⟨⟨(R u79 Z341 79),(R Z5262 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1504,(R Z6834 u94 94),Z1504,Z1504⟩,⟨(R u113 Z2575 113),(R Z7396 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3879⟩,⟨⟨(R u79 Z645 79),Z5660,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1828,(R (R Z6929 u70 70) u116 116),Z1828,Z1828⟩,⟨(R u49 Z2920 49),Z7761,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4370 u26 26)⟩,⟨⟨(R Z887 u22 22),Z6106,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u40 Z2040 40),Z7063,(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z3195,(R Z4783 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5105 u26 26),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1318,Z6738,Z1318,Z1318⟩,⟨(R u112 Z2377 112),(R (R Z7262 u82 82) u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3619⟩,⟨⟨(R u1 Z426 1),(R Z5419 u26 26),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1618,Z6855,Z1618,Z1618⟩,⟨(R Z2671 u60 60),Z7648,(R Z2671 u60 60),(R Z2671 u60 60)⟩,Z4046⟩,⟨⟨Z694,(R Z5761 u106 106),Z694,Z694⟩,⟨(R Z1866 u104 104),(R (R Z6983 u70 70) u94 94),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2989 u26 26) u60 60),(R Z7816 u116 116),(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩,Z4524⟩,⟨⟨(R Z967 u84 84),(R Z6230 u82 82),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2138,(R Z7123 u94 94),Z2138,Z2138⟩,(R u63 Z3247 63),Z4853⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4927 u76 76) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z1057 86),Z6458,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2212,Z7162,Z2212,Z2212⟩,Z3375⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z5186,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1388,(R Z6763 u82 82),Z1388,Z1388⟩,⟨(R u113 Z2526 113),(R Z7332 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3735⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5531 u26 26),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z6890 u70 70) u94 94),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2781,(R Z7696 u94 94),Z2781,Z2781⟩,Z4150⟩,⟨⟨(R u79 Z747 79),Z5982,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1929 38),(R Z7014 u70 70),(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R u127 Z3063 127),(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4986 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,(R Z6590 u116 116),Z1167,Z1167⟩,⟨(R u124 (R u112 Z2274 112) 124),(R (R Z7185 u82 82) u116 116),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,Z3463⟩,⟨⟨(R u38 Z256 38),(R Z5237 u84 84),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1447,Z6817,Z1447,Z1447⟩,⟨(R u49 Z2542 49),(R Z7359 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3832⟩,⟨⟨Z581,(R (R Z5571 u26 26) u106 106),Z581,Z581⟩,⟨Z1814,(R (R Z6913 u70 70) u82 82),Z1814,Z1814⟩,⟨(R u127 Z2846 127),Z7740,(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4244 u84 84)⟩,⟨⟨(R u79 Z792 79),(R Z6054 u70 70),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2015,(R (R Z7042 u82 82) u94 94),Z2015,Z2015⟩,(R u127 Z3152 127),Z4757⟩⟩,⟨⟨⟨Z88,(R (R Z5041 u76 76) u106 106),Z88,Z88⟩,⟨Z1262,(R Z6723 u70 70),Z1262,Z1262⟩,⟨(R Z2347 u111 111),(R (R Z7244 u82 82) u94 94),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3553⟩,⟨⟨Z349,(R (R Z5270 u84 84) u106 106),Z349,Z349⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z6838 u94 94),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2598 49),Z7577,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3978⟩,⟨⟨(R u79 Z656 79),Z5671,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1832,(R (R Z6960 u70 70) u94 94),Z1832,Z1832⟩,⟨(R u113 Z2943 113),Z7765,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4384 u26 26)⟩,⟨⟨Z922,(R Z6174 u82 82),Z922,Z922⟩,⟨(R u40 Z2049 40),Z7081,(R u40 Z2049 40),(R u40 Z2049 40)⟩,Z3201,(R Z4818 u26 26)⟩⟩,⟨⟨⟨Z149,(R Z5114 u26 26),Z149,Z149⟩,⟨(R (R Z1336 u82 82) u94 94),Z6743,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7269 u82 82) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3637⟩,⟨⟨(R u65 Z441 65),(R Z5457 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1629,Z6861,Z1629,Z1629⟩,⟨(R u49 Z2707 49),(R Z7657 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,(R Z4062 u76 76)⟩,⟨⟨Z704,(R Z5769 u106 106),Z704,Z704⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R (R Z6989 u70 70) u94 94) u116 116),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u124 Z2995 124),Z7839,(R u124 Z2995 124),(R u124 Z2995 124)⟩,Z4536⟩,⟨⟨Z974,Z6254,Z974,Z974⟩,⟨Z2142,(R Z7127 u94 94),Z2142,Z2142⟩,(R u127 Z3257 127),(R Z4861 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4934 u76 76) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94),(R Z6514 u94 94),(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94),(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94)⟩,⟨Z2224,(R Z7167 u116 116),Z2224,Z2224⟩,Z3417⟩,⟨⟨(R u1 Z199 1),(R (R Z5215 u84 84) u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1393,(R Z6768 u94 94),Z1393,Z1393⟩,⟨(R u113 Z2530 113),Z7341,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3756⟩,⟨⟨(R u15 Z519 15),(R Z5536 u26 26),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6895 u70 70),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u86 Z2792 86),(R Z7704 u94 94),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z4178⟩,⟨⟨(R u79 Z752 79),Z5998,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1934 38),(R Z7026 u70 70),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u124 Z3113 124),(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4995 u76 76) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z6662 u116 116),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2319,(R Z7226 u82 82),Z2319,Z2319⟩,Z3491⟩,⟨⟨(R u15 Z308 15),(R Z5247 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1492,Z6821,Z1492,Z1492⟩,⟨(R u49 Z2546 49),Z7371,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3849⟩,⟨⟨Z588,Z5598,Z588,Z588⟩,⟨(R u40 Z1819 40),(R Z6917 u70 70),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u127 Z2852 127),(R Z7745 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4322⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6070 u70 70),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z7048 u82 82),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u127 Z3163 127),(R Z4771 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5063 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1268,(R (R Z6728 u70 70) u116 116),Z1268,Z1268⟩,⟨Z2355,(R Z7249 u82 82),Z2355,Z2355⟩,Z3585⟩,⟨⟨(R u88 Z385 88),(R Z5276 u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6843,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),Z7604,(R u113 Z2634 113),(R u113 Z2634 113)⟩,(R Z3994 u26 26)⟩,⟨⟨(R u79 Z660 79),Z5709,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u40 Z1836 40),(R Z6972 u70 70),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2953 113),(R Z7784 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4426⟩,⟨⟨Z941,(R Z6194 u82 82),Z941,Z941⟩,⟨Z2108,Z7114,Z2108,Z2108⟩,Z3220,(R Z4825 u26 26)⟩⟩,⟨⟨⟨Z160,Z5138,Z160,Z160⟩,⟨Z1343,Z6747,Z1343,Z1343⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R (R Z7284 u82 82) u116 116),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,Z3644⟩,⟨⟨(R u65 Z450 65),(R Z5481 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z6875 u116 116),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2724,Z7680,Z2724,Z2724⟩,(R Z4092 u76 76)⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z5780,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u38 Z1880 38),(R Z6995 u70 70),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u124 Z3006 124),Z7848,(R u124 Z3006 124),(R u124 Z3006 124)⟩,Z4560⟩,⟨⟨Z984,(R Z6282 u116 116),Z984,Z984⟩,⟨Z2146,(R Z7134 u116 116),Z2146,Z2146⟩,(R u63 Z3266 63),(R Z4876 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4967 u26 26) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1151 u24 24),Z6538,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2240 u111 111),Z7172,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3434⟩,⟨⟨Z218,(R (R Z5225 u26 26) u84 84),Z218,Z218⟩,⟨Z1402,Z6775,Z1402,Z1402⟩,⟨(R u113 Z2534 113),(R Z7345 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3774⟩,⟨⟨(R u79 Z551 79),(R (R Z5544 u26 26) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1789,(R Z6900 u70 70),Z1789,Z1789⟩,⟨(R u63 Z2815 63),(R (R Z7724 u94 94) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z4206 u84 84)⟩,⟨⟨(R u15 Z760 15),(R Z6018 u116 116),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 (R u38 Z1938 38) 40),(R Z7032 u70 70),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,(R (R u124 (R Z3122 u116 116) 124) u128 128),(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5009 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z6707 u116 116),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2328,(R Z7234 u82 82),Z2328,Z2328⟩,Z3498⟩,⟨⟨(R u79 Z331 79),(R Z5257 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1496 u94 94),Z6827,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2550 49),Z7390,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3868⟩,⟨⟨Z618,Z5611,Z618,Z618⟩,⟨(R u40 Z1824 40),(R Z6922 u70 70),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2881 u24 24),(R Z7756 u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩,(R Z4342 u106 106)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z6090 u70 70) u116 116),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 (R u38 Z2033 38) 40),Z7056,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,Z3175,(R Z4776 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5072 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1285,Z6732,Z1285,Z1285⟩,⟨(R u38 Z2365 38),(R (R Z7254 u82 82) u116 116),(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3615⟩,⟨⟨(R u1 Z414 1),(R Z5300 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6847,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2666,Z7643,Z2666,Z2666⟩,Z4018⟩,⟨⟨Z688,(R Z5735 u106 106),Z688,Z688⟩,⟨Z1848,(R Z6978 u70 70),Z1848,Z1848⟩,⟨Z2961,Z7806,Z2961,Z2961⟩,Z4466⟩,⟨⟨Z963,(R Z6214 u82 82),Z963,Z963⟩,⟨(R Z2131 u106 106),(R Z7118 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R (R Z3229 u94 94) u128 128),Z4848⟩⟩,⟨⟨⟨Z165,(R Z5150 u106 106),Z165,Z165⟩,⟨Z1362,(R Z6754 u82 82),Z1362,Z1362⟩,⟨(R u49 Z2509 49),(R Z7289 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3704⟩,⟨⟨(R Z480 u26 26),(R Z5510 u26 26),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6879,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2738 113),(R Z7686 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,(R Z4112 u76 76)⟩,⟨⟨(R u15 Z731 15),(R Z5844 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1919 u102 102),(R Z6999 u70 70),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u127 (R u124 Z3045 124) 127),Z4580⟩,⟨⟨Z1023,Z6314,Z1023,Z1023⟩,⟨Z2152,Z7143,Z2152,Z2152⟩,Z3318,(R (R Z4907 u26 26) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4920 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1046 u22 22),Z6442,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2162,Z7158,Z2162,Z2162⟩,Z3352⟩,⟨⟨(R Z189 u76 76),Z5169,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1371,(R Z6760 u82 82),Z1371,Z1371⟩,⟨(R u49 Z2518 49),Z7299,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3719⟩,⟨⟨(R Z506 u76 76),(R (R Z5525 u26 26) u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u38 Z1723 38),(R (R Z6884 u70 70) u82 82),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2753,(R Z7693 u94 94),Z2753,Z2753⟩,Z4142⟩,⟨⟨(R u79 Z743 79),Z5966,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 (R u38 Z1926 38) 40),(R Z7011 u70 70),(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,(R u127 Z3057 127),Z4684⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4979 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1161 88),Z6566,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2251,(R Z7180 u82 82),Z2251,Z2251⟩,Z3455⟩,⟨⟨(R u65 Z239 65),(R (R Z5232 u26 26) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u124 Z1427 124),Z6792,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u113 Z2539 113),Z7354,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3813⟩,⟨⟨Z567,(R Z5563 u26 26),Z567,Z567⟩,⟨Z1800,(R (R Z6907 u70 70) u82 82),Z1800,Z1800⟩,⟨(R u127 Z2837 127),(R (R Z7731 u94 94) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R Z4232 u84 84)⟩,⟨⟨(R u79 Z786 79),(R Z6038 u70 70),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1943 38),(R Z7038 u82 82),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u63 Z3139 63),(R Z4751 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5018 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1257 u26 26),(R (R Z6720 u70 70) u94 94),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2342 u111 111),(R (R Z7240 u82 82) u94 94),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3536⟩,⟨⟨(R u79 Z343 79),(R Z5265 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1510,(R Z6835 u94 94),Z1510,Z1510⟩,⟨(R (R Z2593 u82 82) u116 116),Z7422,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3881⟩,⟨⟨(R u79 Z646 79),Z5664,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u40 Z1829 40),(R Z6930 u70 70),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2921 49),Z7762,(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4374 u26 26)⟩,⟨⟨(R Z888 u26 26),Z6130,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u40 (R u38 Z2042 38) 40),(R Z7065 u116 116),(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,Z3197,(R Z4806 u106 106)⟩⟩,⟨⟨⟨Z139,(R (R Z5108 u26 26) u106 106),Z139,Z139⟩,⟨Z1324,Z6739,Z1324,Z1324⟩,⟨(R u112 Z2378 112),(R Z7263 u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3620⟩,⟨⟨(R u65 Z434 65),(R Z5420 u26 26),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1619,Z6857,Z1619,Z1619⟩,⟨(R Z2672 u60 60),(R Z7649 u116 116),(R Z2672 u60 60),(R Z2672 u60 60)⟩,(R Z4050 u76 76)⟩,⟨⟨Z695,Z5763,Z695,Z695⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z6986 u70 70) u94 94),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R Z2990 u26 26),Z7836,(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R Z4526 u106 106)⟩,⟨⟨Z969,Z6242,Z969,Z969⟩,⟨Z2139,(R Z7124 u94 94),Z2139,Z2139⟩,(R u127 Z3253 127),Z4856⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4929 u76 76) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1058 86),(R Z6482 u116 116),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2214,(R Z7164 u116 116),Z2214,Z2214⟩,Z3378⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z5191,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1389,Z6764,Z1389,Z1389⟩,⟨(R u113 Z2527 113),Z7333,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3737⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5532 u26 26),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z6891 u70 70),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u86 Z2783 86),(R Z7700 u94 94),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z4152⟩,⟨⟨(R u79 Z748 79),(R Z5986 u94 94),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1930 38),(R Z7015 u70 70),(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u124 Z3100 124),(R (R Z4734 u76 76) u84 84)⟩⟩,⟨⟨⟨Z35,(R Z4990 u76 76),Z35,Z35⟩,⟨Z1181,Z6594,Z1181,Z1181⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z7186 u82 82),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,Z3465⟩,⟨⟨(R u38 Z262 38),(R Z5239 u84 84),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1452,(R Z6818 u94 94),Z1452,Z1452⟩,⟨(R u49 Z2543 49),Z7360,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3842⟩,⟨⟨Z585,(R Z5585 u26 26),Z585,Z585⟩,⟨Z1815,(R (R (R Z6914 u70 70) u82 82) u116 116),Z1815,Z1815⟩,⟨(R u127 Z2847 127),Z7742,(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z4250 u84 84)⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R Z6058 u70 70) u94 94),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z2022,(R Z7043 u82 82),Z2022,Z2022⟩,(R u127 Z3153 127),Z4758⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5059 u26 26) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1264,(R Z6725 u70 70),Z1264,Z1264⟩,⟨Z2348,(R (R (R Z7245 u82 82) u94 94) u116 116),Z2348,Z2348⟩,Z3557⟩,⟨⟨Z353,(R Z5271 u84 84),Z353,Z353⟩,⟨(R (R Z1525 u22 22) u26 26),Z6839,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2610 49),(R Z7587 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R Z3982 u84 84)⟩,⟨⟨(R u79 Z657 79),(R Z5690 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1833,(R (R Z6968 u70 70) u116 116),Z1833,Z1833⟩,⟨(R u113 Z2946 113),(R Z7766 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4410 u26 26)⟩,⟨⟨Z934,(R Z6182 u82 82),Z934,Z934⟩,⟨Z2084,Z7108,Z2084,Z2084⟩,Z3208,(R (R Z4819 u26 26) u106 106)⟩⟩,⟨⟨⟨Z150,Z5128,Z150,Z150⟩,⟨(R (R Z1339 u82 82) u94 94),Z6744,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7270 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3639⟩,⟨⟨(R u65 Z446 65),Z5463,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1630 u24 24),Z6870,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2713 49),Z7662,(R u49 Z2713 49),(R u49 Z2713 49)⟩,(R (R Z4066 u26 26) u76 76)⟩,⟨⟨Z710,(R Z5771 u106 106),Z710,Z710⟩,⟨Z1871,(R (R Z6990 u70 70) u94 94),Z1871,Z1871⟩,⟨Z2998,(R Z7841 u116 116),Z2998,Z2998⟩,Z4544⟩,⟨⟨Z978,Z6258,Z978,Z978⟩,⟨Z2143,Z7131,Z2143,Z2143⟩,(R u127 Z3259 127),Z4863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4936 u76 76) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,(R Z6518 u94 94),Z1129,Z1129⟩,⟨(R Z2236 u111 111),Z7169,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3418⟩,⟨⟨(R u1 Z200 1),(R (R Z5222 u26 26) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1394,Z6769,Z1394,Z1394⟩,⟨(R u113 Z2531 113),Z7342,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3763⟩,⟨⟨(R u15 Z524 15),(R Z5539 u26 26),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1765,(R Z6896 u70 70),Z1765,Z1765⟩,⟨(R u86 Z2794 86),(R (R Z7709 u94 94) u116 116),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z4186⟩,⟨⟨(R u79 Z754 79),Z6006,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 (R u38 Z1935 38) 40),(R (R Z7028 u70 70) u116 116),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,(R (R u124 (R Z3118 u116 116) 124) u128 128),(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5001 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1218 88),(R Z6678 u116 116),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2321,(R (R Z7227 u82 82) u94 94),Z2321,Z2321⟩,Z3493⟩,⟨⟨(R u15 Z309 15),(R Z5248 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1493,Z6824,Z1493,Z1493⟩,⟨(R u49 Z2547 49),(R Z7374 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3854⟩,⟨⟨Z589,Z5607,Z589,Z589⟩,⟨Z1821,(R Z6919 u70 70),Z1821,Z1821⟩,⟨Z2855,Z7746,Z2855,Z2855⟩,Z4326⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6078 u70 70),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z7050 u82 82) u116 116),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u127 Z3164 127),(R Z4772 u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5066 u84 84) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1273,(R Z6729 u70 70),Z1273,Z1273⟩,⟨(R u38 Z2356 38),(R Z7251 u82 82),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3602⟩,⟨⟨(R u88 Z396 88),(R Z5289 u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6844,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2635 113),(R Z7631 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z4006⟩,⟨⟨Z669,(R Z5710 u106 106),Z669,Z669⟩,⟨(R u40 Z1837 40),(R Z6974 u70 70),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2955 113),(R Z7788 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4432⟩,⟨⟨Z960,(R Z6198 u82 82),Z960,Z960⟩,⟨Z2109,(R Z7115 u116 116),Z2109,Z2109⟩,(R (R Z3225 u94 94) u128 128),Z4827⟩⟩,⟨⟨⟨Z161,(R Z5141 u106 106),Z161,Z161⟩,⟨Z1349,(R Z6748 u82 82),Z1349,Z1349⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),(R Z7285 u82 82),(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,Z3649⟩,⟨⟨(R u65 Z452 65),(R Z5488 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6876,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2727 113),(R Z7682 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,(R (R Z4096 u76 76) u106 106)⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z5787,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1887,(R Z6996 u70 70),Z1887,Z1887⟩,⟨Z3009,(R Z7850 u116 116),Z3009,Z3009⟩,(R Z4564 u106 106)⟩,⟨⟨Z985,Z6286,Z985,Z985⟩,⟨Z2147,Z7135,Z2147,Z2147⟩,(R u63 Z3268 63),Z4880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4968 u26 26) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1153 u24 24),Z6546,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2241 u111 111),(R Z7173 u82 82),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3437⟩,⟨⟨(R u65 Z232 65),(R (R Z5227 u26 26) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1411,(R Z6776 u116 116),Z1411,Z1411⟩,⟨(R u113 Z2535 113),(R Z7348 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3793⟩,⟨⟨(R u79 Z555 79),(R Z5545 u26 26),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1796,(R (R Z6901 u70 70) u82 82),Z1796,Z1796⟩,⟨(R u63 Z2820 63),(R Z7726 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,(R Z4210 u84 84)⟩,⟨⟨(R u15 Z761 15),Z6022,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 (R u38 Z1939 38) 40),(R (R Z7034 u70 70) u116 116),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,(R (R u124 (R Z3123 u116 116) 124) u128 128),(R (R Z4744 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5011 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z6713 u70 70),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2329,(R (R Z7235 u82 82) u116 116),Z2329,Z2329⟩,Z3506⟩,⟨⟨(R u79 Z334 79),(R Z5258 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1497 u94 94),(R Z6829 u94 94),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2551 49),Z7391,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3874⟩,⟨⟨(R u15 Z621 15),Z5614,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u40 Z1825 40),(R Z6924 u70 70),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u88 Z2889 88),Z7757,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z4350⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6094 u70 70),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 (R u38 Z2034 38) 40),(R Z7057 u94 94),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,Z3177,(R (R Z4777 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5102 u26 26),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1286,Z6733,Z1286,Z1286⟩,⟨(R u38 Z2366 38),(R Z7255 u82 82),(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3616⟩,⟨⟨(R u1 Z415 1),(R Z5302 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6850,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2668 u60 60),Z7644,(R Z2668 u60 60),(R Z2668 u60 60)⟩,Z4020⟩,⟨⟨Z689,(R Z5737 u106 106),Z689,Z689⟩,⟨Z1853,(R (R Z6979 u70 70) u116 116),Z1853,Z1853⟩,⟨Z2965,(R Z7809 u116 116),Z2965,Z2965⟩,Z4470⟩,⟨⟨(R Z964 u84 84),(R Z6218 u82 82),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2133 u106 106),(R Z7119 u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u63 Z3232 63),Z4849⟩⟩,⟨⟨⟨Z167,Z5152,Z167,Z167⟩,⟨Z1364,(R Z6755 u82 82),Z1364,Z1364⟩,⟨(R u49 Z2510 49),(R (R Z7290 u82 82) u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3706⟩,⟨⟨(R Z483 u26 26),(R Z5511 u26 26),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6880,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2739 113),(R Z7688 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,(R Z4122 u84 84)⟩,⟨⟨(R u15 Z732 15),(R Z5851 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1920 u102 102),(R Z7000 u70 70),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u127 (R u124 Z3049 124) 127),Z4638⟩,⟨⟨Z1038,(R Z6338 u116 116),Z1038,Z1038⟩,⟨Z2153,Z7144,Z2153,Z2153⟩,Z3320,(R Z4908 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4923 u26 26) u76 76) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1048 u22 22),(R Z6450 u94 94),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2189,Z7159,Z2189,Z2189⟩,Z3357⟩,⟨⟨(R Z190 u84 84),(R Z5175 u106 106),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1375,(R (R Z6761 u82 82) u116 116),Z1375,Z1375⟩,⟨(R u49 Z2524 49),Z7324,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3724⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5526 u26 26),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1736,(R Z6885 u70 70),Z1736,Z1736⟩,⟨(R u38 Z2767 38),(R (R Z7694 u94 94) u116 116),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z4146⟩,⟨⟨(R u79 Z744 79),Z5970,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 (R u38 Z1927 38) 40),(R Z7012 u70 70),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,(R u127 Z3061 127),Z4690⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4981 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1162 88),Z6570,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2257,(R Z7183 u82 82),Z2257,Z2257⟩,Z3456⟩,⟨⟨(R Z244 u70 70),(R (R Z5234 u26 26) u84 84),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u124 Z1433 124),(R Z6807 u94 94),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u113 Z2540 113),Z7356,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3823⟩,⟨⟨Z579,(R (R Z5567 u26 26) u106 106),Z579,Z579⟩,⟨Z1812,(R (R Z6909 u70 70) u82 82),Z1812,Z1812⟩,⟨(R u127 Z2840 127),Z7736,(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R Z4234 u84 84)⟩,⟨⟨(R u79 Z787 79),(R Z6042 u70 70),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1977,(R Z7040 u82 82),Z1977,Z1977⟩,(R u63 Z3140 63),(R Z4754 u26 26)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5033 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1259 u26 26),(R Z6721 u70 70),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2343 u111 111),(R (R Z7242 u82 82) u94 94),(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3539⟩,⟨⟨(R u79 Z344 79),(R Z5267 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1516,(R (R Z6836 u94 94) u116 116),Z1516,Z1516⟩,⟨Z2594,(R Z7450 u116 116),Z2594,Z2594⟩,Z3885⟩,⟨⟨(R u79 Z647 79),(R Z5665 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u40 Z1830 40),(R Z6931 u70 70),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2932 49),(R Z7763 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4378 u26 26)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z6158 u116 116),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u40 (R u38 Z2043 38) 40),Z7066,(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,Z3199,(R Z4815 u26 26)⟩⟩,⟨⟨⟨Z141,(R Z5109 u26 26),Z141,Z141⟩,⟨Z1330,Z6740,Z1330,Z1330⟩,⟨(R u112 Z2390 112),(R Z7266 u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3632⟩,⟨⟨(R u65 Z437 65),(R (R Z5424 u26 26) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1627 u24 24),Z6858,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2673 u60 60),Z7650,(R Z2673 u60 60),(R Z2673 u60 60)⟩,(R (R Z4054 u76 76) u84 84)⟩,⟨⟨Z696,Z5765,Z696,Z696⟩,⟨(R Z1868 u116 116),(R (R Z6987 u70 70) u94 94),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R Z2991 u26 26) u60 60),(R Z7837 u116 116),(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩,(R Z4528 u106 106)⟩,⟨⟨Z972,Z6246,Z972,Z972⟩,⟨Z2140,(R (R Z7125 u94 94) u116 116),Z2140,Z2140⟩,(R u127 Z3254 127),Z4858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4930 u76 76) u84 84) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1075,(R Z6494 u94 94),Z1075,Z1075⟩,⟨Z2217,Z7165,Z2217,Z2217⟩,Z3395⟩,⟨⟨Z194,(R (R Z5208 u26 26) u84 84),Z194,Z194⟩,⟨Z1390,Z6766,Z1390,Z1390⟩,⟨(R u113 Z2528 113),Z7338,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3739⟩,⟨⟨Z512,(R Z5534 u26 26),Z512,Z512⟩,⟨(R Z1761 u102 102),(R Z6892 u70 70),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u86 Z2788 86),(R Z7701 u94 94),(R u86 Z2788 86),(R u86 Z2788 86)⟩,(R Z4162 u106 106)⟩,⟨⟨(R u79 Z749 79),Z5990,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1931 38),(R (R Z7024 u70 70) u116 116),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u124 Z3101 124),(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4991 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z6598,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2295,(R Z7187 u82 82),Z2295,Z2295⟩,Z3488⟩,⟨⟨(R Z268 u22 22),(R Z5244 u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1453,Z6819,Z1453,Z1453⟩,⟨(R u49 Z2544 49),Z7361,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3847⟩,⟨⟨Z586,Z5587,Z586,Z586⟩,⟨Z1817,(R (R Z6915 u70 70) u82 82),Z1817,Z1817⟩,⟨(R u127 Z2849 127),Z7743,(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z4314 u26 26)⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z6062 u70 70),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z7045 u82 82),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u127 Z3154 127),(R Z4761 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5061 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1265,(R Z6726 u70 70),Z1265,Z1265⟩,⟨(R u38 Z2353 38),(R (R Z7247 u82 82) u94 94),(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3559⟩,⟨⟨(R u40 Z366 40),(R Z5272 u84 84),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R (R Z1526 u22 22) u26 26),Z6840,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2632 113),(R Z7594 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,(R Z3984 u84 84)⟩,⟨⟨(R u79 Z658 79),(R Z5692 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1834,(R Z6970 u70 70),Z1834,Z1834⟩,⟨(R u113 Z2947 113),(R Z7767 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4412 u26 26)⟩,⟨⟨Z935,(R Z6186 u82 82),Z935,Z935⟩,⟨Z2104,Z7109,Z2104,Z2104⟩,Z3209,(R Z4820 u26 26)⟩⟩,⟨⟨⟨Z158,(R Z5131 u106 106),Z158,Z158⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z6745 u116 116),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u112 Z2493 112),(R Z7279 u82 82),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3641⟩,⟨⟨(R u65 Z447 65),(R Z5466 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1631 u24 24),(R Z6871 u116 116),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2718 49),Z7674,(R u49 Z2718 49),(R u49 Z2718 49)⟩,(R Z4080 u76 76)⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z5773 u106 106),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u38 Z1873 38),(R (R Z6991 u70 70) u94 94),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u124 Z3002 124),(R Z7846 u116 116),(R u124 Z3002 124),(R u124 Z3002 124)⟩,Z4550⟩,⟨⟨Z979,Z6270,Z979,Z979⟩,⟨Z2144,Z7132,Z2144,Z2144⟩,(R u127 Z3261 127),Z4865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4959 u76 76) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1141,(R (R Z6522 u94 94) u116 116),Z1141,Z1141⟩,⟨(R Z2237 u111 111),(R Z7170 u116 116),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3420⟩,⟨⟨(R u1 Z201 1),(R (R Z5223 u26 26) u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1399,Z6771,Z1399,Z1399⟩,⟨(R u113 Z2532 113),(R Z7343 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3765⟩,⟨⟨(R u15 Z531 15),(R Z5541 u26 26),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1770,(R (R Z6898 u70 70) u116 116),Z1770,Z1770⟩,⟨(R u86 Z2797 86),(R Z7719 u94 94),(R u86 Z2797 86),(R u86 Z2797 86)⟩,(R Z4194 u84 84)⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z6010,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z7029 u70 70),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,(R (R u124 (R Z3119 u116 116) 124) u128 128),(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5002 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z6702 u116 116),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2326,(R Z7228 u82 82),Z2326,Z2326⟩,Z3495⟩,⟨⟨(R u15 Z320 15),(R (R Z5251 u84 84) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1494 u94 94),Z6825,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2548 49),Z7387,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3861⟩,⟨⟨Z590,Z5609,Z590,Z590⟩,⟨Z1822,(R Z6920 u70 70),Z1822,Z1822⟩,⟨Z2859,Z7754,Z2859,Z2859⟩,Z4330⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6082 u70 70),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2029 u111 111),(R Z7051 u82 82),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u127 Z3165 127),(R Z4773 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5067 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1282,(R Z6730 u70 70),Z1282,Z1282⟩,⟨(R u38 Z2357 38),(R Z7252 u82 82),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3613⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z5295 u84 84) u106 106),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6845 u116 116),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2636 113),Z7632,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z4008⟩,⟨⟨Z671,Z5714,Z671,Z671⟩,⟨Z1838,(R Z6976 u70 70),Z1838,Z1838⟩,⟨(R u113 Z2956 113),(R Z7794 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4450⟩,⟨⟨Z961,(R Z6202 u82 82),Z961,Z961⟩,⟨Z2121,Z7116,Z2121,Z2121⟩,(R (R Z3226 u94 94) u128 128),Z4838⟩⟩,⟨⟨⟨Z162,Z5145,Z162,Z162⟩,⟨Z1350,(R Z6752 u82 82),Z1350,Z1350⟩,⟨(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),(R Z7286 u82 82),(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128)⟩,Z3697⟩,⟨⟨Z459,(R Z5491 u106 106),Z459,Z459⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6877,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2731 113),Z7684,(R u113 Z2731 113),(R u113 Z2731 113)⟩,(R Z4098 u76 76)⟩,⟨⟨(R u15 Z726 15),(R Z5820 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1912,(R Z6997 u70 70),Z1912,Z1912⟩,⟨(R Z3016 u106 106),(R Z7852 u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z4568⟩,⟨⟨Z986,Z6290,Z986,Z986⟩,⟨Z2150,Z7136,Z2150,Z2150⟩,(R u63 Z3273 63),(R Z4886 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4969 u26 26) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1154 u24 24),Z6550,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2242,(R Z7176 u82 82),Z2242,Z2242⟩,Z3439⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5228 u26 26) u84 84) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1416 u26 26) u60 60),Z6777,(R (R Z1416 u26 26) u60 60),(R (R Z1416 u26 26) u60 60)⟩,⟨(R u113 Z2536 113),(R Z7349 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3794⟩,⟨⟨(R u79 Z556 79),(R Z5546 u26 26),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1797,(R (R Z6904 u70 70) u82 82),Z1797,Z1797⟩,⟨(R u63 Z2821 63),(R (R Z7727 u94 94) u116 116),(R u63 Z2821 63),(R u63 Z2821 63)⟩,(R Z4216 u84 84)⟩,⟨⟨(R u15 Z763 15),Z6026,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 (R u38 Z1940 38) 40),(R (R Z7035 u70 70) u116 116),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,Z3124,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5013 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1235,(R (R Z6714 u70 70) u82 82),Z1235,Z1235⟩,⟨Z2330,(R Z7236 u82 82),Z2330,Z2330⟩,Z3517⟩,⟨⟨(R u79 Z335 79),(R Z5260 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1499,(R Z6830 u94 94),Z1499,Z1499⟩,⟨(R u113 Z2572 113),(R Z7392 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3875⟩,⟨⟨(R u15 Z622 15),Z5653,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1826,(R Z6927 u70 70),Z1826,Z1826⟩,⟨(R (R (R Z2906 u104 104) u116 116) u128 128),Z7758,(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128)⟩,Z4358⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z6098 u70 70),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u40 Z2036 40),Z7058,(R u40 Z2036 40),(R u40 Z2036 40)⟩,Z3190,(R Z4779 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5103 u26 26),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1287,Z6736,Z1287,Z1287⟩,⟨Z2367,(R Z7256 u82 82),Z2367,Z2367⟩,Z3617⟩,⟨⟨(R u1 Z423 1),(R Z5304 u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6851,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2669 u60 60),Z7646,(R Z2669 u60 60),(R Z2669 u60 60)⟩,Z4038⟩,⟨⟨Z690,Z5740,Z690,Z690⟩,⟨Z1859,(R Z6980 u70 70),Z1859,Z1859⟩,⟨(R (R Z2987 u26 26) u60 60),Z7810,(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩,Z4510⟩,⟨⟨(R Z965 u84 84),(R (R Z6222 u82 82) u116 116),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2134 u106 106),(R Z7120 u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u63 Z3233 63),Z4851⟩⟩,⟨⟨⟨Z174,Z5154,Z174,Z174⟩,⟨Z1366,(R Z6756 u82 82),Z1366,Z1366⟩,⟨(R u49 Z2511 49),(R (R Z7291 u82 82) u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3715⟩,⟨⟨(R Z484 u26 26),(R (R Z5514 u26 26) u106 106),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6881 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2743 113),(R Z7689 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z4130⟩,⟨⟨(R u15 Z735 15),Z5915,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1922 u102 102),(R (R Z7006 u70 70) u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u127 (R u124 Z3050 124) 127),Z4640⟩,⟨⟨Z1043,Z6410,Z1043,Z1043⟩,⟨Z2154,Z7146,Z2154,Z2154⟩,Z3324,(R Z4909 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4925 u76 76) u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z1051 86),Z6454,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2191,(R Z7160 u116 116),Z2191,Z2191⟩,Z3370⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z5177 u106 106),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1376,(R Z6762 u82 82),Z1376,Z1376⟩,⟨(R u113 Z2525 113),Z7331,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3733⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5529 u26 26),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1754,(R Z6889 u70 70),Z1754,Z1754⟩,⟨(R Z2775 u22 22),(R Z7695 u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z4148⟩,⟨⟨(R u79 Z745 79),Z5978,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 (R u38 Z1928 38) 40),(R (R Z7013 u70 70) u116 116),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,(R u127 Z3062 127),Z4706⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4984 u76 76) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1165 88),Z6582,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u112 Z2273 112),(R Z7184 u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3458⟩,⟨⟨(R u38 Z251 38),(R Z5235 u84 84),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z6815 u116 116),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2541,Z7357,Z2541,Z2541⟩,Z3830⟩,⟨⟨Z580,(R (R Z5569 u26 26) u106 106),Z580,Z580⟩,⟨Z1813,(R (R Z6911 u70 70) u82 82),Z1813,Z1813⟩,⟨(R u127 Z2841 127),(R Z7738 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z4242 u84 84)⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z6050 u70 70),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u40 Z1978 40),(R Z7041 u82 82),(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u127 Z3151 127),Z4756⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z5039 u76 76) u106 106),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R Z1260 u26 26),(R Z6722 u70 70),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2344 u111 111),(R (R Z7243 u82 82) u94 94),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3543⟩,⟨⟨(R u79 Z346 79),(R Z5269 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z6837 u94 94),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2597 49),(R Z7487 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u79 Z648 79),Z5669,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u40 Z1831 40),(R (R Z6943 u70 70) u116 116),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2940 113),Z7764,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4382 u26 26)⟩,⟨⟨Z917,(R Z6170 u82 82),Z917,Z917⟩,⟨(R u40 (R u38 Z2046 38) 40),Z7067,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,Z3200,(R Z4816 u26 26)⟩⟩,⟨⟨⟨Z146,(R Z5112 u26 26),Z146,Z146⟩,⟨(R (R Z1335 u82 82) u94 94),Z6742,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z7268 u82 82),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3633⟩,⟨⟨(R u65 Z440 65),Z5454,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1628 u24 24),(R Z6860 u116 116),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2700,Z7655,Z2700,Z2700⟩,(R (R Z4056 u76 76) u84 84)⟩,⟨⟨Z697,Z5767,Z697,Z697⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z6988 u70 70) u94 94),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u124 Z2992 124),Z7838,(R u124 Z2992 124),(R u124 Z2992 124)⟩,Z4532⟩,⟨⟨Z973,(R Z6250 u94 94),Z973,Z973⟩,⟨Z2141,(R Z7126 u94 94),Z2141,Z2141⟩,(R u127 Z3256 127),Z4860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4931 u76 76) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z6498 u94 94),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2223,Z7166,Z2223,Z2223⟩,Z3397⟩,⟨⟨(R u1 Z195 1),(R Z5211 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1392,Z6767,Z1392,Z1392⟩,⟨(R u113 Z2529 113),(R Z7340 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3741⟩,⟨⟨(R u15 Z518 15),(R (R Z5535 u26 26) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1762 u106 106),(R Z6893 u70 70),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2790,(R (R Z7702 u94 94) u116 116),Z2790,Z2790⟩,Z4170⟩,⟨⟨(R u79 Z751 79),Z5994,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1933 38),(R Z7025 u70 70),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u124 Z3107 124),(R (R Z4737 u26 26) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4992 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z6618 u116 116),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2318,(R Z7219 u82 82),Z2318,Z2318⟩,Z3489⟩,⟨⟨Z300,(R Z5246 u84 84),Z300,Z300⟩,⟨Z1490,Z6820,Z1490,Z1490⟩,⟨(R u49 Z2545 49),(R Z7367 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3848⟩,⟨⟨Z587,(R Z5591 u106 106),Z587,Z587⟩,⟨Z1818,(R (R Z6916 u70 70) u82 82),Z1818,Z1818⟩,⟨(R u127 Z2850 127),Z7744,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4318⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6066 u70 70),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z7047 u82 82),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u127 Z3162 127),Z4767⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5062 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1267,(R Z6727 u70 70),Z1267,Z1267⟩,⟨Z2354,(R Z7248 u82 82),Z2354,Z2354⟩,Z3575⟩,⟨⟨(R Z374 u24 24),(R Z5274 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1553,Z6842,Z1553,Z1553⟩,⟨(R u113 Z2633 113),Z7596,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3990⟩,⟨⟨(R u79 Z659 79),Z5706,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u40 Z1835 40),(R (R Z6971 u70 70) u94 94),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2952 113),Z7768,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4418 u26 26)⟩,⟨⟨Z940,(R (R Z6190 u82 82) u94 94),Z940,Z940⟩,⟨Z2107,Z7110,Z2107,Z2107⟩,Z3211,(R Z4823 u26 26)⟩⟩,⟨⟨⟨Z159,Z5135,Z159,Z159⟩,⟨Z1341,Z6746,Z1341,Z1341⟩,⟨(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),(R Z7282 u82 82),(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128)⟩,Z3642⟩,⟨⟨(R u65 Z449 65),Z5470,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u88 Z1649 88),Z6873,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2719 49),(R Z7679 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,(R Z4084 u76 76)⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z5776,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u38 Z1874 38),(R Z6993 u70 70),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u124 Z3004 124),(R Z7847 u116 116),(R u124 Z3004 124),(R u124 Z3004 124)⟩,Z4552⟩,⟨⟨Z980,Z6274,Z980,Z980⟩,⟨Z2145,Z7133,Z2145,Z2145⟩,(R (R u127 (R Z3263 u111 111) 127) u128 128),Z4867⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4966 u26 26) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1142,Z6534,Z1142,Z1142⟩,⟨(R Z2238 u111 111),(R Z7171 u116 116),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3432⟩,⟨⟨(R u1 Z213 1),(R (R Z5224 u26 26) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1400,Z6774,Z1400,Z1400⟩,⟨(R u113 Z2533 113),(R Z7344 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3767⟩,⟨⟨(R u79 Z550 79),(R Z5543 u26 26),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1788,(R Z6899 u70 70),Z1788,Z1788⟩,⟨(R Z2800 u102 102),(R (R Z7720 u94 94) u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,(R (R Z4198 u26 26) u84 84)⟩,⟨⟨(R u15 Z759 15),Z6014,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 (R u38 Z1937 38) 40),(R (R Z7031 u70 70) u116 116),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,(R (R u124 Z3120 124) u128 128),(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5005 u76 76) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z6705 u116 116),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2327,(R Z7233 u82 82),Z2327,Z2327⟩,Z3496⟩,⟨⟨(R u79 Z328 79),(R Z5255 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1495 u94 94),(R Z6826 u116 116),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2549 49),(R Z7389 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3866⟩,⟨⟨Z591,(R Z5610 u106 106),Z591,Z591⟩,⟨(R u40 Z1823 40),(R (R Z6921 u70 70) u94 94),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u40 Z2871 40),Z7755,(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z4332⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6086 u70 70),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 (R u38 Z2031 38) 40),(R Z7052 u82 82),(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,(R u127 Z3166 127),(R Z4774 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5070 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1283,(R Z6731 u82 82),Z1283,Z1283⟩,⟨Z2358,(R Z7253 u82 82),Z2358,Z2358⟩,Z3614⟩,⟨⟨Z406,(R (R Z5297 u84 84) u106 106),Z406,Z406⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6846,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2645 u116 116),(R (R Z7640 u94 94) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z4012⟩,⟨⟨Z685,Z5716,Z685,Z685⟩,⟨Z1846,(R Z6977 u70 70),Z1846,Z1846⟩,⟨(R u113 Z2958 113),(R Z7795 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4460⟩,⟨⟨Z962,(R Z6210 u82 82),Z962,Z962⟩,⟨(R Z2130 u106 106),Z7117,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R (R Z3227 u94 94) u128 128),Z4839⟩⟩,⟨⟨⟨Z164,Z5149,Z164,Z164⟩,⟨Z1356,(R (R Z6753 u82 82) u94 94),Z1356,Z1356⟩,⟨(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),(R (R Z7287 u82 82) u116 116),(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128)⟩,Z3703⟩,⟨⟨Z472,(R Z5509 u26 26),Z472,Z472⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6878 u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2732 113),(R Z7685 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,(R Z4100 u76 76)⟩,⟨⟨(R u15 Z727 15),(R Z5840 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1918 u102 102),(R (R Z6998 u70 70) u116 116),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u63 Z3037 63),Z4572⟩,⟨⟨Z990,Z6310,Z990,Z990⟩,⟨Z2151,(R Z7142 u116 116),Z2151,Z2151⟩,Z3317,Z4902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4972 u26 26) u76 76) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1156 88),(R Z6558 u116 116),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2244,(R (R Z7177 u82 82) u94 94),Z2244,Z2244⟩,Z3452⟩,⟨⟨(R u65 Z237 65),(R (R Z5229 u26 26) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1421,Z6783,Z1421,Z1421⟩,⟨(R u113 Z2537 113),(R (R Z7350 u94 94) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3799⟩,⟨⟨(R u79 Z557 79),(R Z5548 u26 26),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1798,(R (R Z6905 u70 70) u82 82),Z1798,Z1798⟩,⟨(R u63 Z2826 63),(R Z7729 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z4224 u84 84)⟩,⟨⟨(R u15 Z764 15),(R Z6030 u70 70),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1941 38),(R Z7036 u70 70),(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R u63 Z3127 63),(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5014 u76 76) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1248,(R Z6715 u70 70),Z1248,Z1248⟩,⟨Z2331,(R Z7237 u82 82),Z2331,Z2331⟩,Z3521⟩,⟨⟨(R u79 Z340 79),(R (R Z5261 u84 84) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1503,(R Z6831 u94 94),Z1503,Z1503⟩,⟨(R u113 Z2573 113),(R Z7395 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3878⟩,⟨⟨(R u15 Z634 15),(R Z5656 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1827,(R Z6928 u70 70),Z1827,Z1827⟩,⟨Z2912,(R Z7760 u116 116),Z2912,Z2912⟩,Z4366⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z6102 u82 82),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u40 Z2037 40),Z7062,(R u40 Z2037 40),(R u40 Z2037 40)⟩,Z3192,(R Z4781 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5104 u26 26),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1317,(R Z6737 u94 94),Z1317,Z1317⟩,⟨(R u38 Z2368 38),(R Z7260 u82 82),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3618⟩,⟨⟨(R u1 Z424 1),(R Z5311 u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1606,(R Z6853 u116 116),Z1606,Z1606⟩,⟨Z2670,Z7647,Z2670,Z2670⟩,Z4040⟩,⟨⟨Z691,Z5751,Z691,Z691⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z6982 u70 70) u94 94),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R Z2988 u26 26) u60 60),(R Z7815 u116 116),(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩,Z4516⟩,⟨⟨(R Z966 u84 84),(R Z6226 u82 82),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2135,(R Z7122 u94 94),Z2135,Z2135⟩,(R u63 Z3237 63),(R Z4852 u106 106)⟩⟩,⟨⟨⟨Z180,Z5156,Z180,Z180⟩,⟨Z1369,(R Z6758 u82 82),Z1369,Z1369⟩,⟨(R u49 Z2514 49),(R Z7292 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3716⟩,⟨⟨Z491,(R Z5521 u26 26),Z491,Z491⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6882 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2744 113),(R Z7691 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,(R Z4134 u26 26)⟩,⟨⟨(R u15 Z741 15),Z5958,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1923,(R Z7008 u70 70),Z1923,Z1923⟩,(R u127 (R u124 Z3051 124) 127),(R Z4652 u106 106)⟩,⟨⟨(R Z1044 u22 22),Z6414,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2155,Z7150,Z2155,Z2155⟩,Z3325,(R Z4910 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19375 ok19375)
