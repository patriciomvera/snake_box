import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s29566 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 57349) (lf 57349)) (node (lf 1908903) (lf 79166716444688) (lf 1908903) (lf 1908903)) (node (lf 59929625469003) (lf 113257751363612) (lf 59929625469003) (lf 59929625469003)) (node (lf 1925227) (lf 1080987064193646688) (lf 1925227) (lf 1925227))) (node (node (lf 9740205143287027277830) (lf 3211625) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8929061900174174208146) (lf 837748703850086416) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327135158341) (lf 1080959576134516782) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175194349) (lf 7969876222341210996748) (lf 16175194349) (lf 16175194349))) (node (node (lf 88520417976457) (lf 95668450738200) (lf 88520417976457) (lf 88520417976457)) (node (lf 138001260109979) (lf 927840484519739416) (lf 138001260109979) (lf 138001260109979)) (node (lf 51133398212635) (lf 927841586850152502) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056315) (lf 129753781469226) (lf 2056315) (lf 2056315))) (node (node (lf 12550627467) (lf 100066497888310) (lf 12550627467) (lf 12550627467)) (node (lf 56630687948871) (lf 131949449314328) (lf 56630687948871) (lf 56630687948871)) (node (lf 942187) (lf 918844280784126024) (lf 942187) (lf 942187)) (node (lf 3416479) (lf 8117450201319434911804) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1138823) (lf 3162439) (lf 1138823) (lf 1138823)) (node (lf 7315365931) (lf 810727101253779472) (lf 7315365931) (lf 7315365931)) (node (lf 121509793849485) (lf 131949717749788) (lf 121509793849485) (lf 121509793849485)) (node (lf 15772246187) (lf 120955406614536) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624270987) (lf 3178869) (lf 13624270987) (lf 13624270987)) (node (lf 103366241173652) (lf 963849490866536464) (lf 103366241173652) (lf 103366241173652)) (node (lf 1761367) (lf 8855301945472603127860) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 115458653700116) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013756563) (lf 107214061027356) (lf 12013756563) (lf 12013756563)) (node (lf 4362575925) (lf 100063880069144) (lf 4362575925) (lf 4362575925)) (node (lf 1126020867820241050) (lf 918836584202731578) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 68727329235005) (lf 134153036005436) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270363) (lf 963877535526600768) (lf 270363) (lf 270363)) (node (lf 1646665) (lf 900818886352863260) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 8855419050058031251528) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 108864805060676) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630683653) (lf 3162451) (lf 4630683653) (lf 4630683653)) (node (lf 16040452239) (lf 783705505637187600) (lf 16040452239) (lf 16040452239)) (node (lf 131405532684431) (lf 7084387489496965791790) (lf 131405532684431) (lf 131405532684431)) (node (lf 131957302051044) (lf 9002956938666584981512) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 79174300680324) (lf 3441021) (lf 79174300680324) (lf 79174300680324)) (node (lf 135252212498582) (lf 95660598853656) (lf 135252212498582) (lf 135252212498582)) (node (lf 1108004270018969750) (lf 981883680853753908) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 112434676557187077582389300) (lf 9002893894868871446548) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 83418980840616371454885892) (lf 131952334995484) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12886450356) (lf 918844280247222296) (lf 12886450356) (lf 12886450356)) (node (lf 68725987057741) (lf 7527172407557188288576) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105591) (lf 1933420) (lf 2105591) (lf 2105591))) (node (node (lf 4362346525) (lf 113262784577614) (lf 4362346525) (lf 4362346525)) (node (lf 128106595147913) (lf 900822184887795740) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986815079) (lf 8265105227498765598796) (lf 7986815079) (lf 7986815079)) (node (lf 3359007) (lf 9003056050843736145988) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3490139) (lf 11208302727) (lf 11208302727)) (node (lf 32439150206995) (lf 7084369458605781860368) (lf 32439150206995) (lf 32439150206995)) (node (lf 102158438020456222074355730) (lf 900815591307804718) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040943823) (lf 118756651761676) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892722831) (lf 819744752043212816) (lf 13892722831) (lf 13892722831)) (node (lf 1405189058732654616) (lf 819750793317302296) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 66526426865737) (lf 8855274924974350483510) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577880247) (lf 9003056024455457079316) (lf 16577880247) (lf 16577880247))) (node (node (lf 963870385950048390) (lf 1080959579020197934) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1613893) (lf 1008919572671741976) (lf 1613893) (lf 1613893)) (node (lf 1585337444088905816) (lf 927847081992372288) (lf 1585337444088905816) (lf 1585337444088905816)) (node (lf 8657838145) (lf 8117414160427787976742) (lf 8657838145) (lf 8657838145))) (node (node (lf 1368227) (lf 1008923975214694486) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 927851479636181020) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870068535266164902) (lf 119854821228628) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457325) (lf 127558113624156) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548869) (lf 3408193) (lf 548869) (lf 548869)) (node (lf 3959808043) (lf 837748699420622864) (lf 3959808043) (lf 3959808043)) (node (lf 51132458639373) (lf 131948912214044) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449960491) (lf 76974940848136) (lf 7449960491) (lf 7449960491))) (node (node (lf 9731907717) (lf 3178861) (lf 9731907717) (lf 9731907717)) (node (lf 3557187605) (lf 864770301345923088) (lf 3557187605) (lf 3557187605)) (node (lf 64327672078421) (lf 819754093865517108) (lf 64327672078421) (lf 64327672078421)) (node (lf 17248952553) (lf 118756651761676) (lf 17248952553) (lf 17248952553))) (node (node (lf 720655664502898824) (lf 105564055535640) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1126003273486385306) (lf 1080962874132037656) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 12765696388194831515674) (lf 8855446061760190873654) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 8255135803) (lf 111062620389426) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129237069845) (lf 107214866645050) (lf 51129237069845) (lf 51129237069845)) (node (lf 127007486189767) (lf 819750793317302300) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990885) (lf 8043708267617806041160) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 115461338054716) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204363) (lf 3195211) (lf 1204363) (lf 1204363)) (node (lf 1351139265865924620) (lf 900799095143366672) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 130305886822541) (lf 7379508373079091216430) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722712141) (lf 97865662087176) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 7453250302387237781643) (lf 3342709) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098981675319574676) (lf 79172890951696) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12618104419007622332438) (lf 900818887158333492) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16846315731) (lf 129752305074196) (lf 16846315731) (lf 16846315731))) (node (node (lf 1220629) (lf 102265520603164) (lf 1220629) (lf 1220629)) (node (lf 8389140541) (lf 981886979388424216) (lf 8389140541) (lf 8389140541)) (node (lf 53332555817045) (lf 1008908577555513402) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658288700) (lf 120959433146436) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 188431) (lf 1008913531800387648) (lf 188431) (lf 188431)) (node (lf 57730333745223) (lf 963869282075574300) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258181) (lf 1008916276016054344) (lf 7047258181) (lf 7047258181)) (node (lf 3195157) (lf 120959433146436) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000375941) (lf 3342675) (lf 10000375941) (lf 10000375941)) (node (lf 1071952929991475342) (lf 783705508053106704) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130855776862350) (lf 8855274920576303972398) (lf 130855776862350) (lf 130855776862350)) (node (lf 131957302001868) (lf 7231790286609372577804) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 112159649513604) (lf 3359103) (lf 112159649513604) (lf 112159649513604)) (node (lf 8120623157) (lf 105557411463192) (lf 8120623157) (lf 8120623157)) (node (lf 48934106603593) (lf 98964368687156) (lf 48934106603593) (lf 48934106603593)) (node (lf 112434676557187076642734132) (lf 120956211920916) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12080816274) (lf 13087244316) (lf 12080816274) (lf 12080816274)) (node (lf 17248559293) (lf 981894675969933336) (lf 17248559293) (lf 17248559293)) (node (lf 51132995575837) (lf 8043681241621995257920) (lf 51132995575837) (lf 51132995575837)) (node (lf 2023663) (lf 127557442535506) (lf 2023663) (lf 2023663))) (node (node (lf 6509830169) (lf 113262784905294) (lf 6509830169) (lf 6509830169)) (node (lf 128107668906121) (lf 981886979388424220) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798663) (lf 1008918474770874444) (lf 7986798663) (lf 7986798663)) (node (lf 3522847) (lf 134153707094086) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 11208417415) (lf 11208417415)) (node (lf 92487031301390908245950482) (lf 819734302656217104) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1089990970954113218) (lf 927837186387722286) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16040714415) (lf 134149814779916) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706439) (lf 918823943845543952) (lf 13892706439) (lf 13892706439)) (node (lf 67624059232283) (lf 918829986595848216) (lf 67624059232283) (lf 67624059232283)) (node (lf 53332287234073) (lf 864791189650931766) (lf 53332287234073) (lf 53332287234073)) (node (lf 1112522164304265398) (lf 1359910) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5972893717) (lf 981883685752750132) (lf 5972893717) (lf 5972893717)) (node (lf 97926681115941660810297348) (lf 131948912214040) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345474265) (lf 1008911876090396736) (lf 141302345474265) (lf 141302345474265)) (node (lf 141303352131776) (lf 134151559610406) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 56628540203047) (lf 1008926174237950042) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314784459) (lf 1080973869248479260) (lf 129207314784459) (lf 129207314784459)) (node (lf 66528037642313) (lf 123153624596564) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506479) (lf 134155988795496) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 548871) (lf 3522881) (lf 548871) (lf 548871)) (node (lf 129205167055019) (lf 927820693310210064) (lf 129205167055019) (lf 129205167055019)) (node (lf 12249124496039062568972) (lf 1008926169741606940) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040960235) (lf 93467615510536) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 3375473) (lf 1138699) (lf 1138699)) (node (lf 4094074901) (lf 8043681215233716191248) (lf 4094074901) (lf 4094074901)) (node (lf 64327403610133) (lf 7084387492795500675124) (lf 64327403610133) (lf 64327403610133)) (node (lf 8255348851) (lf 134149814779916) (lf 8255348851) (lf 8255348851))) (node (node (lf 5570453523) (lf 117660831105048) (lf 5570453523) (lf 5570453523)) (node (lf 4362575931) (lf 900819985864507416) (lf 4362575931) (lf 4362575931)) (node (lf 138003542139083) (lf 100063880609846) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250171) (lf 129754318340146) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384569877) (lf 102265521143866) (lf 51131384569877) (lf 51131384569877)) (node (lf 127008023109831) (lf 927837185984806940) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990887) (lf 981894675970031688) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 134153036005436) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3342667) (lf 1597587) (lf 1597587)) (node (lf 1360147563759878182) (lf 1008885487810871312) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 1062962225558880396) (lf 810743598491795502) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584194637) (lf 108860778528776) (lf 7584194637) (lf 7584194637))) (node (node (lf 15944059559941) (lf 3424633) (lf 15944059559941) (lf 15944059559941)) (node (lf 65424633159703) (lf 8265123208911926280208) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415303) (lf 900818889842688052) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007157) (lf 7969840197942238478356) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 113260637044764) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570810909) (lf 927847081589604376) (lf 68723570810909) (lf 68723570810909)) (node (lf 51133398294605) (lf 8855401027962940342330) (lf 51133398294605) (lf 51133398294605)) (node (lf 1056891) (lf 1622086) (lf 1056891) (lf 1056891))) (node (node (lf 1319055) (lf 107215269593152) (lf 1319055) (lf 1319055)) (node (lf 48933166948361) (lf 98964099989532) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906709733) (lf 8265069198701746569292) (lf 15906709733) (lf 15906709733)) (node (lf 3424537) (lf 7969939303522319876164) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006706695) (lf 3408215) (lf 1006706695) (lf 1006706695)) (node (lf 12953444497) (lf 7379508356586416799760) (lf 12953444497) (lf 12953444497)) (node (lf 47834460741651) (lf 7527136368864564609070) (lf 47834460741651) (lf 47834460741651)) (node (lf 7584211023) (lf 91268860657676) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973575) (lf 3473791) (lf 1140973575) (lf 1140973575)) (node (lf 4362510361) (lf 5637373976) (lf 4362510361) (lf 4362510361)) (node (lf 66526963769431) (lf 981883683135504436) (lf 66526963769431) (lf 66526963769431)) (node (lf 134706416615604) (lf 7969939277134040809492) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1237015) (lf 864786796906020910) (lf 1237015) (lf 1237015)) (node (lf 565315) (lf 109959484866584) (lf 565315) (lf 565315)) (node (lf 123709890977997) (lf 900825486912454720) (lf 123709890977997) (lf 123709890977997)) (node (lf 8658067569) (lf 127558113624156) (lf 8658067569) (lf 8658067569))) (node (node (lf 12953329809) (lf 123156241842260) (lf 12953329809) (lf 12953329809)) (node (lf 8560262138234951729288) (lf 102262903357468) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577798375) (lf 1008919572671791182) (lf 16577798375) (lf 16577798375)) (node (lf 3309863) (lf 134153975529546) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 133602945179827) (lf 8855256889685120040976) (lf 133602945179827) (lf 133602945179827)) (node (lf 8929206034056095482002) (lf 1008901980485746734) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926084186217) (lf 7231970430594467725324) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9346855575561) (lf 981874338628845584) (lf 9346855575561) (lf 9346855575561)) (node (lf 103916399648939) (lf 1008901980485435416) (lf 103916399648939) (lf 103916399648939)) (node (lf 103972048137830297449857048) (lf 864791192066850870) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 70926621122665) (lf 103365502009386) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1269787) (lf 837769597188259894) (lf 1269787) (lf 1269787)) (node (lf 125907571875973) (lf 117655797940248) (lf 125907571875973) (lf 125907571875973)) (node (lf 123709823844512) (lf 8265105220901695832128) (lf 123709823844512) (lf 123709823844512)) (node (lf 3219847) (lf 111062620389426) (lf 3219847) (lf 3219847))) (node (node (lf 12282355879) (lf 1080987066810892384) (lf 12282355879) (lf 12282355879)) (node (lf 8634058124478226456770) (lf 963882476215304220) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13282196226605860044872) (lf 1008923972329013334) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3227955) (lf 9002984000946279481426) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1138821) (lf 1138821)) (node (lf 1053937981793255562) (lf 1080943082922508304) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 121509793849541) (lf 1080987063388209180) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943819) (lf 111059801817096) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403029131) (lf 3482023) (lf 10403029131) (lf 10403029131)) (node (lf 103915996995733) (lf 7600977371862391160848) (lf 103915996995733) (lf 103915996995733)) (node (lf 64327135043605) (lf 7600923348458071916596) (lf 64327135043605) (lf 64327135043605)) (node (lf 7718199347) (lf 9003074034455920082956) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013707411) (lf 13087211544) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860085) (lf 981884780365135896) (lf 68723570860085) (lf 68723570860085)) (node (lf 138003407855771) (lf 864793391358541882) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732019261) (lf 118759872987196) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 85837127663781805736280084) (lf 105558753935395) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7896134315035445444742) (lf 95665565057052) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925315) (lf 8265105225299742343240) (lf 1925315) (lf 1925315)) (node (lf 3375377) (lf 9002983988851651575868) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409359877) (lf 3359055) (lf 1409359877) (lf 1409359877)) (node (lf 11745452175) (lf 6641611572038928285712) (lf 11745452175) (lf 11745452175)) (node (lf 1504262753983479822) (lf 8264961095818015064110) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 110016824881924623630630988) (lf 120955406614536) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5167620109) (lf 3219847) (lf 5167620109) (lf 5167620109)) (node (lf 135801968320663) (lf 1008885489690476560) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 918833288083767348) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727597867061) (lf 7748515297854340235284) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 83417800140907063963435012) (lf 119857706909724) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105565801365684) (lf 1008911876090232856) (lf 105565801365684) (lf 105565801365684)) (node (lf 68725718605853) (lf 1008908579434659898) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007727) (lf 1720402) (lf 1007727) (lf 1007727))) (node (node (lf 87971266216078) (lf 109959216431171) (lf 87971266216078) (lf 87971266216078)) (node (lf 128106595147973) (lf 1008906378532012060) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676933) (lf 1008918473160163404) (lf 15906676933) (lf 15906676933)) (node (lf 3440925) (lf 8117540277710028996676) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617434119) (lf 3178841) (lf 2617434119) (lf 2617434119)) (node (lf 1974417) (lf 8855247882485865283600) (lf 1974417) (lf 1974417)) (node (lf 63228026183699) (lf 8855301942174068244526) (lf 63228026183699) (lf 63228026183699)) (node (lf 16175194347) (lf 107761535320076) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301985295) (lf 107215269134371) (lf 5301985295) (lf 5301985295)) (node (lf 1405158271735988248) (lf 131948911755288) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 66526426882073) (lf 1080962874669400116) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121147479) (lf 8117540251321749930004) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642899) (lf 95668451049518) (lf 14429642899) (lf 14429642899)) (node (lf 1614019) (lf 1080976068271767576) (lf 1614019) (lf 1614019)) (node (lf 123160135155916) (lf 8265060184905422045248) (lf 123160135155916) (lf 123160135155916)) (node (lf 8658034785) (lf 134155988795496) (lf 8658034785) (lf 8658034785))) (node (node (lf 1335331) (lf 8053751875) (lf 1335331) (lf 1335331)) (node (lf 58829174317131) (lf 1008911876090232860) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040911015) (lf 113258020143182) (lf 16040911015) (lf 16040911015)) (node (lf 3309867) (lf 134154512400466) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40133852274697) (lf 3228003) (lf 40133852274697) (lf 40133852274697)) (node (lf 133603213631667) (lf 837748701165731856) (lf 133603213631667) (lf 133603213631667)) (node (lf 48933972369429) (lf 981880384332185646) (lf 48933972369429) (lf 48933972369429)) (node (lf 1657395039200723052) (lf 8707709956493916209164) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1224996691971784712) (lf 89619862355984) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 138001394393259) (lf 819754091852234776) (lf 138001394393259) (lf 138001394393259)) (node (lf 123159866687688) (lf 900819989085880374) (lf 123159866687688) (lf 123159866687688)) (node (lf 8658034793) (lf 115460130095146) (lf 8658034793) (lf 8658034793))) (node (node (lf 3959644179) (lf 981884785264377910) (lf 3959644179) (lf 3959644179)) (node (lf 1026930679425286276) (lf 119855089664024) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 876645) (lf 1008911877969543232) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 134152364916786) (lf 3293443) (lf 3293443))) (node (node (lf 15503646887) (lf 131952335061104) (lf 15503646887) (lf 15503646887)) (node (lf 1679437) (lf 112158239719452) (lf 1679437) (lf 1679437)) (node (lf 16175145189) (lf 1008926171620704346) (lf 16175145189) (lf 16175145189)) (node (lf 3277113) (lf 8707908156658962727000) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 90117) (lf 3506491) (lf 90117) (lf 90117)) (node (lf 1908873) (lf 783705503086870544) (lf 1908873) (lf 1908873)) (node (lf 51132458688525) (lf 117653516222492) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315742795) (lf 123153624793184) (lf 7315742795) (lf 7315742795))) (node (node (lf 9740205143287027277828) (lf 3260777) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8929061901273685835922) (lf 7379562399781945344016) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 46734814781461) (lf 1080959576402952238) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194345) (lf 9002893890470824935436) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731940489) (lf 95662008287256) (lf 9731940489) (lf 9731940489)) (node (lf 846779546229620890) (lf 98961684070424) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 67626072694859) (lf 1008906378532257846) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615707) (lf 134151828045866) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111115) (lf 107214598537270) (lf 14698111115) (lf 14698111115)) (node (lf 98531217785703672605851654) (lf 131949717749784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 106994141370981130044981282) (lf 8265060189303468556360) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3449251) (lf 8560172059089269456956) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1204359) (lf 3211591) (lf 1204359) (lf 1204359)) (node (lf 7315218445) (lf 819734300642738192) (lf 7315218445) (lf 7315218445)) (node (lf 130305886871693) (lf 8322482204) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234301610) (lf 127552476479496) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476885643) (lf 3195253) (lf 11476885643) (lf 11476885643)) (node (lf 134153036538034) (lf 981863889644453904) (lf 134153036538034) (lf 134153036538034)) (node (lf 48934106587207) (lf 864790092555223092) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662515) (lf 118757188632596) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161240211) (lf 98966985670684) (lf 14161240211) (lf 14161240211)) (node (lf 35738221977629) (lf 864793387331960856) (lf 35738221977629) (lf 35738221977629)) (node (lf 1126020867820175514) (lf 8855355991966666555450) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 68726792364093) (lf 1605700) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 270351) (lf 981890282822516800) (lf 270351) (lf 270351)) (node (lf 48933166964805) (lf 918833285130780700) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 981894677983346760) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 9002902928456405270596) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9463472261) (lf 3195219) (lf 9463472261) (lf 9463472261)) (node (lf 96218744414351) (lf 7895990169053459496976) (lf 96218744414351) (lf 96218744414351)) (node (lf 130855776895174) (lf 7379535394676855488558) (lf 130855776895174) (lf 130855776895174)) (node (lf 1080994218402152652) (lf 9003056017858387312648) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 918813498284261508) (lf 3473789) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1107986125593821334) (lf 98959536390168) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1108003719927611542) (lf 1008905279020630068) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 112434676557187077582258228) (lf 111060607123476) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 83418980840616371656237060) (lf 131954482479132) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1581121) (lf 927851479636181016) (lf 1581121) (lf 1581121)) (node (lf 53332555702301) (lf 7600959383852160712768) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105583) (lf 1998964) (lf 2105583) (lf 2105583))) (node (node (lf 6509830173) (lf 1008919577168183374) (lf 6509830173) (lf 6509830173)) (node (lf 128107668906181) (lf 918836583665713180) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274567) (lf 963882478497087564) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 118760544075846) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3178845) (lf 13355786375) (lf 13355786375)) (node (lf 63225878454323) (lf 7379517363785671557136) (lf 63225878454323) (lf 63225878454323)) (node (lf 133605361377491) (lf 918829987132964910) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040943791) (lf 120955675049996) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 837759150552727568) (lf 11745222795) (lf 11745222795)) (node (lf 1531963) (lf 837765192095219736) (lf 1531963) (lf 1531963)) (node (lf 48933972287513) (lf 7379562420672666271798) (lf 48933972287513) (lf 48933972287513)) (node (lf 16577781975) (lf 93469628776486) (lf 16577781975) (lf 16577781975))) (node (node (lf 13745439023113) (lf 95668451344430) (lf 13745439023113) (lf 13745439023113)) (node (lf 97926681115943860034904130) (lf 113257751363608) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 12987084341976316444704) (lf 927847084408291392) (lf 12987084341976316444704) (lf 12987084341976316444704)) (node (lf 17248952545) (lf 107763280150566) (lf 17248952545) (lf 17248952545))) (node (node (lf 1400995) (lf 117658683899990) (lf 1400995) (lf 1400995)) (node (lf 120410416455883) (lf 109956800512028) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908841) (lf 119855089664084) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 129757136912476) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 90119) (lf 3440961) (lf 90119) (lf 90119)) (node (lf 32438747488267) (lf 864770297587499024) (lf 32438747488267) (lf 32438747488267)) (node (lf 59928551661581) (lf 8053751836) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255266891) (lf 81372987424776) (lf 8255266891) (lf 8255266891))) (node (node (lf 13490004101) (lf 3195245) (lf 13490004101) (lf 13490004101)) (node (lf 7852171315) (lf 7527172381168909221904) (lf 7852171315) (lf 7852171315)) (node (lf 51133264076821) (lf 8264961099116549947444) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153054011731837160) (lf 120955675049996) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1204243) (lf 107215269134360) (lf 1204243) (lf 1204243)) (node (lf 1126002723126591642) (lf 98964099989528) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 121510733439179) (lf 1008906380142968886) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 1458226) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129505521685) (lf 981886984287633466) (lf 51129505521685) (lf 51129505521685)) (node (lf 113812943986823) (lf 837765192095219740) (lf 113812943986823) (lf 113812943986823)) (node (lf 1876163) (lf 927851482454802504) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 120958896275516) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3244363) (lf 1335435) (lf 1335435)) (node (lf 164933992415244) (lf 918813493921284112) (lf 164933992415244) (lf 164933992415244)) (node (lf 130306960629901) (lf 810743596075876398) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389501035) (lf 7305793433487435923464) (lf 8389501035) (lf 8389501035))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 134153036538004) (lf 79173159387152) (lf 134153036538004) (lf 134153036538004)) (node (lf 119311441748167) (lf 8043681235024925491252) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315699) (lf 134150351650836) (lf 16846315699) (lf 16846315699))) (node (node (lf 29139004465171) (lf 105564055535644) (lf 29139004465171) (lf 29139004465171)) (node (lf 68723839311901) (lf 102262903357464) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555817037) (lf 1080966172667183162) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792889672121417788) (lf 127556503011396) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1288047087359016974) (lf 1080969474624847936) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 48933166964745) (lf 981883680853491740) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852630117) (lf 1080973869785677896) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 127556503011396) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3391829) (lf 13221601413) (lf 13221601413)) (node (lf 1581231) (lf 783705508321542160) (lf 1581231) (lf 1581231)) (node (lf 1071970524325265550) (lf 837765196256067630) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1957999) (lf 81373255860236) (lf 1957999) (lf 1957999))) (node (node (lf 112159850864772) (lf 3383707) (lf 112159850864772) (lf 112159850864772)) (node (lf 4362526745) (lf 109955994845208) (lf 4362526745) (lf 4362526745)) (node (lf 66526426882133) (lf 963869284625989684) (lf 66526426882133) (lf 66526426882133)) (node (lf 16443654372) (lf 127553281785876) (lf 16443654372) (lf 16443654372))) (node (node (lf 98966046916740) (lf 810743601377476654) (lf 98966046916740) (lf 98966046916740)) (node (lf 17248559265) (lf 1008916274136809496) (lf 17248559265) (lf 17248559265)) (node (lf 68725718556701) (lf 8265042170506912530496) (lf 68725718556701) (lf 68725718556701)) (node (lf 140754267586798) (lf 134154512400466) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 4362346513) (lf 117660831105108) (lf 4362346513) (lf 4362346513)) (node (lf 1044953874296258756) (lf 1008908577555300380) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7986798631) (lf 1008918475039309900) (lf 7986798631) (lf 7986798631)) (node (lf 3162407) (lf 9003056051943247773766) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3440993) (lf 13355901063) (lf 13355901063)) (node (lf 92487031319405306755432466) (lf 7896026197850478526480) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 981902380672499858) (lf 8265069182209072152622) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8855513644349823500462) (lf 8560036924712169029644) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892968591) (lf 927831143100301328) (lf 13892968591) (lf 13892968591)) (node (lf 67623924949035) (lf 927837185984806936) (lf 67623924949035) (lf 67623924949035)) (node (lf 66526963769369) (lf 8043645207327418089526) (lf 66526963769369) (lf 66526963769369)) (node (lf 66528440393833) (lf 120957419880486) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 2214797321) (lf 1008905283517022260) (lf 2214797321) (lf 2214797321)) (node (lf 97926681115943859833552900) (lf 8053751832) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123709890961569) (lf 1080969471202066496) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162371) (lf 8707836071577133973542) (lf 3162371) (lf 3162371))) (node (node (lf 10846928735012479320070) (lf 1080983768276009050) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410282221707) (lf 109959216431132) (lf 120410282221707) (lf 120410282221707)) (node (lf 13282196226605860044900) (lf 131949449314388) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522863) (lf 134156257230956) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 155659) (lf 155659)) (node (lf 129204361715851) (lf 79170474541072) (lf 129204361715851) (lf 129204361715851)) (node (lf 12249124504285601153036) (lf 1080983764853276700) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16846266603) (lf 103363220307976) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033271307) (lf 3408241) (lf 5033271307) (lf 5033271307)) (node (lf 7852236853) (lf 8265042144118633463824) (lf 7852236853) (lf 7852236853)) (node (lf 64327672045637) (lf 837768495059386420) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852679251) (lf 7969939272735994298380) (lf 7852679251) (lf 7852679251))) (node (node (lf 82814444134824463330082835) (lf 123156241842200) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35738222026781) (lf 918834384642424856) (lf 35738222026781) (lf 35738222026781)) (node (lf 121510733373595) (lf 7379562422871689527354) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846119099) (lf 134152364916786) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569869) (lf 900827140743299136) (lf 51131384569869) (lf 51131384569869)) (node (lf 118211393151111) (lf 95663149137948) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892547) (lf 1008916274136907848) (lf 1892547) (lf 1892547)) (node (lf 3178765) (lf 9002956967253887303740) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1360147563759878158) (lf 1080943082922541072) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1062970472097464460) (lf 810743598760230958) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8389501029) (lf 9002902895471056437256) (lf 8389501029) (lf 8389501029))) (node (node (lf 1946296333) (lf 3449251) (lf 1946296333) (lf 1946296333)) (node (lf 100617327796375) (lf 981863891926204432) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441649815) (lf 918833285667848244) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329415253) (lf 8117414150532183326740) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 46732801155093) (lf 10939432988) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107741) (lf 105558753935384) (lf 8389107741) (lf 8389107741)) (node (lf 68725718605909) (lf 8855419042361449857082) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056887) (lf 129755660517446) (lf 1056887) (lf 1056887))) (node (node (lf 1269911) (lf 105564056027200) (lf 1269911) (lf 1269911)) (node (lf 57729259970569) (lf 98964368424988) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 927853681478058060) (lf 16443580645) (lf 16443580645)) (node (lf 3473689) (lf 8117513256112264724548) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1543577607) (lf 3424599) (lf 1543577607) (lf 1543577607)) (node (lf 16174669969) (lf 7527082309176361648144) (lf 16174669969) (lf 16174669969)) (node (lf 63228026200147) (lf 7600923345159537033262) (lf 63228026200147) (lf 63228026200147)) (node (lf 7584210991) (lf 93467883945996) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154255887) (lf 3506559) (lf 3154255887) (lf 3154255887)) (node (lf 8120705077) (lf 117653515763736) (lf 8120705077) (lf 8120705077)) (node (lf 53332287348761) (lf 8855446060660679245876) (lf 53332287348761) (lf 53332287348761)) (node (lf 134706416615604) (lf 8117513229723985657876) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 3691192343) (lf 878307492130979886) (lf 3691192343) (lf 3691192343)) (node (lf 581699) (lf 112155823800344) (lf 581699) (lf 581699)) (node (lf 123160135155916) (lf 7600977398250670227520) (lf 123160135155916) (lf 123160135155916)) (node (lf 8658067553) (lf 129757136912476) (lf 8658067553) (lf 8658067553))) (node (node (lf 15100813457) (lf 123158389325908) (lf 15100813457) (lf 15100813457)) (node (lf 1044953874296258696) (lf 900825483422728220) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638257863) (lf 113257751412814) (lf 15638257863) (lf 15638257863)) (node (lf 3326247) (lf 118761349382226) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13745036271623) (lf 3539297) (lf 13745036271623) (lf 13745036271623)) (node (lf 102816485367955) (lf 819734305072136208) (lf 102816485367955) (lf 102816485367955)) (node (lf 51133264076883) (lf 1080959575597416494) (lf 51133264076883) (lf 51133264076883)) (node (lf 13577380161132323242088) (lf 103363488743436) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10035172900632860393480) (lf 1008895936393117712) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 103916399648923) (lf 1080959575597105176) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709622509769) (lf 864791192335286326) (lf 123709622509769) (lf 123709622509769)) (node (lf 66528306077785) (lf 107763548586026) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1946378259) (lf 864791194952532022) (lf 1946378259) (lf 1946378259)) (node (lf 1026932878649893058) (lf 117656066375704) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 140752589652128) (lf 963875881427320896) (lf 140752589652128) (lf 140752589652128)) (node (lf 3227907) (lf 120958225186866) (lf 3227907) (lf 3227907))) (node (node (lf 11745419399) (lf 123156242038880) (lf 11745419399) (lf 11745419399)) (node (lf 8634004080183119200394) (lf 981896874993221660) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282196226605860028488) (lf 117656066654294) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3277107) (lf 9003002015344788996178) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 1204357) (lf 1204357)) (node (lf 1053944578863022218) (lf 79172890460176) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130305886871749) (lf 123153356161052) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 1114120) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 3506545) (lf 11476770955) (lf 11476770955)) (node (lf 134702859460787) (lf 918813494458548240) (lf 134702859460787) (lf 134702859460787)) (node (lf 102762089264516544363790356) (lf 864790090139303988) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 111830139851395719213236274) (lf 93468420816916) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14161191059) (lf 10939760664) (lf 14161191059) (lf 14161191059)) (node (lf 4094124061) (lf 1008906378532012056) (lf 4094124061) (lf 4094124061)) (node (lf 138003407790235) (lf 8855337977568157040698) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926889558125) (lf 120958896275516) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85837127663781805736280076) (lf 105564055699520) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486430125394151096454) (lf 95665833492508) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925283) (lf 963880279473832008) (lf 1925283) (lf 1925283)) (node (lf 3408145) (lf 8560280145480326545468) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630585349) (lf 3457359) (lf 4630585349) (lf 4630585349)) (node (lf 16040452267) (lf 6715398548333900709904) (lf 16040452267) (lf 16040452267)) (node (lf 1504262753983447054) (lf 8855256906177794457646) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 132507057873101) (lf 127552476479496) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 81000833945388945089052676) (lf 3375485) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 100617260679318) (lf 1080943083460100112) (lf 100617260679318) (lf 100617260679318)) (node (lf 1108004270019068102) (lf 918833288352202804) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 66528305913909) (lf 7969876226739257507860) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 83418980732527781374738436) (lf 119859854393372) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105565801365684) (lf 1080969471201902616) (lf 105565801365684) (lf 105565801365684)) (node (lf 53332555767885) (lf 1080966173204283450) (lf 53332555767885) (lf 53332555767885)) (node (lf 974959) (lf 1769560) (lf 974959) (lf 974959))) (node (node (lf 1318945) (lf 112163272949836) (lf 1318945) (lf 1318945)) (node (lf 110514274869385) (lf 1080963973643681820) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 1080976068271833164) (lf 16443547845) (lf 16443547845)) (node (lf 3473693) (lf 8707836088069808390212) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4765048839) (lf 3277145) (lf 4765048839) (lf 4765048839)) (node (lf 16174817425) (lf 810727105817378832) (lf 16174817425) (lf 16174817425)) (node (lf 102157552558725185994768402) (lf 864786794020339758) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194343) (lf 108861046964236) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956875) (lf 131952334995523) (lf 9731956875) (lf 9731956875)) (node (lf 1405189058732671028) (lf 8053293080) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 53332287332425) (lf 1080962874937835572) (lf 53332287332425) (lf 53332287332425)) (node (lf 8121147447) (lf 8707836061681529323540) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159239) (lf 107214061338670) (lf 12282159239) (lf 12282159239)) (node (lf 1630403) (lf 112158239719448) (lf 1630403) (lf 1630403)) (node (lf 14832845004) (lf 8855355995265201438784) (lf 14832845004) (lf 14832845004)) (node (lf 8658034753) (lf 134156257230956) (lf 8658034753) (lf 8658034753))) (node (node (lf 319523) (lf 13087211604) (lf 319523) (lf 319523)) (node (lf 50033081278475) (lf 105561169854492) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577781959) (lf 1008923970718318676) (lf 16577781959) (lf 16577781959)) (node (lf 3326251) (lf 120960775323736) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9739988966106397196292) (lf 3309923) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6863008549520194945170) (lf 7896044212248988041232) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51132995625029) (lf 8855446057362144362542) (lf 51132995625029) (lf 51132995625029)) (node (lf 1657395039200723048) (lf 9002857861673805905932) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1224996691971768328) (lf 107212048400400) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 138001394393243) (lf 864790088797028376) (lf 138001394393243) (lf 138001394393243)) (node (lf 15034163400) (lf 900819989354315830) (lf 15034163400) (lf 15034163400)) (node (lf 8658034777) (lf 118758665027626) (lf 8658034777) (lf 8658034777))) (node (node (lf 6107389979) (lf 1080963977066709046) (lf 6107389979) (lf 6107389979)) (node (lf 1026932878448541828) (lf 1080987063388209176) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 942181) (lf 1080969471739166784) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 107764756545596) (lf 3318163) (lf 3318163))) (node (node (lf 127005875364007) (lf 131952335093872) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458688581) (lf 112158508154908) (lf 51132458688581) (lf 51132458688581)) (node (lf 15638241481) (lf 1080983765658763354) (lf 15638241481) (lf 15638241481)) (lf 3309881))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 15570616456) (lf 810727101253746704) (lf 15570616456) (lf 15570616456)) (node (lf 59928551710733) (lf 119852807913500) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742763) (lf 131949717815408) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731907719) (lf 3309929) (lf 9731907719) (lf 9731907719)) (node (lf 1482805) (lf 864770298930003984) (lf 1482805) (lf 1482805)) (node (lf 64327135158293) (lf 95665834098734) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175177961) (lf 8560181039900245147660) (lf 16175177961) (lf 16175177961))) (node (node (lf 10805715085) (lf 100066497314840) (lf 10805715085) (lf 10805715085)) (node (lf 1126003273486450858) (lf 981883680853491736) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 12765696388745191374874) (lf 1080963973643927606) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 8389615675) (lf 103366038880306) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698373275) (lf 864793393975787578) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821732469624815622) (lf 8322482200) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892581) (lf 8855355999663247949896) (lf 1892581) (lf 1892581)) (node (lf 3482023) (lf 9002893916859104002108) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335431) (lf 3293511) (lf 1335431) (lf 1335431)) (node (lf 7315365901) (lf 837748699420655632) (lf 7315365901) (lf 7315365901)) (node (lf 130306960629957) (lf 6715425586424339398702) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 129751499767816) (lf 1941613) (lf 1941613))) (node (node (lf 13624369291) (lf 3277173) (lf 13624369291) (lf 13624369291)) (node (lf 1098981675319574676) (lf 1008885487811330064) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12618104419557713788950) (lf 864790092823658548) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16577880275) (lf 120956211920916) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161436819) (lf 100066497314844) (lf 14161436819) (lf 14161436819)) (node (lf 68723839311925) (lf 900822184887795736) (lf 68723839311925) (lf 68723839311925)) (node (lf 1126020317460381850) (lf 918836586618650682) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 114852675792889672658419804) (lf 115461874925636) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 221207) (lf 981891934036115520) (lf 221207) (lf 221207)) (node (lf 57729259987013) (lf 927840484519739420) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 8855446071655795523656) (lf 7315726437) (lf 7315726437)) (node (lf 3522835) (lf 111063828348996) (lf 3522835) (lf 3522835)))) (node (node (node (lf 10000343173) (lf 3227987) (lf 10000343173) (lf 10000343173)) (node (lf 131403384971431) (lf 8264925050528321617936) (lf 131403384971431) (lf 131403384971431)) (node (lf 113813011087502) (lf 837765193840148526) (lf 113813011087502) (lf 113813011087502)) (node (lf 131957302051020) (lf 81373255860236) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 918813498284261508) (lf 3506557) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4362526773) (lf 100059182235672) (lf 4362526773) (lf 4362526773)) (node (lf 1777753) (lf 1080962874132299828) (lf 1777753) (lf 1777753)) (node (lf 112434528969722038816768052) (lf 115458653700116) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 98966046916740) (lf 13087211548) (lf 98966046916740) (lf 98966046916740)) (node (lf 1441222253865304096) (lf 109956800512024) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 68725987057693) (lf 900825484228100160) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056439) (lf 118761349382226) (lf 2056439) (lf 2056439))) (node (node (lf 2214797329) (lf 1080977171206242382) (lf 2214797329) (lf 2214797329)) (node (lf 119310502109321) (lf 102260219002908) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274535) (lf 8265123241897275113548) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 127556637229126) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (node (lf 63225878437907) (lf 7527091316375616405520) (lf 63225878437907) (lf 63225878437907)) (node (lf 120410953375891) (lf 8265060175009817395246) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040911055) (lf 127552744914956) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706443) (lf 864780748316999696) (lf 13892706443) (lf 13892706443)) (node (lf 33539064487979) (lf 864786790262095896) (lf 33539064487979) (lf 33539064487979)) (node (lf 66526426865689) (lf 7527136373262611120182) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577781943) (lf 97867675353126) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910025) (lf 95668451377198) (lf 1677910025) (lf 1677910025)) (node (lf 97926090784102505085681668) (lf 117653516222488) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585337444088905760) (lf 927847084676726848) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 17248952513) (lf 108862791794726) (lf 17248952513) (lf 17248952513))) (node (node (lf 1466531) (lf 117660831383638) (lf 1466531) (lf 1466531)) (node (lf 129206509478091) (lf 981894675969933340) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642343) (lf 1080987063388209236) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408175) (lf 134155183489116) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 155655) (lf 3473729) (lf 155655) (lf 155655)) (node (lf 90068884532267569981440010) (lf 900799095143333904) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59929625468941) (lf 8322187292) (lf 59929625468941) (lf 59929625468941)) (node (lf 8255266859) (lf 81372987424776) (lf 8255266859) (lf 8255266859))) (node (node (lf 13490069641) (lf 3244397) (lf 13490069641) (lf 13490069641)) (node (lf 33538661834773) (lf 7600959357463881646096) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327403610181) (lf 8855256909476329340980) (lf 64327403610181) (lf 64327403610181)) (node (lf 1990771) (lf 127552744914956) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 13086916632) (lf 3422724115) (lf 3422724115)) (node (lf 1548349) (lf 98964368424984) (lf 1548349) (lf 1548349)) (node (lf 138003542139091) (lf 1008906380411404342) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315707) (lf 120958225186866) (lf 16846315707) (lf 16846315707))) (node (node (lf 33537050976269) (lf 1008908582051905594) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023060679) (lf 900815587817930780) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876131) (lf 927851482723237960) (lf 1876131) (lf 1876131)) (node (lf 3260681) (lf 127555966140476) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3260747) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 79170474573840) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464516) (lf 8264952088618760306734) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727060930637) (lf 107761266884616) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 15944059559947) (lf 3375481) (lf 15944059559947) (lf 15944059559947)) (node (lf 1499191) (lf 8265105194513416765456) (lf 1499191) (lf 1499191)) (node (lf 135804250415315) (lf 8265042163909842763828) (lf 135804250415315) (lf 135804250415315)) (node (lf 16309182643) (lf 7231970434992514236436) (lf 16309182643) (lf 16309182643))) (node (node (lf 46731190509587) (lf 107215269134364) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094074909) (lf 900825483422728216) (lf 4094074909) (lf 4094074909)) (node (lf 68725987057755) (lf 102262635135034) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852565098911132447113276) (lf 129755526299716) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1319067) (lf 1080971125838446656) (lf 1319067) (lf 1319067)) (node (lf 57729259986953) (lf 1008905279020367900) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 1080973870054113352) (lf 7315693637) (lf 7315693637)) (node (lf 3293461) (lf 129755526299716) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221666949) (lf 3424597) (lf 13221666949) (lf 13221666949)) (node (lf 1433745) (lf 6715425569931664982032) (lf 1433745) (lf 1433745)) (node (lf 1728595) (lf 837765196524503086) (lf 1728595) (lf 1728595)) (node (lf 7584211051) (lf 7748299120674179547148) (lf 7584211051) (lf 7584211051))) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 8120705079) (lf 112155286536216) (lf 8120705079) (lf 8120705079)) (node (lf 48934106603545) (lf 8265123228703135580212) (lf 48934106603545) (lf 48934106603545)) (node (lf 134706416615604) (lf 129752305074196) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 98966046916740) (lf 819750800632234030) (lf 98966046916740) (lf 98966046916740)) (node (lf 140750441906336) (lf 1080973869248479256) (lf 140750441906336) (lf 140750441906336)) (node (lf 68725718491165) (lf 8855337980866691924032) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105473) (lf 129756868477016) (lf 2105473) (lf 2105473))) (node (node (lf 6509830161) (lf 119857706909780) (lf 6509830161) (lf 6509830161)) (node (lf 972888033719779464) (lf 1080966172666970140) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 6912794663) (lf 1080976068808933452) (lf 6912794663) (lf 6912794663)) (node (lf 3211559) (lf 120959835799626) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3473761) (lf 13356032135) (lf 13356032135)) (node (lf 102816619602099) (lf 8043600150440423374864) (lf 102816619602099) (lf 102816619602099)) (node (lf 1089988771729391762) (lf 927837188803641390) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1974385) (lf 9002776796880513089548) (lf 1974385) (lf 1974385))) (node (node (lf 7600842263877932630150) (lf 89619862028304) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11585104750433446281242) (lf 95663149137944) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 66526426767385) (lf 8265006136212335362102) (lf 66526426767385) (lf 66526426767385)) (node (lf 66528440295513) (lf 129753513033766) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5972893705) (lf 1080962877555081268) (lf 5972893705) (lf 5972893705)) (node (lf 125907840344261) (lf 8322187288) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345441441) (lf 105561170018368) (lf 141302345441441) (lf 141302345441441)) (node (lf 3187075) (lf 129753781469226) (lf 3187075) (lf 3187075))) (node (node (lf 10847144907794593103878) (lf 119857707188314) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416439435) (lf 109959484866588) (lf 120410416439435) (lf 120410416439435)) (node (lf 13282160193960349040712) (lf 131949717749844) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162419) (lf 8117540285406610391122) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 837765199679471754) (lf 981863889643962384) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 100344827939107644646129676) (lf 119854821228572) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726091) (lf 107761266884616) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033517067) (lf 3441009) (lf 5033517067) (lf 5033517067)) (node (lf 7852171285) (lf 900799098364952592) (lf 7852171285) (lf 7852171285)) (node (lf 51132995510293) (lf 7379562419573154644020) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852679219) (lf 9002956940865608237068) (lf 7852679219) (lf 7852679219))) (node (node (lf 10134659219) (lf 123158389325848) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311931) (lf 927841584031383576) (lf 68723839311931) (lf 68723839311931)) (node (lf 138003542139035) (lf 8265006138411358617658) (lf 138003542139035) (lf 138003542139035)) (node (lf 1130536563082215610) (lf 107764756545596) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 85835946946058649289785356) (lf 927847087293972544) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 127007486173319) (lf 1008901980485435420) (lf 127007486173319) (lf 127007486173319)) (node (lf 1892515) (lf 109959216529480) (lf 1892515) (lf 1892515)) (node (lf 3195149) (lf 8117540273311982485564) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3457357) (lf 1089541) (lf 1089541)) (node (lf 1360147563759845390) (lf 79172890492944) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 1062970472097415308) (lf 7084369475098456277038) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7315693645) (lf 115457848393736) (lf 7315693645) (lf 7315693645))) (node (node (lf 42333143965709) (lf 3473785) (lf 42333143965709) (lf 42333143965709)) (node (lf 135801968418983) (lf 8855446040869469945872) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 8265060178308352278580) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329415221) (lf 9002857866071852417044) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 29139004465157) (lf 13086916636) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115557187765) (lf 963875879145439256) (lf 106115557187765) (lf 106115557187765)) (node (lf 51133398294557) (lf 981886981401952314) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056879) (lf 134153707094086) (lf 1056879) (lf 1056879))) (node (node (lf 1269903) (lf 107215269625920) (lf 1269903) (lf 1269903)) (node (lf 57730333745161) (lf 864791188308672540) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241477) (lf 963882476215369804) (lf 15638241477) (lf 15638241477)) (node (lf 3375389) (lf 8707809066472044118084) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3473751) (lf 2617319431) (lf 2617319431)) (node (lf 1581201) (lf 810727103401459728) (lf 1581201) (lf 1581201)) (node (lf 50033483997203) (lf 864786791604420654) (lf 50033483997203) (lf 50033483997203)) (node (lf 7449960527) (lf 97865930522636) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301739535) (lf 3539327) (lf 5301739535) (lf 5301739535)) (node (lf 8120606745) (lf 119852807454744) (lf 8120606745) (lf 8120606745)) (node (lf 66526426882121) (lf 1008905280631341108) (lf 66526426882121) (lf 66526426882121)) (node (lf 16443539636) (lf 8707809040083765051412) (lf 16443539636) (lf 16443539636))) (node (node (lf 5838675991) (lf 918841538044854318) (lf 5838675991) (lf 5838675991)) (node (lf 614467) (lf 963882476215304216) (lf 614467) (lf 614467)) (node (lf 123160135155916) (lf 918839882737614912) (lf 123160135155916) (lf 123160135155916)) (node (lf 8658067521) (lf 134155183489116) (lf 8658067521) (lf 8658067521))) (node (node (lf 15101075617) (lf 131952334995540) (lf 15101075617) (lf 15101075617)) (node (lf 1044953874296242312) (lf 918839882200645660) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15638257831) (lf 113258019848270) (lf 15638257831) (lf 15638257831)) (node (lf 3195179) (lf 120960372670546) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13745036271621) (lf 3162467) (lf 13745036271621) (lf 13745036271621)) (node (lf 133603213615283) (lf 819734305340571664) (lf 133603213615283) (lf 133603213615283)) (node (lf 48933972369477) (lf 95665565368366) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577380161132323242088) (lf 8117414146134136815628) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1224988445433233416) (lf 1080953530431176720) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 138001394393267) (lf 95665565057048) (lf 138001394393267) (lf 138001394393267)) (node (lf 15034163414) (lf 8265042165009354391606) (lf 15034163414) (lf 15034163414)) (node (lf 8121131113) (lf 108863060230186) (lf 8121131113) (lf 8121131113))) (node (node (lf 3959660571) (lf 878307492667850806) (lf 3959660571) (lf 3959660571)) (node (lf 918844288368394372) (lf 1008926169741606936) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 140752589619360) (lf 8855446067257749012544) (lf 140752589619360) (lf 140752589619360)) (node (lf 3252619) (lf 127555295051826) (lf 3252619) (lf 3252619))) (node (node (lf 15503581351) (lf 123158389522528) (lf 15503581351) (lf 15503581351)) (node (lf 8634058123378647646346) (lf 1008918473160097820) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175145191) (lf 8855446081551400173658) (lf 16175145191) (lf 16175145191)) (node (lf 3326259) (lf 9003056058540317540434) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 1335429) (lf 1335429)) (node (lf 8633913991695749628042) (lf 79173158895632) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 112713566560397) (lf 123153624596508) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846250187) (lf 115457848393736) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624254603) (lf 3539313) (lf 13624254603) (lf 13624254603)) (node (lf 134702322573461) (lf 927820693713305616) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974708232082422267924) (lf 7896071253637961613364) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577896691) (lf 107762072190996) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 13087244312) (lf 12013723795) (lf 12013723795)) (node (lf 8389107771) (lf 1080963973643681816) (lf 8389107771) (lf 8389107771)) (node (lf 1126020867820241098) (lf 900822188109135930) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 68727329366109) (lf 127555966140476) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663780156267462668) (lf 105558753960000) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8486466154191170060422) (lf 837768490630152220) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990851) (lf 963880279742267464) (lf 1990851) (lf 1990851)) (node (lf 3440913) (lf 9003002003250161090620) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1409392645) (lf 3490127) (lf 1409392645) (lf 1409392645)) (node (lf 11745419407) (lf 6862972500923845558288) (lf 11745419407) (lf 11745419407)) (node (lf 131405532717255) (lf 819750797746552878) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507057823949) (lf 129751499767816) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112709673787531) (lf 3391869) (lf 112709673787531) (lf 112709673787531)) (node (lf 135252212596902) (lf 1080943083728535568) (lf 135252212596902) (lf 135252212596902)) (node (lf 972895731106496662) (lf 927840487338524724) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 68727329169461) (lf 8117450179329202356244) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83418980840616371656237074) (lf 123156241842204) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12886450362) (lf 105561169854488) (lf 12886450362) (lf 12886450362)) (node (lf 68725987057749) (lf 1080966173472718906) (lf 68725987057749) (lf 68725987057749)) (node (lf 1720445434587955310) (lf 1802332) (lf 1720445434587955310) (lf 1720445434587955310))) (node (node (lf 2214830105) (lf 1080976071694614604) (lf 2214830105) (lf 2214830105)) (node (lf 128107668906183) (lf 100063611633692) (lf 128107668906183) (lf 128107668906183)) (node (lf 1099008067021611204) (lf 112158239785036) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3490077) (lf 9002983993249698086980) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 9597689991) (lf 9597689991)) (node (lf 131954281660560) (lf 810727106085814288) (lf 131954281660560) (lf 131954281660560)) (node (lf 102158438002440724053245970) (lf 8265042160611307880494) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194319) (lf 1146892) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956871) (lf 89619861569552) (lf 9731956871) (lf 9731956871)) (node (lf 1405189058061565976) (lf 8321728536) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 66526963769429) (lf 98964368982068) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986896983) (lf 9002983966861419020308) (lf 7986896983) (lf 7986896983))) (node (node (lf 14429642887) (lf 963865988708352046) (lf 14429642887) (lf 14429642887)) (node (lf 1663171) (lf 112158508154904) (lf 1663171) (lf 1663171)) (node (lf 15034196172) (lf 918839885153534016) (lf 15034196172) (lf 15034196172)) (node (lf 8657969249) (lf 97867675353126) (lf 8657969249) (lf 8657969249))) (node (node (lf 352291) (lf 10939760724) (lf 352291) (lf 352291)) (node (lf 99740291179273090748661770) (lf 105561438289948) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781927) (lf 117655797940308) (lf 16577781927) (lf 16577781927)) (node (lf 3375405) (lf 127557845188696) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9740205138888510980100) (lf 3342691) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8929061901273753084066) (lf 8855274904083629555728) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327672045651) (lf 1008901982096457774) (lf 64327672045651) (lf 64327672045651)) (node (lf 1657395039200706664) (lf 107761535320076) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9731956877) (lf 13086457880) (lf 9731956877) (lf 9731956877)) (node (lf 102816351084699) (lf 900818886352863256) (lf 102816351084699) (lf 102816351084699)) (node (lf 1794139) (lf 918834385179476022) (lf 1794139) (lf 1794139)) (node (lf 8121032793) (lf 120957688315946) (lf 8121032793) (lf 8121032793))) (node (node (lf 12550627475) (lf 100066497855542) (lf 12550627475) (lf 12550627475)) (node (lf 1630279) (lf 123153356161048) (lf 1630279) (lf 1630279)) (node (lf 876647) (lf 1080969472007602240) (lf 876647) (lf 876647)) (node (lf 3326211) (lf 7748515319844572790844) (lf 3326211) (lf 3326211))) (node (node (lf 8486322024707295297670) (lf 131954482577520) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710789) (lf 113255335444508) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175145161) (lf 119855089909850) (lf 16175145161) (lf 16175145161)) (lf 3326265))))) (node (node (node (node (node (lf 286725) (lf 3375425) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 819734300642705424) (lf 1400875) (lf 1400875)) (node (lf 59929625468997) (lf 123151745450012) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449960523) (lf 76974940848136) (lf 7449960523) (lf 7449960523))) (node (node (lf 13490004103) (lf 3342697) (lf 13490004103) (lf 13490004103)) (node (lf 4094074931) (lf 8265006115321614434320) (lf 4094074931) (lf 4094074931)) (node (lf 51133264076869) (lf 7084369478396991160372) (lf 51133264076869) (lf 51133264076869)) (node (lf 17248952557) (lf 111060070252556) (lf 17248952557) (lf 17248952557))) (node (node (lf 10805715081) (lf 107214597963800) (lf 10805715081) (lf 10805715081)) (node (lf 1126003273486450842) (lf 1008905279020367896) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12765696388745191309338) (lf 100063611879478) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8255332411) (lf 108863597101106) (lf 8255332411) (lf 8255332411))) (node (node (lf 981886983751221386) (lf 878307492936286266) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 118211393167559) (lf 810743593928343580) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925349) (lf 918844283200045128) (lf 1925349) (lf 1925349)) (node (lf 3383707) (lf 9002920938456868274236) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597575) (lf 3162443) (lf 1597575) (lf 1597575)) (node (lf 164933992267788) (lf 864770297587531792) (lf 164933992267788) (lf 164933992267788)) (node (lf 121509793800333) (lf 7084360467899201519662) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930667) (lf 134149546344456) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624500363) (lf 3309941) (lf 13624500363) (lf 13624500363)) (node (lf 134152566751380) (lf 1080943082922999824) (lf 134152566751380) (lf 134152566751380)) (node (lf 12618104419557713690646) (lf 7600959377255090946100) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16577880243) (lf 127553281785876) (lf 16577880243) (lf 16577880243))) (node (node (lf 7748434236364146507923) (lf 107214597963804) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575901) (lf 918836583665713176) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 981886979388637242) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 118760409858116) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 221199) (lf 1008911880586788928) (lf 221199) (lf 221199)) (node (lf 40136939708425) (lf 98961684070428) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 1008916275747618888) (lf 7852597349) (lf 7852597349)) (node (lf 3178773) (lf 118760409858116) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221568645) (lf 3293523) (lf 13221568645) (lf 13221568645)) (node (lf 131403384971407) (lf 8855220860888101011472) (lf 131403384971407) (lf 131403384971407)) (node (lf 130855776895118) (lf 8264979110216524578862) (lf 130855776895118) (lf 130855776895118)) (node (lf 130307833233612) (lf 6936642381429482881036) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 112159850864778) (lf 3539325) (lf 112159850864778) (lf 112159850864778)) (node (lf 3691421721) (lf 102258473926680) (lf 3691421721) (lf 3691421721)) (node (lf 53332287348821) (lf 98964100251700) (lf 53332287348821) (lf 53332287348821)) (node (lf 112434676543674628493180980) (lf 118757188632596) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10000416900) (lf 10939760668) (lf 10000416900) (lf 10000416900)) (node (lf 12953559201) (lf 963880277192015896) (lf 12953559201) (lf 12953559201)) (node (lf 68725718556749) (lf 7896107289032050409536) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056431) (lf 120960372670546) (lf 2056431) (lf 2056431))) (node (node (lf 4362346521) (lf 113260637421646) (lf 4362346521) (lf 4362346521)) (node (lf 128106595131529) (lf 963872580610506780) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 8855446073854818779212) (lf 7449927719) (lf 7449927719)) (node (lf 3490079) (lf 129755660517446) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 13355835527) (lf 13355835527)) (node (lf 92487031319406406334308386) (lf 7600878292670588829712) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 133605092909203) (lf 918829989548884014) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040911023) (lf 129751768203276) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 878307490117713936) (lf 11745222791) (lf 11745222791)) (node (lf 67624059232299) (lf 900815587817930776) (lf 67624059232299) (lf 67624059232299)) (node (lf 66526963769417) (lf 7600923349557583544374) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577650871) (lf 103365233573926) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677893641) (lf 107214061666350) (lf 1677893641) (lf 1677893641)) (node (lf 97926681079912863791333380) (lf 123151745450008) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585337444088872992) (lf 963875879145603136) (lf 1585337444088872992) (lf 1585337444088872992)) (node (lf 17248821441) (lf 129753513033766) (lf 17248821441) (lf 17248821441))) (node (node (lf 1368103) (lf 117660831416406) (lf 1368103) (lf 1368103)) (node (lf 113813212455051) (lf 1008916274136809500) (lf 113813212455051) (lf 113813212455051)) (node (lf 66528037642341) (lf 123153356161108) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457327) (lf 129757942218856) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 286727) (lf 3506497) (lf 286727) (lf 286727)) (node (lf 102816082649227) (lf 918813493921251344) (lf 102816082649227) (lf 102816082649227)) (node (lf 12249052438445024641036) (lf 1080981565829988380) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7181262891) (lf 91268592222216) (lf 7181262891) (lf 7181262891))) (node (node (lf 900799099506311300) (lf 3285391) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64324987412501) (lf 900799095949033488) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972254741) (lf 819754096281436212) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913395) (lf 129751768203276) (lf 7986913395) (lf 7986913395))) (node (node (lf 5570207763) (lf 117658683621400) (lf 5570207763) (lf 5570207763)) (node (lf 35738222026805) (lf 864791188308672536) (lf 35738222026805) (lf 35738222026805)) (node (lf 121510733439131) (lf 1080963974181027894) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250203) (lf 127555295051826) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129237020685) (lf 1080966176089964602) (lf 51129237020685) (lf 51129237020685)) (node (lf 118210990497927) (lf 918829986595848220) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925351) (lf 963880277192114248) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 129754989428796) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3293515) (lf 1335443) (lf 1335443)) (node (lf 25841409253391) (lf 981863889643995152) (lf 25841409253391) (lf 25841409253391)) (node (lf 990904631520952460) (lf 8855247898978539700270) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8389533805) (lf 9002893888271801679880) (lf 8389533805) (lf 8389533805))) (node (node (lf 1946263563) (lf 3408249) (lf 1946263563) (lf 1946263563)) (node (lf 3691405351) (lf 963849493148254224) (lf 3691405351) (lf 3691405351)) (node (lf 119311441748119) (lf 8855337974269622157364) (lf 119311441748119) (lf 119311441748119)) (node (lf 9224480056519836713138) (lf 103364025614356) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29139004497941) (lf 112163272884252) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107765) (lf 918839882200645656) (lf 8389107765) (lf 8389107765)) (node (lf 53332555816989) (lf 102262903570490) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792886373586534460) (lf 134153572876356) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319063) (lf 105564055994432) (lf 1319063) (lf 1319063)) (node (lf 57730333745221) (lf 1080962874132037660) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564549) (lf 109959485259848) (lf 7852564549) (lf 7852564549)) (node (lf 3326229) (lf 134153572876356) (lf 3326229) (lf 3326229)))) (node (node (node (lf 882786900221427845) (lf 3359063) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1974447) (lf 7084360451406527102992) (lf 1974447) (lf 1974447)) (node (lf 50033618231379) (lf 7379562416274619760686) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211047) (lf 9002677717688710758412) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140973579) (lf 3441023) (lf 1140973579) (lf 1140973579)) (node (lf 8120623129) (lf 113254932381720) (lf 8120623129) (lf 8120623129)) (node (lf 53332287348809) (lf 981883682867068980) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443654324) (lf 134150351650836) (lf 16443654324) (lf 16443654324))) (node (node (lf 12080816260) (lf 837765199141748782) (lf 12080816260) (lf 12080816260)) (node (lf 1597507) (lf 109959216431128) (lf 1597507) (lf 1597507)) (node (lf 105181121531399715726983244) (lf 900825486644019264) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8658067577) (lf 134154915053656) (lf 8658067577) (lf 8658067577))) (node (node (lf 6510092321) (lf 119859854393428) (lf 6510092321) (lf 6510092321)) (node (lf 1044945627757707400) (lf 102262634922012) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040927463) (lf 112158508515404) (lf 16040927463) (lf 16040927463)) (node (lf 3260711) (lf 129755928952906) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100617462112403) (lf 8264961079325340647440) (lf 100617462112403) (lf 100617462112403)) (node (lf 1089990970752647314) (lf 981880382318870574) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 62129856946281) (lf 6936777489418304241676) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1187857) (lf 107212048072720) (lf 1187857) (lf 1187857)) (node (lf 11585104750433446215706) (lf 981880382318559256) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 103972048137830297584074776) (lf 8855301946572114755638) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147497) (lf 97867943788586) (lf 8121147497) (lf 8121147497))) (node (node (lf 84628054144109948558278664) (lf 98966986260532) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 112713432342661) (lf 1008923970718318616) (lf 112713432342661) (lf 112713432342661)) (node (lf 140752589652184) (lf 105561438453824) (lf 140752589652184) (lf 140752589652184)) (node (lf 3195139) (lf 107764085456946) (lf 3195139) (lf 3195139))) (node (node (lf 10847144912192639614982) (lf 119859854671962) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129206509461643) (lf 112155823800348) (lf 129206509461643) (lf 129206509461643)) (node (lf 13282196222757368004680) (lf 8322482260) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3195187) (lf 8707836095766389784658) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 1053944579064422562) (lf 1008885487810838544) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12249124504285601103884) (lf 119855089664028) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15906726059) (lf 108860778528776) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722763) (lf 3457393) (lf 9597722763) (lf 9597722763)) (node (lf 64325524299797) (lf 900799098633388048) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327672045589) (lf 7527136372163099492404) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255332435) (lf 9002983962463372509196) (lf 8255332435) (lf 8255332435))) (node (node (lf 10403094675) (lf 10939727896) (lf 10403094675) (lf 10403094675)) (node (lf 33539064504349) (lf 100061195714584) (lf 33539064504349) (lf 33539064504349)) (node (lf 138003407855819) (lf 864793391090106426) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084845) (lf 1540156) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127537679366701088780) (lf 927848738507571264) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8486466157489772093634) (lf 1080959575597105180) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990891) (lf 109959484964936) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 8560262131081817030716) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3490125) (lf 872488965) (lf 872488965)) (node (lf 11745452199) (lf 79173158928400) (lf 11745452199) (lf 11745452199)) (node (lf 1695823) (lf 819750795330633774) (lf 1695823) (lf 1695823)) (node (lf 8389501005) (lf 118756383326216) (lf 8389501005) (lf 8389501005))) (node (node (lf 5167521805) (lf 3187075) (lf 5167521805) (lf 5167521805)) (node (lf 135801968418967) (lf 1008885489422041104) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 8855355988668131672116) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727597867093) (lf 107762072190996) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46732801187861) (lf 117660831105052) (lf 46732801187861) (lf 46732801187861)) (node (lf 105565801365684) (lf 981890277923356696) (lf 105565801365684) (lf 105565801365684)) (node (lf 51133398229021) (lf 8855446063959214129210) (lf 51133398229021) (lf 51133398229021)) (node (lf 1007735) (lf 1654858) (lf 1007735) (lf 1007735))) (node (node (lf 1237135) (lf 109959216431139) (lf 1237135) (lf 1237135)) (node (lf 119310502125765) (lf 100061195714588) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443613413) (lf 981896874993287244) (lf 16443613413) (lf 16443613413)) (node (lf 3391773) (lf 9002956971651933814852) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3539287) (lf 4764803079) (lf 4764803079)) (node (lf 1974465) (lf 8264952072126085890064) (lf 1974465) (lf 1974465)) (node (lf 63227623530515) (lf 8265006131814288850990) (lf 63227623530515) (lf 63227623530515)) (node (lf 7449731119) (lf 103363488743436) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154239495) (lf 89619861889040) (lf 3154239495) (lf 3154239495)) (node (lf 8120705049) (lf 123151744991256) (lf 8120705049) (lf 8120705049)) (node (lf 48934106505241) (lf 1008905280899776564) (lf 48934106505241) (lf 48934106505241)) (node (lf 2023543) (lf 9002956945263654748180) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 927837191689322542) (lf 12282159251) (lf 12282159251)) (node (lf 680003) (lf 1008918473160097816) (lf 680003) (lf 680003)) (node (lf 15034196186) (lf 7896125303430559924288) (lf 15034196186) (lf 15034196186)) (node (lf 8658034801) (lf 129757942218856) (lf 8658034801) (lf 8658034801))) (node (node (lf 123158188531856) (lf 8053751843) (lf 123158188531856) (lf 123158188531856)) (node (lf 1663051) (lf 105558753935388) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 1080977168320561230) (lf 16040911047) (lf 16040911047)) (node (lf 3244331) (lf 127557442535506) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40133315338245) (lf 3195235) (lf 40133315338245) (lf 40133315338245)) (node (lf 102816619585683) (lf 7379535378184181071888) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327403610195) (lf 95665833803822) (lf 64327403610195) (lf 64327403610195)) (node (lf 1657386792662171752) (lf 8560136003903971360780) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1224996691971784716) (lf 89619862323216) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 103916399583387) (lf 95665833492504) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564376776) (lf 8855337975369133785142) (lf 14564376776) (lf 14564376776)) (node (lf 8121131097) (lf 1392682) (lf 8121131097) (lf 8121131097))) (node (node (lf 6107144219) (lf 107214598209590) (lf 6107144219) (lf 6107144219)) (node (lf 8412634141899923931268) (lf 1080983764853276696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843877) (lf 1008911877701107776) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 129754318340146) (lf 3285391) (lf 3285391))) (node (node (lf 12282290311) (lf 123158389555296) (lf 12282290311) (lf 12282290311)) (node (lf 8634058124478159274122) (lf 1080976068271767580) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15638257865) (lf 1008926171352268890) (lf 15638257865) (lf 15638257865)) (node (lf 3178809) (lf 9003002018643323879512) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 4093992973) (lf 783705503086903312) (lf 4093992973) (lf 4093992973)) (node (lf 130306960629963) (lf 131949449314332) (lf 130306960629963) (lf 130306960629963)) (node (lf 16846250155) (lf 118756383326216) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 3424627) (lf 11476787339) (lf 11476787339)) (node (lf 134702859460757) (lf 927820696129224720) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974726248130400518164) (lf 8265006135112823734324) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16846332147) (lf 1212436) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161207443) (lf 95668450738204) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860061) (lf 100063611633688) (lf 68723570860061) (lf 68723570860061)) (node (lf 990912328639266970) (lf 900822188377571386) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 68727329366077) (lf 129754989428796) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736230924) (lf 107215269298240) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486466157489704943750) (lf 864790088797028380) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990819) (lf 8265123239698251857992) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 9003056046445689634876) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630618117) (lf 3539279) (lf 4630618117) (lf 4630618117)) (node (lf 16040452263) (lf 7379481334988652527632) (lf 16040452263) (lf 16040452263)) (node (lf 113813078204559) (lf 819750798014988334) (lf 113813078204559) (lf 113813078204559)) (node (lf 1080994218402152652) (lf 134149546344456) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 112709673787525) (lf 3416479) (lf 112709673787525) (lf 112709673787525)) (node (lf 135252212596886) (lf 79173159682064) (lf 135252212596886) (lf 135252212596886)) (node (lf 1108004270019068054) (lf 927840487606960180) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 112434676557187077582389332) (lf 8707745989688981749780) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 83418980840614172431630340) (lf 123158389325852) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12685099188) (lf 105561438289944) (lf 12685099188) (lf 12685099188)) (node (lf 53332555767837) (lf 102262903865402) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105595) (lf 1900648) (lf 2105595) (lf 2105595))) (node (node (lf 2214830097) (lf 112163273277516) (lf 2214830097) (lf 2214830097)) (node (lf 119310502125705) (lf 864793387331960860) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449944167) (lf 112158508220492) (lf 7449944167) (lf 7449944167)) (node (lf 3522845) (lf 9003002007648207601732) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 6863008529720864587792) (lf 1466419) (lf 1466419)) (node (lf 102158438020455122562727954) (lf 900815591039369262) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194287) (lf 115458116829196) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745239183) (lf 810737552788455440) (lf 11745239183) (lf 11745239183)) (node (lf 1405189058732671000) (lf 810743593928343576) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 53332287332377) (lf 7379535399074901999670) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577880279) (lf 9003001981259928535060) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429905047) (lf 981880387217866798) (lf 14429905047) (lf 14429905047)) (node (lf 1728707) (lf 113255335444504) (lf 1728707) (lf 1728707)) (node (lf 1843297) (lf 918839885421969472) (lf 1843297) (lf 1843297)) (node (lf 8657969217) (lf 7305757421183091310630) (lf 8657969217) (lf 8657969217))) (node (node (lf 417827) (lf 13087244372) (lf 417827) (lf 417827)) (node (lf 99740291233316286277107722) (lf 918844280247222300) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15503777959) (lf 1008926169741606996) (lf 15503777959) (lf 15503777959)) (node (lf 3391789) (lf 134154915053656) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740205143286557491204) (lf 3178857) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8929043885775664726162) (lf 837748703581650960) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51132995624981) (lf 1008901982364893230) (lf 51132995624981) (lf 51132995624981)) (node (lf 132507192107241) (lf 7748515293456293724172) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731956873) (lf 95660598911000) (lf 9731956873) (lf 9731956873)) (node (lf 138001260109995) (lf 918833285130780696) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398278219) (lf 918834387595395126) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950943320) (lf 127554758180906) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14698111123) (lf 107214598504502) (lf 14698111123) (lf 14698111123)) (node (lf 47834058006599) (lf 123153624596504) (lf 47834058006599) (lf 47834058006599)) (node (lf 942183) (lf 105561438748736) (lf 942183) (lf 942183)) (node (lf 3350935) (lf 7969876248729490063420) (lf 3350935) (lf 3350935))) (node (node (lf 1368201) (lf 10939760760) (lf 1368201) (lf 1368201)) (node (lf 42336231399437) (lf 1080977167783411740) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992019110461640) (lf 1080987063925211232) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359035))))))
set_option maxRecDepth 524288 in
private def p29566 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe13180d300ee035407780cd05d6103c27787b9083a3cdc30183f9000600241ee88290ee2208c3768f31104e1db4450887f084e3cf42d287cd076e153c79d86091e851f365f08b8d0f9719a422347b9806a032a3c3cef704423c5a3c0c66908951826244871d0de618222e3c2211df90dd61ac8374881f13bc79f85c70b6a0d6401a8781081d1e160f2829d20091e0e34a82688eff1dfc3e947818012001c00085cd03da0e0c3bac7d10e2f219441246f191962242375c8b7104d1a461ac837a8bcb1db4410426381de00d417584ef04c6032c2e0c4291e81098e17580ef04c63d0c2a7c0391d3e00d4060854f005208840a6829f1e2d098e34883f905d613bc20e8f370c06000c00480d507ba20ac3ba8879104e1db444484271e7a00e474f82630b4a01dc07781a7034600dc01a871d0c7203042a78029044206543da8787119217942e042df86b20b7a348c2eb006a03bc06545c1914221fc2d285ef0afe16fc2e087170f01179637586f10b4a0024003866f0bca1cf434885828f031b04142814c8e3700a40a646fb8efe1ff2376c0090002170c1c146bf884a0dea31ac5ef0c1b1dc444046098bde15fc35f426384c63cfc2e3c2011dd115e63bb87f284c703bc01a826305d6153e060809b1ded14261ac837889df00ec791449d8ea219ea208c8b90f99103e79883b906f10b7e2dd837a84c7034c03b81a7034600ec01b8039000e000413182df0b8a07b43e587cd0eda1dc4431887f0faa210c43b840f0af2160430286090c1a183c2f685ef0eae19e44488893112e1e1c3c0878510ba23243db8833109621b439e8195032e104436c86ed0dd60ccc80b8567093a14242a7440f81a6069c0d18037007200240038003041a0c6c0ca87b50f761e1c3c287ff0fc20bb411587070b4a160a16fc0d301aa03bc01a8009000e000c00082df03da1f343b8882905d6032c06083f9013a3cdc30783dc85d700dc72e42df81a603540778037006a002400380030afa0b7c18d820d0fb21dec417840f1cb90b7e2e3857d0aee098c06980d501de069c0d18037007200d40048007000606543da87b70f761e1c3c087850ffe224c3f0822b05d60b7c01b8039006a3954722849f82320532230c77b105d0bae06980d501de069c01b8039006a0024003800305d60b7e06580c107f2027416f42eb9caa391414c8e5685bf3cdc1ee8827105e1db43bd88890fb2083417687310e0a19ec31c426384c6034c003800105be07b43e6877108c20b9417544618fde1f540038005000609ac2c0820c85d70b7c00080d3000e07b43e5876d0fee098c03a81a7034600dc01c81950f6e1e0440482ea881f032c06083f9081d0bae0d182af08c20b643ad834485bf098c06981a7034600dc01c82df05d60b9411581950fc222643dd42eb81a6098c16f82eb0b96171c03a81a7034600dc01c8221032a1ed43c388c90e7a127c230c00700020abc16e846103d512a645b87ca893f001c000875b055e07ac16c84618f9622dc3fb440f813a0f7479b42df8afe15f40038005000609ac10687f111561f5a131c0d3034e068c01b8039000e000c000832d032a1eec3c287e10456181415781eb0f9a1dc43ea820d05d6098c230800101a6001c0f587cd0ee221dc4148037065a00e40d381a3032a1eec3c287e10456035407780350012000c16f85830c6a0f7480a8e5c85bf0004069800703d61f343b888290f961db444488590fee00dc1968039034e068c0ca87bb0f0a1f8411588350f6a1e1c464807700ea035401d8009000615dc2e385cb0b9a1cf437d849f05be1d7c3aa87610c7213bc2788549089e0f84207449f80720cb401b81a70346065437d87b50f0e213c03b8075035212a4277876105bd118600080d3000e07ac3e5876d11121f343b88829108621dc3e8877b104a3b0c3fb8037065a00e40d381a3032a1eec3c287e104561edc3c088090f6a1e1c42e884f050a01dc03a80d501de06a400480030e3611842c183830c6a0f7416f9017068a1ccc253446181de0354142871b006e0cb401c81a7034606543dc8783109a1ed43c3884f035200ec00480050b961734253846108ba14d4145849e8e3700dc01c80350012000c72f80cb07f20f7438d4ec3806e0cb401c81a7034606543dd87850fc208ac3dc8783109a1ed43c388c910ba213c142807701aa03bc0d480350012001c00180011d86160c1c1863507ba405472f901720331b642535017834e0024002846108ba14d428350158182027479b4ec3850a06a401d8037007200d400480050aee171c2e585cd0e7a129c3a787570c720fe40658e5f08c2117429b86bb093d1c6e0608029013a053476147178e361c5c39e4e5f9c8a397c809c11b0299404607d900f90da1e7e44c879e8c9305640ae80328c8b19242c38644a01b056c0ab8032a017034c07c5009834e1c14177872b19e31ffc46588ba8dab0214044803281e702cc07946cf8daa16243674b0fa01233c416a82c9161d33c68048cf1058e2cf2804c2d3058a0b4458f500783c2090c10a44c789be13742638b70a00b0464351827e9e272d6c6e484d31b853c163a1835b06ba112a143c2871e0a3c82143c293050e3c4a782c28b1e09400e032806903713fee0258ffaa00301240a64fff86a2123c1b24ffd9ffa3ffc01b8e449fff382c7fec039007a381a7fdc41d06f5) (ReplayFast.packedGroup 6 0x417a44cc759205920d63a8901c881b103441a40f3837e03ca438c351207121961a88fce8203010c080426383c6098a106c1dd04190f861aa83e090c3072c805438586a60e120f7c1db03dd07b60ed81ec83d7076c0f543dd86aa0f72135c1df04d5099e0ef826686cf0d441b3481380823ffa1b1c35106c50dae1a8836a88bb0d5c22e438386a60e0a22dc35708b51e9640987a48227204c0894811902620423f5c8130fd51e8e40987a2835721c40d547bd90e21ef241bc871106d20f6438883c900b21c443047a190e21e8200ac80500291e5e40287968f2320143c847f5900a1fd23bcc8650ef1211e4328846912f226444b483b913220ea3f3c8990fcd1f8644c87e08d3722cc34d484d91662132429c8b310a5229645f88bc90bf22fc42f4833917e20ca400c8bf10011f7e45f87de90eb232c43a477d91961df242ec8cb10b9213e465884e9073232c41c47ff91961ffa447c88f1149216e447885a8ff3223c3fc482b915620aa3e4c8b70f911dae45b876a908322dc420473d91a21cf244fc8d50e7921f6466873c90f7234c39e4877919e1cf243ac8c90e791a6e44f869a8b0721dc2c147c990ea160a3e3c87d0b051f1643d858283571f1c0d547c18f8a06aa3d2c7c903551df63e081aa82271e9408940158efa00523bcc77900291dce3b980148edf1dbc00a476b8ed60052843c04d0d210f7e1aa83de88bf0d5c22f507f83c641fa35fc3590d7d0de61ac837886f70d641bd505583c64152828c35f20a1406e0e6901a88e31ab4238484386ba210a3e6c3510f99218e1ae88628fe70d4c3f947b980961ee20a7c359029d13be2da84ee842b078c10a421983c6086210bc1e3042d3fee1ae8ffa86ef0d641bb437386b20dca1fbc35d07ed0fc61ae83f088d30d7c23441fd83c207f210dc1e30435401e04f900684f7079413d427f83ca09fa235c35f08d50e761ad839c85070794141427d83ca09f2140c1e5050108760f1821c873f0d6c1cf439b86b60e6a1cbc35b072d0e661ad839887e70d741f943f586ba0fd2237c35f08dd41ee1ad907aa083078c82047fd83ca1ff23d8c8b30f611f0e3e181aaa10b01041b45083a0660da2840c065037141fe11c809f043141f63d688a68d7f16e435f507b80da177c1cf507981ce038c019436986a20da2839c76109be14fc0989063111a41ca83bd07708ee12442468eb8a0ef41dc24284811d7541de76884991f6111b61af846ca0eb0c9c29f9056a0e707041898175033141c62428fb2a0df1d6426e853f20c641b60e1887303321efe40987bea0af073c82b506b82f61c24834c44f0a09065e0598859032d0de60238378a0cf139426e84cb16dd419632d86590b4122c645988b0a0c7070c29f8562a0c31fb440a505f9d823ef423c8fb6a0bb3b7c7df84831fe5416e1a88041027e40cc1b4446d8d5a11b268bcd1717b60c445e750598dc60e342604f939d6a3e4c2418f8488db049423650578ec2158c4148344a0ab0d7431085a0a0a701243b6437b80960dea3edc8050fb5414608d846ea09f0a0c019820f03020c22826c5dd0bb21d2a134c1df04d1345e18d83271a2d412e1af811b08d941261af846ca08f01fc822c8850f1f21943c747e38cf61bc637887e2a087034c11a50418c42029c10d503f8b5217ba333c6670cc616821b2c35106c940f63b1857495172a2c0598bde9b332adc0598c1a991f13b46cc4c8789b2134c26b8da6961f2b6c0598a1a95f32c3c57c903d190e0b5c647503d85960b3c6514af9961e2c2c57c82cd15f540ee3a88728a07316b41b5481d90ca20723d6c8650f5940de34486830e9540d62db86cca067207c3d7c8050f5d40c62c785910e2940be09b8198a05b13742b1502b81c2111a814c76703aa0d32813c7670ae5409632980d30465408e45e88bf112540863a981cf203f0ca41a2501d8ca618bc33c501b8eba15923d3c6950922043409f82690fda1e9a80ac76720291fb645b87eca02f18bc3188dcaa02b07542ba500581c204227d6d0051f5a16bc7f550058b5616b47d74471824a11c2800c78b102d3f3e01d83669dfb0d6c03380eb073d3b0e4038e5f91961f8a45cc565032e223643487b7917e1eda440c75d0ca210ec43cc67b10df1bc441c40cb8c3219aa063c0c70032032a431c09d07e5212e4318fad10963e92431c86307fe0ff474748639f9e102c7434859834e03da425c40507fa39f23e5c0eb0f95210e04e83f4881b10347d684091d1d1036203840d1cf920d67458fe308163ea2417c6150c8520a6407882790e221ba412c049001200ca411c70902f60bb2410c7110cb21d2a40cc7130e951ff6356812504fd1fce2e6805b07091e2e45c878a8fe3046480047ef8bca20523ecc043020603123ebc2f703711f5640c88ab1119040608080c08eef1ddc45286c68fa71b9c0af82be8f9b16bc020849906d51ee62ce858906f7109c1bd47ab890a043c0a047838dce057c25f477b838606ac2b187c11196219a3b8c88f0f55053e02583768293053c00d81488edb026c060460986ba1822376c0090289182631080a707e5153e2d3878b0f1e1dc43bd88a3110a1b142bf85ee89df0d641e18378881f1684335869f0e95001e00380050f05098e04d8237043101de0a28029001204140604009822e04540dc400380060bac27785c106b200d41bd85b91e81)) (q (ReplayFast.packedGroup 6 0x337c2f48ce0991f405c70086371b8d321e26c84e51bb52dbe6438b7d169613545b74c87990e323c6f844dba34e2dac26d8b4e899f46bc27484cea36f18bc39751b582be130a8d9c52d15b946c6381908ca35f46bc6cd84eb168d46be26884d3169d133e27384cf16e146b62758f12823f048c08f81b895a71344569452b8a82150c2958c16a35718c45c151a989d2137c6ca51a789ce13745a251a5808a051a8d1c5410a8614ec606503b8e0614cc81d514d81d219748a651a18a7a137c82b519f83e209228cec2cb16f942fe0e78807217d466e33480eb089146662ff8204a32f01340a5519385de464c1a25195839e0824188870902f642fc1779193900220228c8c09b231d42b68568366a31f185c10c47e1839e42fa3eec209062208a43ee87e11cbe203411987350689463635186d0a05f05dc29a902ea3170fac0c28b0b0611455638491548c5b06fc3a880b50c5944e643a913890b306fc3d087bd10b1462606a81bf230f44848c2d00f01ed44fe3ae81cd227d44ee89d80f6a307010c060518180aa07ba8bfc61f043545f609781bd033145ee381872aa2f3455c0cc5177a2ee306c2a68dc8a2ef15142a08bf8a2eb0114047517382ae0aea8b8c0d3214220d241dc83b10d945be0d382eca2db057c260516b8a7a431a8b4c5632117422c394500984124022846c7532119459e1af835d0a3d4556104902522aa0bba1f5c3eb0306148a8adc3e322b5459635e81371dbd458e3a881bf0c5e458605988d2907f1e9441f515f80e203e28aed09f01f1456e39f87430a4606d422351598f7e066a8abc7bd1005455640087e4a1c705d438290e30335431e31790c6a2a71efc3945151836a148a895c60d0b0543ee21d84390b8644ac1ef50e582f20bb20b9c12b02e542b62f7909d8c1a205a758c04b0d7d33767cc8eb109323dfa66cd08b0ac533560238374999f0c9c8a24cc78716111265cc7b70335328e022814a9763161c2cb86d09617086410a862121c9296e5d88cdd161632e466e8a5b21f60ccc31b8f8f186309643224b0b96162ec487d833321392c2e5d88b0b0a4e2ec452d90ad224233542a88ccf0e060ccc6638ca304a2096c618915119b1331e86d8755101e202440287bd114a331a8a8c62f0ea2424e8498834a15b296c4368873112e204486d8ca304a230c441a90aca29f214c435514d8716112252dca5b19b932f60d6834c94b7296c5d880b321f632f41998ca31ce6031c8a6825719b1453687d8a5b01660ccc7398cbd194643dc3178cd51f1e1d9c0ea914b885615ca8a4d00f2245451e42f8868a28b0d140cd91438f7a203a8a0c0d501ed32f652d81bf21b6203c3de87a10656448c07b8859186203542a68539197a32e48678ccea13b42747c5513f8ca20354469462d8c5a449288ec175063e447289ec6a1209544ee3cf87c0a273224433c512d8ca6034c433886d1cbe1e7c44b9025225a03da89bc755062a43aa89ac6df0e9544ce32b8438a2631c3418386a78d4e1d2a897c657046544b61118678a25711843e251298e220c22893c745097d4496069865311a5436e19590daa247034c07b51218a8a1d4c2b2511f82ea447638282eea2371d8c2b951198c2e085a88bc5bb0a1144563aa9113868a1cac4528808a2230824177510f80f203e285bc1cf216d42a68548678a21b194c873510b8166440a884c04b06e9439e3af90e6a20f01e427480fb220b403c2b3510381a6082407b90252203397c3cc50ffa01a0b0287ec0d9087543ee5d88cdd06820954125825714b630c466c81bf0166034c329875121f318bc46950f78a8a42f287ac7130a4905ce0b98198a17b070c059901b217a21b40d3879f01ed43ce2ae8522a16b194485a50f181aa10ec1d6867aa1df034c87550ed8092030a875c345218203da874c7fd0615439e86490ab0cf143960c28522a1c71cac3dfc7bf118d438613b82baa11b42342b2485990b2066a86fc5b906e543768608344a1b71d541a24cc78a4e15446678cc702ee1c0c2828199090a1ca2585c1bd161543663288438a1af177c1ce50d5836a0422869c1770a721c0c28350d183a615ca85ec1c32179433e1f187caa18f1d44863901aa14f1c1441a86530412224472f87ff214e08ca804c7050e56402445d8e5f046543361f190cb830a1c4c291467d8262066233bc67d0e6a19da864c1c12189431e434886d114a225c86150c58ebe0d12861c72b0e7219e2860c7a1101d42fe3b08344a17b406c85dc88d033542e641387e8a16f1d841a288290ac942d606a8438a167225c33d50b182ea066a857c09d019142b612d8cd8a157204444e50a9a146159a853c1a705dd41a60bb870320d142962b290a3904e226a850c7a301f1427e41c8798a13b152c663509b8cae08d284cc0f90f4619ea3ddc79f0f75425e3818504a12b0ffc7915093a0461caa848c8a510f9423e2b1908d8e56422e4528868a113406c82fd00f01f1413e452872aa07320743e2502d873e0f3a80ec09f014e111a808c1cd016e40442b24fff80ba017c0dc47798ef21f127e7d011203523560d5887a91a703dc33c87a38f462272468c65d0d15233e06a80f8919b1d4c465c5450ac5232609286ad050122fe00b8023029922f639485ab0e5522e60f2904e80ef012403b4197837e065a45bc04901811e9e0ef87a69167070c45c48aba0ee) (ReplayFast.packedGroup 6 0x46ee18f91baa1b7070486d512183864482980c5c30b8a3d9297fd2ff260226441898946a6030c541958928a5ff26144d9831f12554bf6025841d215d4bee2d783b106d14be62cf859d0c9200cc1c784c0a5ef0f9c0728444a2db1b9c8b652f58b9e17443a5483b8aca20ec21d52f3852a389a978c06b07314bbe2eb839aa5d7019c0dc52e983ee0b02715ce2b25d24bac1d68faaa5d34ba47164e2ba5de4ba471552efa5d63e82976c3a51e614bae1d983a71f894ba671d83a51c614b9e3538280922303840dc490f921e24442d049f38382072c0e38a0093c7278c26989f2a5cb073c0e38b7c9be337c49728c9b025e2cca972c13702622bea6f8cac9173e04cc5eb44c7898e2df426384cd1be143c632880d5101e20343d0883d112e43c407c52e38cc21682970c55107c6456c2b981ad0362148c3a38446a5bf034c8c2901a999f070c3b08ccea5bb18bc3a88678a5b70354328843aa5b31a8c3654513814a144c1fa52d78136086a94ac6512529486e0e18198a33b0b348ce446b88d6162490d52d58d2a09a292cc10f24b14b4e14f8148a5174a2c60352d18b6e4a9a967c5b7206a165c32052cd813608dc10a52cb85e20cfa964c01b0a1144ae01c912aa58f0e8428452c5890a1b123d4c78b0f514b0e2548788a583026c10c51eb8b72012c8f552bf8096142284ed09d06c53f3e0e68fce8c0b07742d28604a57b09fc1854dfb9bf6308295dc0290032051a95cc4891bdd4ade2a28ddea13b427481f52b58d7637b26fdcdfb0a5e3802959c5b723194ac660580b315514abe2e285ec8ed7185c10d44598ed611643e452ad9bc2379c2978c0a907f20fc21c46358c6a228a955c4ff1bc14aa608c8280a54f185c32052a5a14619e2933c4ff24cd0e0e02d85cd070547fe02585b923fd321e2758c868eef1ddc40d52358b0a48d2951c425254316e4843529f8b2209fa938d271103d4a76053862107ed4a6e3518280a5330084060433785e20cda94bc2bf058209c45bcc1f90b412b5656a929716ea15145bc52978a5e14e45bf512f81b244ba94ac75d20364a4e851867aa16742cc406447186be11c2948c61507e14a3e0318398a51b1d4c397528b981a14b460251b38e26061418451138eaa1c0c88950d780da435a56acad523662b5a86ad09d0bd92abe0d690d4955b2ab4557528980b607b2943c5d307354a163a4868aa5070bc410d52818c2e191a93fc237231d49f630a83f2a4f72d4c2758db8806b011c02685bb0b6a00d474f9279890a3d0a939c56b0ab9490611b8218806b3cfc01a8e9e8b47024c3019272806b00d47a18e1b052a043c2d188a70f5a49e22d1c5a3248149e60b3813ea4ef170c1d685eea4eb10443b75273880a0f72938c7af027d46d637391b4a4df0e5c1cf806307a949b614e918ca4d7436c3be8806a4d316cc8fe514583824512933c1110d32117a932d21510f5498e30a8646a4c30ecc03f426b84d61f1e3fa87c6a4bf046c0a3525d8b0e496e2cb86caa4b313fc22f5137839644da3bfc77f103d1b0645086c0a4af059c1d9905aa417010c9055255803600a4061525387f2031a928c01b00520322927c2cf05ae33a2926c05502ce01ea925c2cd05ae2b82913c589244d49260f38204a48f01240a3524589021b12921c1e700e20812920c6930dea1b12906c423241948fe82285eca47b170c2f6523b8d42412291cc10f027d338e67182cf1a9d48de8008368a46b163c323520f842e483c10a5233802e48c60118146a45f19b431fc5b70d96165c31f522b8b0a48aa916c119050547368e686f1208548ae2c7863ea45316dc36592278b2e191a912c5b70d95488e44786c4a443015c03f51ad8dea296a895c05702ce01fa10ec621014e0872789d12b0bdd181630287c89b833c4c6e091ad16a9487e30783dca43b2d6c90cd21919fd486e00d86909e27128478984d109b22d5a90cc2cb059e3572900c5a7051e480290bc20107a52ab626c84eb15592abe5578a1b09a62ada90ac0d90355484e50382cd1415480634a9200a423177c03681fca41f163c01081fca41b1854421520b811e482601080c2a40f05b403f520580c60e72901c0950c1e0f7a900c6f309221b1261ac5bb06f52b9661a82cf15c947fe2148690a3fb1a8436551fb878647e62da8372a3ef04943568282a3eb011c1bb51f38b6a0f0c0a751f18b6a47be025869089df013427751ed859e2cfa8f5c42906ed33be6bd82cf19dd47a63f5889ea0fb04fc83e86c4a3cf0c4c6494b9d973e2e7418a8bb2a3cb026c10a51e38b7210941b951e18b760de28efc3a50b8640fa8eec4ab2095476e25583bd23b3174c1ce445d8d32044422e51d78b7647561e28378a3a30f1c8e851d38d2a1b128e8c5b506f1473e80791aea39b194c33c50e389b2438a8e5c75f21d7072c87551c988ce130a353c6ab0d4d471e382872aa38b1d8c86851c38e8213028e0c6d909aa1bfa8afc1b1088d0f462f1915f07a144ce06c9132a11714b4381875303864484198908aa37f06143898520a2d31d4c8b451bd81b6037401951bb82ea1c14176502783aa409a8dcc1d30ae945060e69140a35f07342b3511f8666082488f51a78a8a066a871c1550db2129285dc31f21c537ce27584d31be5405e806803304de0afa6edc6510cf1209604d81e31049371e29c85351bd1338685d856299bf))) (q (q (ReplayFast.packedGroup 6 0x4e5e9cb872a977b2ef41658ada9a174674685541f82fe43ca4bfc97f123150765c282cb1a2145a635b84dd0a7a45a2a0dc05b03dd19f62a5867c91971d3c27588caa83341642d05417870e130a18bc31706322f729b0c75b26c1289e0e381bd144d3f767ef86f51fb950560a382a0a827073c2b35081914a1c92034c069210207f2a06d40d16595046092846ea7bb4f74a088a8905aa282aa08c2d105a6286a9eeca5b149e0b5c5024f359e6a3eba909c26d27ba0c1a539c043011d2986539921305ae0b3c5304a739512286c1658a7290771d4c41d540f872601ba8d4c4db235213b42728d92a413005c904540d85aa32529fdc1af058138de9fd8e36a8170cac9a95409874a48f2562cac9059a2b12483d3d3059a241a9b0c74f1af125fe4d882cb12fd047608e9360a80f16542cd866aa80b12ac1e754038bae0e7aa00c38709e94fbe07084449a1f03740374b1d963a0b3459d4cef9a1e33ba034c06927dd3f0e71b8fc3075a3f729a3cd4d1b560b5c5a64d8f839e070c0e48ac896e34ba480b4b4789ca13646c744d7968a2d1c2658b4e8993132426b84ed09c63772264d34716d613245b853ff9c6e3e9c1d38fc29b2314bc29f8d90a7fb38dc7d383b31fb94fee0b38ec6a7f345b426745cf8b6a173a9a5d34b19414fde2eb8396a7eb0094010801703ee403403753f396960b5c6d3539d85ae362a5b7d39d16ad133e2678b6e861f0c3c191832517a12f6659c81bd17b14fc616b82d315f94fbe3a3874327c14fb604c809703714fae02580c0a7d3005c00c80ec84f70484179827aa7cf019c1cd443b8db20dfc21d84a6a7cb186c10c53e3814606e29f0d04d03f94f7e2688b64a7bb06cc15f53db802e008406451a9a352379c2718da6a6fb03240148146a1d313ac2728d68930b078c0f289a3267a26123bdc52f02ee1dea585d1bf161643a2612c2cf1849469e2a2937d234d4f6630d8216a71702e49c553d78c5e18c465d53d5826241ba9e9c90b27a30b3c4ba53cfa4de0f2a9e6c83d101d4f2e2c885970cd54f261688a5aa5f70c1497d8306a78f0b0c0d9830aa78b0e1c25d53c38c2219029e0c1e103ca0af29dfc8bb0e514ef683487032777217c43e53b9a3760c7c0ba91788b9f173c2ff52e38cca4b8a9dbce1b02ce3a7a76ac275060d3afe76a84751d7d4ed600f802d01914ece0c2833ca76307c413882bca75f0d7c1ad84baa75b09c415f53ab8d6e1ca29d4c0ed03714dc6260937109754e9e04f8218a74b412429253a39b5e365c35d8cb0a743373c35d8cbaa73f3f747d383a51f854e766c184ed1b914e6e0998131170d4e6638181770e524e5e3df8198a7274e4c63a93958d7a296a9c9c6b90d6e30aa848d09122f51f0e40087c2a72304c40ce538f8ffe447a9c6c2f1042d4e2e196874f0d724e2631b854d033a1efc39753878f42200a9c2c7590acd4e0e014802301d94e0613687d2a51b057c1614cd9837a1d3c2a284eb19b24a329bfd38126fe2eba9c0c12f026233129bfc133181141b68368564a6fb22342b1537b9e863a7c1478f0a9d230cd414182a69d1b3a3437a8e90a6f34cbc94453778ea614f42b15375889e1292687c2d70596343a9b9d2ed1e7d4dc60ac846ea5db4bb4791476f8f161dba858c1c3063642c29b7c5230a3a05fc82448af914a22ba9b6c75d0acd15863ae8560a6d741ec1e7443b835210ea9b4ce1b1e464d9e1d98f3ea08b015c822923ca6cb0a9c139833ca6c70bf40dc5361824206e29afc18502fa11ba9aec15f05814d6e011808ea51317349445359835e15d29abc3ab1f894cd60909334a6ab217c404535382ee45648bd5351a672148a9a7c2f1054d067e09b819d833a06840cf534d8a4a155a6a0cb411a820b5c6c34a4d85e20cf2503d34d149a28141648a06949b0b3c16a8a4ca69b29cc52d82c7143532369a68a5b191a0b3c584534da69a0b541648b1ca69b343c1638b80a6972cec16a8d7aa6933d5c71283b31e594d1e26a84e116c94d162138374a68702640605341808e023a99fcf3b1e460ec470d4e439c862e046f584df1bfd4cf60c2830aa0034004041533b89d62862985d30b03f94cae02a931ca56b386c9958f229c87390c5bd84dd16d1390e27584e51bc938ce35c92b49c5f38cc72183a51c5d4ce60c2833ea66f01ac259839ca66b0bcc14044dba352136a999c759039213ac2b35299802e4a62998cf4305163c2a772c28f1dc94c8e0249322a65f1f4438b87f29c330ff470c532d8132032298ac01926293cd671383a71e694cae1d38f30a65300e470a532785ee086a992c11904fd4116822807ca6470514990c02901814c7e0f882c0a63b00ec98e43c18782018c94347ef8fde219298ec07d2637400443248638842218a98cc8b1112919ce44b8672848b091433553178136031298ac021011d4c4e184818101914c4602180c4a61f018c1cd50d5a1aa0d9a986c10d25a94c2e0108218a5f7028c10c52578b52495a883c1c5220d4be636f92f8a36314b48d851cd8ca647328dbc751236d469e0e191a6a3171c4c8c550a7863a429a877c1cb21dd45962a591648f4f0a3c3d35067891a4bea263d067098d4b7e0e692dea613040c8c153078b6e190292cc47f24b1371e2978dc6a35313ac8d453058396448a87bc33321ed41a629a9068a5d3056c9745303864e43228e4c6df2391) (ReplayFast.packedGroup 6 0x3382a7ac29b0fa5060e2e9839682ff060c0bf54bf808652faa79c1ff079d45668ac8728a9e312ac27a4ceb83a615c258ccceb05ae0b3458c4ceb966e0b3c67554e7870e539aa77c1850e260c1aa6ac3cb29aa0f4aa76c5bb1ff534266848d74a9d716342cf86caa2a7095451548af915e1bfa33ec54b22a619f2a74c5b30d9553461ae85b729a105fe0bf8032a9cf12f425d81b729cb1d2422454e38712199422454e1811a50b2a6fc443088a1d240db84c2a2a3110c222874722a143d60c290f48e171c2c38785a0a9bb197422354db809a1422a6cc01d005e051aa6bc5d10dbe1682a6ac0470d21534e30986150a39534630a85a0a99f1a043a54847908e229aa66c09d0fb148c6081923114e5532e1dd8374a9930efc8ba54c785320522a62c09d0189530e2799014a983011492f54bf813a00caa5ec09b006552ee0119048a973025c04e8446a96f10a406352c7809a4b1aa5ac11b006550661ac836d283152ce3b1856ea9631d8c46854af809a16e420d8690a95b1a6413454ab8dfa0ed42f9536d8c060f7a8c0c4a92301453e9b6914f094d407632e901d231d04f606c813c843b4f6410e8446a94301b4a5054a98e861122a53c7630cba15cc0d88448a94b007401580c4a947400c0fe54a18bbe0e6aa4fc6e3098145fe17c917ea93b1a9c13e53a3a7464e5465486b91b2945e60ba917922394e5635b93948d4b1aa4352874aa93711f479254999b7e32cc35c8dbc99e306f40df8a0e85df33c417754978e9e1c1488e8cf10e51525634f869d0e95524e0df83330166066a392c7030a661c92a48c1cb203d45860df9160a91f072c1888344a137036484d548d86562d9aa45c5b10bfd52263299042a133072c06a875f0ca2426280cc15509b24062a43c25d28f303ac3349478a90b1d748d74083870e466a040c08300020202a41c04b290316d4284547f8c2a0fdaa3ec5db0e9513562dc85088877135421d547b83c20922a3cc7cb28ef410412454758396487aa39c067073151c63298b46a8df072c1a250f183961d7c87883448de3194c33c86f104692d1e3ab8b46827b195c899813d046947a632b91e9046910ee32887570bd219ec44a889b10a610ea98cc5e9263146660f085950b1a466221dc83d0875496e2db925b0c8151b61ae83590b32162c320842ca8d716442ff54698ca621d2a33d467192a0ca4658546786420cbc6a854658ca2487a86ed0dd01f5518e06a91caa8c316142c78640a6334c6433d543584423c729efc39727630e740338446a6a706fc19980b326a54eb60268374a6c318741f851938c261902685c7571a15050e18882090ebe194c0a182330346069c8c941438fca397c400880705de0684862413d907a1fa2002c143000a04f26facdf51c0214e460c5319a6321bfa926c0392499091630d8244a6bb1d649b04a27838a289a8e4c6e1275943f637093b0a0cf195c87e4c878076419a4f1c6e726b927860ac91c888b30d5c22c426b83be09aa3eac7590ac50d8e31c87d506c5131e2638c87286a379a489c91313c6245a489d3df122613644f053df89d613444874c87990e4f7a778c0431de142be8008f409de310848574e579cb2088c7794e539cae08941108e529caf3bc472b4fc59f8a3e841d48faa9f8b0ebc1d18fc49d133e9c2048e88a5df018c977545f870e45b2a2ec8ab20ee123c23a8ed68d7f011c35f4e878b720de221ec5d7087a4c3a1fdc3fb1d0d377e29b85431bbd3fd62428e7e9dc33fd42418ee0a84b5174a128eaaa8bb120424c8ea0a8b7010474f5459a8b23d32952c1d3200915863ae92a50ac142963ae90a50cf109162ec8244a003400472e4ef1844608947785457a8ae381aa2ccefb04463982a2bc2231c2151560a382a6a853037c084521fa43e43127e5c3b3074e3f2a90fd0ab2851025604a921ea8a711e42458ff29da7124424484771da5514602d8778a89f3d1c75284851ea9513623a8f4aa897043c241905aa8830aaca2082a2a89316b42d48f56a8573d041fe8f36a84b120c7a546c78d261b1aa08cf251d3a121479753d3a856361a58ac2cd162940061118ef6819710f40654f6590ca00ec8004d818d5a5042673c05700aa3d925a0cd81168213946c344d799ce2f4c18d8d128993132426b4bd9a84a2f628d4c2d716ad42ce3af90b3219136de2978db699cf0c9c1888bc0977b0b3c6734ac5958a2ef2854d1a91b91363e3ae90a897b3363c5ec51a996ae13946dc4f6d9d1e3e3c10f8f6c958b0b5c562519d803a00ac06450a98c6242a26cdc209225d342e9b685e925252d1e2f4867a9637074c08444d789ae2d1c6ca84cd1b3525fe8ce8d0b05ae2c6a483c90712fd2df676984811d792d9e0bb852f2435136e26d91a916962d9c2708b7c96270b3416b8b12920f241c16b93d2a88f1584a22d0a30ced510e0e3816e9a1334241658b7aa88304640a3543f841208c2a1ec1e1040950ee8d484db167150e63ae90a8a1d3131c6b690e91665241616b82cd120920a60e787610ace20a43f0543788560422a1acddd09a62daaa19c75f0cea50c685590c4a7bf4f7c5b3542f817a02fc8065297a7824a5a5bcd3c102be4d749d68b78a85b06bc0db8108a85713ac5a054298ebe19e2a13c35b06b20f32a12cd8f038e070456b53978e0a05d49cb54238e0605dc29c8504a8431d1c0be811d0615)) (q (ReplayFast.packedGroup 6 0x1adc39488bb118e1ffc40890db00e6447c4aa476f8ede01fa4bbd3bb20d51b6e48c835b06be1b6a4a2c1cd270a02dc8a446db8db21b6c4bb49198b3a162c365891883db47140f64919928a276c0188359003e24647b1c14702623d8c75b84811d9d3d8e1af8ec49dbb051c767493b86b60d7c36c893a9d030734a834d8fa38a51b2493c3f90b1616641ac835d0c8e249a4bac35b06be05540a989749287095c320493b8db625d2253c945124224ec4a184a70e0651a2253c35b06be1b6436d84a693cb0c0c18281ad0e7e0d324e9c65724c9272e8408868922b07043af940a8b2724544e98592921f0cac8ae45938b32164c2c5859d121e279427289ca86ff0dfc8334d0b8ebe19ea4e9c9d30996136448649f587fe3e1a4e9c919099a276a48ac915098a0d6c1af84bd275e24640d7874113a615d44fa49d389be557248ac91509d6137448649159a16245427289d29a1713149d7874106b60d7c9ac84bc936b1c0c3aa872884b7096c9d449b1816645124d6ce931d0126a62d7869502221fd44549244869f0d3ca4249a5802a20c41f0430fa3ce0c3a4d0c753234d267e13682bd05761d14a884997a63601fa4c9c5cd2835261e76e84831fe125d64c191b513cd254e3298d8e926f0d6c1ae93ee87030e044da492d898a5172485c1cd01ed239e0e691850ac9236618e9008870324b449b807312a626c41c0874f11ce236443e8801223d236646c81bd1215236649b835f06ba261c87a89a502ee26c43a7838111ce227c46c87a512ea26849de899e92eb0d6c1af91b512ea054c485493786ba0d7c382956291cf01cc4a9835b06ba192c32b8443132d2366039895306b60d7406980d911b2239a493d3b51095241e1ad835d2ac123669f7899680e7093403948b18c06514244ac1cd214901ce1258072894f249c8da893688a31944a1c43d187a2152c2a289d287a324d429e893e87030d6c1af86db0db225d48da89a0869f21b43cf914080e7093c03941ed805a0d6400f835d018210ba03ac4e71a1501ce4d6844b132e239cab38073132626c44d4875d039a194406a835906b60d7c485933310da1e7c44b867b07a213d48da93d080e701c42258997135a194406a88d9045a0d3c1ac835b2aca264ca1383cf098a13cc2f1890b1362267c4d0807300ea1d5c0aa86d90cf6225444d885311621e8441e84a721c61bfc07b90d9070211444838481012607b40f88f629327264c03c890aaacf112c4cb89ad0ca2239c06a89b52aca03e43d0889b25b955960e2890a889719a42255563930e1c0c87a89a488970d6c1ae80eb08953d4e7f68fb909023fda2e3cf1b0b8e3d4aab0c65d0885557e8a09101225d557627589daaab70d6c1af815302aa25da3c0c0eb0f0125de4bb91b513954efe1278218a0d31c0c834874f0d6e21749df534fa69e0aaa8f3c32b062d0c3e18b830f23cd55662a58bf4862b0c548b45557803600640c355558e96145ca915553883e111aaa8c5db0dce4812670c1750a860c6c05c8ce09d8f3e9c7ef84991d8d41b60e1852f20d9553e18a91c6aa9b15140e1908caa97197497755498c22184c3a5536385664d8aaa3d37f15b204dc58455459f163dec2048e72aa8704943c155419e4e3d142418ea2a8931a8423743ef81ca0fba795d4491e5a16947954ebd858e30f266eccdd1d7a3ab42468eb49d7b123c2488f849d2f3b042448ebc9d2736d474984811d2d54fe10c82150c3e0c1aa5ec1e300c60d6c02194bcaa7b507c2ac553ba5b20a82a9cc04106cd4cee99d8ab4aa6f0d6c1c68159097e119c2d055358b52171486a4b33aa1a2cca1f7c3ef088d54ce46487d2aa631974a01403586ea00d41b9552f8c62150c8525385839a4e12a96c695051609a2841d08300094a36373928caa571c44185552982da4882903c055240d549e2ef87d303f9549605386210431548e352846eaa4316442c485fea6c314449b0551f8b761b4aa8ec6a10a1611baa8dcf9d09323e02a8cc0b301ed43760e58327016643723f1c7e32049432618990c8973b05d418f819a843b0854072821c862f2e741878317177d545e3538282a0fb1a4c087907c86cb0ffc1b2551585e60a0aa5accef170103ee02294b481eb03d40d180faaa27054c3d2551183660c1a8aec75502ee14e48a25147839603548ae92da8a0f15948a38506aa1b54341258aed04aa284c56880b3037e448c3d0889b106a2db276ac70d1da9543e2939026a88b511480d550d84ae2da2a85c21527c7027c9f1550989d2159a949c6530eba4a4ca4255078eba44b4a42510b837e442aa4cc66524094e86a4c9395274154166c091b4aa070f1466a550183fe278aa7fc2990fa613daa56d4ad27922d6aa56c2d305ae2bfa088c1112959425684a8f36a9fb18541fa54fb8b361634323547f885e51fc21a547b88163d026dac475091a3a525aacdb516aa370c2668b5a96ab132c2728b549b6b2d4c6da84d91b7949d62c785870bfd3fbe0f1947a9f771d8c32f874a84df09bc15d4e579cae3cb20f6d27503d93ed63aa874f05b53b6e0818a729d7f3afc76d8fbb09063fba75fcebf091e11e47da54f9838e072c50b54f797de36fc2a28db884d3171415785ef10fe12a43f681ef001a09a2a28c1db28a1217e2d886850c81117e349845e905f16e441747338e661cc422784a50a0a217c4284ce18386) (ReplayFast.packedGroup 6 0x9ba417c41b105d253621580c687df19841f7494b803e08b4189907892930c7c9cb493f8a724e6249dc0b9271124de1a18ac4926b15246ef49338922514a465c1bd119501a62ec8068925f166c0f1885f215d24b60bd9154921b02dc31888d2920b2414486897c924f24ac2a289a6924309644de491f9242151448f4921927214b449e491f8a7227a22cecf17123e167419483331255247e2ce89b313fe0b5c48d491d8e021c0c382898492331f84a3788f28563201c72f880f01a6072c82182b10355244e3aa946f21b62372486c2cb059a245a47ec83d22651c9e39383f28d9b14cc499459d84aa07942ce825711fa1b34486896c8d9b167c0f2858d0d9a0a1a486c8df205225ac87b892291fb243447e8980921b07940f082bd0576241e3a08901835e0d3247ec91b059e27fa47dc551204d23be0f281e1251a167c2c6859b0b2a244a476c5e3040915e6aa791130af1235647684dd26ed231e3aa949091773c2c1448e9e915702ac875487b8a7e23b241fc87b13d220fc49e487b90f624e4294893290f714bc29f89cc907f14d44e8473380560074060472d87861cba189c31304961cb4399834129b20794a7582a68f9f2734499899b13ba02cc8ae473383ca078c1818305036a1d1c7f7472f878a0812396d2ff067a3c5a393c55107ed1c5e06a91368db706dc1244699839651922bcc8f106b2238a18cd4fb215d0c4e4b286db0632247c19e83590632254434c895f02ee14e438b859f005e078c4ac846f21b60c4c889880f1012088c3de88a51df2066424285788e2f0c644a881c71201190e12c86428db71a6478b43138d320c644a8875522ba257c1ac8313129d1a6618c8951065225922c1c59f0b1a1b4a2bcc53913690c664b18319129a0b3c480431983ca0784946895d057a0aec36b8749036e25944b183190b0615e44a787050e9e095c4b086551202230445d885310ea4064328837d0892255a32ac7510c5e1c9a18cc30d03ca0c644a5859da9d60a8a18cc579129e0c644b2458392ca256435881e50d7a5364153894a8af307940f18579066a27922bcc94b123e00bc00e8901028a04bc4b2894b0b3e16344ac86d308231af47554359830a0d62189c1c106260d1440387ff02ea2594382911d082245141119114882325942a5895887b3198c12442678e5e1cc439641798e8a1d0419a8cbd060d05ae34a83a70b9a16bc01d835100aa076c14582af13261f443e784110e2e1e3c40e85790b060e0c910807d06ce4b54133865507b203540b5816502f220fa2ccc4ab21ad164e30f92c0894f36a45f385391b3d112e83b88ab125a261a1d1d3ff094e112c1d18e308b173f6434c8f78894f38b4225c3ab07623e821e8c48d08ee3eca1c0c489090e11cc7db435f8a6a152c29f8df886bb39cc7c5818f1d5d0d6e0e181c1037e2a1a1acc1e503c61c4c1854325838206fc47243238aba147a18ac315064a0c8c606431599920cac5d342ef8b5e0da2173c21928b1096e14589a884a7515c712407382ee49aa018c1d10699009e01d8996803f01cc4a480270b3a162c365803106b2007c7b1891c80e716742c586cb004e246435b807283db17a494941a1889e12940d2909680e700c41ac801f06be01ca013c9df126a0d7c1ae8027131243d44e781770e0624643a786db121a556c0de81a11382274c49b41a1837a556c1ad835d088a03344aa40739f5e3f642418edc804f249c013402d861a40a2013c1a11232009c497802d07020b5c47e402d804e24d41a18073005a246435b874f0e0a40a418690270a4e154412b8729094e22ea0d0c027123200b449f89350d6e0f443a7870503da0c748b4872903420bba0f6c027123200b449f893503da01cc104892083db1c140e78314805b2524013c59903da01cc4b383811232009c4fb81c30b261d644ef88ef0ac6219c4398811005a1c041ae835f0e1227bc29281b5035a397c129830d05ce0d34782912f1391094e2cc891913be009c4fb817527aa24720f6c599004e27dc4ef9073123900b60e18759127621d4016896700e60c4c1a2402d8cae194c4e4890713f9009e48c88c70b32277c477817505c600c4016835b06be112c12987570eb627f40398381120e07b40ea8551030e27bc4ad8593004e00b4399815104b5112e1ae835f0e021c244f785510a39094e48c88c70b32277c477893b06b60d741af82531392112c48392e112ce27f4a6f89ef0ca625dc4f342539232231c2cc89df11de24ec0ba88d513fa07b42a889ef10f6259c0398253062626c447d487b82ea0d6c1af865701b2227c43d880520d6279c8da8983123a06f4a8948d59232231c2cc89df11de24ec1ad835f0ca221ec40288d511f6363c2a889ef20d6256e4f391b513060b3c48e48d59232166449d865102ea06fc06a88d512ea2472477c35d06be149c29a853f13de23bc4fb459986ba0d7c2cc852707a214e42a589cf11df459c28e81ad0e7e15ca2ccc59911de24324aac35b06ba110c32588d491df166448c88ef126f256c16b807291df556c0de8175223e200c3de92152926270449b88ee8b330c7c48c88c70b3a162c36582e300620d6400f835f0d6e051c7c9833d0b1600b42cc8359003e0d7412b864104aa030421848c7918e1c1449389be918f231c4aa854d0a92277a4aac9bf0a9626ea463c919124e26fc4dd874f063e)))) (q (q (q (ReplayFast.packedGroup 6 0xc341898941125a24a2105c59d061a0c4c4f5898b0ca618bc80441d98b3a25b419f89230ea218bc1ac8b4712d10076015801d018200942c6859b0a4e409c48f83e3128610ca07cc1d90416249c3aa81cb0b3a0c341a2880f0f420c4c06981e121de03e40558071125e0812105c1d90b3a0c34105892b216e24f2105c59d067a0d6447e831301a616741868d0a83b302d4012802b003a0304970859d061a076448e892b134606fc05981770a7226bc3a791590d6e266a0ecc59d067a0d0418681e503c6072c3aa8345101e20243de88a503b224e4059820b13620674094826102e21c0418542618e521ac4153420b8b3a0c342a587ce83b3072c3aa859d061a07648898b470d9907660f1900082e753ec2ce858d0056166c00e876311a217f41bb884b07ea04d61ac833c816b078c18c40ad8166461a017c02f04ae02b448482d3122d02b616a82d1135d00be2c6802b0b360074060864103ca078c017828b1caa3bbc1118f10805f00bc05680b50257088c7ad40b5805e1ccc73440ad83c63c0a039c0d3139d00be1428582804b009401789470ea216741868313214e18bc41a892911260d6445289390d9a45ea017c025005e01cc4718313214e23e2039c02f004a06fc0598cbc805f009401788f9037e0c4c06983590b3a0c34059912323961e6c3db89b313da0cd44b7902f13b900be01283590626194c01780d322c500be3a8859d061a0c4c47887030a7218bc8494025815a00bc012859d061a01cc05a812b125624a485b8359123e251a095c1cd0b3a0c3418980b322461e7c436880d22421f844d940b586261674186898d127a02cc1ac81bf224627a43cd81770f6e20fc0cd40b18f6e524a056c02f004a1674186831311ba23ac46b88f311c6070c06c865706b223c40bb852f015a0cd447c88df22421d4c8d887031076422c43389d120da18cc31588750d6a25941ed813502561724a2840ad8b3a0c3485b88e4805f00bc012859d061a0c4c46e88eb11e6070c0ba8209225e1fa43f2882710024444398887b0ac900be0128313005e270c49e8209037e02cc8979101224500be18980d3005e16741868257015a24c44ca876113dd02b62ce830d06260824aaf912f0166397c85f892a80e7095c01740598bfa0812017c94111ea00944f889c513f602cc8c4402580560c4c116802501da0c94a0389c513f623d44a081bf0626195c2ce830d005e01644f58359131e1c140ba80b322224e1c891405991ea25040df831301a61674186858d0b3605dc381853900b226ac3aa891300e6201c0a888750dae0ac44cb897a80b316741868313066a263c059911110b2200a017c9fb11ea25040df831311b6167c017802b0b3625b405681d50ece02c44c7870502ea016405a89bd02e6061c38a81b90e96054436b89d30e9e27e20b9c1d512da27ec2cf858d003a154436989d50dda459202cc175037e0c4c069859d061a076407b913b0f321e6c72f87ff10721edc897909b237644cc5ce81950416016413085390a9a04d43b9882b240502c60df831306b227ac0bb85390166524c3dd9122815b25b44fd88f5128206fc189865711b61674186833b13560d643aa891313d643bc407880710121c0c29c80ad01621ef4402883d1cbe229443a87290e5605cc45e90d320ce426c2e5868f11610c9612b850111ba0c9447288f90b3a0c3401581e3003a030419e835911e21c0c29c900122291406667859d0056007412b80c1067a0d6447e8d8f03c6400428089c712621d545a348fd8626034c49589b3134606fc05981770a7203dc3dd94928a03078c800859d061a0c4c0e58d8f124a05dc4a389132226203c28088fc9b1f0c4c069859d061a27b449c8d0b8eaa27ba492c1cb0626195c2ce830d0b1a166c68589470eaa244c381880f100e485472f887502a244bc36b82b1132e2492685c31301a6167418680b313de243c4ffc75b13fd333e12b83410b390c66a528318997b0c4c89191030f42264444d883496f316c43204b7180d64baa5a3c53926a52b16952902b158a4fbc3a183bf23712b1607092a52056526422249fd816a21624fbc1850e2646fc236830693df02cc87549e78ca218c490f49e581d200ca4efc327216d276e0e6916893a305dc0e18506939f07348444643897645b436f827e827f0274025841d018a16e430a864280030004006813e90c746fc43190f4939b070ca9749c9817a04224e0c1c500f226fe8508b468be7013480945f1a65e264a2bbc5f30aee17c24ddc5d728f91dd63ba928881f70804124401f803e03ea4dac01f297d1c2e00f870a9353007ca6b417f803e05fa4d3c01f21fd268600f942e932f007c94b4989803e2de24c3c01f27e9261600f8b709307007c971497d803e46f24bcc01f202d209600f88248ccf007c3334977803e419245cc01f1171103e00f840e92eb007c8064649803e192236ac01f0da900ce00f80328b43007c2d049718bd247024b2c1e503c23b92492c59d061a0c4c104897113020d6419a892512f225944b9496b9ca2088c77149678a5e333a135c10d0d2a09aa4b2c1c10a72243c111911292c706cc3a2830a92c31484a3f495f807e398a4aec1c3134124ee199893a87a312241e8495b8ca6342a187c343061d0d9601f836492b30724a84495780da549a4aac761282525460909514929f073ca7c426f82ae) (ReplayFast.packedGroup 6 0x4cf2672d3ed0191333ea4a90348b37166c2c68640931f00844c74cbd96e20e7a17cc2f9042d322e3529048989f0c2c19e4c3d87ce111a612d37f2a8e2da2606d5330f052fce01480ec97cb4a7c1cd4b7da09a528a58ed36f08d12b9e3a282f5057d293626293f8805f1ff401749ff892a1cca4fdc733093241724fcc61313e31c342d049eda26a1b8c2d049eb960e0b3c64549e98e9e2d1a494c9291afd27761c685e0931733b44c58d7686330c64294852d155527560e48a0a93a714f484647118e2216824e8c48309323a524e7c11f2091271e7248e4f0902393241dc83b059e33924e2c56b03ad270e31b91aa937b466c94e49b39bce37bc2a28c0a935f308c29e8c1a9357123c248848b1f7d268e37286e10b41266e0bf8522932b12c483d49918b2e0a0a30ec61d0e95263e0148160931b1d2c18586a70dd1262e1678b3893030ccc59f497baa9219024b9c09f01d925be4f184f892db25b47cf86f71f2d25b637a86fd1f3125a661e82cb15e9240601f890092cb1bd47c24947807616a48224943817202dc514494181662f4a49ec447294238aa49cc6f50b4e54b2498d5490c8d24be1e794f107a924ae304884a85df391c7388e7b1cde4c3424c906105dd24a68f68cf291fb23f473b49278d4e0ad4aa485a08aab12bc1918554924b06e44ba94a2921324944848bd2924b0ca41938bec924711942ab45539032154a48ec91d06520c9c606491f8afe17b248ecd6f06662f5a431c8dd1d3d0fde04d86212082218c1fb491b875a411248cc1610371245e2db86469227170c480490986663542482c4b3073124062d490d491fb1bd473d48f9989e2b9c16b8c5e91ef4fb406248f5933e135a479c119006523c608280fd037123be47788f1140a04dc50048f1826204cc51048ef942629540978a2c91d7399c2d28e6491a31c2c46848e994b6309456f48e58682293415348e382fe1482470c905135e2424167897291bf0a547a747a782d21e9a46ec2951e851c8e6778b1d29691c866b182cb1a01128e39187211fd5116e25184ff0dd621049b6801308b5236e32484bc91af0b5c5a148d58d4e09fa468c61d07ed146628c874a91833d0479e87231e2d1e9e15787a6917b1c2c29148b18d264962238c8c9219611c2440ce5b1e66088c77a487b8a8a14b45f24871830205f60be8032909302941fa483f8ae215bc0d791c290770b2c16b8cfe90273f149cf47f592fa04223eac653287d1c2606c888088bb46cc6c041d984da0cd40ec41118e12070c27587d510ce21740bb850510d21edc3ff82ed22fa117442487f5059e04423f8d0550c2e10c22ccc3b70b311b4e2a586d284cf1adc2a582668f9f199c3e6c94b04911f0e11b95248b970a2c2e547bb80ae0eb43dd47ab807a063c3d547bb82ce00e403f4107820e06e23bbc9e308d91dce2d790848e6b33d41678b4a8e671ccc39a8ed709263ae239ac47b08fa3b02399cb7d1dbd1ca62db903517621a7434f819b0c811c6e71b816d02d2382a36bd46b0d951b4e3a793aa8c6b2dc41cd452b8b4e18d4362420b8a56082a366c17720d91ad62d7905a8d1f17dc2d0464384960852319c2990fe1009601285450a5a2eaa315c7cd102a1fb40868695261a16bc3e6837710360b3c91145cb855e04422e4c169008249c4409458382d2416a2bcc5d3073d1406020908287b716a4020836a86ef1f34020927086b319443ae90b510de19e219dc0d50ca243e2192c0190e350c66551853d15650ac63e1911084d752b46ae8b2f05aa325a130c20b1b96371429c8bf48417082c29f8db684172fcc2948bee83d3009466b41a1918a20144608853034107660bc9213057e1cfc480419b8d0e533a0ccc63b0c7a16820b9c17315da13ac63a417389ba137c57a4151852a059c83e41358b5e124c203871d0eee21c2017c64302b212f2012cbad0a72333200ec01d11f20074017802512dd03e610480d30fd2203c07c4025803a00940df8946804b00742ce802513220d6419a89ed128e05dc05989b30b3a0c340a8880f0f7a04d20a8c59d061a27fca374135833614d43e74025803a00940ba894681f308cc39a948e804b0c4c06980f903ca07840d58151004a0aec4c040f9862608242ce830d0fd2200c05ac2330e724442012c1531235007605a8025062608b412e802501f223a447a862f0ea20c4c329802f11be1674186833511c6007480440f991ea18bc3a883130ca600bc46f859d061a08b412e833511c623742a69008804b009412b80f911d204d4a528172826b03e4474825711ca1d542ce830d11e624642a081cf1012229431b857881f3095c472859d01f206640ec813511e107662ce830d0eaa246440488a5101e1ef447981cf005e235c18981e503c2078c38191950a5a15e482b88bd0e5218ac11188ef11ba3b8c77788e1291a07a41354199805e237c12b88e50eaa00942ce830d03ca4b8446e891311e2070440788090e0614e40bb87bd114a0664094826081f3095c472802501f223cc97088dd121e23c207cc25711ca4084407882711ee073c46a40b581f2095c05a802f004a1674189801d03b20cd410587511282263c0df80b3223e455c5ce420b86260ac410592e1063225044c789f10166447c8ab90b08633167418683130ca618bc863900913190ac618982b1168e05dc3179493131e4e3c3da42b18b3a)) (q (ReplayFast.packedGroup 6 0x1da339c62f03921d642a288cb06663364830886d0dea1ce433950a384764f9278cd0a3253d3bee77d82211e314af64c1902aa52f0cbc94b92dca53f18bc33b52978e721952946c32f0c5e19548118676a50b037c9d3412182420c2293dcf1905263d3a71bc983088505f61828307041e05f260bc35f0a7a305a198c3150662326a4d5ce37135546162cb9184a3db47b41ce5271875e3cfa922d1b30aad39867a692451cc1396e72d8430a4d73ce42418e9e88075094a0843ff87fe0fee1fd84029ae711dc2488ea0966b13d41e54935926a301a265cb351ae6132c26c8b329ae72cf42668d6c966b35cc59a84e51acd49967a28ea3090a3d3a922c2251e313db67a08e5d044a3c5a202cf37080a3d02777ceef1e15394e7298f6ca47f3ce42408f429723194c3288b90a44704dc0998acca43b54c43454f279e4e3cba73fc4771cfd3c9e79384771e4948663ae87511bd147b681889ba881319a4a0143fb88120fea8f4c0b90451479e3e5907aa38b05fc29251c38a4611ba677c74919dd27fe14093cb25cd27ee32484bf077e130a25bc4b7095e0f2a32dc1990cb61782399c9fb0e66125c4ff51c18c320fc27d2c61907e939f6791947b1cb918769e594948c33186430e44039cfa100c7d251bda51e4814332902aa3770b5c9e451ab86660c9c6525195a32a54928d3c739222906367c58e8b031a3b228d2d19b1255468e9b884c6851f126414747f18b1e161c2cb87f0a32b466c3044db7855636dc15342a98c3e45fc154821aa31314fc29e8bec8d5f1d243a386af1305461e23d8ff0a30b1624320517da9a210ba4a4c1bd0262152c4a4517988ca13d28b4cd5522cf36f416b8b528dc30af437086ca9b1f4aec3b549478abe363a315c3a5128d0a3e147862a87570eaca9449ef864e27ba0a8c48502a1068629981a0a267150c89950d584b24f0a07dc66901f5272606d89c892e31d5c4b849898dce2622393c6210e4d1aae35590d4a1c3012c9a24e4d8eae3932466c1c31199055e0ab90e08333066412c801ca2cb1624237515d8116021c046801d006526961aa89a48cfb06f433e49158a7224524d8c327136141a629a9068863f0c7ca4b5159863e45e24bcd3c112f13ee69d98fc49d77151c60e4e97a1fe44cc603492b87f224aa71bc4871c6d26ae75d89ab1d2d3aee7dc8fbd092e3aea71bc48d1c6d1c9e05387269f9b3e447bd84991d5d25461538951055535a66bc8d590a8e35a27dbd35d0ea635fa1ffcfcd1d160ffc7d449ff88fe27fc7db43319ade0cc45eb5157a09614924d3d3c1134d455616a8d6ca28b0b4c1688b6aa2870b445a751379b5e44d65a882d71aa12c8635284be93170b5c1668b2092ff25fc4c54d0d96fe0b2c68641818052060495e51338a9215346f4511da2860672744ce891fb50aa617f82a8a0e3192425f4d5f8a7a357a82ec1c9165d27ee82e89fb20e21cca87fc55f234653dc29e853f17f5272e3a989cb0ac943e62a0853b1add43be71c8fa907663f82088c52f022127b64f6874aa1ab0bd413e50bf8b62191a7bec499090a3df267fc74519fd42861b683cea12f0a6415d50959b020c2a849d1bf08da33b2847c41b24c5423639f87470d15422e1d68e1aa11305fc28f5085836602a44ba508386422e7c1948bb2a10300a40528918a0fb0c6c5cf507984da0c0a83bcf191cc2087c77d507380124692836c5b7204141ae0bf8848a0cb03648f44be38a8a2f8a830c753211d32f655790051979416e004814692333ffc48c504d934250b2822d01d231e40be010839ea043525436546e38dc6178280cc5a113bb1b8c4ee5017a12a3972806c0a903020cf27b1c5b923e936462ab947e90f73d8c1a044a7894e21ec6c88bec982f14a460b50098e824a127f7d27b1b793f1619e834104da0c2a7d9c4c728b13e8670882211c253e7ea1a8efe9f2f00249234f8785e60cf27b1c299189d3d7e438833c9e6716142c886ca9e0b161c28441518072054277ccf311e760eac70d4ee78c9225d468c4ee39dc6088477343638b5a124c38e836299c701bc0bf4bdd93c613da5dfc61f042d0c466718311177e0c745ee4ef580ae01547af4eef8d2a3d0a772ce6504463bfa76fc215131e542a482cb71120a06e276ed38d054d0c5e67183168587057c373826d058534662e886e897a31f4c57c431186220ca45e84ce3864e0ccc18d8d189623338c5a78b11059a2cb2196d4950d4e0aa2190c321065a0cbc5ee4ed78c26191a760c2770671338e67182cb05ae33e275ed23f010135c659c8d77203235c2589d39d168520ee90e883b16262cba41dc83b243128c60e28a309d734fb445b4e95a57622da73bc615088d39c602684d49cdf184c38a40a381464c9a731c1671c95396e21a855125392b862758cc286ef12641bb48e991d22b8416a8ebc95c32b8457a4e51805208524f0d2f92a6e2782727c5b112f50fde1fb842c9c9b1d643a78e009c934e6c560813715bd1c46185870d0e21391e225950c9c6f26ac76f4dfb82fa24926fcc88d0339377ea30948a9b8b01249964db784da0cf26cfc62f2361363e6fd85450a5a304a685c6e713093406aa187d293e3174ca4f48218e9620844f84cff8c4626a267ac70d061533be3a28cee8faf1f5ca85451585f61454aab4cf38c2a02a2570c2c915c10be630f82f899df188c4d14ced8e26) (ReplayFast.packedGroup 6 0xe24332844291934cf446446ab9f12125c23e8ec486bb3f943798fe084f71aac13d8b7c807b3a7c01e8e5c8327064c1ae4fbf9d3e49e479c4f899d9e3f6423f8fe49db33b647fb84851fd926bea5087cb04c10c6618c89ae91b7046c46d4f859fb63f7c23e8fd29d5b125c7564f7b80364d6a765c5690ed1392e2d4909c9c1b279422449f593ea3dec2408f8896df2dbc27384e916b537de95d925f20e130f601989e5187926d600e92551369338e75b8ecb076638325f9c55119c614824f8c1b10ae5027e4f8948a80cf027c03380ec832706440c98e4a95c31ce485249af935e2a92558cdf71c0526ce0e18566935f2ae42998ab0917f26cc4d7853f0a96380a376cae114b5053645f86ed17e605324fac9f51f093ef68f383ce8a6300ec0208e0a84c3435c3c192108417082c29882609f6312ac2364fab895641ea756c4931d593ad675a84951f0938b69fe8fab075e0ed47164fab9f560ec471d428d851a3a7a7d4cb9128711d4e72687530eba38124f2c0e513c93e9e7f48faf076638fa7cec1cd08a13e667d192a9050d3d3e22480e529f93d1608e95168dc70e443714e7b9e8a12047a749f593ea39ea7cacfab1fae12047f44f2f9606330616b8c9a98233f6c7ef84931f4d121e2438c1097af30245eb8a2d0d322ff229bcba7196614dc660447b9f5211ec79743d18d4a412a1c0c38107a13cbea4d8f2e9eff4aec1fa4935999214b46604381870224d42498fb0926b0e048c38fbc8a5314a429e8cd084c3082c49a8260890f3dfc24384891f093dfe7cc84931efd3d4e3a08ff49d671e0c2634305a366360418243d19ea60f447df84751fe530467ca8f9d091a3e02182c30506061aa49af4549aa363aca298c2610a6215246084fa99faa3f942408fa89abf14ec6af5403983a14cc60847cf84e61f3a74bce9729ed4ffe6c091b3119111ee249847b1e954fe664d8ba7199233040e08315222549c69388f22a4fb00fc72e4ff58e8a1d244f648498c2a21227e5c11d04fd3ec623e8fb088bb11748fb4fc189263d0a7d1cf171e860a5c74f4d91a4fa0ffa4b0cd9112c2107c2924e2f9c5e3f2c7d183ad1f8127463858524938f271c4e88ff51d054e9610b9525042a165c01493a4964301542e28b20a5f3068439251eda3da008401192f8a7cb155c39940ad839a02b29b8c941216e4dc26e5d0ff2ab2372a9cbd1f70e2636029a9c33d053233b2898cc8b21e944a68989128a643006c99051c182324b9a817cced2a4a43d2545ce731287250c545498193024f945644981864e26020a8c6f50b4e054274acb6b16660b4c58142f385e60aea5f7d1bf2381243e1f7902e89c328b4551853915550166102868500b10cb627184e116b501661968059049e0fa49a9418384b2031a02cc25700b217f4196890f04d620ec6a089e309ee278c2fa85f90bfa1d8c3418575074606bc0d881832392111c82a90ae921f0cb4218824f07d1234621883e9aa4a42ba196c259018e01642fe82571d2a13dc4f18259176a2be419685fd1d2a13dc34180ab0bea17e43b1801d261a2fbc216809d11a240dc4f684ad07d2243a6f0cd07059635b2487d3ab0e664e5c9278de11ada243c6f7539796d60b3659982cd162d3a563418259253217d42fc85fd0ec615d42b781b10842111c986928717de0e8c9e5432d8bea17e42fe8763272e197412c801d17de10b42b794a707ca13dc25885a110420cf41964bef8ec610845f793ab05552fbe12c801d1d2a0cf441093ab17dd4fd62569554a7e72d6c5748b2f159a1d6c06989eea343008c076811c92832504541505f865246824acc079039a417c4ac53f19aa22d441658cfa9a1b34346bc53e586522b729cec2ff27393e867d08e248eeb05743ba53cba796450e9f8914314b51dd6074940e87071dd41c14ce3836606d467153d3a7e6352a9e8ca9505ae28325edc0b3176b24dc5da8ac9059e2f6a9e5d40d1a9d35163a194b8968b36545a282d71a89411e27c8f3a80b3411c02c84fb1e7542160db9084a7930ccc1938928a77b02840dc51a9871a27e44f650b9a25e42e49994dc99ab246a46e453bb9f8a05829daca5b193e0b5c58353b3967e0b546bf53b1837e285a456c1cd0386280237fc8ad0dfd37de29c8df6a1532dfc2738b84a08f411c1024fef9fde42a426f84dd16b5411e2fe84da9643411c2f649a993e216844d48b20a75f1a9423453aba92a53a2916c2a3245a0aaa9d4d3b103054e7e52d84dd09ca2c1a68cc0ed00112fbe6db82a7269e09d467f8d1895372a6c05c80b714592a6e5f780b315354e7630f8714a737074ca1452f1a9424bc29ccc5bb23f94e5e32e8259297222da9c7c34905f21d2a109c21304914e26334878101d651da9c3c9a305814bc64f1839725e2176c160537fa31e41da9bbc66926ed3bee77d8f4ca6ef03ac1245129a25216829b8ca9301662f9a6c1d3d31b054d4e342884a920f12ec48384bca68b1d2c4dd86e89e07268c15e412b9cd204ac781533da1963602997cb590c5e2d72993c62f17094c6e3bb91f6a61b491c95d8117022a23c445b500786920d1c17c920f27b2401c3a582b90fad4bfe08e8282a5f3061c5b852eb81360322971c04d29011b261b780bf009d1b0e9a792d68af71b242bd86c290df376c43792da968f18bc3a88b4699b3203444b929e91971374599407781fa))) (q (q (ReplayFast.packedGroup 6 0x187c10c4e299c523dd41d98f6ea6d736f42768b52a6b7194c90f45598ab2082c7c5435d86ba3f6a997d461254e3f7a93dc38f24f54be61cd84f3073d4a2e1f484329b6351842dc859b254e1c422ebc49116d5032e2eb80ca8d571aaca27406b80d605820e4c1c9039e2bea632cdb1225e31924e1c25913860964997527fa8c222f293dc6491a1d42de27a940509f53f6625789ce9e4f1a9c9ce874a9d2717140f74cb589263b2264bccb50a7642dc64b447388e612247ec4e7ba4f639ec7934e7f9d2639fa93dd35b1e4d26ee4dd839ca4eb50ac791524784163cf212dc2af04b5146e052851b0e9548dea8287d2a41301b41de8204a387096493a824d25813a4674882aaa35707840368032a32316eca6d4fdf8b3a3f7a8bbcd4d105236928abcda910523542709c2251c25146e28d83f4a1f3094c72b83b313a9421614d8710a1072f9c4148bd2999b3d4c261432186423332816ce2d23b20e8a80fc03b246d386670c8e24a02736dc1a04f2f84aa0d02772d0d704924ddc9fb406f80de3d7a1d6c9d504a60eb44404ea1a1ae08124c8c2f113224e322d5c70f1eae16ac7ac470f8b4e16947ad451da37e410410d870f0a392a1e1128e6493ab3b947ab49cd8ca62732146cf0b051a3c5a4a7c94f13aa07145434127836e049c4f24dc1837a4ec26c7d5251ca535a6218884b1b8127564a789d51671357e49590ae805f45b40174d19a02a0d0267fd0cb20a133368d59082998f35a487c8d551abe35a262dc1c70396284a4eac1cd13a92a6684d904315312c5652d8bb317522eac58a8ba6982f025c0764b158e9e4e5436c92f895a702cc61144d39996134c66b49f393e62b22517cb151661150e8bb85431b9d11d623a8ea08a6714cc51749d19e6647f44e8497395ae2b4c56d4543a2ee308c2a18e028bc31d2c2f0870a8a8f3f741498a5a8a83052c80993fc8a7714ec6618cd70a8e32d229dc53b196614f465d453b8a7615046644243848625ca60ac57907993046a9d82aa977b08044f0c1ff07a914a695d8d19028d064e0c9852919ae14cc66649b5809a5102390cbbd0e410cee3a8833a935748244da493d81d2331a371c6650dc51d4e2af87528c371d5480f421381c6084a07dc0eb01f5091e30d824691e7079447949219242007249ac9ab1d8d249e3859156924b16244f048fd874224f22aac1b30aa920fe3a48cfe8b930784492458383ca249a1c5c48f0b910d8e24785828663101c1b1427da516305ca014193926a330a0bec64504fa316c0c9864502fa0aac986842f0c2a510442f808b07a90c3e1c58c3c82fb064c0be9015182905f60c98c5b0c8a05f4211830f0ade15c419887410e7e4c848c281ad035e470c25f430f861e1bb46c780491f450c3e93d8a5b18223cba0bec25d0326316c322801d085e185460a856f0ae20cc43a0873f0292217c0d7883f230e12fc7d183d511fa0e3c3fe808b02fa0c3a60acf3b0dda2ac60a48fa28a5b2ac460d8c230a5a30526c7cd630dd9316e6c7902d18b5363e62d808b0406064c7f98d639f46127c1434c5b8c8a10940c983d50b6210aca034b9fa10a4e1a4fbd3c917691b6e13889a30582199c36d41938326358c81484f30c8a09748c88617254e08dc42f836d173e363c62d842f014e41044fb947f23360efc1024c5b89e6107c62d4d8f9b6e267c6c7519183264274706d30d0555316e1559441008a4daa5dec2d7177925a64b48c5a87170e2c706515f8e86457a5e5d0a7179541f61b794409ac7064c155930d1ac6092c0c982ab2576463c84e502d811651027fac9a32779358e6b181932642491c15547cf84ea1f3a6b1c6451ac6064ca20836f085e18545bc819328820aac02292bb040a49fc84e4d6389ea09740418527098a18948c38bd9176a29844bf87231fea02cc85e832708a2178c7468d628327064c814902d078a41f457c502d832613cc1984b9fa532108ca308617013646445bc91830f9640b2198c149230a1914198842b26423e8c8248a5b0e663cba198c645230a18947d1940b085e18545bc88fd06620c3c39989f708d123f652d8b9f27ba02cc47e540b94b6149c2a893f908d2271c5cf80b327b94cf60598bac9f9b4c7c0db919e9bfb428c3a541938292064a558cab10a8a14bc6fe4e738c2a2de20c9c645032609f621485b9280d048613f812104f9064ea058e73098a18941258fa3267a50341998f8b1f9a1514661418d83260632739cfa32816191421584c50c4a092c99e8e7306665032739cfcd1ce602cc52a540d9866336c52e8e8119ad4cf65d68baf267a2e1aa05c4f504ba461c57c5407a54e42729fec11509854ef684282bea73f2794223536b9d8a3ef41024f838ed642724b2c9651f054d6e246944c897312e40dc533d8ca650e4456c1c9115941f61e18205192307c412e430f861e41f46485279816e2882123c247274d0906120825ca3cf21249de94fca30f07c44f146eda73e1bb4581509d9cba3bdc10f8f16a09707fc100936a9fef3ba44c98f308d8f12043634ff592fe511c39142939e860a4c78b4ff394b63f767ee86f70dfa3fa27f6c5fb0b720f527efc9f90611265e4d189969faf08044f14fd392da296a7c4c5f703f208125cfcb9f05ae2b0a77ecca105ae2c22762c3cf242208124f8c443088a1d0c4f84eab9dfa41ec1244d739ae63d2c23c8eaa96fb) (ReplayFast.packedGroup 6 0xed49ab4ed587a64afa6e3c0d5129d0fde1fb809b24ba523c10c43f787ee497404d8219049a4faa1fbd4e90d3e1a741fb90370dad0fdea7486cf0b6649741fb8dc683a3074c0e887689b8f4b5c76a81ad036a3e5c60843f78d9e53a492e92d70136086419a85fd0d3e1a7411d874b0ed2093406385b323fa4a9c1fb90fd053e11d416643f7877a15a41afd39d07ed09f613e8dc706be4adc6f151a197d634746d58a952216317a4ffc9ff00524682887c0b31781360e0e2910e96df07045974aff82922bfc9d086cf1d9d2bfe5b78b5324462bfa5b7c12f026232ca144cb6f1b050506086828902811236246848f1d9d4ea6908878320f54216842833ca73b466ca929490a5871074a62524f8b6a1a426f0c5af0efd08967348f21044a3d6a517c65d27525582395c5390e062024452862f0e550bce0d982f2859b28bc92782cc945f37845b5461fa586264a123c2470c3d289e19e8e528e431c845178b6293e74e7451389f2a9b3018c8ba50ad8b5242b2a4dc3f90c894bbe7bd8146a4ef043409c503f84924ddc9774ff1895648ea779c6f524ed1ad60b386b48b573eb41e185aa84433aa41108e9a8d8b3bcc796457f86d2205c306881b111e1b142bf903e9f270ecca9a4f7d9efa3e4a78ad293158124cea4d8933092e11fc7f84cb58ea615924ded0412a4a53bc4de4ab3996a3ada29ac4e1146e14d45594ef39de6088478a54d79d3e00e470d54d5a7b24e3a709ce071c263892a67c653046952fe3178d388bdf170c1d485ee87e7109c06340a1814227941f9529b85364a6a278c55f02d213c2017c02f08e1270e1fc89c2924b165c49246678056199aa45c1b5291550262d49408a87f00eca1f51bd811a46f2a01c203280537060e18dc08487019412149c9811a2722a53c61720fd084e33182129ccb096473246db83ca1b6a3e7c1e50f9d37dea6c8df6a7eb4fd464553a5850a3e625dfcbbf27494d4e9a98340a2531674894467389d619ca492c59f124915562798554813f1a1404f53a98ba64ea235ac2950d6932ae978916c93d332c45288ba113d232aa347c5fb0d1d527e3ab87511b5d4e760de81bf0382282a845cf3f21163cc288cc9e31dff133c79d4e65849a4b4430b82192576446412a934f11b30d041908f168cd71d4446c421f9cca3bfc10f8f1c8c2318443354d8f9b1e10c29bfc4bf097a176c1cd5105808e0f14047508f8b72423a6e5d02b04b936fe6df87590eb6352a6dfcda70ec2353a4a7c1cd220a253a690cf3f0b523c8a5becdcb1d2d19966318dbb1b7e429c690439591b22c9a1c8c7cb273a199422380e508860e548158b7d0b1e1614a5f839114e64dfa8e7d1cf12154dfe2c2837908610e462c785850c8216145be83790cca110c5be902b072a1a1c539866508861f2c5be8391088e0394a53939d04ae16142c785db297e10bca4f84c90aae206419e937ea97f1f6432390aea96b29440598ba0a95b45d4155521d8ec64872a53c6652056111c3e581b1293e40f4a52d01504b9527e332844307222df427b539d8cca163ca92939ca93724cc76c5289854e4d3c8fb477f874e4a243bf8864a933018c12c8a72a8e716d41bd52318fa6160c4f14ee5a1ae4ddca398ee49beb19246664947928e37d2872d38121ae0af271ac3b31c6940ce83d82bc82b7056c15d43b1876216b40134e4f809248c2383c70704ca43920a0c49500820504819836a8cff1d0c3a4867f1c9d525e27e8d8088eb11d4aa054918886091c222548f846e0812a46cc771bd237b47408aaaa91706cc3eb44b989721d2a58cc97f176a14bc58c542b811a0f527c6cf8d0dea3e4297fc11d25fe50ac15993ec82ff05fc23752cb850a4b2c7d1547d9f46296aa3bd44106412366329862f11b14f1e14c82bc841f51a4107826d0e921d1c9e346678b42199c109546d889636529f1c98f27c54b1634992c4a8d7204c9878e2c9e9f3d3c9484f539ea612eaa34c0290032083c3e654658b764afa3b9c4990ee551764ab90d6a8af16cc2ff438b851204341c54377852a0ddaa29c04700c60eec04754518b724752a27d551057951362da83b929b550fe1d89206a86b08b4a92532380ee4c8aa17c94d085630c28aac4250c893d8e2128f62820f03fc0835145883a053a7d2d315116d27b64f689ba9d2b3e94014952299833a54660914522a933066608a5a929f03dc485894ea85700cc0fb828283e707cc12e542984ba509e11e8204a8373f640dc54139ef6328a6dad2f1236926b66da89aca823130425e87410e8a148ca91540f83fe4ddaa06c335030d502e70191631835501e8248380a6774cec55d4f25a69e1daa23cc32112d911d623c848f08e911e679284791d395016a6a83728cbf197c9e154038402016243bc0d30ca62702227c6d90e06113c871885310ed305660a83d48c3f187c3a553fd8432394a9bfd37f1cc137f68bf8dfca7ef09b410d50aba5a20f64983505da862256a3f0c95b21561f820e7c1cf1ab2071c5ab41cf839e4172684c2591a114f761428d62a3b3278c41d472b8eaa1caa36bc5b30dad3a868ec8ea08563034c15853bd888611240db91e6a7630a6424f53a7952a02cc5f5539da74e111a3bbc77708b93a0e0d68522824f06d40934e7f97d228a45f0869917a536d66da8e7f1d053dd60d186f0993f12cc27c41c983922c1c0e38c9e8c3f)) (q (ReplayFast.packedGroup 6 0x1f343a3887b067a1f3c1534bdf848e09725eac04b25851c46388833c96174c843b687cc87d70cfc99c871307d62c2a5e1c24728ad2e8e92d8b8f8d021a1c8364b6f8a9a447486d4b41807e00ec70345f9a5e6382a2fac5f50bf22b2a58bd09d1cca3db257ec8e51f892b961de9456959f012400491aa959b06640504a2f93c607e49184a2b8fa60e7c2ed90328e3f3f8c38f8fe4944f05549ba415b83ee056a4b4c96924962b924d4c53d16a502d60ba82090169227e317868316de2cbc19987eb222a1ce487347eb8a962d4a344c24704091a0e5178bf9159a1a0c16a8ba28d07454c4d48bf90d062fc436c87570d1240a41258335171e2f0c32980d3041208cc3f5889f0e0a2fea344c68317e22fe456684d90d122fd2341ca2f0d06454a4d4c25717ed1a0e4d48bdf17f22b3412b8bf710ee1a0a4d4cbf9144e095c4d445178a2e3a524d4cacd17ee2fe45678bf5135228ac2758688959f530c517cbf9144f2f5416b8acc93532b345fc82d704aa2f52344ce810d07092c5c745fd88da278c3fe45f9826204dc57e45f5826204cc5d0440f81662b3a06fc25901c2037c207406580ca305a196c759239d091e2fa85f90bfa091c12c801d0d12136c264832d0ec615d42b781af03621544a0186830a1210644d480170036111c2cb846f26fd253e155826a865b2d04196936a8d13091c79d45f587f2253a123c247280514662038f3c848f17e42fe85f504b2007434186890a12006c28c93ab048d1466a918c8b095a31d2123c5fd048e32dc64485f90bfa1464284801b00322c5c20c90e1049e1a24341825709de1a142fa8259003a289c410883f269e2be2513d517042a289a28cc2470d121a0c2fc85fd0bea096400e8519145e32de6da84f6991317f427b4c77a15e23947b64a2f84b200742fa85fd0bf21a0c344851904ae13bc9d5850b8d560b32123c5f90bfa4afc12384ef04ae1a0c344824f0a1617e434285f504b2007421983e52a4a168463886a7144f0a9c1a08e52848f093c344868304ae17e42fe86850bea096400e90e1162e142420c8019145e5374ab084b11042091c5134a73908222c228cd2c927ea322ca9188bd095a1462080d315008629cc9a181011ffd0ae615c81b898eb1c2c3a548f3809207dc0af87d327da23ca4e7d1d909f115262a492e70052273c08e4c378136460a5f7ce5f0ffe45bca6749df9dc63bb2368c6a305361b424e7c239042927162628eb293571314a2f84da929f142ca0148e3a01e521238bc0d3129d1ba612c801d12ed152611d93d884430884757450b8bfa47e202fc05f22e910fe1a08321087e3ab475a443f86820c842a443f1a6ca0d02050c6e904b2423c30a90bf01420f2c031850b2966245c91a801d04ae022c21f83f1073e1c5c4718517096a066a471d12711c51c5e0af84b70a270e04166443fa11e185485f83cb122e26ac913843f070e144ca7e833d03ae273c8df45138052501c4ef40a184b21ba41df91950a161854340801d04ae02840d881d708921d8c63b83f08143021c30a808b20d60cf41df9195244e31d467691bf024a0284a0d450b8dd2185412c801d0a262fbc28583bf232a095c0458341067a3f144e2830b04e64574050908109e61572285c615122e423c5f7855b0aba142c80a824f2a4a4d4c7dc844b05991ba68478615217e48d491383cf07aa1c5c28986e903362fbe288855a8dd3016425889950dd210fc61b927303711c5e8478615217e0f3c340922704ae1a1c1ea891719121c5c2798341067a0a9c6db82f526891c5e30a908f217e0f5485b8259211e185485f83cf19121a1c12b83d5098a245c186873309ea0e1c2588bef1e7a331c4148de91b7237445528d29016e1c5a644d08f0c2a42fc1e7922704ae0f548ee8615067a46fc7bf4c77a04e15bc2799093067931d69de929093bf131c744916886b70d6c9b889df1aa22a0c89080ad10d2069c65c4c739b522a4c5f38d4b0eaa27bc0d389b097c72f8c6d48be70a96364a5f1d18917c6365a638c5b3292a1682637c3b7222d14061d985a902ce0a4424a81910a0131a6342864498c749747a94c55875e16a41b443d18d4a0f4482884ad0a1a1d2a622c61510bd15fe2d7857e986f0ae402c4637a7ae32dc31b8cda985748b418b4b939f063db2235c46b08d12c5e8fd9402960710348f383fe862b0c5464d4aed99b2231a520c7a12a311b261f1956082e705cc63a8aed05ae2c0a0b9c17305a209720b9cc7315da1b2463882d1148205cca42886d112e21a44528c75162e0b3c61b81d9188a31dc94f831d0e0a1bd432a4b1798e62bb43648c7105a229040b9948510da225c43488a518562e4c63b46c998ea1d5c58b8c690d920b546154b1785a2290406a8651162d2e4e9c99296962f31dc8b18b929607095c62a46c985a229048148b93066a06fc63b8c4501662d1c3178c6f21764b842a68c628d6b023436442d1849a3a6a165c10f0d690b161658b17058a2c0a165c2d10596322274dce9b15da0b5c63a4ed98c5e0ca490f4cc5998a38cc6f54ed38c5e429274dc255049a3152677d187059924ce67782be847f08fc12e447d88fa24cc7698ece97b72f6c5304e459c8a088c74d4823878a4c52176c82305da05d46024ed19f9a097223ec9331db23b3c23e8ed0a6af3cfc95bc6f51e85488e1c892052ac1259e0bb8966a06f) (q (ReplayFast.packedGroup 6 0x16142c387d3261512be9ce82432a4a13d449084af0fae06b429192371b02483c45d8c53192d24868da883a8df337244148d5d165e354c85c8c508d231a4402682470b06095c804866d124209ac41d92bb13091a4612385830ec62d5434586590c96095c12795030d12079c06194b104b2253c3488019277e27547298e39061a2d6c5078ae9165e1be454c8ec328dd253e12385830ec62d54345865904ae093c06185bb129e09ac153938d215d2d563b1824704ae093c1b882590b061a2c8048575280a19640d780c70b7613045aa8e6128b209ac5fd8edc98d33f7468b4371806a0dc44bbcfef1e750dc612385832012093c722921100da095c01a866d124252c43b1921d29424ea4515868b0d5a31a4341897706e22bfc6fb8db69c8b1a2402394ca9c73094c0b3837a9c2b092c0fe4e0b861a3db2703c4f3003d17762dc8ed703361a1c3408257049e17742dc92a10d22005c0fe82b520da0a9c1a045838c8a1a1c34085b904ae093c950869123de005c00c8047231e1a24913923503fa160c36582a71ba30d0484e4db981364faa6c9c02901361f323c3c7871e810b4e8dd8b8505a62c3214ac2951d51358e37b8efa9a1f4d2c8dd8b0905a62e02682c3a1205933961a290c508d5337660f82d715b133668998ebb1d2d331e0eb81b89973152c8ac41fb8b0a163c0fd8f02996f34142a58bba99130a2c72a4c878e8a2b9c15f8299238105369f4814c98eb49f47914b419682385401b8e5892bf257c794425b9eaa3bac7868f2904b63d1a635c557085d31a62dd86a30dd102d672f87ff0169314e19a81d6982f108c61880c6982b06c4a544bfba01242347dd92bb0431175e0b485d697ef0aac5fb4bf998221b3a5fbc96d28f90f961f28e3697eb1c7424b8cc897e33e3452d4bc3a88205223f6c7ed09520abc96a800d1d2526b64d68c86950f3c745438f56972719147b64b919b5e369c5f590f71b551fee0e6865301a6402c8808232800f05b437b82af05ba1fdc3fd87ed0f1e001c903460b8c1644e258cc3c3139b3ccc5e149ad903e1e44a1f49878dea15fa029c5d308ed01460288053227517662ec861092631abc9cf487b805251a4140483f8b6211da3e7c2b527c10b46328865305a22e44629907518d51ee693c86828d7f1b3c9ca8ece8d530104994465f8b1e161c23b45ff84963bf452d45558f46360a29bd03125e911ae3ad87551c090dee7228ea886e72e046d5807915750b7ea5884fa82a33a0c88d40c99d923f5471c8fe102a23f92061c04b05be030c41180c885bf040c06441238e960bd497340c98192012c16f81228193012c97580c702060414064910902c213cc81385730e7e0b7ca20932d27b649449dd8ce481930584064924682470584064812302921aac43185371e790c8e0988b0c824747bc2c4846b08de12bc92a812311e105862ad80c9818e012c99680c900960b7c1bd937d24a2041407e82590b1a1ee4758910911e2506c1b990030066027419190f50aaa058415982a7067e358c81483210c6e3e3a1b9d1f304090326025919d018e03249ed92fd01fa041404c899b21121aa4a0d4035876e00d41b9858506ea005c1ce84ab1e710b0e8fa85852409039e3a98566815325a45da8723139a25fa00fc65f058640f40ea808b0d021d8c00f80e7015218f481086be8153197c161903d03aa17fc04580e7036206b4a59801f01521afea2086be8153489c91a894d003a16dca6892811fbe02a45c946bf8642358c7e944799f460aac23c8a5a8a271914a30918522f90b0e2ff801f24b605f200fc01f0cbe1afc073801f202a0b0c322903d067a02840d894dd0d021d8c91a83cb279e156c87a84b510310b0e00f942f0bfe405400e80e7084a107c2a8833d07960b0c31e903d0ec61a0431d81af036246a4a6e906d20f64ebc9c38bdb135a0b32161c01f0bfe405419e834101ce10941e58551083e50bc32f825d28c246143e5808b03fe49bc16192250a2615d40d787cf096a33bc5ed89ac8f9f37dc25f83f108dd144e045833d0e821d0c6fb946907e2457200fc5ff202a197c00e94b304ba021c0ff856f0ae21d043a181af03624c7c19e8249215651a495388e50b72007c289465f81ce0f4c7f683d50cbe52cc212903d03621d8c498824f211e537429986888cbf40542ff825d0cbe17fc417901504ba1f2c00e925b0f9e45542b7857123fe1d0439f81ad036219149539461067a22f4054836f1d560c2c6c090708f9f05f42ffc0e7011a0f5467584251861039e312868518d24054073808d237233ac0e987410a4e10942158551079a50b42fb8cbd230a496c25f905108de36041f882a5050e0c8466e93f881cf31a480a86850b624a9c32091930c2a17fc212855104ba14d43e580e7040606d40d881b7182a496c2ba817d0e820cf484a84be8bff1a142d88641254e40542b881b10a6b097410083d88a6741ec25a93a889c34ebc35290188977138429a854b0a6511de12385fe878f11dca4183c30b6a0dec8f780bd1ff60f1c1dc804b261a041407e8ceb04aa080415381e5023a00cc93d89871a1e131c23681b31fb6147c23e8b19255911de25d804b288111ce2398fd508ee3f9225dc01d29060f0c02585b507e64d0c5ea93210eda52dc3e790150bee22f413e8fdb28aa0f0c1dc85b51b02131c41f84ba8f9f1db49a18bdf0402) (ReplayFast.packedGroup 6 0x1de179825924b64614a308031011a0e84732825500ee09cc1e782d1067a0c449d28b411e3622fc4b2821f1e42124c4c3427380ee30c412c925b06de0954139842f86820c5c78b427384aa0cf4a204077811a30c41268255155e0bcc12c859b28c2399421785b9083601dc6d891930c824f0c997834104e609b4a5181d3088910be0468c31049a0954a7082f304b2496ca3080310c4a50ac1e7842f05a2032c27a90b70ed20e1c25891bf0e9651fc762801900524e0457393dd0296064c39993f885e70964a308c31006202343128527083e1094215942b079e0b4412a84c5049a13d43b4838709621844102874b03ce255c12f870104b231ac5ec871306220bcc21f8ce5222a201c7008c7f17de34e221fcd7918ae35d43358d1485e7415c8308d6508a235f2168c08d1c0e074c65e41d186de1b7ca0c407784b216e48ff882f084a2abc93f403180620bcc797403184b202342d882f316f21ad43228031265e06b40da8aaf286e095403b91ff039310fc660403184b216c48c982f316f21ad473991850c8a00c44bd81d11392080412a8769003e381c1e18ecb085e2c7405f89a70a6500c63a0803105e60c5c3fa867f04b209345bc86b51ce640ac8c285e30c4a3e644be8eaf039209643768c251be20b44a19497d85e605223fac2590c8a43442158c508d6b165c81a439988e60b32179c25924b6096432286b508520e64a1782f304aa0cf43fa874121a213d49c084ad0a651fd612c8e730d6a50bc32285b1085202fc05e919305e609548c2859b12f626143b484f3163a14ce166930d0e650bce12a808d0d6a283c00f867f04b216c41268645017a02fc1cc8e73205646142cd833d0ed225ec2998ee711e206b40da82f31f2e254235ac3990cfe096473986450b62464c2cd8b7928c2399412a820104e70234557833d1f8a54ac14c82730d6a25f43fa900d03a200cc57f898c873316c4732825928c202341cc8bb698a316c4732825928c202345dbcaaf1fbe095458ac3111e2d0e6612c8645017e510412c925a872f0e5c1cc8591297529ae2e9883e8ba3174441f49fd9b560b5c6a649eb84b22bcc62c82d7190124f61288c5105ae319a054c259015220ea3dcc119232d1a462a689fc8a831ee42a08690804b07a4012893c8987049c322841f07c6466c261825c927b3a0461944c3a04e111613e8f3c84b70d1c12e4127973a1894222844301ca19840be8b79230a19141e583cf01164574261842b04b6110c1e584c30e8e24f400e89eb024d096e12d814893d715448bc91c4824f218c22183cb0986149c26283cf061a1d2422281b72336049c6c0941707e207fc16089eb066a2edc58a8a09059e29b45358a6914ea41a45114bb7880605cc6f58def0cd634b258ac4032a1a3a3416780b3176d27ae58a8a5b140e02cc74641278886192c3a48445036e007409382bf054e0d042348a5b298627aa261c4430c961d2422281b7036245444f8842f1d7213d426192371b020a9c9bd8a5b032627ae4f58a07112a3232627c3f9018e0ffa5fdc9eb14b52e762dc882f2786110a5bed0ff19b22df25c8d32717012d7612581729413286450e8a090cd6280a5adce4902e52d6686d935521a52d5e2a280b31739243e2c7890e960f2c1c5618545161911ce2398f84941f0f341e383d291b700a446d498984b200744cb8989035e446c27a497987ce10c23b0d2e912f116063b08fb68a530e04738847c826b0cc42c0813484b702341d081ff04060114986825b028e09bc5ab86450142095cab0824f0a5215ac5074b57853e0fe463a8f231e7e3d0c98086f521591fb614587ec82c3109c0b04a27899a289a5aac03b1f2524962d38ef28c3308dc803451b8c32146a36fc6df12492d4e00c8d9283f716540fd446b8ebe11aa299c9950a650b0e1dd82c295cb174c57241d184b20742597c1ad291527ee0db89fa964f18742d041e583ca4bfa294d2330a512bfe00b927a8a3f4ce428f49d1a9d62742574c26d21c92a661d0946a94a7018c90449fb835e3f6212dc04528a2080c0ff94c125de0efc14c8147022e4aec00e84f513f61d143a48a5324660a6414f825704960d1c294864508860f8c20f827d1eaa3d4437a825a94a7075c82d94a7189d283e1ff883a935309b415d4977868225dc19e450d8d0e1a04352846f0a1a322a4bbc2f5054d235646a82b50245253e5c88a949243496c91287630d025252286c50d095a066a44fd20521ae01623f5cc891cd11a460598a528a8302e43dc44af866a40a2058d1a7243d02b60569121034e02c44344395816642d484f914084a309445ab8b5d135215043488251072a073c5ab84af16b24294329824d15d11a465ae84af0c5e2d622a0c4af072a2cbc1288b5716ba2d64507832922d62d4a1cac25116ae2d744d4825116ae2d742578b5904aa283c0e6862f288a3b4c39c89cb0dea2d6a0e1c333038615143178ed30e725532128c39520521a0c1288cf1095e283c3488b5916ba1d4431780b321762c9c19a8afe872b12bc2a08b5c84a32d742578b59113e1a0c57f8691095e2d645ae87512052094419a839515d11a465ae87eb0d05150644f8b58895f095c12c8a0f049e4fca1b8c3710d2225da1b8c0c30b06382c348824704ae030c127837104b2160ca8184f50d12402484690af1eda15042ae84ae8a83013484385410532)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ed438d93c922c642cc59f474d8a06080412380df0b66405412582e7898e21c4368825b1e064f8c4c793ed28b103164eb93eb018a275c28180df05ce3ccc123825d233616cc8fe82010406140c06f86b10bc611dc2d0836f0d3e1a7437086cf14c21c8c390865101aa3db4857830d053e37f438d874d0ed22fcc5da89ef13390b9e80a824b098e0b9a062c9d70a06080406f85b31e6616843518f0313b2405412582191f66012c06249d98a06091c41d8a610e4602dc31891f11d1d275e101824701be0f3436b49bd8ade15c43a093fa937705b412947e18abe2f644c089d70fc226f44dd49d7967e070c56449c98a7a2cca455c8ab215d26f60e18ac093772e0c82e8af6933b2cec59f8b33166e1274811903a87fb280478a8ad887633d747b78f711eee01541fe83b090e33bec9608e60901b3bec8f28e60900747f4631435f943a2ae42758abe81bf0d7c1238ae5139a200c2d980df003a21c435183c907422c6428183f9101921c61f2868e86bf1b3c1af89cd07920e8458c824715ca140c40183f9133a0a7c438499d8a061e1a438c20110e23c8a1afc5031006273458c835f08620f241fb435f86be27342fb824715ca16cc82a87270d461a7436780a7137a410419a87691bf90d7e9348b19048e2b94281880306be10d24ccd1cb067624a243ccf0315f1212632888488d530354328887921b1167e3548e9c81bf1b3c4018503139a0f0c2fb859f29c210d412c8ae5040616cc8fe86cb24ba53ac34e8ccd09ea2c6c2b480de8b3f27342fb825915ca080c40185b3017e03f4126825504021b2c037c5970b3e4b049868bf9210a06cc037498da3fa13d492e8df49007200c4e6497d8f1212a47fb48cda61a2fe2401c8cd10060f0c91480c71cf9233612a88030b66080446686e1a5b21b82466c0311e82223612c86310e4520361008f231e8216b440648719e82386c74f85ad19ce059c01348498eae19ea401c3c9077a0e8442488710b5a200ca6b8367103e1e4443ace1b1e6244ac74f48039006140c2d9926d0f0e3db46e2809b009254fc126931690e30f0c79148498a063d02406ce1b1e623ba478588650b9a0abc8c0881490070f2412886cf053e4eda3fdd4070702046c49a40f181e206521acc3d706b11dde059862f224a2d722aac5551069058e6048777154e37b40b180ad1bc9058e5b48deb02c60b5c6b541639bda1fec5b48c0906661ddc55380b3037e40a419a824b1a5605cc0ba8705223e034c15888030f7a1e840ca816301e51fee66286cf02923094767477d81c2074c7cb905b008a4a923bbcb6904aa35ac16b8dea8e7b4aec8c7471996b2508c27f91128beb17d49d18ece824f0e1c093439789560e5a34bc1df1e1512362468ec68ccb21c4184463f8b8a42b22a2c06313750c0e8d988490605120e6e088ad1461014e2da83b900a50e968b38d55074a095c6dd43a59b7a459c6aa82510cda0b3c16a8cfd1966092c0ec866485eb0bd419c438585361b3a139c7af000a09cc24c8f4284e709cc3d7800509063ce2139c71904e601043d78139021600342a2927724763fc425086971e1e3c3478385a92a3a0e942e183851e12179440a887f2a7250241fc83fd0cda18fc78846978e321ebc0208139021648ec35089fb0d2e01c439e829b03fe278c98d877726be081c0838bb51402095c814824b15b22b5c3fd8ac08e7b07fc2fe47198f5e00142478f3a8dbb040c61b469784e601043d78139001a001424787910d2e1b7403f8e1e8dbb0d84716469784e601043d781390216003400284830a8a49dc3c883610d2e1b747158ff11c3a0ecc7a446dd808201fc7118e211c3a16a4a8e923b1fe2128470b85c3070a179440a887f2a7217b41fc922f1c311a5e2418499008204a47bc86971dc24984720469780820d8423684ab1c5e01fc71f427380821ebc09c800d000a120c247849924ee1e441b082030d2e09cc70f933f00fd09ce1b089cd1ef23d2c71386ad04e63cd403f469784060e842fd807f1c4e47f470e4545892a0012281c24724b510e62a580b327210c3e0df88cd111a2d5a056c54501590ba64be808d074201c41fc82cd19821c4c18781ff13c609bc8ae82e91ada2ccc6b08d670db2194406a81c50eae26644ce8091119e1e743cc87a110a620e444d90e30872376c33d86030b4a21d421c86970a0643ea174c9e30ebe316c38c89d913ae2dac6ee8dd302aa03543289099228e233c2e187990f3e1e8441c877d101a226c21c90c51bb6180c18685a51e26267c36e8d2d05d21cf238cc75f05ae2d7c5b28651119e1b643cf87a10e7a203444d90c51bb61c645b6498585ae3582187c1ff0116023400e826f22ba0c3c97b87490e860efc9ac82c092fb0b34a80896589ee132479d47f59ef64c5400e808f130a279403194e48e272aa450982d715091ad626e8d968cff19fc54b8255226919fe89a8da909d6095c6d682d71aa2092c7408c608c23161c2cb86151c6d166e8d98077185514ce1fc8d90892748cc8ba443f91ca0aaa179ce5b215d0b46a80883a84e712aca5d91da843f398496b8efa82ff178c7ee82691ed1047e0dc811f02fd0726018837880ef0c4483c832080630954018808d1862096403b91ff079e50ac05e80bf0b3651840e4820514a6093407e81051bf50726618825924b601dc8ff82f3067a02fca20930d0391) (ReplayFast.packedGroup 6 0x1341ba84db0992051c08d88db1bee26bc3a084190add07462da85d508ed04562da8476810302040ff84c525a604542649217009a13142638147022e4aec92f9233202a13241dc907b243a07442c3836d248209a43e5935307e909a683d84c5098e1df4a5241d1809a4ec40f086af03a208dca928dca83a3177c0f08710822b0784262804d04d2536c843921707720e1c9d8814724be4aec08a811727520744a47952b0af109a60f084c5009a09a446d814684d316d4262804d04d240549d892bb0fa6255c1d8948f16220db487690ae84d34ec40a387d312ae045408b83b1284e092c6634081898a013404082010d9e127c06d408184020a7c7a18f3f05320a7c14292a30c4a07fc18685a71dde3c2c79e8e1b091205b48e9852b0a9e020445488a30b7e1bec30682e128ea15da0bfcf2305163ba496984c500a60bac1d5870f02920a1414c8fdd040a09a47bc82af09a205fc1d083a91f92513c24d44d19ef20abc346858b0236412425089e3093633e42f883bb1f91126e68384e3163d09a62628fdd05320a143878eef1e161fb42ce826887570bac96984c500a64a8c7ee908f075617cc239851f1e723cf49558f3687574a8c142829907563f947b985a70fda167449c43ab85323c2c14285b91e8617142448695258e14aa175c0531e7d0b6e2d28f4085173c8c14582db23223d0a16dcf3b00a61cba145cf2305160a643dc428b9e460b6c78580531e7e0a2c8d642db8d623c8c029830d02520a1434b8f3f1dd23c2c77789390dea169c3f685c5055e0e8426887f710fe22849d68e711f6a0b7416d85eb23a63d040e386270e3a0d1479e880b0832213479b849b06aa1f1c2e5405389de1a84142829f05320f1c79d84ef23a2014ca268e1b1dd23c2c77c800680a7474471f8f691ef20bac15780531f92187c1d546a18d821a8236bc6f71e851b0601584ef1a321ee499886ec8d4313bc79d44d389a62c3233dc5bb0da1190e3b290a30d15188630b8b8f260d187698793728b670a7c394459d91421fb415791d30fee138c16e457984960cf22bac03102f9140e79981fc89a31a543f686c085b30ab416c44cb815642ba24ec56f182a15c2246c82323051046321833c881b1bf45434409a2ca14221fec65f10bd0e5e1db839687df422c79f8f431d3e3cf443186f510ea125c2a743ed85560a9c19a91f6876308141269210871704cc20840db9fba4cc452d40cba27a11b415140c59d8e12347d784911d6d02a68fd857480df0ef49ce406b8c420f62015c2030b66080405486d100d60e2c37082cd24ba1b2c8fe80db053e27342fb85030056037c19e80c5049a086467a81b5155e01bc02580bf1d7e223441d406f8b66080406f83b100dd031605480cb00d616cc10086d107161b84166925d23fa036c14f802b01be03141d8c05308e90e2e0f188e127820aec4b1833c819702a403589cd005608044f188e10b66037c367829f0d96200c18386df00a606cc02783f701950c1e8fe86cb0d3a12fa065c5b30bee4212035c3ed049627342fb8255003a140c2d98247060e0fb402980a9049627342fb80df04aa00741a490150a0616cc368802b048e08042f1925d1e061a3c6388219164e032c220806b1ad25162035c6a1068e095480a830d01564c8445b806b037205c4263871b2a1a0e2c1d88ebf12ba18bc5bd43ed81be095400e89cd0a0600ac2d983cd23fa318c9f580c501be4054054802b1762092c19a82151f650e2e1c58b82876325cc1f6438b95ee2dfc50e8b8516e6134474040dba31a2ec443c40a9815216cc46640a9848e2e4c06f80a9202a140c12580db1b1d0c1e23b838724ba267206dc50301be16cc02991fd120e0fba054c5b325b2167412380df0b66178c36b91fd0d96497410182010d3a3c0c05483cd06fa036c9e284bf285a0e2a06dc2470a0602a421a85270b661674100925d1e061b2c34f802b01be39846c78e530996093410d846b126e29841838171136102a62d980df0b3a014c401850324ba00ac3a6824d27f900ae2d9801900524b6436794150762091c2d9802b25b2497405480190406037c4e683cd249e4bdc40186cb1e660ff43a6824d01b62c6c3b4861c87fb00ac04d80990e210fbe2638e6087db0ff456b43b181be0954054802b0b66200c92e874c85cf1e1c9608f6c815316cc2e983b100560fbc10085a10d463c0c173850300a6080c06f80a9081212744bc883b109610341f6855a893b026c07d8bde881303948dc8d45163502a601585d30b66168412382010d463c0c3918477070e263c34e869f0a06014c010801901be178c4bf8769098e1d2c2048969252629844388f5f11e225e405443b185ce091c2d9820306fa008406f85e30af23f5c1d8824d093a1c8439189690e1225fa24ec0db163633ac04c809d017a27442ad43b1848e00842bc8fd705ce0df42f1838b8e422984391865125b620e4448849d0cf61d7c49442e78b66037c123802b0ba6080c02984770742140c125825505ce26741008f3b1c3605b43f887871e4642bc368809d0762031c1fc838b25a63a7a3f8c09b12561fc4128499d8b422c9c34f86a306924bec10b878685cf174c12583ef0b6611dc1c3825501be405410085030056091c06f85b305cd1d3610085b30dc203143a6824704ba466c1018a610e461c8432880d5048e1c8c06f85e32576)) (q (ReplayFast.packedGroup 6 0x52b457c426181ca1344031825922ea1a0434381990d0a4084608854681cb1a1412786870d02066412b81ff09925284908826128ba18f42dc85b7203a1b9c0cd82f501ca145ca6e42f59c5a0bd412c90ed27fe4e046348a8a85eb0aaca338bf6833306640308259018e0664030842f04ae0fec4f180a105ea0eec00f807104b20f4a1fdc42f0332018491a80a105ea022c1dd801f00c601c412c801d073e537412b81b1036e279447b84e107a720ec1fd83d289c309bc7609172885f07fc17a419985ea07fc17a8e8703310f4e530883b12fe1604808419989c210bc0cc82f500c609648ba83d289c31a1c17a954b04ae018c12c801d0c7a18ec4f69021023510be34382f5251e48149119235083e15bc77f42f5849e10bc342820521ae0bd4130442f8d0a0f5434480610bb906663428205033216141bc84b50332095c91a8585033647f408d4199896a1a1412c820500c6552c343825703361a94aa48199122e45d44bb42f5896a10bc34394a10cba095c127874b05ea5172217c42f05321f4c1279210885f095c25a84c9033616dc4bb43d3a1be0f4c02c824f04c10f4e86f82572a020b3491392250189046e3a3873f0e8a018431e8259003a0cf44bb88210e1a091c08d806104b20164a6c865a823707fc2ef81f91c562c42043c14712ed018604380610236177c02c83bf003e0e34065c4c71e75021e03080cb0236164434283cf03fe021c1cc863d0c76096400e865b1346022c608878517850e6691282a2810f095c19e80610d0a0f3c043808b04b200747af863b023616440ff865b0e8a032c1cc829925764efc185439980c21a1412c863d0c76095c065811b0b220f3c0ff868113ba196c00e89a3166a2484153846d059a2f6c399842b138d046e065806104ae093c34386810c7618f412c801d0b421a9ca4a82a70546046c02c808701163d7c19e89f90e7a0c2a08dc06101961a1c340863b0c7a096400e85a1292a1a9c151868504ae093c0ff8ec51346208419e40cb8c7618f412c801d0d0a1a1c3408ccf00c2095c06580590116046c35383410732268c4d3865b077e0c9423c439984ae2be208dc0cb0c7618f412c801d04ae21e2065c63b0c7a096400e86850d0e1a040308257049e07fc1e78ec50bbe268c410842e80c3032c1e98399078a01841b7842502363c5a1e9c3d307320f140308257084a0d04847833d2196381c3b1836102fe18ec31e89890d024ebc2854399803e138c342836f08521094847863b0c7a096434086870196095c03083c5003a07fc270839913462e7c7938f0280c3138c12b806089c7109484790cb04ae0cf458a4061884a09f403084e306423e2a271c061019641f2030c27d00c210a4212863b0c7a09641a0898917b63a2a030c247211e0dbc31e8259003a10a431d80610409132612792110d021a1c51744a7a5f2446c0d894dc87a716e436885b300490186343868100c20f4c2ef824f0b4207f435387d3208a3fd218cd4a114d608120f4c95720f507467388025804a2e8c15384c904ae1a14190817d86822fc2012cba3054e16e432292a708520094797909c804b1914212882f0b72464c5d182a708524a9c0be84c91ba242749a890271e7a092c25381e9160e251c18c84e9004905f63228429084a16e49539193105e2e8c15384c902fa42749a881d082fb00c4813834102f913463428204899313449bd828509924b3a268c4c9050a4b3c143836104d239c2264c2850d021a1c6679330835705d40d5449f9ae6499224dcf7d1d5d12262568c8a85a349c479d428b86c23eb42d685a900563f9a0e7c84b1a82038642580e1039e080c12882011c3605b4144c9cf1e75073e101939b254a080441d89e30515038642582d1039e4dcc12c883b1b920a24978882901c2111c6ad8d5d0c9601d222fd3671c350b46425845f254a0b44562445fa6e64bc441d445d95c2272a21dc25102621a0a1fad4310ced0f9e6ac8c651d864c0a1d8d2c5108e117a1d5c2a7269e39444c8437f9a1218bc68643759b16235c6a143459f5a00ac79542eb92d63bb2145c25104b20a2c49e8dc31aba37346d981c70ebe0d149e6837e85170b5c6ad8d570876354a131c3bd09e6487208dd02728ed032e2dc86cb0d3e1a740cd9184809b3c8c0bf804d09aa3db4065804d09aa536c2c384ef0f0e1b74131820481970bac14580cb2322046c7c5871d1ce23e3a175c28b019646447c8811b9ce2046a065c0cb05174a8c1d593ac819739c48c88f431e760134065948123223f7495c8fe08197032c2f182050f0e1b747b6411b89461c7a065c1ff2322046c97185470546046402685090b0e161414580cb23220a8c08c804d257646aa065c5470546032c8b6845d046e4c2a145c3750a12161426a828b05d611cc1d5c4271ed90bae77c8d94851701b44d7839b07ce46aa0bfcf2302fe09a498694db0b0e013426a92bb248242ba134cf2302fe02041458149295e080496983b707420a647a182eb1dee185c13442eb8d2e3bbc7988f3f1e6e1bd41a985c30b4e183c789428b9e4605fc04092d31e86052414c869704024b4c1db83c5074216ac7778f311e7e386c7a086f5124a0d4c2e18f1310fe18143008ef704d34aec92041d183263cf2040cf2302fe020479d406180c201b41e9411b83a23f72040d2d3010213141008fdc810302041d084c503c2) (ReplayFast.packedGroup 6 0x5e34280a100c2005cab08077211e53ca03bc061002e55843368077014a018400b956104b2305c17a40a180c2005c8cd901d002e0184ab0866d014201de1fc841b08464dcc7918c7500ed028603080e5002e197422480e904b2558405280a1211e016408d917481cb005c32e956104b204fc0cc8058814b005c1d090df26e5028603080172ac202942db8e5d10c609644a1854101420aaa052c01700c2096400e86110c8d01865c780a50d0a3f74135801700c20f2c6d78259014a1a141358fdd152a362c07280710606095c6a743038396231c86088ce80c302943428fdd04d60394038825904ae093c2c180611a9e36bc54a8c5f0183218486088c6814b0394a288f2304b20294060830309261a04343806124520f4472e923f15350c0e0729451018231d40528f23048e09ac00b82590cda1a1c340825720da218c03b83f91cba150454d82ab08060fc428642c39e7e261c7a140c1814a09644a640a581ca096405280c7008603040309314814b0b0c072945118ea3c8c123826b002e0964336868104ae0c0c2c285890b6e01dc2998c4f014e02947a79315159a166caa2430381ca0b0ca288c75048e3c8c13580170cda498c1ff807780ee3cfa17ac9431cb90b0e0729451048e09ac00b8259003a18f431d8061262a1a1c34081ff04ae51fc2f089a3162109ae072801704d6091ca28937284d71a1400b88130b720e841bc80e581ca005c123908a833740dc71883a91c7503960cd806104ae242416184c501ca066c0308257049e0d840268429084a106c31d85b904b21894135830305ea2a345418a3f038e036430d880f100e28a440280b50e3229dc8658a908607096400e915722362fb40d7818d27e2265c1a042f584b2066c03080e504ae09ac1b0804d08520bd44a08e631c110bd612c819b00c2039412b826b038a0d8402684290c361d544038e5f0606066c030824f05e90c0e0598e6321b90bd61238b8d17c2492484d426b96a228345a18b2d0eaa09aa161c0e50336018412b868706c2013421282590e3615bc5068b43165a36fc135c0d513de2b2a0cdc58301cb1a1479180170cda03941fc819a84c30a1443193310526046446a419b9c363cfc01d807681cb09640638f2316823cfc00b866d00ee386c7988e5d016e18aa03bc9131e61005e03b80e5002e01841df83b7244e01647d592251e46066c91f83a4833701dc00b80e5076e0efc02c806104c226540cd825926c2031c80b4261802e01840728077246a0efc1db805900da4be45be8f3c8237028484e401780ee52842688077261e161407291d5246a176c03182592992005c12b819b04c2046c155426180ee3ccc987401781ca09842dc83b723aa005a130c07701ca098402c83bf04ae4bc457c4261848e1ca403b80e50bbe01b44ca94a120f63eac97c80610966489c12786810d0e095c0cd921112ae09841358fa314b63e3418b83150aa61cca135c259018e4aa419285530a6609aa00bc07729424bc402c84d51ce2005c00d8be5004901de03b81ff01ca01dc1df84f713c61a1c072865d00ee05f412b825900c653241df906d15f225dca56417d877e1d2c258854480ef091c10280e500ee435c2588247049e1a1c12b84c903364074908863d0b7216dc0be897702fa0aac7d18a5b1f1a4da4a33417d8bbe4cdc32e8259190e031c84e40778d0e03941db805904ae093c908817d00c23b5c2db8077050f0a141a08ab080ef09640308ed70b6e197407283bd0e8a184c80e9227076e0a1c050851b00ee3e3452d82a304da36dc38a81291f62144423d8d6d1bde36f454d8b6f18150a1e12c89f300c2031c32e80e5077a0e1c1db94dd019a06c40db82bf04be0a1c23684f52236149c2ad8819067a0c4424d89f51f1a04a43418dcf27723492143c25913e603941de80610c4a3304136833d06223e3454d81731ada1f74696426195ce0ce20bec0e5076e01641279211077a197480e825700c2489c3a582b504c216dc0be80a106060e6414382c282fb53740da830b05de0d047cc831702f90bbe19e82a284c303941db8059049e484432e874b056a407403086470c2a53740da830b070e0ab412b922707120e8412c801d204209840638fc50622156c5a08399050e249c2a082ee85870c5c5f8426181ca01843238615070e0e248a684a709e9082e1558546833352e498840e584c203940309235033241ec1cf80630d1106660728061246a1a0400f81990d0a1a1c1058fed07aa095c9408ed7211e53740da912921e60c442ac420b81ca01849138259018e098400f81990d0a0b0c1058ed70b6e0e0417a420b81ca018413082c3244e007c0cc820b0b6e0c141c0c55d0ff6095c48e430580c20964063801f0d0a0bd64b685430aba0bd2105c0e500c209841618687246a09640638681003e0e840cc86850cda4a043238615121e53740da81b1036e07fc894834d06224574a0f953d04162c0c7b0895f1f0254d47cd426181ca0e1c342801f00c2066412c9227244a031c2ae8b7d04c2095c23c4261a44e0964950825705ea247418882610702182418242f5890e2a6c73a4261923a0c4467f838081cb066434282590d021a1c07290d704c20bd402c8063204252b42a342f581ca1a0484793df05ea0e4494742f581ca435c26842618b0a16e444f40e58332095c12c80e513c6134403182610b6e))) (q (q (ReplayFast.packedGroup 6 0x3c5c14282570681042e336821d026a3c8c02082130a3201de0ff810a80b3087479e81351e461254020801705b60da440b860d103e1e4409480770cba005c16d866d032a005c16d866d1c360164a5588751f563cea03bc21d0bc63cf409a8f23092a005c109851904b21a2c3b1876500ee0e94216892f013a460a09acf3d026a16ec8fe85e31e7a084c12c8bd51e6e100430181350b76012c10e801705b619b479c847f043e18e4460823310fe48f49578f311dd231bc3688f3b2966093c4ab84c6846713fc00b86eb1082480c1ef92671dee0244785864305360cda10fc88911162104306891f24b104d610e8213002e0b6c12c866d1e861c7409a8f2317aa3cdc3018401043e18e479c8a73111104d67a181290082218c09a421f8e3a180c20083310c723c8c445860d247a4abc2bb8f311dd21bcc2cc8f3a843b084c00b85e305b6423412c866d0742087410f8e1b26d20ecc1da8bd5009a3cec79b8e9f006a4384a32860307f23cf47a1871d0c72222442088b11e7212ac95f85891639087e10e83a1293108762f1825926e6422c79883a9091a3cea109c0171e8107be9908ff083d7091c79f419984ae01da01ec2470079042ea9a8ee8807b06641d081eb1e46013402381ff1dd200f412c9452807b005c79f82db03de171400b803d0cda17ac43f88871e821bac2e281db049e005c8579525074239742028f311e6e0d4c02d80930c064db400a84fd08b2042c2048f3883df3cfc1d086f5222e3d0a0f5c24f03320d849b980170742552c34587650ec642bc79f952503fe0ebc4258431051106660cc824f002e397485795250809066600b9009049e19b472e81851e7e54940ff8ee903b617144808f2306e23d0479b85a506aa024c30192af10fe1bac3e4936d0d1a13f412b81990d161d8c03b83bb078a468c79d41998dd20db403b4195a55e050a0c2c017215d05462e2814383fe3ba209fc045279504f624c85af074e407c895411b87d2212a07cc0170c89039636785f4814b029489b40d981b2366c3f387c0814b03a402280e50eae23e432980a51622429c31780f9165a344c9c0826d1a8e2f4c48486d909b205543398d4b023635243818539209e21f208dc0e50db240bc0c28ced089a081ca9284a50a4621442a887df23d2350207cc0e90c5e011407288f905ae0ca48868aca81cb23e407486531a9e2d3c0e38ed9226d02960228b110e8a1c043a388f9014a4e041368ae9057e0af489b81b703ce03a431780e51a9e2d3c0e3832926b503a603b934681cb1d3c31780e506521bc40d1935a81cb351c36c90650892350a052c8f90e0201dc05280e513fa0b5c68990a7226d03966a78dab18be050c68e40a5965a2d340a18b24808b011458881f101f2029407280e90e924f1a07ccb1103e2011413790fd230e09b44cf81fb01d20a7c08a8b4509ee412473d40e59622011432f80e503e2086c052919f01d206dc84b4045962203e407481f104de0934102805f008a4c7c4d4894b0e92467c98a821a81f32c440f8826f049a461c2c78663042603a4102807100be01149028fa5057626a43e68299053a4e243b5822506ea2a1c89b86f51a9e0c0c54a40a5962208b4072918703e2197c101802b04360a8c77286db0b6216d405240e9962207c4072824d01d203e41029341008e4ba40ad805d0e9209b48cf8f05043503e60f8822d0626197c2da8f0327ee1b6a074cb1103e243f48c38b1104de2d1427b904908e9039607293ca814b2c4415689df0d8a3e8401d80a51dea07ac3e8878f240e13dc10f40e5962207c41269315040a4aec0158db6814323e49e58b1103e20284052c30d11e902862af8b11230e133c03b91572106070c8bb4077848e005c12c8b11055a093c47c80a11a8203945418b2d038a01dca5880a51a8501de03b80e51a8e353c59684d904b22a0c0508d41049e23e44a293d281cb02846a0824f11f201dc12c93d101ca36fc9e984cf016e1c5a072c25927a2072c0508d411622093c47c8247002e0ab4a588b13014b195c0698247002e096433680b722461e6472f8839208608cc83381e700b617340f78207095221fc102920b11d648f44ea40a184b2028405293d101664e9c16b8aca814b028412c894081434f2c03b8247002e096458880a11a9e2a0c5968d4709b205540528dbf27a6371c6a1824f11f240240698d5117a60964541830f0ef6344c6a48ae90d91029603b8d47165a055412c8a83038a4f2c12380171622093ca58908d11f2350c5e980d30cae029490a87c10fd21e7c821924301e502965e9817102ee05d46a48d130aa209b4185952502a102869e58247002e096458893d10142093c3b194b111f22c4c804868b260a034c32b86590f321e841738e5f01f20c3482190eb03ce1d6c15e826d1a39028612c93d100ee36fc9e984cf0e2e093c47c4077848e005c12c8b11230e4f2c47c938100ee4f4406980a1296236fc10e84d71155028612c807727a22c448c388f913c6079c3e98017195636d42628b13213604f43f483d7104e1e844aa930527a602ac6c080a1016e3502050c551086501de58893cb2702461c47c89e303ce09645418b2d1a26071403b8d4321361fa43de8b4517a6135c05981750262065203bc017048e52c49e98b1127964e0468982591506353c6a88705063a276c5a240618b6e005c96894612109) (ReplayFast.packedGroup 6 0x17240d9807705ee22ec1508ac326062bea081c08529ae03fc74f8f411cba002432980ef1e7e3cdc202809325ba040c05d8107a6062cfa081c7930f2a1bac3c585a30f76419a07fc0851c3503861268e6501bb00247a0862f15ed02fe05f930d1cb902fe055836102fe2c5a046c02b0069022604281d302120374802942d287a0f3c1ea92f90b0a163c2ef9386810b01c40428c3100760234081824d04aa02fc0428b17215e0c34a9280e0810b01c401d808d01fe02140e980bf04064dcc0318089020e0e74839808525c2080c05f937304b20234081810b24b649743678435086210f416881d3096615a4488817d292a1c5418082fb0541042e0428203017e4dcc7918009021612aca12825505d1042e80a80c505d1041e0448203017e4dcc04685df0dc62592044c203017e4dcc042808d02060964987946105e5021604680852a02133c8234085811a040c05f820300e20224042825500764dcc4708b171ebe041c64f82d0817f042c04684fb017e042c04681ff223102fe0858255017e040c1b0808d04b22be4391897f009a09344b48653028e2c5c1868259011a080c79f8f3b0bd213a4a1d8b9125ca487a085c2550206011c04681d3049a042c8eb945101fe07fc0b289e315f2238466a928b0832053c82d9441201a0fc436a41658216023427b410b83a6040c12a8047011a33ac8dc8f630e821cfc46c810b1e2e0cf48f0816501fe416a0b2d34f215d053e02391d720b610fa0a3d1d728a2019c85740bf811a09540cc407d9dd218fc79f403b8076386c0468255014900ee70d8255011a4f2a004c255028e02fc12c8d0f0e46002401d80e900fa0de412690af2a4a078ca1689972392197c95e92f1211501f612c8103029e012c8a29199017a26843b08d0b132e1d24372865f09ee4f7c008403b80120d8412c87231a1e051c12680bf011a00ec0fc81f7033609a403e810501fa012c97e8165054e09b413881e482cb078407e8105053605940d9904d25d642120b2c7d7126501f6046800904b200ec1b0824d028e343c39181f7033609a4a6b820103c202fc0778e1b215e3cfca16952505b6246c8e492bd00fa0a6c5158f3080fb02fc01d81e104b209340048147215e54943918d0f011a50b48e492bd04023cfc70d836103ee066c13489eb1e864d3c37a950b170235ec6eb8d3b0376059466e817501b100ee046800906c209646878147040a00ac1e183c71eda3d0c134871b17021bdc79d40099e4609643918147017e0024074803b040207fc22f403b849a278c01d820508ee174c27b83a28077080c0819373215e54948de400984b21c8c156808d001208140158e1b07423c8c077803b1dd23d0c4d680551e7601f41de897c8013051c7a08259049a051c687872303ee066c04680091c35066e58b8787020a03f48f29363104a0a82004c259177a13140468201079e1c8c0fb81e11f123c8c1268d0f028e02fc18680091cba42bca16840b044654948e492bd08624be437c4009811a08041e781f703c20e84791828b020a03f40cd8e9f053e012456786330012497c04e89311455066e077816713863d920a3c031017e096439180e921aa377c0a3882f20564bc40e4908a828f096401880bf0e4603a468790d51bbe4da40a3937303fe0224042859524564bc41378c3c817f16140cd80bf006216e40a3c2590e4603a49b993692a02481205fc58704b2093405f82190052008400c82e7165e4b04942821705f2066c2c28d0f0e464e040a380e9073a4dcc1b085bb02fe404a0a3c08d1636051c27a8afd0b7650aa05fc58704b20934173819b0b1242bc082810301fa0814687872302c63e5c05f81eb24a216eca7a904924d63c8a05fc1f70b1a161405e80bf1ebe17220f5c2591e7e040c2de8f4306c2030c37a817f0e362e020cdc259049a16342c285b5040616c42fd8201033603a439181eb13c642bc08280fd03de4f6c1ce92b483df41340dc8f87057507ae1869525238610c4070419b8cbe0b9a0ccc0a5279504060818100832b00c48f54185803a010c3b6866483070bc42a44135926a0b32085c30d06220c8490989f680ef0bf4a85406787560aaa007c00f03d5010620e8f22807b007494c899a806f0a1401ac14910c500460cd8fc2801f005c2f1908d04b20104127803d1c3601dc0858f23001e0e8484583b51e7600d40088433006e2cbc16f839700ce1494482856b0aad00de020818480230104127801707d1003e03b810b02fe3a7c79180411cba00f470d80370426005c16d866d02ce2c8477481350bda3af4111887f110a3bdc3d6878f0f8601fc79b800f002200340598139050a237430187c90d1a547a09ac10b008200f470d8e5d00ee05fc74f81671e4609642e18f3103320edc79d86fd161d042e03b830d008200f470d824f1cba084c00b82db0cda0d84a3d83b310ca2d541118815102e3ba477b86eb0c1a48f42f685770f86095c798857d0dfa10c479b819900da3cec04983dd04c610dc37c40778082005c7b64041808201669868e9e8083016412c804107e63c8a020c10b043a19b4020818307f201da085c13502163c8a09ac05904b20fca085c25924a60d842f18e1b0cda087409494d7002e0b6c0b382591226009c798800d03320ddc1ea8f430d9e0a14a2581ef1e71016679e81351e46125402c8f39021e042c70d850124ae)) (q (ReplayFast.packedGroup 6 0x18a430083db0082210a298c0d30f49061675282911e350186298859e800b00140c2403d800a00f200ec01d00c1150e002933a86bf00141af4541800a253a29ac0050fe914ce00e86108a570014a644483800a120a292c0050e25049e00281268a4700149a0451f803a2632289c01d0a25047e00e811e8a3700145044519800a504a12dc00504b5130e00284c2829b00140a643e5803a0f9228bc0051b71144600293828a1b0014958450b800a2c2a284c0050a6914060028bde86e700141b94065800a01921adc00506b5017e002805e89d300145ed44e3800a31ca11fc005047d136600e8c6289a3001476844cf803a4212264c005234112ee00289fe894f00144f944a5803a1a3a1f9c00507e5126e00289e889270014648448d800a39fa243c005220911fe002917488f70014a564479800a52d223ac0052919117e00293ea889b00746fa4449800a50a20f9c00503e510f600293a6887700146e04241800a090221ac01d1e0510be00e899684870014121441b800a3dea20cc00517ad102e00e8c3c881300149904405800a3ae21ffc00511590fee00284ba87d300146cc43e7800a4a621e9c01d20e10f4600e88bc8797001447743af803a1c2a1d5c01d29a10ea60029486874f0014556439f800a29821cec01d13050e660029342872f00145034391800a4c521c6c005116d0e26002905287030014587437f803a25d21bbc01d0c91031e00280c681db0014076425d800a09720ebc00503ad0dd60028a1286e3001450c4345800a28f219cc00514a90cc60028a5c862f00145274315800a2942189c00514ad0c460028a04811f00140474033803a00ca182c00514f90c060028a5e85f7001453f42f7800a2a0217ac00514f50bce0028a7685d300742d042e7800a287a170c00514750b7e0028a3885bb001452542d1800a2912162c00514cd0afe0028a9e853b0014508428f800a2872144c005156d09c60028a8e84df0014541426d800a2a5a135c00514c509a60028a9084c700145464259800a28fa12bc005152509560028a9c849f0014516424d800a2aaa11ac00514d108ce0028aa884630014551421f800a29e210ec005154108660028ab48427001453241f7800a29620f7c00514dd07ae0028a6c83cb001454a41e3800a2a920f0c0051485074e0028a02839f001452441c9800a28820e0c005142d06ee0028a1a8337001453a4195800a2afa0c7c005146505960028a24829f00145004147800a288a08dc0051469042e0028a288213001455d4107800a29c2082c0051579040e0028a4681ff001450540fd800a2a22077c005146d03a60028ab881c3001450a401d800a007206ec6b70cf9035e83d94a1071a4be205ec43b074902ee6e9898516bd0256317807a80b70abc02d8e92811336bc33f8b50810b0714596407b801e01de0748b4d00f601dc6d6407b97d236ac0b18da5169a04c416a82cf195e33dc0ec8d1b02ea0c6c83740779b56058c5f48333037a1d3c35b8131127e24ec6d088fb1b0900d62a59390806300ac102400b936a0aaa004c2c5166633a41638c9a800b0024018807b006a021403b824d000a3c8c0778e1b001634841029369263a015c58b8f31298e5172005c0bd001301dc126800511a200140428077068a01ec01a8129049a09545a08e5d1e4600240778e1b162e42bc18682072a4a073c1d0932b10ca4c7479b8f411dd2205440f800b00ae180c10086eb0f2e02ec79883df24223cfc1ee80890ce210dc36683e680f701dc126800502360964a4d403580f600d203bc03501fe059c74f80fd020a3e5a01dce2919c60a3c7d34035800a3c8c12c80351a4201dc01d83f9138619147a04077810a00d40029368807703bc7b2803a806b178c0028009010a0964100824d04aa0254a16803513021f8478b833d1352035c05e80dd254a01da06ec00906fe0fd459c40bd84b202f206bc08504b206ec5ec9005017a01de8578d5f1cb6094201ac255049a00ac2f18009006a01da04ac02b006e025412a824d0bc6002403b80bf8056383204ac30d04b2025405ec0311bbd02562f18f41049a0024317809515ee002432990b315b9025612a8b3e800b02fc0028e9e80ef2bec56f895b113a20449818ac2800b01dc01580d71e763d0c37b8491017e218c0428e1b29ae025403b85e3001203bc12a82011dd249343d3878d1e16223c3b887f90af602f400282e105ba0cac356812503820ab478b827f07ea23941e3900081af01dc2da80bf04b20f0c06f92bf1bbe095463b40bd9f7e48e479c4095817e01ea03bc0bf00ee01ee04293b680ef093405f825900ee01ec72e8095215e455479e80bd1581025612c807b1cba01dc042820503ce095405f8009215e189484e830d22aa3cf404a8ac9017b063c74f40958ca61d7c7ba921e80f7093404a92fd00f502560ca80dc80f70654042820503ce02fc0048653017a201c72f909b046208d406b808529ae00240778e1b00f61e243758f410c62025479b40bd8012194c0ca804b00ee09540428205017a397c44880e0817b0024329810501fa079c84d823503461e1c3ea830d218a2cc4591902b27de50847a091ab0c6202f412840e180124b7456e8255020e002203bc085040a079c12a824d017e00241038e650f86038432982310fd2397c41e88071122040c02580fd020a026c96091e50b1e) (ReplayFast.packedGroup 6 0xe7c4bf84e9227e1c82114cc0108a2307a0c0c017230a464c0c0864083473f7438d8380830318549b7416b898e13d479d414d81663972090c12114b610ec00b87530ac6415c43487b70fbe053400b8625016642f485882291af634ec10383352365053600b81090247070c0ca4121850a03b60048093002e00eca0084c281271b3c049405f802e01dca4f94610c4a096402f865303ce19e437891cd1136068c12b882701cd024e04980171bbe03b443193310f7214649b440ed802e377c0b5409381f200ec00b862500ee024c6588ba101da070c9708cac8127024c12582868127024c00b8077293e0024262862504ba409c12c86530cf2226c413812102462f8c7f241238d721502090cda913662fb2049c01700ee527c07c83f91bbe00ec21b84250856107c7918e5d087a4e8c01f86251fd23f442f386ef01260d9c40a86eb07ba181c30540ed8936296a03ecb7125f10176791945b284a0b0a01dc07d0b62017401d92b302d5017603e803b2566218c2c49325023216c4651803b00ba4acc4318119002e081424982b503e20d242ec812280fb00ec02e92b3002e4f0c8c2933502420d241a380ed00fa218a076c01700ba00ec8c2812106920d1c99a93c301da01f68e0932500fa06e4125814c81db005c02e803b256604841a4897b01f24f0c004827b084a3c8c23780ed14b60d5ca1284f707423d0c74f8f390596386a076c01700ba4a9c8c9803b230a00249e18121069225ec2378347096246d4a4e827f03023f2c01180ec88df0494244427b802e017401d8121069225ec3208615001209ec256847084f700ec00b92b30242409c355855282430d0402ec05d002e15d409085b91e4616c400b918528c20174149803b04f61ff4992827f284a008c1cd9373195109ee09085b90b62017414992f126e609ec814946717e1048600b805d254e0c5409091eb21390c5600b85748243005c8c2803b23264a9c090805d05264bc46ef9373062a329c13d8077213a0354814949f01560c848758c9480bb4acc01dc14900ba0744264846f0b0a16c402e81d11e461ca425d942f01f239741fc84790c3a00ea237c46f001201740e884c90ad212ec00b942f1bbe25ec72e84f708f212c49b944c988de409c02e8af927964bc49b9883f0ba2175415e40ed849603b225dc6cf266111be394805d08de010418c446f802e01740e8933104f6377c9b9427b8012131400b862500ee0c546568f9d194d017602e872904024cc40b5d35714b5017639483a1001201741e481459e163d0c77489391e7d017602e80091e4608141de8f0b1e86386c774816b1e610176396800980121ca402e8145074209ec100800685031d5c33a427b8406017213bc72900124cc20a2c05d14d600240a281d10402010439483a3000f4cc47858f3b1e86386c0038ee8828b017406dc01f07f9017639480db0013005c02e8009230a09fa02fc041107e0812004c05d0012008c00b805f28c207f202fc24b15f1006e1fc80f88013017c00d84d500ba1ff408c805f08360814015844b0502002202fd2b300ba2be402e80170aea04643fe8347023a157c00b801f0bc6092c28894e7191a131c474839725262fec46f8ea280bb005c02e805f049609ec0a2801b005209dc0928119134e1b3c3a08575068e12ec261855f040611161dc82818e36391a13dc017056a07fc7f692b312f6082e1a48574828b017410585b70b623fb404581450abd082e039805d003e017c00b828100fa4acc2ba933505821d0432086152786464c4f185fd22621564222407d802e4a9ca3081b3056e3f7c1a4897a80e7005c8c2405f80ba1ca400b83410ae9017607c805d2566405402f8073202a01f46558d01181a1e0c8ad827908dd01f62368529198101ce80a856f00bf154421281491b02112c660405da566005c8c2805d002e518441f854680bb010400b8ddf040a0d040f380171bbe4cd40208625068e0d24125827b03f20acc15a81b92a92033417485b91c5a01dca4f86f104b101060208017230a40d40ff841b09f6010400b918500ba446413f405d840613ec06d8041802e080c27d804124b63f72020cba3002e5184101820b09f6010402f8299009a0d840ff82bb00e6092c02e8a991621017602e919a80e701341b0801704ba0cd4264937300bb018c23f4041802e080c27d807101f2017403e85230082149c212841f018a1f2c0b18de7046601cc0b94523802e0fb4944940f04b901f600b9461040607fc080853513c63974023920526e610f202ec01728c2080c27d80f9261e15ac02e8cab1dfd0176101855d00ba148c0ff807c8ad70104212937328d9157600b820307da4a242ae81ff0c8216e403e455f90c63fca2aec25d03fe0f62105cba30a9e080c27d820a88f7151c72e8fdd08f610f403193728ab717a4a23407d81f20fe49b98f2328b64d5c03e425998c2317412c90f71719156607c841f2699154e6648163174e330c87b83388a9f48cc23f4549802e124a299c7cb04b9130e2618533260d151645981a711cd13f600b8641278639da1e9c38f07a6248c01940dd8e9e03721edc1bb050a0524367838b04650ec60a483cb0d7d0d5e101935680831aac4318e9f1e7a3d0c79c8f3f0b4e4b141ab8693021e228445388a307621eb440e860d09fa13fc3d58f371cba48347a081ff1dd2076c2e285eb0f92)))) (q (q (q (ReplayFast.packedGroup 6 0x3c69b43e5801e31ea1ecc00f172d0f4e0078bfe87a3003c5dd43cd801e2dda1e0c00f18750e6e0078dfe871f003c59d437f801e303a1bcc00f18410dde0078c1e86bb003c691435b801e2e0a1a5c00f1c010cb60078d3c8657003c6414317801e3812183c00f18250bce2b8915f0add0b0e569819483db003c1478b83170a2dfc0f68af685730dfc15d4295852a3d6a143ce13076a3982121c24320060ae49f0427f9df605a4110427d968e362213cc1c517da347c059910302ea318489d815502a636748c38cfa84bb029404941a3894e13a41cf872313321c8206dc0f9084a16e4a6d8279000e409c0498db709d1005e003801706c2007c13c804d01b6068a00bc00701b6057c04980f9000e005c13f841f0ae206c413e849d014a38b412e81ff207e018c23f843e84fb057c04981d104f90926a5093e7049109fe0af809303a2005c0528533153109f654c80a484f347fc72e41f180560c541fe41a1802e001c0af825d01b6523a0b7c4991565021e3a786d9144e021c0d08725109e19bc37f415781a61552053cc9b014e10dc01d800f1942329431786cf272a3faa053c00f19420c5c52d80a7192a17a40ab8afb15f2071403c84ed230e32740aa827921c607c43d988b502de25c42428c9a83e3003c0f88ca084f3003c650885503e3225c94f8ca482af296c0078ca1062e309c43b8afa814f003c64c8af904ba01ae33480eb03e2467c3e594e3075201ac053815722ba09e42fd948e84f30ba413c843484f7003c12e4277816e0fe40638e5c80bb017472b4259a5d64c4a123c5af0d8d090600b84c281af09fc020408583960212036c06d01ad017e2c3805e8453005c8aa420b802e4a9a0f1c0172785075e031852a83a3005ca30416b850a09da0afd015000d007e2dc800728a2007c1bc415d9c0e001a0acc32b0e5504d62678340824f4b2c9bd4121802e144a08fc2470a1102d618d80b4822f0cac5b740ed881e0a72071c4e70659027e88782f2810f1d3c227405f8b2e0f9202ec37b093204aa020c01f000f005c0208ddf008200ac003816b094203e41fc83a1077a0f0c1e482011e46386c7a18ee91e6216bc3f787f280830104003816b1746005c2ba830d098a03e4312805d0a4e107c2158557024e39749ab83e907fe0484114405d97460172020c0f917460104212805d9e7a4d5c45f4041800e2e8c02084c502d603e400b862500ba38ac1be84ab00ee058c90c805f180e093c740886f02e62ff4867855704fa43ba02fc0170082001c5d1805d02d638ac255807702c6017c12681c303c501de7918fa71f2a120471a405f9e46001c0b5804100ba38ac2558ba3002e518431280b3037e397460b83e7261a0e6ca1287cb02c64864892817280bb2f8c00b8077000e131407c862500ba107c2158e5d00be1584329865104b21f2c6c68263015a2f8202fcbe70166095a02ecbe31e79001e00b816b000e06dc02e946100be190423b8615035e06cc07c8087084a074473883d109fa360431a84d90d560a1a043c01700ba05ac00394610082057c0ae820503fa092c02f805d0082001c0db80170c4a38b427e8be3121212341ad84e280bf01740b58007002e5184020815f02ba16e42d882051c5a3854588405d82d6001c076828501f20e8402f8429261a021c2db85b1096e0172043c0f900be10a40b58007177a4c3400b918502be05640db80ed254e4f0c124825d24b63a4202fc01728c205ac003815f02ba05640db81af036603e402f837706de021c9e1919322ba027c12e81fd006215d41a484b90799027e07c816b000e017c1bb836f002e06dc0ac8087254e19045de83d8810f45747f6405f802e46140b5800702be05640d980ed00324aec02f85b90b6e16c42ba84b71d22021c2ac813480bf06dc0d98017254e33cc320400780be05ac04f801701c6001c25a94c1023d001e02f80e3002e496c2ba81d7022e03b414c83a1177a001a0ebc3610101045e0b584bf0e8a017c07192bb261a027c1c380f90776457408b896081c7017c0b5809f070e005c8c280ed01c61e0c25f925b0e8a075c1dd83c112a2112c2ac85210585075e0eb805f02d6038c3c1809f071e416412581fd040a075c02f801701c6496c222809e83af05ac071805f002e1e0c04f838704f5038e04f801700be05ac25a80e3023f3fb44bd8769002e2e8c10540e382d603b4071801703fe496c4f183ec81c7027c02f83bb02d612d41c78387002e461407c825d03ae07fc045811f0482038c4a5850b07a61194a3f409f802e017c0b580ed097a45b4260925b0e92027c0ff857529820fb41f8825d067a51a48ae409f80be005c0b580ed01f23fb43208615079a10941b784c10e92005c92d916d097a46142ba925f12a20fb41f8941080bf05ac02f809f09821d043a4906d00820d7202fc16b00be16dc183405f94d60104076846f069616e4716805f2422092c022405f82d6461c26d805e8697177ca50806d01da05ac00b92a7278611c412e81fd135628bc1a58349055623cc83b4471802e19049e1804114d605ac07c94270496554c3b4897b096a14a4143446f94d601041024287802e058ca69828687bb3c8c79e8fc1059909ee13d8722876f0cd41a4834723d90d7600b8fdd00221502165c8e312150b0e0b1828784fa0d746058def046643dc6f3427f802e0edc5ce427b8c4a) (ReplayFast.packedGroup 6 0x6e0038625061a006c0af8349068e409c293942f045201cc07c81d11cba3c8c20f8551007e2e8c01d83fd01260a1419a8e6f00c64cdc1db8023095612c41c9874b088200e40dc9557011e4da2031d37300f603c404f8751238e230c44b86790c961944221826304fa2f8201dc01b02be001c07c8ba3204e08a479183510aa2107ca178e5d03a201cc1a383a102ba11a403f803b0046018c100885f0c023cdc798923f1e723d0c77483650b9a1a4c2d781db2071018e003801b204e03e42a8807f00760a14039806280474be403e80210046503203fc01b00e6001c07c90270aa205742348ba304523c8ca178e5d00fe0a140a494250a1a0b54a86407f800e006c81380f902be09041de80730aa2018e0ae846907422e8c1148f23285e397401f8039a6ae48fc7a1857f1e7d006e13d80391746006c3e5806b01ae03e420f83dc8037006c01c804102ba0c34312806306c247fc2dc8229078a05fc72e8073030211a435580c9083202cc1fd40638036001c01c815d07423c8c82580f90122018c2a8807308d248fc9ab807e812300bc102406380760a147918e5d007e05149ab8f431e7e0a640b7857e803700e4020827b045a037c1e1820304020ef4791801b1c363d0c7748de11e6100e61fe8ba3007209ec0e8806303fe007c9bb930f00ef4dcc12e40638126018c01c827b01b602949b98ee5095601dc67740639746005a00ec1ad003900e6310801704f60ff4a4783910ed60bc431084f70a9e3c945e8402f820200e41df8f31005e037c0098d211e460e8403181ff1dd2016c1fc80f9299a49d202dc0df1e7e170c8568367102a179425487f300b6264c2508f0b055a0b2416787851d3e512c79c8125247500e679d809104063a7c79f86fd007102460808041005e1b74969878680c74c34a2d403982520244791945b0bc6123c9388c551036205c42d860d00c600e48ef8f3080c713c4003403980c6030c79e80911e46123c2f192711de249d401c40c381223c8c24785e324e213140618f41080e00e2061c0411db5024601791ff002630d47a082db1e763cf4245809123c23cf479b8f3b07763cc42f7887f01864e6479c40c38802116a048d4ed005f024479192fd261a080c79f8f4301223c8c09c8f3b0de63a7c24891ff1e82169c79b810107763cc42f7887f1106210444792011e160fcc79e871d116215ec79c8285005d02461018f3f06c202441d092ed00c63b6a048d30d1d3e3d0c24c82031e7e0d5ca2d88630afd00e60a88e4a802704e48eb8013261a535a009c161027251941d0804b18de475c2dd80c3083a3a7c79b8e1b1e620d5402b80130da21a5c785810d02ce02443b74013827200ac79f80c30b82107479b8603009631bc79891d71c36109c79e8e9f28ca0e841fc8f170322059c14887bb00721e24009810d021e1bac1ef8f0b292e3ce20b0c13928ca012c63791d70b760d84061842723fe05fc3c3811f0136409c28f41399e864c3406184271e7a3a7c061841d07f2170479b860302723ce445884ff108a20ac1ef80918122117a09cc0c30b821074213804b23fe04e418682970f0e2fd404d82a9054a00f46c041398186170438e8497083a109c26280ab0272409c1258474827309340b1827b1ade1f2ca318dd4823f09ec08f8161005600c41e7948f03ea012c2dd8399026a1e1a01cc03902721ea49104161a61a06c41e1816107dd06c67918e9f1c363cc409e8f42823f001c8ff815d01f2108c1e7842b01be16c44f8820b00764c34153846d0e660804003902710be047c0d881b70ae61d0416082cc84e7058c6ea8de9069e09320d5d539103e06ac7b2426d831e18bc07741ab816609ca00bc041002d062e56e862f08510626147862f06e1025604a80f0825f2db4317816281774cf4189407f8a1a14940b180bb181635b4193946280a3219440f8791025e062c0c48f6500a201fa078cb51096a36a4078913720520cd465882d51b5d03c613681c500f6347c5f682791aa24fc426b90c91016203c40387b11cbe365c0d581311b3a055426680f1288509e625a8da920520cfc1258c61096a36a413680d300f640a419a82788a3708b413d41ab84da01ec4f1918703ce522463040f18f7a05d407881aa896b36bc35a826d00f63a0463080a1849602820d1c4d91d9e1afc1f684b5062d003e00781a28a33003c2a9406b801e01aa289c00f0a85058e00781628a23003c28d425b801e096a284c00f172113f60078cb689c7003c687446b801e11aa26cc00f1849039e00780e689ab003c2ff4373801e0dca11fc00f047d13460078636899f003c26844c9801e32d2249c00f092511d600784748893003c22441f3801e07ca263c00f2a41130e0078efc8833003c20c44c1801e1d4a25ec00f1c9912ee00787228753003c1d444b9801e390a122c00f048912de00785ce896b003c71944ad801e337a24ec00f191d126e007876886e3003c1b8448d801e2eba182c00f060912260078bcc890b003c69d4481801e34ca23fc00f185d11e60078af288ef003c6eb4471801e2e02237c00f1831113e0078b7a8897003c6984219801e08620fbc00f03ed063e007818e888b003c584443f801e35ea21bc00f19a510d60078d748853003c56c4425801e3202084c00f0211041e0078106820b003c0824103801e040a207c00f18910fb60078cda87d3)) (q (ReplayFast.packedGroup 6 0x1ac147837101fe01cc070814f02b2436a035c28f03120dc43a8814f066601cc070853922f6230c44b806a80e701cc03e8551204e0dc4039807d25c20a74328814f051e0ccc0c480ff094e487a03ec28f029e094403f807d037600541e5938a80ff0a3c0a782510a9a062405c837506660dc407f827b094e186c4f38117101e202414e8837114a1f2c8db83d70932105203ec28f029e09442a680c7031203e405c83331cf20cd4125851080e7053c0e0837103860a3a035c8350496074a00ac09f0022005403580a7202a409c2628a5b011e01fc0a4807300fa1adc5d980bb026203c476694c309a21544048407d80e605243678feb1d9e18bc03e407f813e005403580a714b601fc22240bb811e06fc03580a714b6092c61980b328e21e8c891409f80d6029c52d808f02c633245d38757037e1dda01ac03502c501ae04f834301762be4035827a817702ec06080c316010306060808f01ae18bc34c40d794b60d0c26140c1865202ee0618b0c813f296c04f82d71619027e04f808f228617a457640b18d6e058a04fc08f00f6111403c83ed09aa030423f408f811e0cc419c854b0391023e52d808f016207dc198824b05be194c31792dd1126027c0e440b1811e0c348148014813f22941338338811f07dc19880a70c5e0ca405881c7011d005604f80150176029c06b83ed20be058a06bc015088902ee00a80bb088903260e69149266502ee52d809f049600540fb847f01a60734999886d0f3e03dc05580bb0143001c7b64093803607fc4b7401581920cc400a809327ad005604f80c90662073400a80a11d0211446198cbf0a76433c0c940a18192035a00ac015013e03940e6875d203644b452d80db014230a200ac09f01ca406c44a86510c961ce439d81cd0eba44b400a80c9021e1d746198cbf1976433c041919b01d63344665837d088e453c1eb81a50a0d043e04f80e5112a19440e6875d203644b40648c33197e020c26940e581920cc200ac0c9013e005419840db89ce156a00ac75d039a406c44a9445016e4044435886710d221cc896873b0e721944327864d11ce1ffc42e87df1066069c0d480cf01a2000c209841706aa0ecc2d4810f01ca14141f089a51062118406d87c504ca1c1c00a869a81cb0d5407283e1134a1bac23088150f8a115c1b4410f83ba089a072c459102a0da422a84530ef100562d483b306aa039406d822703ba0b9400a810f07c220b4375888f102a091c3b98112821f141422c88a1048d039641888a907c2091c28240db8fb6083411340c98c5e027c0e180bb000e3e3c19480a70392001c04f80bb0c5e3e3c3ae81cd0d9e128c7f5901b225a092c9c94093813e024c5d980c90a7a1462064cbb30eba073480d90c7225a03241904093813e02cc87b80db19a2259c29780a725be024a06dc0e5013e43dc059875d07c6036c64990cb0a4e1514191851881b7027c87b831b01b642f2072c09f21ee02cc3ae8cbf01aa239c06dc53f199102ee04f830d0176036c0e18331067e42f4293853b0a5e334486690cb197e0f5c1ca40db8176036c04f4073829201ca06dc1f7015a0fb205dc48d1766036c05d830d013e18bc8d881c9218e149c5d5833f219a14ea06dc09f039a072205dc1c9013e073405d848d174a194406d85271da62eca06dc09f091a2ecc19f862f06b2432a06bc09f161a13ac52d40bb813e073405d40c984962e1a05dc30d091a2eac6cf8bb2813f4ed421b8cd70c5e1d441898bad017606fc892809e81870b5c52d40bd90b2226a04fc24b1859026e1a1827a812301fc0488cd1175604c435f4091838a02445d98ccb02ee1b640aa8a2710ae14c4049c24b1865024635f93950262021c5d4407f80fe2c32047c1cb062101fe0a486bf00fe04c41e581bf04962d6c0598b470c5a0cec58280bd25c22c0203fc1490d7e0f2c9ca8757158613940e2824b16b6194c0698877121a039405e901509e6409c5d48551010e2eaa03ec131176501ce26c86bf07d9018e04a8f4080b70e44018404d9b02512415340499252262ca0e403f80363f7401f8e9f0bae3d0a01fc01b1e7500be086836280470ddc05981088037006c1fc83bf078a0f241d080231e4600bc7988c751a42170c856935700b6050a01dc007083e409a011c3c91e7d007e9848e5b1ca5006e07c83c51e4600bc72e803f077e0f241d0828b03fe006c1b388170c1a3cfc7988ee900b64adc8ef401b878a0efc1fc801b018e42ba00dc3f9232a212c04d87d88023006c0088ba306290046008942f0036007c2db803a803f008c00b40118022008c0048007003640a42b8856f035a06bc3a0873f003e0124184804d0a9226f2024c01b00460024003856f0e821cfc3a1801f05460aac02480110c2e068442f847a809b0aac151922d23ee131c23984bf1fba48cc2a78d051b29012608c800720520e241f3804904f601cc26788b8803f008c003856f0e7e15c40d6801b205216dc1058309162900460118009000e006c1b091ff211e007c026871b055600ac8f182f3031a0c640088aca8047006c01191ff0b7200ee105909c8047001c00d90290126008c0f88039a6e60292011c093003629ac011800720520292011c007003640a401185b9211e082c13d81d103c61f2c124402383a2024c011930f0631008e0e88073000e006c814827b0f960eac15581d726d1) (ReplayFast.packedGroup 6 0x740f280f1012a01ec5f5843d00fe06fc5a3833b1b0e368c9708d8a8077004408090ae804b0004102401d9b2a369c0f281cd137226dc03d809501e214f4a228ed308ba193c32685a70d663c4a00bcc85184634fc885819480131d5c35b88af236d000600880010d6200740128051001900060008017001242bc5d18001001239a200bc017001208dc012827b205200f400a86cf0fd5000600080510076013a028c017046e09ec814803d0291013e004812b25a6394a01dcba31e8500067a180010076009600b8237004a40a413d403b80122e8c1c28e52804b00f41788619066d000645d8065002a00f4012800d03fe00ac5d180090002212c01d403d846e09ec19a861880773cac004837b21f2094c71c81ab1cad00960328015004a00ec13d83350c32132a01dc03b002e0094004800d03fe3ff40158001046e0dec71c803d0f9601b201ec00904a6275444083ad06a6015c3dd878d1e161dc40ef810d24ee02bc3b7403b804a00ec13d8237099500ee80a8017807a00ec11b827b0c320cd41788015002e428c19288ba802f005c01e803b046e09ec30c82f103d20cd400a83490002111c83f8bb104c100f600480a0802f001c0048f6d002e00ee003801d801242ba00bc237273a0be4597827b04b609141a48243271d0026063801d049600ec0278017003a001401e8349068e0144204929b001202ec015806912ae38ac031406989ea002201dc04f003a00f400b8349068e0144000803b0812002405d930d0aa251247918e9f1c363d040b3926b025d0146003914b01f1007600880c7009e005c13d823d003a08dc0ff823f007a00ac055800100a20cf467688fd04f60c34034807b04f61f2c04a80f100ee09a448a826e80ef01ec042833b04f901a603d8bd30216518c3e58be080a3013c028833c80c30e7c39084bb06760122028c27b046e013c00b801d19da07fc004803d005600042168fbd09e6155a00ec29b06810026004803d002e00ac4f04009802e013c028800701f210ac0af8009003a15c2028c0170d9e07fc00b802b00a2112411f803d000223f40524051809e07fc00b829b007a00ac80a824b28ba0f9c715809500a229347a640518a06005a027c051000a4b3400b8051261a019435181ff005600f481480071e5600141a186c5044201841fc8fa1009e059c432881f0df61b3c142840905b20a0a032c2a1051a0052030c05103fe40a4003930d044203847d04051802e2e8c028404f9f421b141d98f9f269100f68ff803d009e014613d82370f0d013e01e930d0026005c61a91ff000a092c8f2880d04fe171c110848b2a1900f600b8013005600f480a804f03fe014433d87d3019501462dd801324223b52027c24b007b005c13d81f5046e012c1cc85bb0269005e00b930d0171005e986800d002e09ec11b81f5047e08040008341067a25dc13a803d285e0fcc027403d801a005c1a0833d04ea25dc000849300a2004c01e405184f608dc0fa8201047e0004008804f8c4616f4174403d88120034166893508fa012c02693970079005e100800104964c340028349068e003400b81b5036e019404b804f00a21984063845f007650bc2de842f067d0146986800d04960d241a38017036a013c15a874b0e0207e40328201012e033412f8005061a00040f380c70812117c46a805100c2001c2de83af0aae00ea030d2e102c605cca6787e510020bb46978d27043e2d1c5e2405180a24b84026840280a3001c2de83af009a4f92027c00500d21024a8b4017a61a00341a38349000a092c00b81b9056601a47a24017a61a00341a3811d069200141258201015606cc04c83e708be061c0638051002e50bc2a8850f27c216f44e2833f056a10bc3a586610c96100c0274051818e026422f80010075013e0b1950d04e605cc241862f214e50e4694403b885a409c00340178a2a0e62006c2a726f60052000c0db00ee00040038423083e423c6228121204e005c05c823f03e607fc02783f1081601b41e7803a800307fc06d809d083a3c8c06d809d0842000400684951e79003603b8e9e800301dc74f80db013a10741008f2b07f201dc030842101564da41b5881f0f5e386c79e8167004e00340008051027502763e190ae80ef1f0c00890af013a0e3201dc03b211e311403b40e182ce01f206dc0c70f8603e48574063879e018a03ec07d04a1035e3299103297e234a062c62f0a2502ee00d8100800b001419a93230176001419a80c390c60052048c09109e90306063801526f60a5438d812f0a12031424f8fdd28e6107446440bb800a0cd43674005a61a02e41259029000e00142c9878681733e8c053c2ab0029027e5cd8c1d1d020de2002d02904960f9c0158005013e4b04053820517621d043e78178813f0f9c002802b018e027c8c58309035a06cc102834d080a1d0405c80152426140a05cc18515aa0b54296409f87ce027c3a0824b0056001492280a787ce4b04102858f1762484c0fe409f87ce0d3400281ad07ee0c22047c07302c60d6c04784290666027c1e6870302ee524c3de8471118a1b4a04fc09f06b610a419980730166023c03e82510aa2216440788c7204e0e3a04fc35b085201cc056844e81230f8c1c3805f25ee537c221846308ca0e74252915d2141023e1ad81630a9610a203fc7510a9a0ccc348889b118a430a03ec27700e7))) (q (q (ReplayFast.packedGroup 6 0x44037808307b2132c064403b898a0e842798003003a008c2418001003600ec08d824b05ce254c34180331fae0b3c0a34033870e4bdc02f87750dc60f3c1b6836f05d211342338032807713141d084f30006007401180831d020e1c25083a1007600440008f6726f23f1a01dc62f013d008e24184a10496008c7d4826d1d022e640008e81059e278c5c4402387b20ddc1e9818f270a219c72f88392136419c16785f0803b092c025400389e6131400e807d00e6023ca86800300462d840488b75168e2dfa011c08f00e602cc21d833b16fd000e03980b3011e3a043ae853f059615147e780d1019e000c09683a1049623fc481876e803b0074262824b0076018409880230386321474081948047092c030853f0046130418b9063066637e201dc4c509e610ec00e824b0002278c02e80590eb201dc098853f1132219c4348e5f0f6e0b3c01d8047020d00ee29f800113c6092c01d804705c100ee2628e810002278c279843b12a6084c0028085058a114401d912e810b00044f184f3012207ac5b38333033501de00089e302c605cc74082cf04690176279843b0942131418d817500ba1d649ea8ce102c605cc08883a51d0208d4118815301b2024412a405d80c204c429f805c80c3058c0b98e81046501760ba831b24361ed43db87ff10d2158c398875d2222109202cc05d0262016462584851d020bea02ec16302e63a0410f40598eb214fc1678301008f02cc2a2401d89e600746f3800113c60b3c681401d805200044f184f3078600ac02c80a10022092c1a48347003a052495d8335008d0076008800d003a017202cc13100b1012e5608045885201cc7408ad680730004a3c402980360092010cbb5073e12ec02490f712fd007e25384e900c100660fd82b921fa199a007c00f1e7600640008205008a49c400b86fd0dee47847ac40198072003c00b80110056006409586f728b1006600c92e30406003c99f80448033007c32f802b098e080c007804500020034178821b00320084014828313c652046824039803e00e432f802b00964c3496b82f10019012e01c800100ee012c25b850a80ef00e407d8203001e01141d183e7250d00e6080800f008a38b402281010a2e01da00fc00f002e007c01c810100cb00442068e6080730114007801f007238b202bc62f009100e6022800f003e00e4a328011150e00441434039803e003c7ee8016803f003c00b80110056007c73086f70449007e00b800f003e00ac1c480b8803f00ac0088d631e85003e00f8039001e02fc032400f8072007c000930d017600c402b865f0d8600041258039003e02ec018930d00ae0c3407d8db7001d015e00f80bb004900e600f8039000204041024039811a005200fc06b0072005400f802b002e197c263824b00ae4cc411d800105e221ec10d4057802a004411286bb198100e60088f6d00d6005c00f824b098a0114008808509de015c8cd91a529fe20ec72d803880af092c00f82030cbe015c2748e5c810b007c32f802b098e080c022800d269e086c00c80290506015ca4092b4803f007c0354065803e00443c34045849604fa01cd35d12fe12ec1cf91af0bd23c64024401f804a00e4022801f1c9e092c042401f808a106c01c806505fe092c0428043297a007c12c4085802e00440008a87033217a425d899f09c5007e11c80450072019417e80b90d46106c1c8823b003e02148cd929d0a3a4fd427d856d2835021627d919b0e4d007e8eb839100221e0400f84fa808b00e41c880010436165c022806508362f7414140458022393c7b6403984960d041258391047200040228741010a028c10d82f10836126c15e856d12323ffc0dc8487096600e2042c21106790116125839122fe08ec00b817d1e7e011437a937323ae3d0a036c0e90c5e0862033c3350029011e20890ae8077088c72e401d80ce060a00bc017003a00ec023806d00f203f4194819480db2cf41948b84808f0044023801d00760dcc0368f8e807700ec70d4047808e021400b830d007600740088e3d012e0264084843f06060c5a04cc62f1afe43c40ca409788ee18bc6ec4085802e00741868373008e021407e8073057e071c328806d243d021603c8b3d21e22d8a023c01704f6011c8cd407780223cfc70d90af07660ed479180131e7501b6317850900f20652023c01704f600ec00082050cbe015c2f1801d073e011c03c8e1a80af00044f18ee51d420084941815a808f0e7c25d830d167a072c28483f48077011c01d80570202005c13d8001067a39748cd82f1289e13a2023c0170076015c1c8830d04060074000833d05e2003ca2782b9008e4dca035c011215d003e007839f01aa1c8202bc10100ad01a60008bdc80af00447b640178496007400b805700d20a24091811a80d3007400b805700d2194c069940b0eba073489688bf0ac901a602b8c7d17321d74059910715e9015e1cd8109084a034c260804f92b2023a00bc017009e10940118377021206fc0699029061a448c3cc879b016a1edc24284af002a058c2a5819e809f007400b862f009e01a457a8b9900ae06f403f80b318ce0cec9708c6c80d3194c41a80d31136458c3d08d8315b5013e00e8017039e01ac02784af07b60052031c4af0029015e0e78b99168e31e200bc3170586005c028c0051cb9013e853815705f500f6a87866a803b) (ReplayFast.packedGroup 6 0xbc15c820f067900be02b84ba804f3d347858f2d005e3aa2010c02500360d8479d8f3f01023a7c7a086fd02d2142200fc7570ca64c62002c001004208140a680050042011c01580070742008c0058027261a008c38d801f006b092c016401fa026007a013cfad018e0fe400080b90712277c7d08efb0d8a01540b68026800b02cc72e8021008e008c0008007000a09ec1d4866926ee01ac28b83d500564d3c0604005808e00840118005261a00e438d802c804302cc72e8035009a00840388005008601bc0298d3880df02cc07a87a1113600040df917125ba0034325850a806b01c405980f50f361edc0268021008e0d2c199824b006a00b2026c02100e2011c05981bf01ea02b43cf886d01ce132429f824b005a13ac6f7402180e209ec116804700460e840598001000e06fc026802121ba278c07a90e90f3a1e7c429886d0ace35e46b8843506760e0c3178f6a80d700045a9838c80a7014c02ec24b0019014e05981bf01a6448c028c0b50f31011e00b84bd001e0034069804b016606fc89180530f3202d4028804680a702cc0df800f001a448c3cf886d01a6005c07191210969011e06980d707d100b602f808f00e60d0c006802d1d02011c4658b84808f01cc047800d0eba0ffc896901b06862722016c08f0ca601cc0698b7f0ea218bc8b08ad68027004c0b1401d88621272006c00d008e0072006c01d04f60034257801502e61b3c099814907163b3c35d8c84803b0074029802c803b007404d8c57001a0174197801503b200b461c82cf15e1017602e809b18ae003416883e5000e18bc0028e7901662e5202ec1730136315c00682d107ca0c3419a8b9518fe0054059854b026e1af40ce87bf236d00b60168c7c803b00b463f400d803a003402e807308f22bc457b81cd0c5e05cc382831d13a5018609589d50dea005a02ec01d008f2bdc039847900fa2b040198b4701662bbc19d92e115d5007600e8c85008e0b3c61f40478002278c023800309ed011e00e802d202a31fa016c05300b90076023802d05a201843178c7d172a00740b94061808e0f92016c00d00c21094016870507b205cc0ba80dc80c3018402f801680c318bc0b98751001a1c1435b8949202a00b432a800311862e3444b85e9253d00365c58ae3001a310416b8c4a801b00346218c4b00a6311c02fc003202900360068c4b00a6311c626840f068a17a401680b3017a4a7a006c00d189901760238c8480a7011c0b98b9b00a6011c19584dd290a21b43cf88690f6e14fc0cb813115ed014e16e8047808e014a02cc0051cc1014e08181c305cd011e0238b9907b207340b986b70a7a18bc22e404784f6011c00a805300b243dc23c840f09d60c3a029c1d900a6016687b842480a743dc23c82cf0781011e87b842505aa11e2006c54b02e5002e1b0802b008e0054006817f0015003602e802b06c2011c00a83c71cba0f0c8e8820100a601041dc85e30e3602e403e8073011e0e041868757001a14048cd80ed0d5221241eb889d08662044293946f252a2ce2006c00d01720cd4a86931b0dae4992029c05d07864054100802b0082016463b80531ed90176015805d002e1b5c79d405d89f6037c97180c3022a037c97180b9001e09ec12d8767095e409c05485510a6d01661b083c7002a011e0238292809b12f423584c11aed012e007827a808f05fc431403d84f600a60078023800609ec1168011003600a41de83c30056466c08f8fad004600f40008f231dd21dfc798403d8036386a011c0111abd004e2448377031e1c1418e89da8013027c0774003807a008c004824b0002006c814830d067e00c40018013261a031c20488fb009a100c0b181731a5e011c12640038002008c814801b007a00c40ea824b000601ac10a94d52a163b7c95d82b70019011e4968de2807b008c0029029066a005436781490022000400d82050bf2049c1de83c302560dec72b813d11010026001800909ea092c001802d007a302c568824f02c605cc601874f038a18bc32980d30db2243434188fb204e30142938703212100f61258003098a00f40239029066a2b1c5e78b8b02ca12245e3874f0d6e194c06981c5010e24345e488fb0d05011e00886cf02924e540d1862f1fd500f6016824b0002006c0188047009600f45cc404b8c5e004435b8fea808f1c14171800308520ddc1bf818f07b21adc0aa81c504120ac40b8817b060e23ec5df8683018e02dc73640098496000c1998023006600240b1808f009604c48148335008e05d465c870504120374212404786661214225874f0d6e41a449d848111f60d72004d50f0066000c0088001003613143a8862f001202cc5a3807f2176011c0259029066a00c402c88fb018e349435b8e9880b32ca400e8d34809700540a481370d7d011e00883a5204e154469380051ccd002612590290012078410e866b07620cd417a4009a052092c00481cf07b619ac00a833505f50026039824b0db200240b9866b043e12bc01dc2d500290026199800111da0022019c1bf037a01ca011c00309e9007619982670f7e10e2001c4c509e6000c00e8023183600044f182cf1771008e26284f300060074000801b0742008c01d8377031e011c2f180330d06251412583d8808f0ddc0c783870942000400d83a1098a011c0198683018e02dc4a28e8526f239aa023c18f06ee)) (q (ReplayFast.packedGroup 5 0x3cac1578141095a19ac1e84009802a000c00b80110012080c7128e270c5e02c2004c0150006004400080072052018c1028101072210440304007802a001c02e80090bc6002c01582030402006400d8047003a1304011802d004203141af4023802e139c04a401d800e011c00e806c8043001c38d930d1376081c25c86530fc5007600a801d005a136a00ec0070e364c344dd8207286a008425e84b9000e194c8128e5f1122007433a4021800e0e6c701862f008d006e79d801980121314011801300e600540118017098a017427c8fd700320b3c0834013802a0174017801a8013005402e80290012004c01b802109d6139c26e802d04e1008600a8013002e00b426f8163049a18bc00b83a10002001c0b48ea900424c347b640219d5200840138038806f00a479d4013802a0004003806d0512004c12b802d1e9a0e9c4f182cf03dd004e10c80070bd23fe4276807280130054014805d007a005401680090026137c27581c50002081403884b922e237ba009c015001200b40e28005000208140388013006e00ec9868064806f0e6c8b88e0280270054033846f17963072004c005008200547408005000e00dc0338013001101060038f4d001218bc237403d89b6005400b805d01a600a401e8e810eb2013c03d403d802e001c017808f169602142f4862f1ff100de00a8059010100be0698005002e00bc740875912b201ea017cbe710ee11ba014c015098a01740008003040a005c049801b059e0064083800507a1006e039800500890066329801709060b3c00c807510ee07ba00cc017059e1cd4740826a802b0054015801a802b005401e816b0096006403b802900fe4eca014c62f065e3c7a00dc037002b0004025851b0052010400d80490056002c02385f70bf600bc029801500d6029c1c68f6c808f3bb47a68e251e5a26b47ad401580a6129402b8015004e1d1415d80830366011c1854049804a006e101804b0036006402a802f00923c7c1998bb480ab012c00d8203003207fc02a8b14810b42a4042403b82d21bf4753401b80360102004c22d0011003e142803a801b003c006402d845a00b2014c029001900569e38014810b08b40f6408385de0052040c22d101901fe14282d280ef0a14271406f845a0a141f5406b8cce003202bcdb7002901564cf801480a7003487e8014809b0a141cb404784220032021c22d042d00fe14d8014804f0a6400a4021853e005200cc019004a022c0ff8af9004213840a54021804a0064367803e8033009404581ff04f60e84010802705320a7c2de8039003200ba01ccf571fd63c2c49c8eec804f3cac142808b00360e8401f829b004e) (q (ReplayFast.packedGroup 4 0x1c00c84db0c5e002c007c0111e99002e0098017000e002c007835a801703c400680d3002e51c4005889b00662902009c007002e004c00cc2d5011d004e00a8007002640a4262800d003201f400d8acb168e2d24034855100dd006e00380170d7200342f4801f0e6e4a3200cc00705aa005a009c4c50025002601a8014800f00540039015002a000c02e80070012006400a806301e2007403880250cbe010c00d401d965601e417b401b84123bda00cc015000e000c004805d2052018c00c8105065a0de4069805101e5006600a80f1002e000402e86530bd2002c01980190406197c70780431c22082411789bf05ed00660088001040a04041c8841113a9002e32980ef15ba034c4e04009802a01740038063001200540388003002e40a418680250cbe010c005801900f6023c03c83050e0a05d406e81628033005400180250cbe010c2f18017002240a418686530c5e0a0444987df099608aa005c01100160824780809504da01e40c5400b82ca2b1c03c8bc0801300540058003002e0044000805d000e40a403180090d6200ac01f803100b604042088f0b05d6275415784f713c612b410490a709fa0c7a005c0150006005c008800100ba001c814806309ee278c004802b25a600fc92e8031008604048f08f0b05d6395c73e837b13aa) (ReplayFast.packedGroup 3 0xa000400481088003002400a800b0006405400a800b00060004007862f000a0652000c007000a01cc02680050002278c1d3400b802e0026002800705aa01ca002c0150016000c80a800b000e00240068005062d0036006800b000e002616a8008801b0054005800700ba00b416380150016017401680050002380c6888e8113c637ca002c005002a017c0054005801a0044006800506ed003600a805d002a002c001862f00120714007816d22e1002e00a800d00164052006c00d002e004600c8006801b004400b800d011221dc0424011802e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29566 : (runProg 6 (evenMask 217) (s29566,get4 s29566 0) p29566).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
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
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h18 h22 h28 h40 h76 h78 h82 h84 h86 h88 h92 h104 h106 h124 h126
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6205 u18 18) u40 40) u82 82) u104 104)
  have u95 := (R (R (R (R Z6206 u18 18) u40 40) u82 82) u104 104)
  have u47 := (R (R (R (R Z6207 u18 18) u40 40) u82 82) u104 104)
  have u111 := (R (R (R (R Z6208 u18 18) u40 40) u82 82) u104 104)
  have good : Claims4 f s29566 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4733 u76 76) u78 78),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1932,(R (R Z5170 u78 78) u124 124),Z1932,Z1932⟩,⟨Z2700,(R Z5870 u126 126),Z2700,Z2700⟩⟩,⟨⟨(R Z166 u20 20),Z3794,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1286,(R Z4848 u126 126),Z1286,Z1286⟩,⟨Z2144,(R Z5506 u124 124),Z2144,Z2144⟩,⟨(R u88 Z2889 88),Z6996,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z390,(R Z4062 u76 76),Z390,Z390⟩,⟨Z1492,(R Z4971 u76 76),Z1492,Z1492⟩,⟨Z2304,(R Z5630 u124 124),Z2304,Z2304⟩,⟨Z3124,(R (R Z7200 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z658 79),(R Z4466 u126 126),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1782,(R (R Z5054 u76 76) u124 124),Z1782,Z1782⟩,⟨(R u49 Z2518 49),(R Z5754 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3331,Z7693,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3642,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1085 22),(R Z4754 u78 78),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1959,(R (R Z5191 u78 78) u126 126),Z1959,Z1959⟩,⟨(R u113 Z2745 113),(R (R Z6760 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3842,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z4883 u106 106),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2189,Z5539,Z2189,Z2189⟩,⟨(R u113 Z2946 113),(R (R Z7047 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4132 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u22 Z1511 22),(R (R Z4990 u76 76) u126 126),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R Z2344 u111 111),(R Z5673 u106 106),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3196,(R (R Z7247 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z726 15),Z4532,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1818,(R Z5105 u78 78),Z1818,Z1818⟩,⟨(R u113 Z2540 113),Z5780,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,(R (R Z7734 u40 40) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3697,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1165 88),(R Z4806 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2022,Z5443,Z2022,Z2022⟩,⟨(R (R Z2801 u86 86) u126 126),Z6873,(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3876,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R (R Z1392 u92 92) u95 95),(R (R Z4906 u76 76) u78 78),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R Z2240 u111 111),(R Z5567 u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z2987,Z7136,Z2987,Z2987⟩⟩,⟨⟨Z484,(R Z4178 u78 78),Z484,Z484⟩,⟨(R (R (R Z1552 u78 78) u86 86) u126 126),(R Z5012 u76 76),(R (R (R Z1552 u78 78) u86 86) u126 126),(R (R (R Z1552 u78 78) u86 86) u126 126)⟩,⟨Z2362,Z5708,Z2362,Z2362⟩,⟨(R u127 Z3249 127),(R (R (R (R Z7276 u18 18) u40 40) u82 82) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4624 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1854,(R Z5128 u78 78),Z1854,Z1854⟩,⟨(R u49 Z2596 49),Z5803,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3460,Z7767,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1241,Z4827,Z1241,Z1241⟩,⟨Z2109,(R Z5472 u126 126),Z2109,Z2109⟩,⟨(R u127 Z2846 127),(R (R Z6912 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3998,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u28 (R Z1420 u20 20) 28),(R Z4953 u76 76),(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨Z2256,Z5595,Z2256,Z2256⟩,⟨(R u127 Z3057 127),Z7171,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4358,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1712,(R Z5032 u76 76),Z1712,Z1712⟩,⟨(R (R Z2475 u40 40) u47 47),(R Z5725 u106 106),(R (R Z2475 u40 40) u47 47),(R (R Z2475 u40 40) u47 47)⟩,⟨(R u63 Z3274 63),Z7349,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4678,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1897,(R Z5149 u78 78),Z1897,Z1897⟩,⟨Z2645,(R (R Z5845 u106 106) u124 124),Z2645,Z2645⟩,⟨Z3531,(R (R Z7827 u40 40) u104 104),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3615,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u22 Z1025 22),(R Z4739 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1942,(R (R Z5175 u78 78) u106 106),Z1942,Z1942⟩,⟨(R u49 Z2713 49),(R (R Z6724 u40 40) u104 104),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3810,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u28 Z1291 28),(R Z4857 u124 124),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2148,(R Z5514 u106 106),Z2148,Z2148⟩,⟨(R u88 Z2903 88),(R (R Z7017 u40 40) u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4078 u76 76),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1497 u95 95),(R Z4976 u76 76),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2321 u47 47),Z5647,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u63 Z3140 63),(R (R Z7219 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z678,(R Z4488 u106 106),Z678,Z678⟩,⟨Z1797,(R Z5089 u78 78),Z1797,Z1797⟩,⟨(R u113 Z2527 113),Z5763,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3351,(R (R Z7712 u40 40) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3663,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z4758 u78 78),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z1969,Z5421,Z1969,Z1969⟩,⟨Z2756,(R (R Z6811 u40 40) u104 104),Z2756,Z2756⟩⟩,⟨⟨Z244,Z3849,Z244,Z244⟩,⟨(R Z1339 u82 82),(R (R Z4887 u106 106) u124 124),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R Z2215 u47 47),(R Z5544 u106 106),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u113 Z2955 113),(R (R Z7051 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z459,(R Z4142 u78 78),Z459,Z459⟩,⟨(R u22 Z1515 22),(R Z4997 u76 76),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2349,(R Z5689 u106 106),Z2349,Z2349⟩,⟨Z3200,(R (R Z7253 u18 18) u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z735 15),Z4540,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1826,(R Z5109 u78 78),Z1826,Z1826⟩,⟨(R u49 Z2544 49),(R Z5785 u126 126),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3413,(R (R Z7750 u40 40) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3706,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1181 u95 95),(R Z4811 u124 124),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5451,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R (R Z2805 u86 86) u126 126),Z6891,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3880,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u28 Z1398 28),(R (R Z4910 u76 76) u78 78),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2244,(R (R Z5571 u106 106) u126 126),Z2244,Z2244⟩,⟨Z2991,(R (R Z7154 u40 40) u104 104),Z2991,Z2991⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R Z4188 u78 78) u126 126),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u88 Z1647 88),(R Z5016 u76 76),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2366,Z5712,Z2366,Z2366⟩,⟨(R u127 Z3257 127),(R (R Z7280 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4648 u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1864,(R Z5133 u78 78),Z1864,Z1864⟩,⟨(R u49 Z2608 49),(R Z5812 u124 124),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3467,(R (R Z7781 u40 40) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1259,(R Z4831 u106 106),Z1259,Z1259⟩,⟨(R Z2130 u106 106),(R Z5481 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z2852 127),(R (R Z6916 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4014,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1457,(R Z4957 u76 76),Z1457,Z1457⟩,⟨Z2260,(R Z5601 u106 106),Z2260,Z2260⟩,⟨(R Z3068 u124 124),(R (R (R (R Z7181 u18 18) u40 40) u82 82) u104 104),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u28 Z581 28),Z4402,(R u28 Z581 28),(R u28 Z581 28)⟩,⟨Z1736,(R (R Z5039 u76 76) u106 106),Z1736,Z1736⟩,⟨Z2492,(R Z5734 u106 106),Z2492,Z2492⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7382 u40 40) u104 104),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z935,Z4694,Z935,Z935⟩,⟨Z1905,(R Z5154 u78 78),Z1905,Z1905⟩,⟨Z2664,(R (R Z5849 u106 106) u126 126),Z2664,Z2664⟩,⟨Z3542,(R (R Z7831 u40 40) u104 104),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3619,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1064,(R Z4743 u76 76),Z1064,Z1064⟩,⟨(R Z1947 u40 40),(R Z5183 u78 78),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2727 113),(R (R Z6749 u18 18) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z194,Z3826,Z194,Z194⟩,⟨(R u28 Z1300 28),Z4863,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2152,Z5521,Z2152,Z2152⟩,⟨(R u49 Z2917 49),(R (R Z7021 u40 40) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4100 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u22 Z1502 22),(R Z4981 u76 76),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2329,(R (R Z5652 u124 124) u126 126),Z2329,Z2329⟩,⟨(R u127 Z3165 127),(R (R Z7225 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z690,(R Z4510 u126 126),Z690,Z690⟩,⟨Z1808,(R Z5094 u78 78),Z1808,Z1808⟩,⟨(R u113 Z2531 113),(R Z5769 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3359,(R (R Z7717 u40 40) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3670,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1151 u24 24) u31 31),(R Z4764 u78 78),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨(R Z1973 u104 104),(R Z5429 u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u22 Z2769 22),(R (R Z6849 u40 40) u104 104),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨Z258,Z3860,Z258,Z258⟩,⟨Z1361,Z4894,Z1361,Z1361⟩,⟨Z2223,(R Z5550 u126 126),Z2223,Z2223⟩,⟨Z2965,Z7123,Z2965,Z2965⟩⟩,⟨⟨Z472,(R Z4158 u78 78),Z472,Z472⟩,⟨Z1519,(R Z5004 u76 76),Z1519,Z1519⟩,⟨Z2353,Z5695,Z2353,Z2353⟩,⟨(R u63 Z3232 63),(R (R (R (R Z7258 u18 18) u40 40) u82 82) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4548 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1833,(R (R Z5113 u78 78) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2568 113),Z5792,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3434,Z7754,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3718,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1216 88),Z4816,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2087,Z5455,Z2087,Z2087⟩,⟨(R u63 Z2814 63),(R (R Z6901 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3884,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u28 Z1406 28),(R (R (R Z4914 u76 76) u78 78) u106 106),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2248,(R Z5580 u126 126),Z2248,Z2248⟩,⟨(R (R Z3015 u106 106) u124 124),Z7158,(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨Z512,Z4326,Z512,Z512⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5020 u76 76) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2376,(R Z5716 u126 126),Z2376,Z2376⟩,⟨(R u63 Z3266 63),(R (R Z7287 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4658 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1868,(R (R Z5137 u78 78) u126 126),Z1868,Z1868⟩,⟨(R u113 Z2622 113),(R Z5819 u106 106),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3505,(R (R Z7802 u40 40) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨Z1265,Z4835,Z1265,Z1265⟩,⟨Z2135,(R Z5490 u106 106),Z2135,Z2135⟩,⟨Z2870,Z6982,Z2870,Z2870⟩⟩,⟨⟨Z354,Z4030,Z354,Z354⟩,⟨Z1478,(R Z4962 u76 76),Z1478,Z1478⟩,⟨Z2268,(R Z5606 u124 124),Z2268,Z2268⟩,⟨Z3082,(R (R Z7191 u18 18) u82 82),Z3082,Z3082⟩⟩,⟨⟨Z618,Z4422,Z618,Z618⟩,⟨Z1754,(R (R Z5045 u76 76) u124 124),Z1754,Z1754⟩,⟨(R (R Z2502 u104 104) u111 111),Z5739,(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,⟨Z3320,(R (R Z7605 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u84 Z948 84),Z4710,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1918,(R Z5159 u78 78),Z1918,Z1918⟩,⟨(R Z2672 u20 20),(R Z5858 u124 124),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3557,Z7836,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1072 u86 86),(R Z4748 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1955,(R Z5187 u78 78),Z1955,Z1955⟩,⟨(R u113 Z2738 113),(R (R Z6756 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3830,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1320,Z4868,Z1320,Z1320⟩,⟨Z2156,Z5534,Z2156,Z2156⟩,⟨(R u49 Z2932 49),Z7036,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4116 u76 76) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1507,(R Z4986 u76 76),Z1507,Z1507⟩,⟨Z2340,(R Z5662 u126 126),Z2340,Z2340⟩,⟨Z3186,(R (R Z7243 u18 18) u82 82),Z3186,Z3186⟩⟩,⟨⟨Z694,(R Z4525 u106 106),Z694,Z694⟩,⟨Z1813,(R (R Z5100 u78 78) u124 124),Z1813,Z1813⟩,⟨(R u113 Z2535 113),Z5775,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3392,Z7726,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3680,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1158 88),Z4799,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2001 u40 40) u47 47),Z5439,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2774,(R (R Z6865 u40 40) u104 104),Z2774,Z2774⟩⟩,⟨⟨(R u22 Z267 22),Z3868,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1387,(R Z4900 u126 126),Z1387,Z1387⟩,⟨Z2235,(R Z5557 u124 124),Z2235,Z2235⟩,⟨Z2978,Z7131,Z2978,Z2978⟩⟩,⟨⟨Z480,(R Z4170 u78 78),Z480,Z480⟩,⟨(R (R Z1548 u86 86) u126 126),(R Z5008 u76 76),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨Z2358,(R Z5704 u126 126),Z2358,Z2358⟩,⟨(R u63 Z3238 63),(R (R (R (R Z7272 u18 18) u40 40) u82 82) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z4583 u124 124),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1847,(R Z5123 u78 78),Z1847,Z1847⟩,⟨(R u113 Z2573 113),(R Z5798 u106 106),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3454,Z7759,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3725,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4823,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2102,Z5461,Z2102,Z2102⟩,⟨(R u127 Z2834 127),(R (R Z6907 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3930,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u28 (R Z1415 u20 20) 28),(R (R Z4918 u76 76) u78 78),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2252,(R Z5584 u124 124),Z2252,Z2252⟩,⟨(R u63 Z3024 63),Z7163,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4342 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5026 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2398 u78 78) u126 126),Z5721,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨(R u63 Z3270 63),(R (R Z7291 u18 18) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z811,(R (R Z4667 u106 106) u124 124),Z811,Z811⟩,⟨Z1874,(R Z5144 u78 78),Z1874,Z1874⟩,⟨(R u113 Z2633 113),(R (R Z5837 u124 124) u126 126),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3524,(R (R Z7822 u40 40) u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z159,Z3769,Z159,Z159⟩,⟨Z1274,(R Z4842 u106 106),Z1274,Z1274⟩,⟨Z2140,(R Z5501 u124 124),Z2140,Z2140⟩,⟨(R (R Z2883 u24 24) u40 40),Z6990,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4046 u126 126),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1482,(R Z4966 u76 76),Z1482,Z1482⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5615 u124 124),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u28 Z3089 28),(R (R Z7196 u18 18) u82 82),(R u28 Z3089 28),(R u28 Z3089 28)⟩⟩,⟨⟨(R u15 Z630 15),Z4450,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1762 u106 106),(R (R Z5050 u76 76) u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2510 49),(R Z5749 u126 126),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3325,(R (R Z7617 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u84 Z952 84),(R Z4722 u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1924,(R (R Z5163 u78 78) u124 124),Z1924,Z1924⟩,⟨(R u84 Z2686 84),(R Z5865 u126 126),(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3585,Z7846,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4736 u76 76),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1933,(R (R Z5172 u78 78) u106 106),Z1933,Z1933⟩,⟨(R u49 Z2706 49),(R (R Z5871 u124 124) u126 126),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3797,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1287,Z4849,Z1287,Z1287⟩,⟨Z2145,(R Z5507 u126 126),Z2145,Z2145⟩,⟨(R u88 Z2892 88),Z7000,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4063 u76 76),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1494 u95 95),(R (R Z4972 u76 76) u106 106),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2312,(R Z5634 u106 106),Z2312,Z2312⟩,⟨(R u63 Z3127 63),(R (R Z7201 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4468 u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1788,(R (R Z5055 u76 76) u126 126),Z1788,Z1788⟩,⟨(R u49 Z2524 49),Z5757,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3333,Z7694,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3644,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1086 22),(R Z4755 u78 78),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1960,(R (R (R Z5192 u78 78) u124 124) u126 126),Z1960,Z1960⟩,⟨Z2750,(R (R Z6761 u18 18) u82 82),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z237 65),Z3843,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z4884 u106 106),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2191,(R Z5540 u124 124),Z2191,Z2191⟩,⟨(R u113 Z2947 113),(R (R Z7048 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4134 u78 78),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1512,(R Z4991 u76 76),Z1512,Z1512⟩,⟨(R Z2345 u111 111),Z5677,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3197,(R (R (R (R Z7250 u18 18) u40 40) u82 82) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z728 15),Z4534,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1820,(R Z5106 u78 78),Z1820,Z1820⟩,⟨Z2541,(R Z5781 u124 124),Z2541,Z2541⟩,⟨Z3399,Z7740,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3699,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1167,Z4807,Z1167,Z1167⟩,⟨(R (R Z2024 u104 104) u111 111),Z5444,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z2802 u86 86),Z6882,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R Z295 u78 78),Z3877,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1393 u95 95),(R (R Z4907 u76 76) u78 78),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2241 u111 111),(R Z5568 u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z2988,(R (R Z7145 u40 40) u104 104),Z2988,Z2988⟩⟩,⟨⟨Z485,(R Z4180 u78 78),Z485,Z485⟩,⟨Z1606,(R Z5013 u76 76),Z1606,Z1606⟩,⟨Z2363,Z5709,Z2363,Z2363⟩,⟨(R u127 Z3250 127),(R (R (R (R Z7277 u18 18) u40 40) u82 82) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4634,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1858,(R Z5129 u78 78),Z1858,Z1858⟩,⟨(R u49 Z2597 49),(R Z5805 u124 124),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3462,(R (R Z7777 u40 40) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3742,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1242,Z4828,Z1242,Z1242⟩,⟨Z2121,(R Z5474 u106 106),Z2121,Z2121⟩,⟨(R u127 Z2847 127),(R (R Z6913 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4002,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1447,(R Z4954 u76 76),Z1447,Z1447⟩,⟨Z2257,Z5598,Z2257,Z2257⟩,⟨(R u127 Z3061 127),(R (R Z7173 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z567,(R Z4362 u124 124),Z567,Z567⟩,⟨Z1733,(R (R Z5034 u76 76) u124 124),Z1733,Z1733⟩,⟨(R Z2477 u47 47),(R Z5730 u124 124),(R Z2477 u47 47),(R Z2477 u47 47)⟩,⟨(R u127 Z3298 127),(R (R Z7355 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4686 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1899,(R (R Z5150 u78 78) u106 106),Z1899,Z1899⟩,⟨Z2647,(R (R Z5846 u106 106) u126 126),Z2647,Z2647⟩,⟨Z3536,(R (R Z7828 u40 40) u104 104),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3616,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1037,(R Z4740 u76 76),Z1037,Z1037⟩,⟨Z1943,(R (R (R Z5176 u78 78) u106 106) u124 124),Z1943,Z1943⟩,⟨(R u49 Z2717 49),(R (R Z6731 u18 18) u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3811,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u28 Z1292 28),Z4859,(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2149,Z5517,Z2149,Z2149⟩,⟨(R Z2906 u104 104),(R (R Z7018 u40 40) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z406,(R Z4080 u76 76),Z406,Z406⟩,⟨(R Z1499 u95 95),(R (R Z4977 u76 76) u124 124),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2326,(R Z5648 u124 124),Z2326,Z2326⟩,⟨(R u127 Z3162 127),(R (R (R (R Z7220 u18 18) u40 40) u82 82) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z684,Z4494,Z684,Z684⟩,⟨Z1798,(R Z5090 u78 78),Z1798,Z1798⟩,⟨(R u113 Z2528 113),(R Z5766 u124 124),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3352,(R (R Z7714 u40 40) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u22 (R Z1102 u18 18) 22) u24 24),(R Z4759 u78 78),(R (R u22 (R Z1102 u18 18) 22) u24 24),(R (R u22 (R Z1102 u18 18) 22) u24 24)⟩,⟨Z1970,(R Z5424 u106 106),Z1970,Z1970⟩,⟨(R u22 Z2762 22),Z6839,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨(R (R Z1340 u82 82) u92 92),(R (R Z4888 u106 106) u126 126),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2217,Z5546,Z2217,Z2217⟩,⟨(R u113 Z2956 113),(R (R Z7052 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z465,(R Z4146 u78 78),Z465,Z465⟩,⟨Z1516,(R (R Z5001 u76 76) u126 126),Z1516,Z1516⟩,⟨Z2350,(R Z5690 u106 106),Z2350,Z2350⟩,⟨Z3201,(R (R Z7254 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z4542,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1827,(R Z5110 u78 78),Z1827,Z1827⟩,⟨(R u49 Z2546 49),(R Z5786 u124 124),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3417,(R (R Z7751 u40 40) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4812 u126 126),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2029 u111 111),(R Z5452 u124 124),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2806,(R (R Z6894 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3881,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u28 Z1400 28),(R (R Z4911 u76 76) u78 78),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2245,(R Z5576 u126 126),Z2245,Z2245⟩,⟨(R (R (R Z3012 u106 106) u124 124) u126 126),(R (R Z7155 u40 40) u104 104),(R (R (R Z3012 u106 106) u124 124) u126 126),(R (R (R Z3012 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4314,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u88 Z1652 88),(R Z5017 u76 76),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2367,Z5713,Z2367,Z2367⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),(R (R Z7282 u18 18) u82 82),(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4652 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1865 u104 104),(R Z5134 u78 78),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2609 49),(R Z5813 u126 126),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3498,Z7795,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3760,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1260,Z4832,Z1260,Z1260⟩,⟨(R Z2131 u106 106),Z5484,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2855,Z6929,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z346 79),Z4018,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1465,(R Z4958 u76 76),Z1465,Z1465⟩,⟨Z2261,Z5603,Z2261,Z2261⟩,⟨Z3073,(R (R Z7184 u18 18) u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u28 Z582 28),Z4406,(R u28 Z582 28),(R u28 Z582 28)⟩,⟨Z1737,(R (R (R Z5040 u76 76) u106 106) u124 124),Z1737,Z1737⟩,⟨Z2493,(R Z5735 u106 106),Z2493,Z2493⟩,⟨Z3317,Z7390,Z3317,Z3317⟩⟩,⟨⟨(R Z938 u20 20),Z4698,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1906,(R (R Z5155 u78 78) u124 124),Z1906,Z1906⟩,⟨(R Z2669 u20 20),(R (R Z5850 u106 106) u124 124),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3543,(R (R Z7832 u40 40) u104 104),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1065,(R (R Z4744 u76 76) u106 106),Z1065,Z1065⟩,⟨(R Z1948 u40 40),(R Z5184 u78 78),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2731 113),(R (R Z6753 u18 18) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3827,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u28 Z1301 28),Z4864,(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨Z2153,(R Z5531 u126 126),Z2153,Z2153⟩,⟨(R u49 Z2920 49),Z7022,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z429,(R Z4106 u76 76),Z429,Z429⟩,⟨Z1503,(R Z4982 u76 76),Z1503,Z1503⟩,⟨Z2330,Z5653,Z2330,Z2330⟩,⟨(R u127 Z3166 127),(R (R Z7226 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z691,Z4516,Z691,Z691⟩,⟨Z1809,(R (R Z5095 u78 78) u106 106),Z1809,Z1809⟩,⟨(R u113 Z2532 113),(R Z5770 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3372,Z7722,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z4765 u78 78),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R Z1974 u104 104),(R Z5430 u126 126),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u22 Z2771 22),Z6855,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u22 Z261 22),Z3861,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1381,(R Z4897 u126 126),Z1381,Z1381⟩,⟨Z2224,(R Z5552 u106 106),Z2224,Z2224⟩,⟨Z2971,Z7124,Z2971,Z2971⟩⟩,⟨⟨Z475,(R (R Z4162 u78 78) u106 106),Z475,Z475⟩,⟨(R u22 Z1520 22),(R (R Z5005 u76 76) u106 106),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2354,Z5699,Z2354,Z2354⟩,⟨(R u63 Z3233 63),(R (R Z7263 u18 18) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4550 u126 126),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1834,(R (R Z5114 u78 78) u126 126),Z1834,Z1834⟩,⟨(R u113 Z2569 113),(R Z5794 u124 124),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3436,Z7755,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3719,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1218 88),Z4817,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2089,Z5456,Z2089,Z2089⟩,⟨(R u63 Z2815 63),(R (R Z6902 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3885,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u28 Z1407 28),(R (R Z4915 u76 76) u78 78),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2249,Z5581,Z2249,Z2249⟩,⟨(R (R Z3016 u106 106) u126 126),Z7159,(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z518 15),Z4328,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5022 u76 76) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2395 u106 106) u126 126),Z5717,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u63 Z3267 63),(R (R Z7288 u18 18) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4660 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1869 u104 104),(R Z5138 u78 78),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2623 113),(R (R Z5821 u106 106) u124 124),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3506,(R (R Z7818 u40 40) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z146,Z3764,Z146,Z146⟩,⟨Z1267,(R Z4836 u124 124),Z1267,Z1267⟩,⟨Z2137,(R Z5491 u106 106),Z2137,Z2137⟩,⟨(R Z2880 u40 40),(R (R Z6985 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z374 u24 24),Z4034,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1479,(R Z4963 u76 76),Z1479,Z1479⟩,⟨Z2273,(R Z5607 u126 126),Z2273,Z2273⟩,⟨Z3085,(R (R Z7192 u18 18) u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z619 15),Z4426,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1759 u106 106),(R (R Z5046 u76 76) u126 126),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2504 u104 104) u111 111),(R Z5741 u124 124),(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,⟨Z3321,(R (R Z7614 u40 40) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u84 Z949 84),(R Z4714 u124 124),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1920,(R Z5160 u78 78),Z1920,Z1920⟩,⟨(R Z2673 u20 20),(R (R Z5862 u124 124) u126 126),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3559,Z7839,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1074 u86 86),(R (R Z4749 u76 76) u124 124),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1956,(R (R Z5188 u78 78) u124 124),Z1956,Z1956⟩,⟨(R u113 Z2739 113),(R (R (R (R Z6757 u18 18) u40 40) u82 82) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3831,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1321,(R Z4869 u106 106),Z1321,Z1321⟩,⟨Z2158,(R Z5535 u106 106),Z2158,Z2158⟩,⟨Z2935,(R (R Z7038 u18 18) u82 82),Z2935,Z2935⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4118 u76 76) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u22 Z1508 22),(R Z4987 u76 76),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2341,Z5669,Z2341,Z2341⟩,⟨Z3188,(R (R Z7244 u18 18) u82 82),Z3188,Z3188⟩⟩,⟨⟨Z695,(R Z4526 u106 106),Z695,Z695⟩,⟨Z1814,(R (R Z5101 u78 78) u126 126),Z1814,Z1814⟩,⟨(R u113 Z2536 113),(R Z5777 u124 124),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3393,Z7727,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3684,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1159 88),Z4800,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2002 u40 40) u47 47),Z5440,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2782,(R (R Z6866 u40 40) u104 104),Z2782,Z2782⟩⟩,⟨⟨Z269,Z3873,Z269,Z269⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z4901 u124 124),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R Z2236 u111 111),(R Z5558 u126 126),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z2981,Z7132,Z2981,Z2981⟩⟩,⟨⟨Z481,(R Z4172 u78 78),Z481,Z481⟩,⟨(R (R Z1549 u78 78) u126 126),(R Z5009 u76 76),(R (R Z1549 u78 78) u126 126),(R (R Z1549 u78 78) u126 126)⟩,⟨Z2359,(R Z5705 u124 124),Z2359,Z2359⟩,⟨(R u63 Z3241 63),(R (R (R (R Z7273 u18 18) u40 40) u82 82) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z758,(R Z4596 u106 106),Z758,Z758⟩,⟨Z1848,(R Z5124 u78 78),Z1848,Z1848⟩,⟨(R u113 Z2575 113),(R Z5799 u106 106),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3455,Z7761,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3729,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1228 88),(R Z4824 u124 124),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2105,(R Z5462 u124 124),Z2105,Z2105⟩,⟨(R u127 Z2837 127),(R (R Z6908 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3963,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u28 (R Z1416 u20 20) 28),(R (R (R Z4919 u76 76) u78 78) u124 124),(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨Z2253,(R Z5585 u126 126),Z2253,Z2253⟩,⟨(R u63 Z3025 63),Z7165,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4344 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5027 u76 76) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z5722,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨(R u63 Z3271 63),(R (R Z7292 u18 18) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4668 u106 106) u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1886,(R (R Z5146 u78 78) u124 124),Z1886,Z1886⟩,⟨(R u113 Z2634 113),(R Z5839 u106 106),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3525,(R (R Z7823 u40 40) u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3773,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1282,Z4843,Z1282,Z1282⟩,⟨Z2141,Z5503,Z2141,Z2141⟩,⟨(R (R Z2884 u24 24) u40 40),Z6991,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4048 u126 126),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1483,(R Z4968 u76 76),Z1483,Z1483⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z5616 u126 126),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u28 Z3090 28),(R (R Z7197 u18 18) u82 82),(R u28 Z3090 28),(R u28 Z3090 28)⟩⟩,⟨⟨(R u15 Z634 15),Z4458,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1763 u106 106),(R Z5051 u76 76),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2511 49),(R Z5750 u124 124),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3326,(R (R Z7690 u40 40) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z961,(R Z4726 u126 126),Z961,Z961⟩,⟨Z1929,(R (R Z5164 u78 78) u126 126),Z1929,Z1929⟩,⟨(R u84 Z2689 84),(R Z5867 u126 126),(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R Z4737 u76 76),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z1934,(R (R Z5173 u78 78) u106 106),Z1934,Z1934⟩,⟨(R u49 Z2707 49),(R (R Z5872 u124 124) u126 126),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3799,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1288,(R Z4852 u106 106),Z1288,Z1288⟩,⟨Z2146,(R (R Z5508 u124 124) u126 126),Z2146,Z2146⟩,⟨(R u88 Z2898 88),Z7006,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4070 u76 76),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1495 u95 95),(R Z4974 u76 76),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2318 u47 47),(R Z5635 u106 106),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3128 63),(R (R Z7216 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4470,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1789,(R (R (R Z5056 u76 76) u124 124) u126 126),Z1789,Z1789⟩,⟨(R u113 Z2525 113),Z5758,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3335,Z7696,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3649,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1096 22),(R Z4756 u78 78),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1967,Z5418,Z1967,Z1967⟩,⟨Z2753,(R (R Z6762 u18 18) u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z238 65),Z3847,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1337 u92 92),(R Z4885 u106 106),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R Z2212 u47 47),(R Z5541 u126 126),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u113 Z2952 113),(R (R Z7049 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4138 u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1513,(R Z4992 u76 76),Z1513,Z1513⟩,⟨(R Z2347 u111 111),(R Z5678 u124 124),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3198,(R (R Z7251 u18 18) u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z731 15),Z4536,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1821,(R Z5107 u78 78),Z1821,Z1821⟩,⟨(R u49 Z2542 49),Z5783,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3410,(R (R Z7741 u40 40) u104 104),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3701,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1168,Z4809,Z1168,Z1168⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5447 u106 106),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R (R Z2803 u86 86) u126 126),(R (R Z6884 u18 18) u82 82),(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩⟩,⟨⟨(R Z296 u86 86),Z3878,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u28 Z1395 28),(R (R Z4908 u76 76) u78 78),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2242,(R Z5569 u106 106),Z2242,Z2242⟩,⟨Z2989,(R (R Z7152 u40 40) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4184 u78 78) u124 124),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R Z1630 u24 24) u31 31),(R (R Z5014 u76 76) u106 106),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨Z2364,(R Z5710 u106 106),Z2364,Z2364⟩,⟨(R u127 Z3253 127),(R (R Z7278 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4638,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1859,(R (R Z5131 u78 78) u106 106),Z1859,Z1859⟩,⟨(R u49 Z2598 49),Z5807,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3464,(R (R Z7779 u40 40) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1254,Z4829,Z1254,Z1254⟩,⟨Z2122,Z5477,Z2122,Z2122⟩,⟨(R u127 Z2849 127),(R (R Z6914 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4006,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1452,(R Z4955 u76 76),Z1452,Z1452⟩,⟨Z2258,Z5599,Z2258,Z2258⟩,⟨(R u127 Z3062 127),(R (R Z7175 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u28 Z573 28),(R Z4366 u126 126),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1734,(R (R Z5036 u76 76) u106 106),Z1734,Z1734⟩,⟨(R (R Z2478 u40 40) u47 47),(R Z5731 u126 126),(R (R Z2478 u40 40) u47 47),(R (R Z2478 u40 40) u47 47)⟩,⟨(R u127 Z3299 127),(R (R Z7363 u40 40) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4688 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1900,(R Z5152 u78 78),Z1900,Z1900⟩,⟨Z2652,(R Z5847 u106 106),Z2652,Z2652⟩,⟨Z3538,(R (R Z7829 u40 40) u104 104),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3617,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1049,(R Z4741 u76 76),Z1049,Z1049⟩,⟨Z1944,(R (R (R Z5177 u78 78) u106 106) u126 126),Z1944,Z1944⟩,⟨(R u49 Z2718 49),(R (R Z6741 u40 40) u104 104),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3813,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1294,Z4860,Z1294,Z1294⟩,⟨Z2150,Z5518,Z2150,Z2150⟩,⟨Z2912,(R (R Z7019 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4096 u76 76) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1500,(R (R Z4978 u76 76) u126 126),Z1500,Z1500⟩,⟨Z2327,(R Z5649 u126 126),Z2327,Z2327⟩,⟨(R u127 Z3163 127),(R (R Z7223 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z688,Z4498,Z688,Z688⟩,⟨Z1799,(R Z5092 u78 78),Z1799,Z1799⟩,⟨(R u113 Z2529 113),(R Z5767 u126 126),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3355,(R (R Z7715 u40 40) u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3666,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,(R (R Z4761 u78 78) u106 106),Z1129,Z1129⟩,⟨(R Z1971 u104 104),Z5427,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2767,(R (R Z6841 u40 40) u104 104),Z2767,Z2767⟩⟩,⟨⟨Z249,Z3858,Z249,Z249⟩,⟨Z1341,Z4890,Z1341,Z1341⟩,⟨Z2218,Z5547,Z2218,Z2218⟩,⟨(R u113 Z2958 113),Z7118,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z466,(R Z4148 u78 78),Z466,Z466⟩,⟨(R u22 Z1517 22),(R Z5002 u76 76),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2351,(R (R Z5691 u106 106) u124 124),Z2351,Z2351⟩,⟨Z3202,(R (R Z7255 u18 18) u82 82),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z742 79),Z4544,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1828,(R Z5111 u78 78),Z1828,Z1828⟩,⟨(R u49 Z2547 49),(R Z5787 u126 126),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3418,(R (R Z7752 u40 40) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4813,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2083,(R Z5453 u126 126),Z2083,Z2083⟩,⟨(R u63 Z2808 63),Z6895,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z300,Z3882,Z300,Z300⟩,⟨(R u28 Z1401 28),(R (R Z4912 u76 76) u78 78),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2246,Z5577,Z2246,Z2246⟩,⟨(R (R Z3013 u124 124) u126 126),(R (R Z7156 u40 40) u104 104),(R (R Z3013 u124 124) u126 126),(R (R Z3013 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4318,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R (R Z1655 u92 92) u95 95),(R Z5018 u76 76),(R (R Z1655 u92 92) u95 95),(R (R Z1655 u92 92) u95 95)⟩,⟨Z2368,Z5714,Z2368,Z2368⟩,⟨Z3264,(R (R Z7285 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z767 15),(R Z4654 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1866 u104 104),(R Z5135 u78 78),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2610 49),(R Z5814 u124 124),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3500,(R (R Z7799 u40 40) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1262,Z4833,Z1262,Z1262⟩,⟨(R Z2133 u106 106),(R Z5486 u124 124),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2859,Z6945,Z2859,Z2859⟩⟩,⟨⟨Z349,(R Z4022 u106 106),Z349,Z349⟩,⟨(R Z1470 u31 31),(R (R Z4959 u76 76) u106 106),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2262,Z5604,Z2262,Z2262⟩,⟨Z3079,(R (R Z7186 u18 18) u82 82),Z3079,Z3079⟩⟩,⟨⟨(R u28 Z585 28),Z4410,(R u28 Z585 28),(R u28 Z585 28)⟩,⟨Z1750,(R (R (R Z5041 u76 76) u106 106) u126 126),Z1750,Z1750⟩,⟨Z2499,(R (R Z5736 u106 106) u124 124),Z2499,Z2499⟩,⟨Z3318,(R (R Z7472 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R Z940 u20 20),(R Z4706 u126 126),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1912,(R (R Z5156 u78 78) u126 126),Z1912,Z1912⟩,⟨(R Z2670 u20 20),(R (R Z5851 u106 106) u126 126),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3553,Z7833,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1070 u86 86),(R Z4746 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1949,(R (R Z5185 u78 78) u124 124),Z1949,Z1949⟩,⟨(R u113 Z2732 113),(R (R Z6754 u18 18) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3828,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u28 Z1304 28),(R Z4866 u124 124),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2154,Z5532,Z2154,Z2154⟩,⟨(R u49 Z2921 49),Z7026,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4108 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1504,(R Z4983 u76 76),Z1504,Z1504⟩,⟨Z2331,Z5659,Z2331,Z2331⟩,⟨(R Z3175 u126 126),(R (R Z7238 u18 18) u82 82),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z692,Z4522,Z692,Z692⟩,⟨Z1810,(R Z5098 u78 78),Z1810,Z1810⟩,⟨(R u113 Z2533 113),(R (R Z5772 u106 106) u124 124),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3373,Z7723,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3675,Z35,Z35⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R Z4766 u78 78) u124 124),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R Z1976 u104 104),Z5432,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u22 Z2772 22),(R (R Z6863 u40 40) u104 104),(R u22 Z2772 22),(R u22 Z2772 22)⟩⟩,⟨⟨Z262,Z3862,Z262,Z262⟩,⟨Z1382,Z4898,Z1382,Z1382⟩,⟨Z2229,Z5555,Z2229,Z2229⟩,⟨Z2972,Z7127,Z2972,Z2972⟩⟩,⟨⟨Z476,(R (R Z4164 u78 78) u106 106),Z476,Z476⟩,⟨Z1527,(R Z5006 u76 76),Z1527,Z1527⟩,⟨Z2355,(R Z5700 u124 124),Z2355,Z2355⟩,⟨(R u63 Z3234 63),(R (R Z7264 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4552 u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1838,(R Z5116 u78 78),Z1838,Z1838⟩,⟨(R u113 Z2570 113),(R Z5796 u106 106),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3451,Z7757,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3721,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4819 u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2090,(R Z5457 u106 106),Z2090,Z2090⟩,⟨(R u63 Z2820 63),(R (R Z6904 u18 18) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3886,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u28 Z1410 28),(R (R Z4916 u76 76) u78 78),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2250,(R Z5582 u124 124),Z2250,Z2250⟩,⟨(R (R (R Z3017 u106 106) u124 124) u126 126),Z7161,(R (R (R Z3017 u106 106) u124 124) u126 126),(R (R (R Z3017 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u15 Z519 15),Z4336,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5023 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z5718 u106 106),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u63 Z3268 63),(R (R Z7289 u18 18) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4662 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1870 u104 104),(R Z5139 u78 78),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2624 113),(R (R Z5822 u106 106) u126 126),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3519,(R (R Z7819 u40 40) u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z152,Z3765,Z152,Z152⟩,⟨Z1268,(R Z4837 u126 126),Z1268,Z1268⟩,⟨Z2138,(R (R Z5492 u106 106) u124 124),Z2138,Z2138⟩,⟨(R Z2881 u24 24),Z6988,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4038,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1480,(R (R Z4964 u76 76) u124 124),Z1480,Z1480⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z5613,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u28 Z3086 28),(R (R Z7193 u18 18) u82 82),(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R u15 Z621 15),Z4428,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1760 u106 106),(R Z5047 u76 76),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2505 u104 104) u111 111),Z5747,(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,⟨Z3322,(R (R Z7615 u40 40) u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u84 Z950 84),(R Z4716 u124 124),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1922,(R Z5161 u78 78),Z1922,Z1922⟩,⟨(R u84 Z2680 84),Z5863,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3561,Z7841,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1075,(R (R Z4750 u76 76) u126 126),Z1075,Z1075⟩,⟨Z1957,(R (R Z5189 u78 78) u126 126),Z1957,Z1957⟩,⟨(R u113 Z2743 113),(R (R Z6758 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3832,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1324,(R Z4876 u106 106),Z1324,Z1324⟩,⟨Z2160,Z5536,Z2160,Z2160⟩,⟨(R u113 Z2940 113),(R (R Z7043 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4120 u76 76) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u22 Z1509 22),(R Z4988 u76 76),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R Z2342 u111 111),(R Z5670 u124 124),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3194,(R (R Z7245 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨Z696,(R Z4527 u106 106),Z696,Z696⟩,⟨Z1815,(R Z5103 u78 78),Z1815,Z1815⟩,⟨(R u113 Z2537 113),(R Z5778 u126 126),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3394,Z7729,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3686,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1161 88),Z4801,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2015,(R Z5441 u124 124),Z2015,Z2015⟩,⟨Z2791,(R (R Z6867 u40 40) u104 104),Z2791,Z2791⟩⟩,⟨⟨Z277,Z3874,Z277,Z277⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z4902 u126 126),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R Z2237 u111 111),(R Z5564 u124 124),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z2984,Z7133,Z2984,Z2984⟩⟩,⟨⟨Z482,(R Z4174 u78 78),Z482,Z482⟩,⟨(R (R (R Z1550 u78 78) u86 86) u126 126),(R (R Z5010 u76 76) u124 124),(R (R (R Z1550 u78 78) u86 86) u126 126),(R (R (R Z1550 u78 78) u86 86) u126 126)⟩,⟨Z2360,(R Z5706 u126 126),Z2360,Z2360⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),(R (R (R (R Z7274 u18 18) u40 40) u82 82) u104 104),(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4610,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1852,(R (R Z5125 u78 78) u124 124),Z1852,Z1852⟩,⟨(R Z2593 u82 82),(R (R Z5800 u106 106) u124 124),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3456,Z7762,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4825 u126 126),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2107,Z5469,Z2107,Z2107⟩,⟨(R u127 Z2840 127),(R (R (R (R Z6910 u18 18) u40 40) u82 82) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3978 u78 78),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u28 (R Z1418 u20 20) 28),(R (R (R Z4920 u76 76) u78 78) u126 126),(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,⟨Z2254,(R (R Z5586 u124 124) u126 126),Z2254,Z2254⟩,⟨(R u63 Z3030 63),Z7166,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4346,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5028 u76 76) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R Z5723 u124 124),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨(R u63 Z3272 63),(R (R Z7325 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4670 u106 106) u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1894,(R (R Z5147 u78 78) u126 126),Z1894,Z1894⟩,⟨(R u113 Z2635 113),(R (R Z5841 u106 106) u124 124),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3527,(R (R Z7824 u40 40) u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3774,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1283,Z4846,Z1283,Z1283⟩,⟨Z2142,(R Z5504 u124 124),Z2142,Z2142⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6994 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4052 u76 76) u78 78),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1490,(R Z4969 u76 76),Z1490,Z1490⟩,⟨Z2295,(R Z5618 u106 106),Z2295,Z2295⟩,⟨(R u28 Z3091 28),(R (R Z7198 u18 18) u82 82),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4462 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1765,(R (R Z5052 u76 76) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2514 49),(R Z5751 u126 126),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3327,Z7691,Z3327,Z3327⟩⟩,⟨⟨Z969,(R Z4728 u126 126),Z969,Z969⟩,⟨Z1930,(R (R Z5165 u78 78) u106 106),Z1930,Z1930⟩,⟨(R u84 Z2692 84),(R (R Z5868 u124 124) u126 126),(R u84 Z2692 84),(R u84 Z2692 84)⟩,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3614,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,(R Z4738 u76 76),Z1023,Z1023⟩,⟨Z1941,(R (R Z5174 u78 78) u106 106),Z1941,Z1941⟩,⟨(R u49 Z2712 49),(R (R Z6714 u18 18) u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3800,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u28 Z1289 28),Z4855,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2147,Z5510,Z2147,Z2147⟩,⟨(R u88 Z2900 88),(R (R Z7009 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4072 u76 76),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1496 u95 95),(R Z4975 u76 76),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2319 u47 47),(R (R Z5636 u106 106) u124 124),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3137 63),(R (R Z7218 u18 18) u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z669 u78 78),Z4472,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1796,(R Z5088 u78 78),Z1796,Z1796⟩,⟨(R u113 Z2526 113),(R Z5759 u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3341,Z7711,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3661,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u22 (R Z1099 u18 18) 22) u24 24),(R Z4757 u78 78),(R (R u22 (R Z1099 u18 18) 22) u24 24),(R (R u22 (R Z1099 u18 18) 22) u24 24)⟩,⟨Z1968,Z5420,Z1968,Z1968⟩,⟨Z2755,(R (R Z6763 u18 18) u82 82),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z239 65),Z3848,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z4886 u106 106),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R Z2214 u47 47),Z5543,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u113 Z2953 113),(R (R Z7050 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z455,(R Z4140 u78 78),Z455,Z455⟩,⟨(R u22 Z1514 22),(R Z4993 u76 76),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2348,(R Z5688 u106 106),Z2348,Z2348⟩,⟨Z3199,(R (R Z7252 u18 18) u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z732 15),Z4538,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1822,(R (R Z5108 u78 78) u106 106),Z1822,Z1822⟩,⟨(R u49 Z2543 49),(R Z5784 u124 124),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3412,(R (R Z7749 u40 40) u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3704,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1171,Z4810,Z1171,Z1171⟩,⟨(R (R Z2027 u104 104) u111 111),Z5450,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R (R Z2804 u86 86) u126 126),Z6890,(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3879,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u28 Z1397 28),(R (R Z4909 u76 76) u78 78),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2243,(R (R Z5570 u106 106) u124 124),Z2243,Z2243⟩,⟨Z2990,(R (R Z7153 u40 40) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z4186 u78 78) u126 126),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u88 Z1646 88),(R Z5015 u76 76),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2365,Z5711,Z2365,Z2365⟩,⟨(R u127 Z3254 127),(R (R Z7279 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4646 u126 126),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1860,(R Z5132 u78 78),Z1860,Z1860⟩,⟨(R u49 Z2607 49),Z5811,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3465,(R (R Z7780 u40 40) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1257,Z4830,Z1257,Z1257⟩,⟨Z2125,(R Z5479 u124 124),Z2125,Z2125⟩,⟨(R u127 Z2850 127),(R (R Z6915 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4008,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1456,(R Z4956 u76 76),Z1456,Z1456⟩,⟨Z2259,Z5600,Z2259,Z2259⟩,⟨(R u127 Z3063 127),(R (R Z7177 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u28 Z579 28),(R Z4368 u126 126),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1735,(R (R Z5038 u76 76) u106 106),Z1735,Z1735⟩,⟨(R (R Z2479 u40 40) u47 47),(R Z5732 u106 106),(R (R Z2479 u40 40) u47 47),(R (R Z2479 u40 40) u47 47)⟩,⟨(R u127 Z3300 127),(R (R Z7381 u40 40) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z917,(R Z4692 u126 126),Z917,Z917⟩,⟨Z1901,(R Z5153 u78 78),Z1901,Z1901⟩,⟨Z2658,(R (R Z5848 u106 106) u124 124),Z2658,Z2658⟩,⟨Z3540,(R (R Z7830 u40 40) u104 104),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3618,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1063,(R Z4742 u76 76),Z1063,Z1063⟩,⟨(R Z1946 u40 40),(R Z5180 u78 78),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2719 49),(R (R Z6748 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3823,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1298,(R Z4861 u106 106),Z1298,Z1298⟩,⟨Z2151,(R Z5519 u124 124),Z2151,Z2151⟩,⟨(R u49 Z2914 49),(R (R Z7020 u40 40) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4098 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1501,(R Z4980 u76 76),Z1501,Z1501⟩,⟨Z2328,(R Z5650 u124 124),Z2328,Z2328⟩,⟨(R u127 Z3164 127),(R (R Z7224 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z689,Z4502,Z689,Z689⟩,⟨Z1800,(R Z5093 u78 78),Z1800,Z1800⟩,⟨(R u113 Z2530 113),(R Z5768 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3357,(R (R Z7716 u40 40) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3668,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1141,(R Z4763 u78 78),Z1141,Z1141⟩,⟨(R Z1972 u104 104),Z5428,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u22 Z2768 22),Z6847,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u22 Z255 22),Z3859,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R u28 Z1343 28),(R Z4892 u124 124),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2219,Z5548,Z2219,Z2219⟩,⟨Z2961,(R (R Z7121 u40 40) u104 104),Z2961,Z2961⟩⟩,⟨⟨Z471,(R Z4156 u78 78),Z471,Z471⟩,⟨(R u22 Z1518 22),(R Z5003 u76 76),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2352,(R (R Z5692 u106 106) u126 126),Z2352,Z2352⟩,⟨Z3203,(R (R Z7256 u18 18) u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z743 79),(R Z4546 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1832,(R Z5112 u78 78),Z1832,Z1832⟩,⟨(R u49 Z2549 49),(R (R Z5788 u124 124) u126 126),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3420,(R (R Z7753 u40 40) u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3716,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4815,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2084,Z5454,Z2084,Z2084⟩,⟨(R u63 Z2811 63),Z6900,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3883,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u28 Z1404 28),(R (R Z4913 u76 76) u78 78),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2247,(R Z5579 u124 124),Z2247,Z2247⟩,⟨(R (R (R Z3014 u106 106) u124 124) u126 126),(R (R Z7157 u40 40) u104 104),(R (R (R Z3014 u106 106) u124 124) u126 126),(R (R (R Z3014 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4322,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1659,(R (R Z5019 u76 76) u124 124),Z1659,Z1659⟩,⟨Z2369,(R Z5715 u124 124),Z2369,Z2369⟩,⟨(R u63 Z3265 63),(R (R Z7286 u18 18) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4656 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1867 u104 104),(R (R Z5136 u78 78) u124 124),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2621 113),(R (R Z5816 u124 124) u126 126),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3503,(R (R Z7801 u40 40) u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z139,Z3762,Z139,Z139⟩,⟨Z1264,Z4834,Z1264,Z1264⟩,⟨(R Z2134 u106 106),(R Z5489 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2860,Z6960,Z2860,Z2860⟩⟩,⟨⟨Z353,(R Z4024 u106 106),Z353,Z353⟩,⟨(R Z1471 u31 31),(R Z4961 u76 76),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2267,Z5605,Z2267,Z2267⟩,⟨(R u28 Z3080 28),(R (R Z7189 u18 18) u82 82),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z587,(R Z4418 u126 126),Z587,Z587⟩,⟨Z1751,(R Z5043 u76 76),Z1751,Z1751⟩,⟨(R (R Z2501 u104 104) u111 111),(R (R Z5737 u106 106) u126 126),(R (R Z2501 u104 104) u111 111),(R (R Z2501 u104 104) u111 111)⟩,⟨Z3319,(R (R Z7590 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R Z941 u20 20),(R Z4708 u126 126),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1913,(R (R Z5158 u78 78) u106 106),Z1913,Z1913⟩,⟨(R Z2671 u20 20),(R (R (R Z5852 u106 106) u124 124) u126 126),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3555,Z7835,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1071 u86 86),(R Z4747 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z1950 u40 40),(R (R Z5186 u78 78) u126 126),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2733 113),(R (R Z6755 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3829,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,(R Z4867 u126 126),Z1307,Z1307⟩,⟨Z2155,Z5533,Z2155,Z2155⟩,⟨(R u49 Z2929 49),Z7030,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4114 u76 76) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1506,(R (R Z4984 u76 76) u106 106),Z1506,Z1506⟩,⟨Z2338,(R Z5661 u124 124),Z2338,Z2338⟩,⟨Z3182,(R (R (R (R Z7241 u18 18) u40 40) u82 82) u104 104),Z3182,Z3182⟩⟩,⟨⟨Z693,Z4524,Z693,Z693⟩,⟨Z1812,(R Z5099 u78 78),Z1812,Z1812⟩,⟨(R u113 Z2534 113),(R (R Z5773 u106 106) u126 126),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3380,Z7724,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3677,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1156 88),(R (R Z4767 u78 78) u126 126),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1977,(R Z5436 u106 106),Z1977,Z1977⟩,⟨(R u22 Z2773 22),(R (R Z6864 u40 40) u104 104),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u22 Z263 22),Z3866,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1383,(R Z4899 u124 124),Z1383,Z1383⟩,⟨Z2230,Z5556,Z2230,Z2230⟩,⟨Z2977,(R (R Z7130 u40 40) u104 104),Z2977,Z2977⟩⟩,⟨⟨Z478,(R Z4168 u78 78),Z478,Z478⟩,⟨(R (R Z1547 u78 78) u86 86),(R Z5007 u76 76),(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨Z2357,Z5702,Z2357,Z2357⟩,⟨(R u63 Z3237 63),(R (R (R (R Z7265 u18 18) u40 40) u82 82) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4581 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1846,(R (R Z5120 u78 78) u106 106),Z1846,Z1846⟩,⟨(R u113 Z2572 113),(R Z5797 u106 106),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3452,Z7758,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3724,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4822,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2093,Z5460,Z2093,Z2093⟩,⟨(R u63 Z2826 63),(R (R Z6906 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3895,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u28 Z1413 28),(R (R Z4917 u76 76) u78 78),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2251,(R Z5583 u126 126),Z2251,Z2251⟩,⟨Z3018,Z7162,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z550 79),Z4338,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5025 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),Z5719,(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨(R u63 Z3269 63),(R (R Z7290 u18 18) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z4665 u106 106) u124 124),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1871,(R (R Z5141 u78 78) u106 106),Z1871,Z1871⟩,⟨(R u113 Z2632 113),(R Z5835 u124 124),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3521,(R (R Z7820 u40 40) u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z154,Z3767,Z154,Z154⟩,⟨Z1273,Z4839,Z1273,Z1273⟩,⟨Z2139,(R (R Z5493 u106 106) u126 126),Z2139,Z2139⟩,⟨(R (R Z2882 u24 24) u40 40),Z6989,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4042 u124 124),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1481,(R (R Z4965 u76 76) u126 126),Z1481,Z1481⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z5614,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u28 Z3087 28),(R (R (R (R Z7195 u18 18) u40 40) u82 82) u104 104),(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4444 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1761,(R Z5048 u76 76),Z1761,Z1761⟩,⟨(R u49 Z2509 49),(R Z5748 u124 124),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,(R (R Z7616 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u84 Z951 84),(R Z4720 u126 126),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1923,(R Z5162 u78 78),Z1923,Z1923⟩,⟨(R u84 Z2683 84),(R Z5864 u124 124),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3581,Z7845,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1084 22),(R Z4753 u78 78),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1958,(R (R Z5190 u78 78) u124 124),Z1958,Z1958⟩,⟨(R u113 Z2744 113),(R (R Z6759 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3837,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1333,(R Z4881 u124 124),Z1333,Z1333⟩,⟨Z2162,Z5538,Z2162,Z2162⟩,⟨(R u113 Z2943 113),(R (R (R (R Z7046 u18 18) u40 40) u82 82) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4130 u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1510,(R (R Z4989 u76 76) u124 124),Z1510,Z1510⟩,⟨(R Z2343 u111 111),(R Z5671 u126 126),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3195,(R (R Z7246 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨Z697,(R Z4528 u106 106),Z697,Z697⟩,⟨Z1817,(R Z5104 u78 78),Z1817,Z1817⟩,⟨(R u113 Z2538 113),Z5779,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3395,Z7731,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3688,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1162 88),Z4803,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2016,(R Z5442 u126 126),Z2016,Z2016⟩,⟨(R Z2800 u126 126),(R (R Z6868 u40 40) u104 104),(R Z2800 u126 126),(R Z2800 u126 126)⟩⟩,⟨⟨Z286,Z3875,Z286,Z286⟩,⟨(R (R Z1390 u92 92) u95 95),(R (R Z4903 u124 124) u126 126),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R Z2238 u111 111),(R Z5565 u126 126),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z2986,Z7135,Z2986,Z2986⟩⟩,⟨⟨Z483,(R Z4176 u78 78),Z483,Z483⟩,⟨(R (R (R Z1551 u78 78) u86 86) u126 126),(R (R Z5011 u76 76) u126 126),(R (R (R Z1551 u78 78) u86 86) u126 126),(R (R (R Z1551 u78 78) u86 86) u126 126)⟩,⟨Z2361,(R (R Z5707 u124 124) u126 126),Z2361,Z2361⟩,⟨(R u127 Z3248 127),(R (R (R (R Z7275 u18 18) u40 40) u82 82) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4620 u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1853,(R Z5127 u78 78),Z1853,Z1853⟩,⟨(R u49 Z2595 49),(R (R Z5801 u106 106) u126 126),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3458,Z7765,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1235,Z4826,Z1235,Z1235⟩,⟨Z2108,(R Z5471 u124 124),Z2108,Z2108⟩,⟨(R u127 Z2841 127),(R (R Z6911 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3994,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u28 (R Z1419 u20 20) 28),(R Z4952 u76 76),(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨Z2255,Z5588,Z2255,Z2255⟩,⟨(R u127 Z3056 127),Z7169,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4350,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5029 u76 76) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2454,(R Z5724 u126 126),Z2454,Z2454⟩,⟨(R u63 Z3273 63),Z7344,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4672 u106 106) u126 126),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1896,(R Z5148 u78 78),Z1896,Z1896⟩,⟨(R u113 Z2636 113),(R Z5843 u106 106),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3528,(R (R Z7826 u40 40) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3793,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1285,(R Z4847 u124 124),Z1285,Z1285⟩,⟨Z2143,(R Z5505 u126 126),Z2143,Z2143⟩,⟨Z2886,Z6995,Z2886,Z2886⟩⟩,⟨⟨(R u88 Z385 88),(R Z4061 u76 76),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1491,(R Z4970 u76 76),Z1491,Z1491⟩,⟨Z2300,(R Z5623 u124 124),Z2300,Z2300⟩,⟨Z3092,(R (R Z7199 u18 18) u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z657 79),(R Z4464 u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1770,(R (R Z5053 u76 76) u126 126),Z1770,Z1770⟩,⟨(R u49 Z2515 49),(R (R Z5752 u124 124) u126 126),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3328,Z7692,Z3328,Z3328⟩⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4730 u124 124) u126 126),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1931,(R Z5169 u78 78),Z1931,Z1931⟩,⟨(R Z2694 u124 124),(R Z5869 u124 124),(R Z2694 u124 124),(R Z2694 u124 124)⟩,Z3589⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29566 ok29566)
