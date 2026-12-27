import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s17561 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 9298239972726016966702) (lf 90119) (lf 90119)) (node (lf 3154468903) (lf 134148204068876) (lf 3154468903) (lf 3154468903)) (node (lf 6241869853) (lf 936857581392625734) (lf 6241869853) (lf 6241869853)) (lf 3342675)) (node (node (lf 9731956871) (lf 891817740988891178) (lf 9731956871) (lf 9731956871)) (node (lf 11437512781245968597014) (lf 1098959680724336660) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 7315742763) (lf 6862891436130552741904)) (node (node (lf 85835946946058649289785356) (lf 828753594659684360) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 680003) (lf 828753598149492774) (lf 680003) (lf 680003)) (lf 16577880247) (lf 981863889644470288)) (node (node (lf 57727112241189) (lf 81371108376588) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405666967751) (lf 846777892263657528) (lf 131405666967751) (lf 131405666967751)) (lf 3326211) (lf 1080956277062434856))) (node (node (node (lf 1089541) (lf 138546787582024) (lf 1089541) (lf 1089541)) (node (lf 385041) (lf 765693307493105684) (lf 385041) (lf 385041)) (node (lf 17181671632) (lf 1098992666073170000) (lf 17181671632) (lf 17181671632)) (lf 3228009)) (node (node (lf 1187982) (lf 945863686705791044) (lf 1187982) (lf 1187982)) (node (lf 991289) (lf 6936777502612443775012) (lf 991289) (lf 991289)) (lf 7449731119) (lf 8855193839290336739344)) (node (node (lf 188431) (lf 1098976173398310920) (lf 188431) (lf 188431)) (node (lf 113263053914246) (lf 1098969576329019430) (lf 113263053914246) (lf 113263053914246)) (lf 16846315707) (lf 6715389547731715719196)) (node (node (lf 101716168335525) (lf 91266713174028) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535523123217) (lf 9003002001051137835064) (lf 44535523123217) (lf 44535523123217)) (lf 3309861) (lf 783720898799976492))) (node (node (node (lf 4764803079) (lf 12818677768) (lf 4764803079) (lf 4764803079)) (node (lf 133602945163411) (lf 7674692292762348781588) (lf 133602945163411) (lf 133602945163411)) (lf 8929278100447367282850) (lf 3416479)) (node (node (lf 1220629) (lf 103358119641096) (lf 1220629) (lf 1220629)) (node (lf 7010609527555859234970) (lf 846766896878944292) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 17181843694) (lf 7600842263873569800208)) (node (node (lf 417827) (lf 936856480001851400) (lf 417827) (lf 417827)) (node (lf 7181295691) (lf 1098971775352242218) (lf 7181295691) (lf 7181295691)) (lf 9445872513900345000124) (lf 819740898920677404)) (node (node (lf 102816082649227) (lf 101162317971468) (lf 102816082649227) (lf 102816082649227)) (node (lf 119860928987282) (lf 936852083834486844) (lf 119860928987282) (lf 119860928987282)) (lf 3359031) (lf 1080958476085788716))) (node (node (node (lf 5033517067) (lf 860278799299035172) (lf 5033517067) (lf 5033517067)) (node (lf 4094107669) (lf 891794097328144404) (lf 4094107669) (lf 4094107669)) (lf 16040911047) (lf 774711505823563816)) (node (node (lf 12349259924) (lf 945837291111350280) (lf 12349259924) (lf 12349259924)) (node (lf 8389107741) (lf 936838889426518052) (lf 8389107741) (lf 8389107741)) (lf 16309182643) (lf 8855274904083629555728)) (node (node (lf 88859811084653856798556166) (lf 115455700910088) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315529797) (lf 7748524321546269409330) (lf 7315529797) (lf 7315529797)) (lf 1958079) (lf 774711502937882664)) (node (node (lf 3020201997) (lf 108858631045132) (lf 3020201997) (lf 3020201997)) (node (lf 12618104422856248573974) (lf 909834884116725828) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3293509) (lf 8855274920576303972398)))) (node (node (node (node (lf 1138821) (lf 100063611879478) (lf 1138821) (lf 1138821)) (node (lf 131403384938639) (lf 7231862348601457147924) (lf 131403384938639) (lf 131403384938639)) (node (lf 8389369885) (lf 1098987168515031110) (lf 8389369885) (lf 8389369885)) (lf 3490135)) (node (node (lf 13892706443) (lf 882810542271004722) (lf 13892706443) (lf 13892706443)) (node (lf 135801968418983) (lf 6936723459416915230756) (lf 135801968418983) (lf 135801968418983)) (lf 16846250187) (lf 702640712478588944)) (node (node (lf 103914386186389) (lf 1098969576328445960) (lf 103914386186389) (lf 103914386186389)) (node (lf 1728707) (lf 846767996659007526) (lf 1728707) (lf 1728707)) (lf 13872528070710259515448) (lf 1080943083460100112)) (node (node (lf 57728185999399) (lf 801730896981164044) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405532717199) (lf 7674728341350577111096) (lf 131405532717199) (lf 131405532717199)) (lf 3293449) (lf 981877083783987240))) (node (node (node (lf 4630585349) (lf 131949449314388) (lf 4630585349) (lf 4630585349)) (node (lf 368657) (lf 7305712375291212873748) (lf 368657) (lf 368657)) (node (lf 1990885) (lf 120953527664732) (lf 1990885) (lf 1990885)) (lf 3482023)) (node (node (lf 5570207763) (lf 909835989198389318) (lf 5570207763) (lf 5570207763)) (node (lf 12416630952) (lf 7674647265562168016932) (lf 12416630952) (lf 12416630952)) (lf 16175194287) (lf 6715389541134645952528)) (node (node (lf 1269903) (lf 101162049536008) (lf 1269903) (lf 1269903)) (node (lf 44535120453701) (lf 828755797172748330) (lf 44535120453701) (lf 44535120453701)) (lf 9298289549712696230074) (lf 774704903452196892)) (node (node (lf 101166412513444) (lf 936842186350477324) (lf 101166412513444) (lf 101166412513444)) (node (lf 7583965201) (lf 7305793462074738245692) (lf 7583965201) (lf 7583965201)) (lf 3227943) (lf 783720901215895596))) (node (node (node (lf 11208417415) (lf 105014500835340) (lf 11208417415) (lf 11208417415)) (node (lf 1089971177395601554) (lf 7305793440084505690132) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 7047258149) (lf 3539327)) (node (node (lf 10537312389) (lf 6979420168) (lf 10537312389) (lf 10537312389)) (node (lf 9224227823600260169882) (lf 7453367401470543560740) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 17181843664) (lf 783705508053106704)) (node (node (lf 1466531) (lf 1098986069003108360) (lf 1466531) (lf 1466531)) (node (lf 1053962173196812426) (lf 828760195219259442) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 1056879) (lf 1080949679992668188)) (node (node (lf 8633859947400709554314) (lf 936852081955274764) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327672045651) (lf 990895279363031100) (lf 64327672045651) (lf 64327672045651)) (lf 3359035) (lf 8855419034664868462636))) (node (node (node (lf 13624369291) (lf 105014367191076) (lf 13624369291) (lf 13624369291)) (node (lf 7852204053) (lf 909808495569223700) (lf 7852204053) (lf 7852204053)) (lf 15503777959) (lf 927836092177694764)) (node (node (lf 6107389979) (lf 1098959680723648520) (lf 6107389979) (lf 6107389979)) (node (lf 139100905906333) (lf 9002956954059747770404) (lf 139100905906333) (lf 139100905906333)) (lf 68727597867093) (lf 79172890853392)) (node (node (lf 127005338443943) (lf 134148204068872) (lf 127005338443943) (lf 127005338443943)) (node (lf 7315529741) (lf 909824988512075826) (lf 7315529741) (lf 7315529741)) (lf 1056893) (lf 7600842277067709333544)) (node (node (lf 7315234829) (lf 111057654333452) (lf 7315234829) (lf 7315234829)) (node (lf 138003542139091) (lf 936856481880997956) (lf 138003542139091) (lf 138003542139091)) (lf 3342663) (lf 1135002771931070510)))) (node (node (node (node (lf 1204359) (lf 1080977167783411784) (lf 1204359) (lf 1204359)) (node (lf 1071961176664227982) (lf 7748371182666264117268) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16980353181) (lf 990902975675990090) (lf 16980353181) (lf 16980353181)) (lf 3318163)) (node (node (lf 7600842263877932630150) (lf 882810542673657912) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651826838) (lf 747687705076613156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7584194667) (lf 6420223621556246741008)) (node (node (lf 103364630364308) (lf 846774590507466760) (lf 103364630364308) (lf 103364630364308)) (node (lf 15302435010) (lf 882796793678037030) (lf 15302435010) (lf 15302435010)) (lf 8389615707) (lf 6862945485923151052828)) (node (node (lf 7046766629) (lf 909817289648668684) (lf 7046766629) (lf 7046766629)) (node (lf 1071971074416656526) (lf 9002893914660080746552) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 3326229) (lf 1080956277062549544))) (node (node (node (lf 2483200005) (lf 12817891336) (lf 2483200005) (lf 2483200005)) (node (lf 925737) (lf 801722104780570644) (lf 925737) (lf 925737)) (lf 1990887) (lf 3424633)) (node (node (lf 12013707411) (lf 120959097733212) (lf 12013707411) (lf 12013707411)) (node (lf 11585104750433446281242) (lf 9002812838871671652388) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 16040911023) (lf 774698306516647952)) (node (node (lf 1564815) (lf 891816085010481160) (lf 1564815) (lf 1564815)) (node (lf 44535120453641) (lf 846770195682263082) (lf 44535120453641) (lf 44535120453641)) (lf 114852675792886373586534460) (lf 774704905868115996)) (node (node (lf 32438747504683) (lf 97863783038988) (lf 32438747504683) (lf 32438747504683)) (node (lf 132505178595473) (lf 882808888037507132) (lf 132505178595473) (lf 132505178595473)) (lf 3309867) (lf 8855274919476792344620))) (node (node (node (lf 40134926016521) (lf 108864469516300) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825623061) (lf 8117450179329202356244) (lf 3825623061) (lf 3825623061)) (lf 6778560549) (lf 878296495001272336)) (node (node (lf 1237127) (lf 747678904554258440) (lf 1237127) (lf 1237127)) (node (lf 4094124061) (lf 9002893903664964468772) (lf 4094124061) (lf 4094124061)) (lf 16577896691) (lf 819734302656217104)) (node (node (lf 125905692598437) (lf 108858899480584) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436432397) (lf 846774593728774194) (lf 5436432397) (lf 5436432397)) (lf 2105591) (lf 1080949679992782876)) (node (node (lf 3020251173) (lf 1098981670956531724) (lf 3020251173) (lf 3020251173)) (node (lf 64327135158293) (lf 7674737355146901635140) (lf 64327135158293) (lf 64327135158293)) (lf 3375425) (lf 7600878309163263246382))) (node (node (node (lf 1946296333) (lf 882810541465698342) (lf 1946296333) (lf 1946296333)) (node (lf 7852040213) (lf 936830093601931284) (lf 7852040213) (lf 7852040213)) (lf 62129453998121) (lf 1080958476085649452)) (node (node (lf 14698127515) (lf 828752495148040200) (lf 14698127515) (lf 14698127515)) (node (lf 138551150084252) (lf 90167202086948) (lf 138551150084252) (lf 138551150084252)) (lf 138554908754148) (lf 8043708236831480463376)) (node (node (lf 8486322024707362447522) (lf 801722100888010764) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7315628045) (lf 9002947954557074407474) (lf 7315628045) (lf 7315628045)) (lf 2105597) (lf 783718702192640040)) (node (node (lf 59927477723149) (lf 114356189265932) (lf 59927477723149) (lf 59927477723149)) (node (lf 138003407790235) (lf 990899677141106756) (lf 138003407790235) (lf 138003407790235)) (lf 3359055) (lf 9298086850338686091310)))) (node (node (node (node (lf 1597579) (lf 138546787287112) (lf 1597579) (lf 1597579)) (node (lf 7583686701) (lf 9002749779680795328532) (lf 7583686701) (lf 7583686701)) (node (lf 1810641) (lf 1098989367538319434) (lf 1810641) (lf 1810641)) (lf 3309923)) (node (node (lf 44531361882121) (lf 105015709368376) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120639543) (lf 7305676355290286866468) (lf 8120639543) (lf 8120639543)) (lf 8389500973) (lf 7600815242275805528080)) (node (node (lf 270359) (lf 945853783786012680) (lf 270359) (lf 270359)) (node (lf 1630279) (lf 936839989206581286) (lf 1630279) (lf 1630279)) (lf 16980599019) (lf 8855193845887406506012)) (node (node (lf 3825541129) (lf 1098968476816801804) (lf 3825541129) (lf 3825541129)) (node (lf 5436465225) (lf 909828287046959160) (lf 5436465225) (lf 5436465225)) (lf 3490079) (lf 6715398563727063498796))) (node (node (node (lf 13221666949) (lf 105015306240008) (lf 13221666949) (lf 13221666949)) (node (lf 3959873587) (lf 828743702544842772) (lf 3959873587) (lf 3959873587)) (lf 1925315) (lf 3539321)) (node (node (lf 12013756563) (lf 81365202731016) (lf 12013756563) (lf 12013756563)) (node (lf 103916399583387) (lf 828752498369429540) (lf 103916399583387) (lf 103916399583387)) (lf 7584194665) (lf 9297933711458680799248)) (node (node (lf 270353) (lf 103361072824328) (lf 270353) (lf 270353)) (node (lf 57729259970569) (lf 9002902914162754109482) (lf 57729259970569) (lf 57729259970569)) (lf 141304224522429) (lf 783712102841171996)) (node (node (lf 96218878664843) (lf 909828284765110284) (lf 96218878664843) (lf 96218878664843)) (node (lf 50033618231379) (lf 9002902924058358759484) (lf 50033618231379) (lf 50033618231379)) (lf 3375413) (lf 94566053642284))) (node (node (node (lf 9740205152083120300036) (lf 12818677772) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 7852236851) (lf 7453376399873705295892) (lf 7852236851) (lf 7852236851)) (lf 1892455) (lf 1080971122617221136)) (node (node (lf 12416376981) (lf 846758097832804360) (lf 12416376981) (lf 12416376981)) (node (lf 499757) (lf 9002902910864219226148) (lf 499757) (lf 499757)) (lf 16577880275) (lf 9297978747454954586128)) (node (node (lf 8412490009117514285188) (lf 114356189265928) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7315628107) (lf 7674728338052042227762) (lf 7315628107) (lf 7315628107)) (lf 2056431) (lf 6862963506918730334248)) (node (node (lf 24741897609229) (lf 990899676335603724) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135043605) (lf 9002902928456405270596) (lf 64327135043605) (lf 64327135043605)) (lf 3522881) (lf 819750797746552878))) (node (node (node (lf 3154255887) (lf 1098983323579875366) (lf 3154255887) (lf 3154255887)) (node (lf 11363716799950965997588) (lf 990873288862040084) (lf 11363716799950965997588) (lf 11363716799950965997588)) (lf 108807751456828358694338600) (lf 5637734435)) (node (node (lf 14698111115) (lf 909817289648668680) (lf 14698111115) (lf 14698111115)) (node (lf 499769) (lf 7231925408891845099558) (lf 499769) (lf 499769)) (lf 2023543) (lf 79170609250320)) (node (node (lf 1384489) (lf 891794094777597964) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929432590) (lf 97863783481394) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3195139) (lf 819747499211669544)) (node (node (lf 11611226276) (lf 120953259130892) (lf 11611226276) (lf 11611226276)) (node (lf 1126020317460381850) (lf 1098986069003403332) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3162451) (lf 95665565384750))))) (node (node (node (node (node (lf 155655) (lf 1135002771931463726) (lf 155655) (lf 155655)) (node (lf 96218744414351) (lf 134148204101644) (lf 96218744414351) (lf 96218744414351)) (node (lf 8389369941) (lf 9002947965552190685254) (lf 8389369941) (lf 8389369941)) (lf 3539285)) (node (node (lf 11745239183) (lf 105014769811498) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957927) (lf 1098959680724369428) (lf 101717107957927) (lf 101717107957927)) (lf 7181262891) (lf 702640711539064848)) (node (node (lf 85837127537679366701088780) (lf 882796790993436680) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1614019) (lf 7231970444888118886438) (lf 1614019) (lf 1614019)) (lf 16577781943) (lf 1080943082923016208)) (node (node (lf 2751782921) (lf 1098959680723648524) (lf 2751782921) (lf 2751782921)) (node (lf 114912858267791) (lf 9002857885863061717048) (lf 114912858267791) (lf 114912858267791)) (lf 3350935) (lf 92367030386728))) (node (node (node (lf 872488965) (lf 1080977168320561230) (lf 872488965) (lf 872488965)) (node (lf 925743) (lf 765693307761541140) (lf 925743) (lf 925743)) (node (lf 106994141370981130044981282) (lf 1098992666073202768) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309929)) (node (node (lf 13959831694) (lf 107764958167108) (lf 13959831694) (lf 13959831694)) (node (lf 8120639529) (lf 7231925407792333471780) (lf 8120639529) (lf 8120639529)) (lf 16175194347) (lf 756683910288834576)) (node (node (lf 778263) (lf 882806686598234120) (lf 778263) (lf 778263)) (node (lf 1035941177349128326) (lf 6936777505910978658346) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16846250203) (lf 6862963500321660567580)) (node (node (lf 101166412513444) (lf 1098969576328445964) (lf 101166412513444) (lf 101166412513444)) (node (lf 62127843434513) (lf 101162318364728) (lf 62127843434513) (lf 62127843434513)) (lf 3326245) (lf 783720898934194220))) (node (node (node (lf 4765048839) (lf 134153237331976) (lf 4765048839) (lf 4765048839)) (node (lf 133603213598867) (lf 846758100785922068) (lf 133603213598867) (lf 133603213598867)) (lf 1876069) (lf 3506557)) (node (node (lf 5704491029) (lf 107756703023112) (lf 5704491029) (lf 5704491029)) (node (lf 9224227824150620029098) (lf 846766897147379748) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16175186128) (lf 783705505637187600)) (node (node (lf 1351843) (lf 990899676335603720) (lf 1351843) (lf 1351843)) (node (lf 1053962173398212802) (lf 1098971775352274986) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1153060609606779068) (lf 8855274910680699322396)) (node (node (lf 129205167055019) (lf 1098979471933243404) (lf 129205167055019) (lf 129205167055019)) (node (lf 133055068520594) (lf 9002947960054632546364) (lf 133055068520594) (lf 133055068520594)) (lf 3408183) (lf 1135001672419541036))) (node (node (node (lf 11476787339) (lf 882810541331480612) (lf 11476787339) (lf 11476787339)) (node (lf 7852236857) (lf 9002902902068126203924) (lf 7852236857) (lf 7852236857)) (lf 16040911015) (lf 783720904101576748)) (node (node (lf 1269787) (lf 990873288056143880) (lf 1269787) (lf 1269787)) (node (lf 103916399599773) (lf 936838889694953508) (lf 103916399599773) (lf 103916399599773)) (lf 9224480056519836713138) (lf 79170474934288)) (node (node (lf 88859811120682653817520134) (lf 1098993765584617480) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436383245) (lf 891810589734125618) (lf 5436383245) (lf 5436383245)) (lf 1153058960071049406) (lf 9297933724652820332584)) (node (node (lf 7315234853) (lf 1098987168514752524) (lf 7315234853) (lf 7315234853)) (node (lf 1794139) (lf 9002920942854914785348) (lf 1794139) (lf 1794139)) (lf 3162439) (lf 95663149350958)))) (node (node (node (node (lf 1204357) (lf 1080963973643943990) (lf 1204357) (lf 1204357)) (node (lf 855780147877691534) (lf 7305649324896429572116) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16980353243) (lf 1098987168515063878) (lf 16980353243) (lf 16980353243)) (lf 3539287)) (node (node (lf 11745222791) (lf 891817741525762098) (lf 11745222791) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 7231871364596804927524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16846250155) (lf 8855139796094808195088)) (node (node (lf 121506572230805) (lf 93465736462344) (lf 121506572230805) (lf 121506572230805)) (node (lf 1613893) (lf 9002857875967457067046) (lf 1613893) (lf 1613893)) (lf 13872528070710259417144) (lf 9298239956233342550032)) (node (node (lf 57727112241161) (lf 828752495148040204) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532684431) (lf 8117450199120411656248) (lf 131405532684431) (lf 131405532684431)) (lf 3326217) (lf 1080956277062533160))) (node (node (node (lf 1409392645) (lf 1135039055815114836) (lf 1409392645) (lf 1409392645)) (node (lf 925741) (lf 7674647256766074994708) (lf 925741) (lf 925741)) (node (lf 1876163) (lf 134148204101736) (lf 1876163) (lf 1876163)) (lf 3252619)) (node (node (lf 5570453523) (lf 108864469827654) (lf 5570453523) (lf 5570453523)) (node (lf 1531963) (lf 7748434241857140441124) (lf 1531963) (lf 1531963)) (lf 16040943823) (lf 774698305577123856)) (node (node (lf 1564827) (lf 101162317971464) (lf 1564827) (lf 1564827)) (node (lf 57729259987013) (lf 7231970447087142141994) (lf 57729259987013) (lf 57729259987013)) (lf 2072701) (lf 774704903586414620)) (node (node (lf 12349415590) (lf 93465736462348) (lf 12349415590) (lf 12349415590)) (node (lf 62127843385361) (lf 7453367414664683094076) (lf 62127843385361) (lf 62127843385361)) (lf 3326247) (lf 9297942734051098345516))) (node (node (node (lf 13355901063) (lf 105014769303564) (lf 13355901063) (lf 13355901063)) (node (lf 1089973376418857106) (lf 7453367392674450538516) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 7852630117) (lf 734172510832263184)) (node (node (lf 85771907383428) (lf 7247855624) (lf 85771907383428) (lf 85771907383428)) (node (lf 1548349) (lf 7674728330355460833316) (lf 1548349) (lf 1548349)) (lf 1990771) (lf 9297942718657935556624)) (node (node (lf 1351717) (lf 936857579513495560) (lf 1351717) (lf 1351717)) (node (lf 8634058124478159274122) (lf 7231970451485188653106) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 974959) (lf 85769960620060)) (node (node (lf 8633913990596238000266) (lf 990895278289027084) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51132995624981) (lf 103361341620284) (lf 51132995624981) (lf 51132995624981)) (lf 3391803) (lf 1080958476622889004))) (node (node (node (lf 13624500363) (lf 860285396503117862) (lf 13624500363) (lf 13624500363)) (node (lf 4093943829) (lf 909808495837659156) (lf 4093943829) (lf 4093943829)) (lf 1108016365720617126) (lf 981879287706239020)) (node (node (lf 10537361555) (lf 747687700647411720) (lf 10537361555) (lf 10537361555)) (node (lf 103916332482716) (lf 990882084955062308) (lf 103916332482716) (lf 103916332482716)) (lf 8389599349) (lf 1134986279256653840)) (node (node (lf 100616656707719) (lf 134148204101640) (lf 100616656707719) (lf 100616656707719)) (node (lf 7315628101) (lf 9002920932959310135346) (lf 7315628101) (lf 7315628101)) (lf 8658034801) (lf 783718699776720936)) (node (node (lf 33538124849165) (lf 111057922768908) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510733439131) (lf 9002947964452679057476) (lf 121510733439131) (lf 121510733439131)) (lf 3375433) (lf 927837186521940014)))) (node (node (node (node (lf 1335431) (lf 119852807913544) (lf 1335431) (lf 1335431)) (node (lf 8781505959233624260750) (lf 8117306064141126238228) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 778331) (lf 990902975944425546) (lf 778331) (lf 778331)) (lf 3514795)) (node (node (lf 1187857) (lf 891817741928415288) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 747687705345048612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8389501035) (lf 6715371526736136437776)) (node (node (lf 120956816408724) (lf 882803388063301640) (lf 120956816408724) (lf 120956816408724)) (node (lf 13222035588) (lf 9002893904764476096550) (lf 13222035588) (lf 13222035588)) (lf 8389615675) (lf 756690504137375772)) (node (node (lf 31338833158153) (lf 936838887815544844) (lf 31338833158153) (lf 31338833158153)) (node (lf 1071971074416623758) (lf 891813888269008952) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3440925) (lf 1080956277599633448))) (node (node (node (lf 4630683653) (lf 105013292728328) (lf 4630683653) (lf 4630683653)) (node (lf 925713) (lf 9002812830075578630164) (lf 925713) (lf 925713)) (lf 1892547) (lf 3449251)) (node (node (lf 14161191059) (lf 1098999268176199772) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648939) (lf 6936804524210208047140) (lf 103916399648939) (lf 103916399648939)) (lf 16040714415) (lf 8043555114444149587984)) (node (node (lf 104463940632718) (lf 909830483788398600) (lf 104463940632718) (lf 104463940632718)) (node (lf 57729259986953) (lf 9002857878166480322602) (lf 57729259986953) (lf 57729259986953)) (lf 139105067245757) (lf 9297933718055750565916)) (node (node (lf 90068884478223274941366282) (lf 1098976173398310924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16174948497) (lf 882808888305942588) (lf 16174948497) (lf 16174948497)) (lf 3326251) (lf 9297996777246626889772))) (node (node (node (lf 9740061023700435124228) (lf 111063492804620) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7852204083) (lf 882786897804951572) (lf 7852204083) (lf 7852204083)) (lf 16443547845) (lf 878297594512916496)) (node (node (lf 1499287) (lf 765693303332175880) (lf 1499287) (lf 1499287)) (node (lf 8389107771) (lf 7453376408669798318116) (lf 8389107771) (lf 8389107771)) (lf 16846332147) (lf 819734302790434832)) (node (node (lf 125905424130181) (lf 1098987168514752520) (lf 125905424130181) (lf 125905424130181)) (node (lf 6241738821) (lf 9002857882564526833714) (lf 6241738821) (lf 6241738821)) (lf 2105583) (lf 1080949680529866780)) (node (node (lf 4094009387) (lf 891820483057057804) (lf 4094009387) (lf 4094009387)) (node (lf 64327672045637) (lf 8117459212916736180292) (lf 64327672045637) (lf 64327672045637)) (lf 3408193) (lf 819750795330633774))) (node (node (node (lf 3020038157) (lf 990896932522786854) (lf 3020038157) (lf 3020038157)) (node (lf 11363716799950966112292) (lf 9002947938064399990804) (lf 11363716799950966112292) (lf 11363716799950966112292)) (lf 66527500509225) (lf 1080971124496269356)) (node (node (lf 12550627475) (lf 846766893925957640) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 1098968476817358884) (lf 1564859) (lf 1564859)) (lf 16913441010) (lf 8855364976076177129488)) (node (node (lf 8486285992611741450374) (lf 828743699054886924) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695823) (lf 945853785262669874) (lf 1695823) (lf 1695823)) (lf 2105585) (lf 9297942731852075089960)) (node (node (lf 103915460059301) (lf 114356457701388) (lf 103915460059301) (lf 103915460059301)) (node (lf 1126020867820241098) (lf 990899677409542212) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3408207) (lf 95663283666990)))) (node (node (node (node (lf 1335443) (lf 131948912230472) (lf 1335443) (lf 1335443)) (node (lf 385065) (lf 747678908983590932) (lf 385065) (lf 385065)) (node (lf 2105565) (lf 945870277937086544) (lf 2105565) (lf 2105565)) (lf 3342691)) (node (node (lf 5435957261) (lf 891820491177246788) (lf 5435957261) (lf 5435957261)) (node (lf 3825655849) (lf 7674611236765148987428) (lf 3825655849) (lf 3825655849)) (lf 110016824881924623630630956) (lf 756683907872915472)) (node (node (lf 270351) (lf 990889780730806280) (lf 270351) (lf 270351)) (node (lf 47834058006599) (lf 9002956955159259398182) (lf 47834058006599) (lf 47834058006599)) (lf 16980599003) (lf 756690507358601244)) (node (node (lf 7046897705) (lf 828753594659684364) (lf 7046897705) (lf 7046897705)) (node (lf 7583965263) (lf 936849884542795832) (lf 7583965263) (lf 7583965263)) (lf 3178789) (lf 6862972516317008347180))) (node (node (node (lf 13221798021) (lf 105015708942344) (lf 13221798021) (lf 13221798021)) (node (lf 63225878437907) (lf 7231970434992514236436) (lf 63225878437907) (lf 63225878437907)) (lf 1925283) (lf 3187075)) (node (node (lf 14161240211) (lf 90162369495048) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393259) (lf 828752498637864996) (lf 138001394393259) (lf 138001394393259)) (lf 8657969261) (lf 6715398548333900709904)) (node (node (lf 303139) (lf 103361341259784) (lf 303139) (lf 303139)) (node (lf 57729796874249) (lf 936842187961401386) (lf 57729796874249) (lf 57729796874249)) (lf 139104664395965) (lf 8855220867485170778140)) (node (node (lf 129204361732267) (lf 936849882931986444) (lf 129204361732267) (lf 129204361732267)) (node (lf 102158438020455122562727954) (lf 909830486070214716) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 3391797) (lf 1135001672419442732))) (node (node (node (lf 1138699) (lf 134153237331980) (lf 1138699) (lf 1138699)) (node (lf 3422855189) (lf 7674737328758622568468) (lf 3422855189) (lf 3422855189)) (lf 7047274567) (lf 774708756574732316)) (node (node (lf 1237141) (lf 882786895388639240) (lf 1237141) (lf 1237141)) (node (lf 499741) (lf 909817291662245924) (lf 499741) (lf 499741)) (lf 16577880243) (lf 837748700360425488)) (node (node (lf 1026913085091496068) (lf 114356457701384) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6241738765) (lf 882803390479368242) (lf 6241738765) (lf 6241738765)) (lf 2056383) (lf 774711499716657192)) (node (node (lf 59926403964965) (lf 107759119400972) (lf 59926403964965) (lf 59926403964965)) (node (lf 12544308438262509764628) (lf 7674755369545411149892) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3547567) (lf 9297978763947629002798))) (node (node (node (lf 5301739535) (lf 860285396771553322) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 990873289130475540) (lf 1499191) (lf 1499191)) (lf 1925227) (lf 6198808649475800924176)) (node (node (lf 14698373275) (lf 90166933094408) (lf 14698373275) (lf 14698373275)) (node (lf 1441222253529727008) (lf 801732000385220646) (lf 1441222253529727008) (lf 1441222253529727008)) (lf 8121147479) (lf 1080943082922999824)) (node (node (lf 2751782949) (lf 909808493555515404) (lf 2751782949) (lf 2751782949)) (node (lf 114912858300615) (lf 1098976173398753330) (lf 114912858300615) (lf 114912858300615)) (lf 3219847) (lf 927833887450136616)) (node (node (lf 12617883818) (lf 120953527566348) (lf 12617883818) (lf 12617883818)) (node (lf 1810525) (lf 1098986069003436100) (lf 1810525) (lf 1810525)) (lf 3195219) (lf 1135002771931185198))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 100063611781174) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403384971431) (lf 6567779561946705330196) (lf 131403384971431) (lf 131403384971431)) (node (lf 6241820701) (lf 945864780378947654) (lf 6241820701) (lf 6241820701)) (lf 3359063)) (node (node (lf 13892722831) (lf 105014769844266) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957911) (lf 6272640672762163413028) (lf 101717107957911) (lf 101717107957911)) (lf 16040943819) (lf 7600761199080276983824)) (node (node (lf 85837127663781805736280084) (lf 91266444738568) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630403) (lf 7453331373773036159014) (lf 1630403) (lf 1630403)) (lf 135805928259766) (lf 79172890968080)) (node (node (lf 7046766631) (lf 747687700647411724) (lf 7046766631) (lf 7046766631)) (node (lf 131405666967695) (lf 7305793459875714990136) (lf 131405666967695) (lf 131405666967695)) (lf 3178761) (lf 1134999473396187176))) (node (node (node (lf 1409359877) (lf 131948912230484) (lf 1409359877) (lf 1409359877)) (node (lf 7583686673) (lf 6936777493816350752788) (lf 7583686673) (lf 7583686673)) (node (lf 1892581) (lf 990907373990936658) (lf 1892581) (lf 1892581)) (lf 3342697)) (node (node (lf 1704081) (lf 107764958199876) (lf 1704081) (lf 1704081)) (node (lf 8120639529) (lf 7305712384087305895972) (lf 8120639529) (lf 8120639529)) (lf 16175194343) (lf 9297915697060171284496)) (node (node (lf 10551960966120767406094) (lf 891813885987192840) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 126457193447558) (lf 7231925411090868355114) (lf 126457193447558) (lf 126457193447558)) (lf 16846250171) (lf 774704902646890524)) (node (node (lf 101166412513444) (lf 828755793682972684) (lf 101166412513444) (lf 101166412513444)) (node (lf 7583965257) (lf 1098979471933636664) (lf 7583965257) (lf 7583965257)) (lf 3162407) (lf 8043564137036567134252))) (node (node (node (lf 11208351879) (lf 105013292728332) (lf 11208351879) (lf 11208351879)) (node (lf 837769598262853778) (lf 846758101054357524) (lf 837769598262853778) (lf 837769598262853778)) (lf 7315726437) (lf 3359103)) (node (node (lf 10182981046450943836164) (lf 108856348868616) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227824150620029082) (lf 9002857874867945439268) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 140753663541456) (lf 783705505771405328)) (node (node (lf 1368227) (lf 107759119400968) (lf 1368227) (lf 1368227)) (node (lf 981897982089117834) (lf 7231952437086679138354) (lf 981897982089117834) (lf 981897982089117834)) (lf 1139548161054572732) (lf 85767544700956)) (node (node (lf 6862972516324592599178) (lf 882808885621522444) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1089990970752647314) (lf 945859282820808764) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 3424567) (lf 1080958476085805100))) (node (node (node (lf 13624270987) (lf 891817740586237988) (lf 13624270987) (lf 13624270987)) (node (lf 3825508373) (lf 7674755343157132083220) (lf 3825508373) (lf 3825508373)) (lf 16577781959) (lf 878297596391964716)) (node (node (lf 3959660571) (lf 81370839941128) (lf 3959660571) (lf 3959660571)) (node (lf 139100906021037) (lf 9002947946860493013028) (lf 139100906021037) (lf 139100906021037)) (lf 2007157) (lf 79170609152016)) (node (node (lf 100617059377319) (lf 1098999263142838280) (lf 100617059377319) (lf 100617059377319)) (node (lf 7315628113) (lf 9002902918560800620594) (lf 7315628113) (lf 7315628113)) (lf 8658067577) (lf 6862972514117985091624)) (node (node (lf 4094009357) (lf 936859778536783884) (lf 4094009357) (lf 4094009357)) (node (lf 104576584825608357357895706) (lf 8117504248913009967172) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3211591) (lf 1080959575597318190)))) (node (node (node (node (lf 1335429) (lf 1080963974181027894) (lf 1335429) (lf 1335429)) (node (lf 1071961176664260774) (lf 7453223277486374420500) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832853149) (lf 936859780415881290) (lf 14832853149) (lf 14832853149)) (lf 3391835)) (node (node (lf 13892706439) (lf 105015306682418) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651925158) (lf 7453232293481722200100) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15772246187) (lf 9297861653864642740240)) (node (node (lf 121508719730843) (lf 1098971775351734280) (lf 121508719730843) (lf 121508719730843)) (node (lf 5704851525) (lf 7674728331454972461094) (lf 5704851525) (lf 5704851525)) (lf 13872528070710125199416) (lf 6346436651858344083484)) (node (node (lf 3825541157) (lf 846766893925957644) (lf 3825541157) (lf 3825541157)) (node (lf 1071971074416656582) (lf 882806689014251576) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3293453) (lf 92367030485032))) (node (node (node (lf 2483134469) (lf 131949449314390) (lf 2483134469) (lf 2483134469)) (node (lf 7583670289) (lf 8117369114535909539860) (lf 7583670289) (lf 7583670289)) (lf 1876131) (lf 3375481)) (node (node (lf 10134659219) (lf 111063493083210) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487979) (lf 801730900605157412) (lf 33539064487979) (lf 33539064487979)) (lf 16040943791) (lf 7600833256674315042832)) (node (node (lf 1237135) (lf 1098979471933243400) (lf 1237135) (lf 1237135)) (node (lf 40136939708425) (lf 7453331375972059414570) (lf 40136939708425) (lf 40136939708425)) (lf 68727329366077) (lf 8043555121041219354652)) (node (node (lf 12349415588) (lf 1098971775351734284) (lf 12349415588) (lf 12349415588)) (node (lf 16174948559) (lf 7674728343549600366652) (lf 16174948559) (lf 16174948559)) (lf 3162411) (lf 8855256905078282829868))) (node (node (node (lf 13356032135) (lf 105015306240012) (lf 13356032135) (lf 13356032135)) (node (lf 8929061901273685835922) (lf 7674728321559367811092) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 7315693637) (lf 756694357259911184)) (node (node (lf 5838921751) (lf 134148203315208) (lf 5838921751) (lf 5838921751)) (node (lf 499771) (lf 882795693897973796) (lf 499771) (lf 499771)) (lf 7852679251) (lf 819734301850910736)) (node (node (lf 88255274378863047984037892) (lf 945864778902454280) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436432453) (lf 7674692309255023198258) (lf 5436432453) (lf 5436432453)) (lf 14093889000144529899614) (lf 1080949679992766492)) (node (node (lf 8633913991695749628042) (lf 103361072824332) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135158341) (lf 1098981670956892220) (lf 64327135158341) (lf 64327135158341)) (lf 3522875) (lf 9298239971626505338924))) (node (node (node (lf 1140957195) (lf 860288695038050342) (lf 1140957195) (lf 1140957195)) (node (lf 7852236837) (lf 9002920916466635718676) (lf 7852236837) (lf 7852236837)) (lf 66528037642313) (lf 1080958476085461027)) (node (node (lf 10537361547) (lf 765702099425329160) (lf 10537361547) (lf 10537361547)) (node (lf 138551150198956) (lf 990882085223497764) (lf 138551150198956) (lf 138551150198956)) (lf 8121131093) (lf 927820693713305616)) (node (node (lf 100617059360903) (lf 738671705165299724) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241689613) (lf 7748569357542543196210) (lf 6241689613) (lf 6241689613)) (lf 1056889) (lf 783718699910938664)) (node (node (lf 59927477723173) (lf 1098989367538040844) (lf 59927477723173) (lf 59927477723173)) (node (lf 138003542139083) (lf 8117513256112264724548) (lf 138003542139083) (lf 138003542139083)) (lf 3457353) (lf 8855364992568851546158)))) (node (node (node (node (lf 1204363) (lf 131948912214088) (lf 1204363) (lf 1204363)) (node (lf 385069) (lf 738671709728833556) (lf 385069) (lf 385069)) (node (lf 778327) (lf 111057923014730) (lf 778327) (lf 778327)) (lf 3162467)) (node (node (lf 1140973577) (lf 909832140437930040) (lf 1140973577) (lf 1140973577)) (node (lf 1515577) (lf 6789167521225479897124) (lf 1515577) (lf 1515577)) (lf 8389533805) (lf 6862945479326081286160)) (node (node (lf 120958896808090) (lf 891810587452260360) (lf 120958896808090) (lf 120958896808090)) (node (lf 125357547602052) (lf 9002902911963730853926) (lf 125357547602052) (lf 125357547602052)) (lf 8255135803) (lf 756690504942682140)) (node (node (lf 57728185999397) (lf 90166933094412) (lf 57728185999397) (lf 57728185999397)) (node (lf 1071970524325265550) (lf 9002902921859335503928) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3490077) (lf 9298239969427482083368))) (node (node (node (lf 4630814725) (lf 105014500835336) (lf 4630814725) (lf 4630814725)) (node (lf 11216124825265393434640) (lf 7231952420594004721684) (lf 11216124825265393434640) (lf 11216124825265393434640)) (lf 1892515) (lf 3473785)) (node (node (lf 12013723795) (lf 12818677864) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648923) (lf 7231952429390097743908) (lf 103916399648923) (lf 103916399648923)) (lf 8855513644349823500462) (lf 8855211853688846254096)) (node (node (lf 2214830097) (lf 936852081955274760) (lf 2214830097) (lf 2214830097)) (node (lf 57729796874309) (lf 7674728333653995716650) (lf 57729796874309) (lf 57729796874309)) (lf 139105067049149) (lf 6862972507520915324956)) (node (node (lf 90068884532266470469812234) (lf 846777889042399244) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131955422773392) (lf 9002893916859104002108) (lf 131955422773392) (lf 131955422773392)) (lf 3211569) (lf 927836086473392172))) (node (node (node (lf 79791760605864921497911300) (lf 120959097602060) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4094058533) (lf 882786898073387028) (lf 4094058533) (lf 4094058533)) (lf 16443547813) (lf 819734300642795536)) (node (node (lf 12282159251) (lf 801722100888010760) (lf 12282159251) (lf 12282159251)) (node (lf 4094124061) (lf 891802893152731172) (lf 4094124061) (lf 4094124061)) (lf 16443662547) (lf 8855256889685120040976)) (node (node (lf 774711505958748292) (lf 111057922768904) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7315480645) (lf 7305793456577180106802) (lf 7315480645) (lf 7315480645)) (lf 2105535) (lf 9298239962830412316700)) (node (node (lf 3020251149) (lf 909834881834975244) (lf 3020251149) (lf 3020251149)) (node (lf 51132995510293) (lf 891820485338775620) (lf 51132995510293) (lf 51132995510293)) (lf 3440961) (lf 819750795464851502))) (node (node (node (lf 80999653353768227677749252) (lf 105014501376038) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11363716799950966112276) (lf 8117513229723985657876) (lf 11363716799950966112276) (lf 11363716799950966112276)) (lf 108807751488355205487820840) (lf 1135001675037114412)) (node (node (lf 14698111123) (lf 882795691481792520) (lf 14698111123) (lf 14698111123)) (node (lf 1564855) (lf 1098968476817391652) (lf 1564855) (lf 1564855)) (lf 16443654372) (lf 927820696129224720)) (node (node (lf 8486322021408760414342) (lf 846758097832804364) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100948774286038799349235726) (lf 990889781536456754) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3162371) (lf 819747495990444072)) (node (node (lf 103365704237220) (lf 1098992666072973324) (lf 103365704237220) (lf 103365704237220)) (node (lf 1126020867820241050) (lf 9003002007648207601732) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3440975) (lf 1080959575597416494)))) (node (node (node (node (lf 1597587) (lf 131949449314376) (lf 1597587) (lf 1597587)) (node (lf 3154452497) (lf 747678909252026388) (lf 3154452497) (lf 3154452497)) (node (lf 17248788689) (lf 990906274479308880) (lf 17248788689) (lf 17248788689)) (lf 3178857)) (node (node (lf 5435957257) (lf 909834889686761540) (lf 5435957257) (lf 5435957257)) (node (lf 8120639543) (lf 765702103586127908) (lf 8120639543) (lf 8120639543)) (lf 1957999) (lf 756683908007133200)) (node (node (lf 221207) (lf 97863514603528) (lf 221207) (lf 221207)) (node (lf 98531217785703672605851654) (lf 91266713714726) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16980598971) (lf 9297915703657241051164)) (node (node (lf 7046766601) (lf 846767993437601804) (lf 7046766601) (lf 7046766601)) (node (lf 5436465169) (lf 936849884811231288) (lf 5436465169) (lf 5436465169)) (lf 3195173) (lf 783720897994670124))) (node (node (node (lf 1105927) (lf 107764957872136) (lf 1105927) (lf 1105927)) (node (lf 102816619585683) (lf 7305757411287486660628) (lf 102816619585683) (lf 102816619585683)) (lf 1990851) (lf 3219847)) (node (node (lf 14161436819) (lf 91262015340552) (lf 14161436819) (lf 14161436819)) (node (lf 102816351084699) (lf 9002839860469435924516) (lf 102816351084699) (lf 102816351084699)) (lf 7584194641) (lf 6862972500923845558288)) (node (node (lf 319523) (lf 1098981670956531720) (lf 319523) (lf 319523)) (node (lf 12101424440460528091144) (lf 936842188229836842) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 1153060609606975708) (lf 783712105122873372)) (node (node (lf 102815948431499) (lf 990893079265738764) (lf 102815948431499) (lf 102815948431499)) (node (lf 133605361344659) (lf 9002920938456868274236) (lf 133605361344659) (lf 133605361344659)) (lf 3424565) (lf 8855364991469339918380))) (node (node (node (lf 2885787659) (lf 860278798225293332) (lf 2885787659) (lf 2885787659)) (node (lf 7852154917) (lf 8117459186528457113620) (lf 7852154917) (lf 7852154917)) (lf 7047274535) (lf 878296495806578716)) (node (node (lf 1515671) (lf 891794094777597960) (lf 1515671) (lf 1515671)) (node (lf 1024061) (lf 909817291930681380) (lf 1024061) (lf 1024061)) (lf 16846315731) (lf 7600896307069098344464)) (node (node (lf 1026915284114751620) (lf 1098992666072973320) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7315480589) (lf 882803390747803698) (lf 7315480589) (lf 7315480589)) (lf 2023663) (lf 774711500521963560)) (node (node (lf 59926403964941) (lf 107759387836428) (lf 59926403964941) (lf 59926403964941)) (node (lf 12618104422856248672326) (lf 8117477227315245695044) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3178821) (lf 7600896323561772761134))) (node (node (node (lf 5301985295) (lf 860288695306485802) (lf 5301985295) (lf 5301985295)) (node (lf 11437512781245968695334) (lf 9003001981259928535060) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 8255283307) (lf 6346382602065745772560)) (node (node (lf 8043618171440365453450) (lf 90167201529864) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 565315) (lf 6936804525309719674918) (lf 565315) (lf 565315)) (lf 8121147447) (lf 79172890951696)) (node (node (lf 31338833174565) (lf 936830091722391564) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405666967755) (lf 1098976173398786098) (lf 131405666967755) (lf 131405666967755)) (lf 3285391) (lf 92364614467624)) (node (node (lf 12617883812) (lf 1098999263142838284) (lf 12617883812) (lf 12617883812)) (node (lf 6241869909) (lf 7748569368537659473990) (lf 6241869909) (lf 6241869909)) (lf 3277139) (lf 981880384332185646))))) (node (node (node (node (node (lf 1106053) (lf 1080963973643927606) (lf 1106053) (lf 1106053)) (node (lf 131403384971407) (lf 6936714443421567451156) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725718556701) (lf 108858899759174) (lf 68725718556701) (lf 68725718556701)) (lf 3424599)) (node (node (lf 11745222795) (lf 860288695843356722) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669491) (lf 6789149506826970382372) (lf 135802102669491) (lf 135802102669491)) (lf 16040943787) (lf 702640712344371216)) (node (node (lf 85837127663781805736280076) (lf 91266713174024) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663171) (lf 7674692302657953431590) (lf 1663171) (lf 1663171)) (lf 66528306077753) (lf 1134986279256768528)) (node (node (lf 31338833174537) (lf 765702099425329164) (lf 31338833174537) (lf 31338833174537)) (node (lf 113813078204559) (lf 7453367412465659838520) (lf 113813078204559) (lf 113813078204559)) (lf 3211529) (lf 92364748783656))) (node (node (node (lf 2483101701) (lf 1080983764853276756) (lf 2483101701) (lf 2483101701)) (node (lf 368681) (lf 7231925398996240449556) (lf 368681) (lf 368681)) (node (lf 1925349) (lf 9003002015344788996178) (lf 1925349) (lf 1925349)) (lf 3244397)) (node (node (lf 1204243) (lf 1098986074036666436) (lf 1204243) (lf 1204243)) (node (lf 12416639145) (lf 7453286336677250744356) (lf 12416639145) (lf 12416639145)) (lf 16175194319) (lf 6420241635954756255760)) (node (node (lf 1269911) (lf 936849882931986440) (lf 1269911) (lf 1269911)) (node (lf 1035941177349128326) (lf 6936804527508742930474) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16846119099) (lf 7600833263271384809500)) (node (node (lf 11342758052) (lf 846770192460890124) (lf 11342758052) (lf 11342758052)) (node (lf 5436416017) (lf 1098979471933669432) (lf 5436416017) (lf 5436416017)) (lf 3211559) (lf 8855220876281263800364))) (node (node (node (lf 13355835527) (lf 105014366601228) (lf 13355835527) (lf 13355835527)) (node (lf 1089973376620322978) (lf 9002857866071852417044) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 7047258181) (lf 3383707)) (node (node (lf 10537312403) (lf 114354578096136) (lf 10537312403) (lf 10537312403)) (node (lf 9224227824150619963546) (lf 7305793448880598712356) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 140753663541456) (lf 8855220860888101011472)) (node (node (lf 1400995) (lf 107759387836424) (lf 1400995) (lf 1400995)) (node (lf 1053955576127045770) (lf 828760194950823986) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1153060609204125884) (lf 981870486714122268)) (node (node (lf 8633913991695816810658) (lf 909830483788398604) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 51132995625029) (lf 990895279094595644) (lf 51132995625029) (lf 51132995625029)) (lf 3522871) (lf 94566053756972))) (node (node (node (lf 11476885643) (lf 105014367158308) (lf 11476885643) (lf 11476885643)) (node (lf 7852204069) (lf 8117477200926966628372) (lf 7852204069) (lf 7852204069)) (lf 16577781927) (lf 837764099630121004)) (node (node (lf 6107144219) (lf 81371108376584) (lf 6107144219) (lf 6107144219)) (node (lf 139100906021021) (lf 8117513238520078680100) (lf 139100906021021) (lf 139100906021021)) (lf 8389566579) (lf 1080943082922901520)) (node (node (lf 96218610196615) (lf 7248609288) (lf 96218610196615) (lf 96218610196615)) (node (lf 6241787917) (lf 7748542335944778924082) (lf 6241787917) (lf 6241787917)) (lf 8658067569) (lf 783718698971414568)) (node (node (lf 7315365933) (lf 990902974870536204) (lf 7315365933) (lf 7315365933)) (node (lf 121510733439179) (lf 936856481612562500) (lf 121510733439179) (lf 121510733439179)) (lf 3260743) (lf 95665565270062)))) (node (node (node (node (lf 1138823) (lf 1080966172667183162) (lf 1138823) (lf 1138823)) (node (lf 1071961176664260750) (lf 7674584206371291693076) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 139103053766813) (lf 8117513259410799607882) (lf 139103053766813) (lf 139103053766813)) (lf 3490139)) (node (node (lf 13892968591) (lf 105015306715186) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925142) (lf 7674593222366639472676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1126030764498567338) (lf 6346436645261274316816)) (node (node (lf 121508719730837) (lf 828760191729549320) (lf 121508719730837) (lf 121508719730837)) (node (lf 97926681115941660810297348) (lf 882796793409601574) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8389615731) (lf 6420223628153316507676)) (node (node (lf 2751766537) (lf 882795691481792524) (lf 2751766537) (lf 2751766537)) (node (lf 936862535504150670) (lf 882806689282687032) (lf 936862535504150670) (lf 936862535504150670)) (lf 3490065) (lf 1134999473396285480))) (node (node (node (lf 4630618117) (lf 1135039055815180400) (lf 4630618117) (lf 4630618117)) (node (lf 335889) (lf 801722104512135188) (lf 335889) (lf 335889)) (lf 1925351) (lf 3408249)) (node (node (lf 10403094675) (lf 1098992671106433104) (lf 10403094675) (lf 10403094675)) (node (lf 11584825526706189451290) (lf 801730900873592868) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 16040911055) (lf 774698306382430224)) (node (node (lf 1564823) (lf 882808885621522440) (lf 1564823) (lf 1564823)) (node (lf 57729796874311) (lf 7674692304856976687146) (lf 57729796874311) (lf 57729796874311)) (lf 114852675792889672121417788) (lf 8855211860285916020764)) (node (node (lf 1400875) (lf 828760191729549324) (lf 1400875) (lf 1400875)) (node (lf 14027448465) (lf 8117450201319434911804) (lf 14027448465) (lf 14027448465)) (lf 3195179) (lf 819749698234925100))) (node (node (node (lf 891803995751956615) (lf 107764957872140) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 3825623077) (lf 7748515297854340235284) (lf 3825623077) (lf 3825623077)) (lf 7852564549) (lf 774708755769425936)) (node (node (lf 1237139) (lf 738671705165299720) (lf 1237139) (lf 1237139)) (node (lf 4094124077) (lf 882795694166409252) (lf 4094124077) (lf 4094124077)) (lf 7718199347) (lf 7600878292670588829712)) (node (node (lf 95119098552453) (lf 108858631045128) (lf 95119098552453) (lf 95119098552453)) (node (lf 7315529803) (lf 846774593460338738) (lf 7315529803) (lf 7315529803)) (lf 2105595) (lf 85769960718364)) (node (node (lf 1417261) (lf 103361341259788) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 1098981670956924988) (lf 46734814781461) (lf 46734814781461)) (lf 3350935) (lf 1135001672419835948))) (node (node (node (lf 1946263563) (lf 860290894061338662) (lf 1946263563) (lf 1946263563)) (node (lf 7852236821) (lf 936830093333495828) (lf 7852236821) (lf 7852236821)) (lf 66528037642281) (lf 1080958479508570156)) (node (node (lf 12550643867) (lf 801730896981164040) (lf 12550643867) (lf 12550643867)) (node (lf 138551150198940) (lf 9003001990056021557284) (lf 138551150198940) (lf 138551150198940)) (lf 8389566549) (lf 927820693847523344)) (node (node (lf 6715398561535624495238) (lf 765693303332175884) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7315431437) (lf 936846586276347954) (lf 7315431437) (lf 7315431437)) (lf 17249050865) (lf 8855220874082240544808)) (node (node (lf 59926403915789) (lf 990906273405468684) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510733373595) (lf 9002956971651933814852) (lf 121510733373595) (lf 121510733373595)) (lf 3539273) (lf 927837188803641390)))) (node (node (node (node (lf 1335435) (lf 8053751880) (lf 1335435) (lf 1335435)) (node (lf 3154485265) (lf 738671709997269012) (lf 3154485265) (lf 3154485265)) (node (lf 778319) (lf 1098989367538286666) (lf 778319) (lf 778319)) (lf 3195235)) (node (node (lf 1140957193) (lf 945860937456959544) (lf 1140957193) (lf 1140957193)) (node (lf 466999) (lf 6936741473815424745508) (lf 466999) (lf 466999)) (lf 7584194605) (lf 756683907067609104)) (node (node (lf 120958896808084) (lf 909824986230177800) (lf 120958896808084) (lf 120958896808084)) (node (lf 125357547602052) (lf 909818391442309158) (lf 125357547602052) (lf 125357547602052)) (lf 16980599027) (lf 8043537106642709839900)) (node (node (lf 57727112224777) (lf 90167201529868) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712209) (lf 8117477220718175928376) (lf 1712209) (lf 1712209)) (lf 3522845) (lf 1134999473396580392))) (node (node (node (lf 11074183301) (lf 105014769303560) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 828743702276407316) (lf 1466419) (lf 1466419)) (lf 1990891) (lf 3506553)) (node (node (lf 14161207443) (lf 134153237332076) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393267) (lf 7453313358275015016484) (lf 138001394393267) (lf 138001394393267)) (lf 1974385) (lf 774698308798349328)) (node (node (lf 270365) (lf 990895278289027080) (lf 270365) (lf 270365)) (node (lf 44535120437257) (lf 891806191956049962) (lf 44535120437257) (lf 44535120437257)) (lf 141304224719037) (lf 783712101901647900)) (node (node (lf 102816082665643) (lf 882806686598234124) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728595) (lf 891816087292264508) (lf 1728595) (lf 1728595)) (lf 3244337) (lf 1080958476085690412))) (node (node (node (lf 9740205152082650513412) (lf 12818645004) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4094058517) (lf 9002893894868871446548) (lf 4094058517) (lf 4094058517)) (lf 15369543845) (lf 837759150552727568)) (node (node (lf 12282159239) (lf 828743699054886920) (lf 12282159239) (lf 12282159239)) (node (lf 8389107771) (lf 891802893421166628) (lf 8389107771) (lf 8389107771)) (lf 16443662515) (lf 819734305072136208)) (node (node (lf 1026915284316102818) (lf 945870276460675080) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5033730061) (lf 7453367409167124955186) (lf 5033730061) (lf 5033730061)) (lf 2056439) (lf 6420241649148895789096)) (node (node (lf 7315234859) (lf 936856480001851404) (lf 7315234859) (lf 7315234859)) (node (lf 64327672045589) (lf 891820485607211076) (lf 64327672045589) (lf 64327672045589)) (lf 3506497) (lf 8855256906177794457646))) (node (node (node (lf 1171471) (lf 105014501408806) (lf 1171471) (lf 1171471)) (node (lf 11363716797751540088852) (lf 9002956945263654748180) (lf 11363716797751540088852) (lf 11363716797751540088852)) (lf 108807456308923179341512744) (lf 1080971124630487086)) (node (node (lf 12550627467) (lf 891802890870751240) (lf 12550627467) (lf 12550627467)) (node (lf 1564847) (lf 6936777503711955402790) (lf 1564847) (lf 1564847)) (lf 16913440996) (lf 9298086833846011674640)) (node (node (lf 8486322024707295297670) (lf 882786895388639244) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929465358) (lf 990889781804892210) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3187075) (lf 8855256902879259574312)) (node (node (lf 103365704237220) (lf 990907372917112844) (lf 103365704237220) (lf 103365704237220)) (node (lf 1126020867820175514) (lf 107759388131396) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3490127) (lf 1080959575597432878)))) (node (node (node (node (lf 7158066364012550996100) (lf 1135039055815114824) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583686697) (lf 6936741465019331723284) (lf 7583686697) (lf 7583686697)) (node (lf 2105553) (lf 114356457898064) (lf 2105553) (lf 2105553)) (lf 3211625)) (node (node (lf 82209907356971112272592904) (lf 936856487451033668) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 466985) (lf 765702103854563364) (lf 466985) (lf 466985)) (lf 7584211023) (lf 8043537100045640073232)) (node (node (lf 778267) (lf 97863783038984) (lf 778267) (lf 778267)) (node (lf 126457663250626) (lf 1098969576328986662) (lf 126457663250626) (lf 126457663250626)) (lf 16846315739) (lf 6420241642551826022428)) (node (node (lf 57728185999369) (lf 91266444738572) (lf 57728185999369) (lf 57728185999369)) (node (lf 62127843434569) (lf 990893080339775544) (lf 62127843434569) (lf 62127843434569)) (lf 3227941) (lf 7600842279266732589100))) (node (node (node (lf 2617319431) (lf 108864469516296) (lf 2617319431) (lf 2617319431)) (node (lf 133603213631667) (lf 7453331363877431509012) (lf 133603213631667) (lf 133603213631667)) (lf 1990819) (lf 3391869)) (node (node (lf 7748434236364146507923) (lf 101158827950088) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260109995) (lf 7231970443788607258660) (lf 138001260109995) (lf 138001260109995)) (lf 7584161873) (lf 783705504831881232)) (node (node (lf 352291) (lf 891820483057057800) (lf 352291) (lf 352291)) (node (lf 6107553867) (lf 93465736970282) (lf 6107553867) (lf 6107553867)) (lf 1153060609606975676) (lf 9297942725255005323292)) (node (node (lf 129205167038635) (lf 101162049536012) (lf 129205167038635) (lf 129205167038635)) (node (lf 133055538421954) (lf 936852083566051388) (lf 133055538421954) (lf 133055538421954)) (lf 3506485) (lf 927836089292013612))) (node (node (node (lf 5033271307) (lf 882810540257738772) (lf 5033271307) (lf 5033271307)) (node (lf 7852154901) (lf 891794097059708948) (lf 7852154901) (lf 7852154901)) (lf 6912794663) (lf 837759151358033948)) (node (node (lf 1515669) (lf 936830091722391560) (lf 1515669) (lf 1515669)) (node (lf 4094009373) (lf 9002920925262728740900) (lf 4094009373) (lf 4094009373)) (lf 16846315699) (lf 837748701299949584)) (node (node (lf 1368103) (lf 990907372917112840) (lf 1368103) (lf 1368103)) (node (lf 6241787973) (lf 9002893911361545863218) (lf 6241787973) (lf 6241787973)) (lf 2023615) (lf 8855211866882985787432)) (node (node (lf 4094009381) (lf 1098986069003108364) (lf 4094009381) (lf 4094009381)) (node (lf 12618104422856248672278) (lf 909834883848290372) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3195205) (lf 837765193974366254))) (node (node (node (lf 9731956875) (lf 882810541734133802) (lf 9731956875) (lf 9731956875)) (node (lf 11437512781245968695318) (lf 81371109064724) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 7315742795) (lf 6420169578360718196752)) (node (node (lf 1286173) (lf 1098968476816801800) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 828753597881057318) (lf 581699) (lf 581699)) (lf 7986667575) (lf 1134986279256752144)) (node (node (lf 22542605918217) (lf 81370839941132) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912858300559) (lf 7231970454783723536440) (lf 114912858300559) (lf 114912858300559)) (lf 3293443) (lf 981877083783888936)) (node (node (lf 1433647) (lf 7248609292) (lf 1433647) (lf 1433647)) (node (lf 51133398294557) (lf 936857581124190278) (lf 51133398294557) (lf 51133398294557)) (lf 3293523) (lf 1080959576134516782))))))
set_option maxRecDepth 524288 in
private def p17561 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16062f085808c8316cc2cc463f919e0f4447f463d810e082a31dc0bd09c2092a319c0070022032a315c6190a6118a60a28c5e8c3f04fc645424185ea090230dc2f5190112c617b84b088f30ccc23c461397ca27ba308c14918610d6e1ae835a8c1f00a463c45db85ee322217fc2ff0c3d104e1a78c60836704fc0d94163827a058a0b0c13d02c10c7617f831c87cb104c1f24377882e0dda2ecc5db0bb117362ed85cc8b8f176c2e341258c2604922cac6130b2917de30985f68b9f184c307458f8c26163a002c5cf0009168e2e785a28b17173c2c5457f8c2215fa2c6c6110b1917fe30885fe8bdb18a42f645bd8c6616f2303c6330c0d1866320863e8c1b190430645cb8c82172a2ddc6410b75185e32386168c0b191c30245f18c8e17c22e4c6470b91170632385c08b6f18ac2db45b58c7a16d230ac63b0c2915d631d85748bf318ec2fc454d8c92153230bc6450a99108e30b84228c2b185421145998c36108a2c0c619084504962cc8124800b1604002457f8afe00122bcc579000915d62ba8004992700e462343dd882a0f721efc41507bd0f8620a83e086eb105c1ba4379882e0de21ddc3010775321e1798c9298e70bcc6434c4f890631ca61cc307187130f617b8c4e89ef103c61e43c180720c4a106c2f70419084e17b821282b7050c0ad4155828605520abc14302ad07160a381c48393051c0e441c7828e071a188c30306210d2e183834a868b0c1c1a24343860e0d0a1dfc14909ed0a3617a828c85230bd4148429385ea0a4a184c309077d0b2617982c885870bcc16142c185e60b020bac14502e905c60a2817082ef05140bb41cb828e072a122c149048909260a48248864b0c241e0416f828a05ba182c30506490a2e17a828a851f0bd4147424d82920932123c149048d092e0a4824a839b051c0e64323860a0c8a18fc305063d0c861828320868f0c1c1a34349860e0d221e2c309078930ce1838c329357051c4d54ca388aa31a2638c14318e131760a48c5c862f00e418b4ca1821204ca64fc43109e1182630986088b8b18cc2e24c9d8952130264dc0ef022132660b78171000e10940ad40f981f2313264bc08b010e007a187c2fd061d0f0e18483c2992b10940ac4bed87a22fb22cbc5db0b2d324e28e82c2984f1294251844097eb0bd4069828a8c6318cc31849ed86aa0dbc4f6496388ae258a1e7ca7d17ea0f3c6134c918aa2155c29e43c389c20f0a647c56f0a7d0f0e05e83c298bf15bc62f846708810b1617982c4991b049c0704c8b8902017421181b30c3616ce2e785b288cf119c2318562991306dc1614c878a3a0b1262fc56f18bd321618483c288f3116c020847900ae320e31185898c221622640c0d3052131fe21181630b06186a163c2f3058d31f6179851d058d31ee07781149357123403581ca84230bdc108415d828611540ae49a79356269c0eb89ce9357079c0e989aa972f07945cb49e7888e11e2258c20d096212b422041b5827e01740da435993ce0d644ec835513f50d664f3835906a6277263cc339088e0c3a1acc35913cf27ac4f3836b13a931de04d809d117d267e0ce8183133d31d6483818512cd0d6e1ad835717e531ce09f80610369178630885e098e3115c01d815a98df115427849658a7613ca2c8c5cf0b21258e01d815892bf257c1eb83cb12c5257e4af83d112c914a621784310a5130362348c0c820b030c0824c6d8ad20bea635c5ad0b3531a60a1803702b5319e2c385de98cb00a401189d6864f0c14023808f064d090600f80d504820a3a61cc0f101da0d1228bc5190a2e11020acc14302b105ce0a28172981b051461c4bdb93ca2fa46308bda93cb27941ab835513e52796606836f13c9318e28d840f0a8531861ae835513ad16ae04785aa983b25044ad836f118d2f965f28be906da27ca5f2c36b06e2275a4f7c9ef183a0dbc5f24c5f8946158a62ec4e1017a092262dc4d109e931662ce85878c7a161a62bc04100ad31560cb8c2c98a710ac212832298a30ae409946278c56189a0a6c02f027e0764228814c989f12a41084c4d8a360fd22fec5fd03c6078446545fd917607a447e44c9860e17f206cc0d90265130e2618553099117f6246806b068d178e5c081a1161102be22084b509a6158a056c0af015a04ca2d2c5fd0b4916ae2598390841f0bdc107454789660e522a2c5450a9e151a2c1c5830b5515de2bb85e28bfb18ec30e431786060c5a2d6c63b0b5915f62be85fc8c3f116c18e457b8af6187a2f2c57b0bc90c4e1818312862b0c0c22b83148b4f18f42d34c4b88ae2fda18bc453062d082e17b820a988331044ca4c498c761692623c303062931160a1815c988702cc0654c4188ae276a06ac0d701aa007a61fc0d1019e007a61ec51b187703c41fa4c39809a05d227bc0b1049113ce27b842909e51de61508297053e1de261bc1e303c207444d54c3595ea07a44cc4b9783d207545984b87970e2e2c1ab8b96970f0d6c1b68b86986703b4078834897932f245cc836f170d2f261ae8357171d272e4e589cf06da2f224e5c36f06d6272a616c13b029919de0a28431047e05da32ccc2d0cee088432c4c318162007c21e824a985f088c35ec2330d7930b611182330ca500c60228049026500ae11182330d910096012802b0046009c4b6402b804a233c01688b8804b009401580311175) (ReplayFast.packedGroup 6 0x11e60ac8451108e05e401e8151028205be0148861107e05bc23c804108b600a417e84f50996015c2c2858b0aee1854312831d068211dc1b984b90bc111e642d850708f105be020845b0052218441f816f13ce11dc28380570b0a15dc18e837307360dbc1b683570bc222bc20c88b28bc30bd417b84f5086210dc0bb800f10d905be01488710c4505664238861113620f40208333033e04bc0ac86230b12213c0118880825f051417a82f7193100f6423845110c207140978179034200f444d883d00820ccc0ac86230b1205bc010805682df21fc44885610aaa05744538507114a130425c81d70f950566430889b107a0ccc22d817908a211dc25c88a4807b218441f8159025e068401e802902f2315c02c809710a104be17a82f702de001c424403d907600f422a8c45006e20cc4348251107100f641d812f108622a46568867007a218441f884902f2279c31185e1061e0f644314867804200cc431c833188a10a462c82531071212617a82f7192a05c241fc32b067220fa0acc58b0c4a056443082f505ee109422a817102f206840a6886306de22dc42488aa90c7214442d88498a0e33d20a6c8991126116c0a6415982b20684622812f1959056617a82f702de001c0ac41c585e60bd417b81c710920712228c4511146113445a4451888a111c452403590de00d42288449088e218a228c8a308a2219a01ac86f006a20d267cc2210ead316617982f501620932454c8430a0e20ea440c09700a921d621b84f08aff01742bf40b389aa02cc642486985e60bd417b8247048a10c4008817690cb0bcc17a88a71926222201ac035108f228c45a836f10ad00d601a883d08b321041b78830829b224c1958878807b218422d883e806b00d40cb8846806b21840a6889b10ca22ac01a8355115100d619c803510c233e444081db185a16842ce85890af612e417a82f708ee11640bb803d00ad05360a6884790c621a41b7884690e30104438414d88b60ccc02088610ac204c4013814d114a316443a859b0b42167443f85770b1215ec67c82ff00aa11dc1ca8093096e0e8c1da889e98b330b40f7884e829b009c1998c59029a0dbc4358c2d03b6212a435c333008221aa0a6c02706660104442886b029a216262cc45b18b233e4456835710b133e617982f719ef123403581cc98b30dbc1aa8c5900d6214a62cc2f305ee07140e78c2d0b3a15ec43cc4b908ed21de2c5805690eb01040ed887390d630b2438c58900ad21be41a831105ee0bd42128177000e0c4a436c3471159179e21783468afb15f42f3486b98b2015a2bfc57f0b41218617a82f710bb11a40268176909310bc007817689c30dec264431588a60c4205ec0bd09c20932051c3b101450ab601d831483a7074c15687b2906b21cc42e883510d621ba41ac87310c221dc2b081310aaa21240f48835014221d4260809709721ad4174884910ee21742b081310aaa20d405088750982025c25c868b01861bea430c87719ee218443682f305da053c0a8884906de311c438486b85e60bd4137825710f221ac649c4d7048d21ce43b8cf910f20bd41798cd310d633ec43982f319ee218443682eb02a221241b78c9310e121ce43b82f505e6334c4358cf919fa043c424837110e533f643c8cfb84b221ba67cc877062e21c41b7884899ef21b40a581a699eb0cac22d89e699e304bc070486d99e221ac17a886d10c2093c67a486d99e221ac67b887904be094c42e80df10d933de678886b05ea328c42e825119eb0aa44364cf388aa056a678c2f305ea091c1228cd30852135c005885d02b621e4138886099df0b746364ced828e051410644db89be136a675c4fd04720a6413e410780e204d40834ce98aa21574260452781f6149c1fa4ce780fe020400f4c7d85ca31f2672cce5033a063c55c4ce5925206444784ce383d2078c4ca4ce195e207844ff4c1388da1e5a5eec4fb0a1102ee1ac835b17ba0dbc60940b7817602dc0994cdf85e603bc0994cbd81de0b1a255c1c9095632f21c9c4b3011e0e4a665c0cd1995337614b86d699b7135c27a43ff81ce0ffc0824cd599aa03d41224cd9807e058a666c4b31999335662e8cd5048d335e24581ca99ab137c1fa4cd1819a3342669c0b10489334620a84ff047209fc2e3854c80f301ec03c87ee999f325c1084ccd811e0842665c4ff04fd332627780c314f9329665285f4998f15442a98cc2998b15ec2114cc182ca0834105855d1981330e0b28211198304b41484645811e191265fc57f0b6114861798520997b12341c84cbb884e10dc27a460d837a183265cc1070b2a175a4f7c57113dd159e2ac85668c1b08f400f40eb81d603b400f45f38c1a17ca65bc56f098132d619f84a106ed148629082c509b7136c2b14cb3806e3112292c525058d32c628d840b0a8532be2b98c9c995b00dc0704cab836e153c2a982c70252159a30cc6190ba532a62b984c0994f0324063801e994b181c1f044ad8416084425681ca8a2b320405043e58a2a0cfc1f24c8b80fa0de2644c0830141320609680e098f313fc630c0cd07c1317e069828e986310a412445cf8766130a121c52101e6090c1644567836e083a297c4950ace10240738511067e14bc2e783e497cb07340fc49ef88221082324c0f107ed190e23483048b9f173c32146478106083a24fc49f06360de2322c4b3041d)) (q (ReplayFast.packedGroup 6 0xbfe17f834106d229921a0c3c90832299a17fc19703de30b42cd857707920d1c1b9831d06d20c1452e841914b506d65418a1714d606d41a3859b06e615dc18e82fe85570d741558a8285ff0c1453042ab879229ec1a8841914e106d60cb82ab027b09745184005884a26044b68983032e06d4182886b12f1000e2138443084a00840058009000e0c043078005027a000c4c0896d130604ec26681b50b3615dc1a0897b08fe185422d82fe86830d1c1b9831d05ff0c144bc41b5832e10a4221826d04ba30b44ba897103b606d44b74003884e110c212830100062a0c50b84cd0276065c1828a610666010417f85850b3601540398c2c85ff116c2bb8615063a0d041b9834714d50aae61681eb03b2291451181b58566092a001c427088610941b480031432283c0da8a0b0b5a0d7450641b5899a0c0422d83330cf20d741b88a0d14260d241a38373063a1794211849308162062001c369032e07bc616859b0aee000c539835d14da0d1c1bd8373063a298a001c19703de30b42ce857b0b3604ec18084cd00060d740da830514b1000e266819703de30b42cd85f90aee0da41a4834707c60dcc1dd8003060a20cc52d841906e229720dac45b066618542488476827b0c04037c8e7119e23a445c84cd027610a4221825d04da099c46a88d911ae0924125828305560acc46888d308ba120432081b4800b10a4213800b0012001c0548005099a01bc13888fd117609bc479813d0c0216cc12f88ef04960aac15981b511d904f61dd83e306920d7447c406f8852110c037813d04e21334054827b04be0da42138aa905fe17ec2f2835d154e0d1c1bd8373154a0c7622d833300820c7217fc3bb07c60d241ae8aa684f7097c557413d884a09c413d8179033e062c09e8abb02ea2a4a09ec4cd015210a4213842504de30c4125818b033e0bfc2be85b10bfe0eec1f18305069204f22bec5910506339217fc33300820d742c08349068e0f8c1b983bb0afa0bfa2c0cab705062a3213dc425088609c426680a90852109c180826f04d20924125827b0bd2180431283bb07c60c141a4813d08b60ccc020831d08ee19e419f859909222b7209ec13d15ad09ee155827b0b66160c2c0859105062aec55981b505662a522c8c2ab152606d454482b3150906d624081dd036904f61ae8ad280df1334180813d00dd05d614181748b03117466c413d84e209bc13482490496265c4c6898b04f60a0c1598985130e04f422e818b007e120463f41638b061662037c25f04e22622002c4290886008400580051332233403780c584b626ca037c99904ca270c501819704d6092412589d104f60a0c15989a3135a117401f81db02c616046164005815210a4010800b0602001457a896b0276065c1328ba704b62df4135824904962f3c13d828305662c845a1845d007e01740b185a70af1001621484430042002c00288ff00db07bc12d826b124224f4036824b12120aac15981810caa2432036c26504920a0c496400586d202a42148427088610940108009060201b4572835d15be0d1c2d6837315b2116c1998041063a19e42f48591000a01bc062406d815200840058007027607bc0cb8c2d04ca166c2d0858904b609ac036803f00820c145ca8b65162a20d6141824880db15dc010800b000e0c042ba805d00be20d4125806d06660c1459c82b3177101b60368054906b00240038b6b068e0dcc1828b6510670ccc17f460f8852110c010800b0602188c05488330aff30ac5798a0112d207bc09d80210016096c13582650c1e2dec5e68ba50506092c58f82b302fe00fc5a0857f185920ce010800b106609c45784833885220cc1388c40906702a4180827111f6097c1378269155a2b0455c824904960a0c15582b315222a7409e803f0902077402e8cbf0369188e53f8a81142a23944bf81ef04ba09b41338623145e290c51b824b05060aac1598a1b144205fc32ac481185a31ac0da462384ba0924517460f84b609245bd45e180d201ac16345ad884e10941bd83230b53003c1a3458b82c208d42db85a88b03169c2ce44cf8ada0bec265c44f0a1111461aa8858889f176431c444d884e21d2225c04f003d08ee23d885b0476211417982f5048a091c21b82f7002a073426588590896213c1ec82fd006a04f442584811062215c307845d0b01112e226844f08962292226c2f305ea11442268c93116d120e265824688f70bcc17a8c9288b300541224451846e219211dc2f305ea334a0b7c437048d05661bd83b4829b07bc61641418676116c020847700aa0e8c18e412f80aa320c23b40ab8c3a11da030c45b08ed016e26a8c84807b00a41878c6700a900d6437883510c20bd417b803508a2211c01e81cf02b204bc0bc81a11122224c43482fd107e116c4438141029a016c23d842f086e18540bb84cf0022116202dc861112620ec0208141112200a417e82f505ee016c4498577063a0dcc2d6814105e60bdc0e6816f068e21f430a889500c2313c11d857480b7016c007801502ee10c42ba80ab08b3321444b414d8c3a05320b7c2f305ee0734449887d063a120c1b98347112905660a282f505ee32640ac845910d221844238561026215540b7888b098222ac25c80a110a2025c23cc2f305ea1b8411c86d482df00f4434815102f2211c0ac845102620bd423c80a1109a05bc04b82970ca9) (ReplayFast.packedGroup 6 0x9340d3824d15ea2b0c21484270f9e180414183bf04de285a3e7cac304b209bc5578301142d09360bc84270ab2154c22b8455034214fc1268655097e212c426883b0bba1f3c4a3895506ae232a3e7c45708aa06841268655097e212c426855902f2154c29f883b084e177421487cf17f609641378b5d10b629523e7c03f08520ce4428825904de1f3c1ab89b11302216e15383be8f9f05e422189eb012e00f427784ed0f9d215e09480a090a32fec60c8357140520ee2218c2312b62fa401f833913e6029404b883b0d712136214884d0c7a214442b835717f609641378b5d0602295242bca0304b209bc4d88301130118f6213842506fa26ac25a863d068d214660c825904de2da41808a6a909b308c12c826f16de0c04538484b8852109c58c8b211622212c2ee8b1706ae2682425c25904de2bec1808a1c849b15642a984550a7e115c0bc829508862ecc2f18bcf12760ce401f824d178212fc04e87cd107713bc01e424d884e093459888330bba20aa419c9ab1057273c1ab8bba849b08042ba8097139d00ce019824d097220cc0c2819d1056079c0eb8a890c1e2a5a415c8f31076114c415884586c20da44c7482b88a6109c16687b110562a2c54783550bba2a3241dc5590aa614fc3e6852d11fd20ce321875e849b00cc419824d097e190c41d424d8066190c12640ab8aea312411680aa8aeb00a419c803f07c615d402a424d80662b8c56184270ab2154c126853f08a62b3c16687590cf317742efcadd06ae265a2eec55906fa17841a3424d8066212456140338ab2154c22a853f08ae00cc25c824d03ce21243e68623030a14b44158b1306de268a126c033097215642a984550a7e09340f4830f030a267430789a6861f12643ca424d8972115c3af8185033a0934581836f1339093631f84551056093449e88d904be2442019c84505b218fc22a845708862ecc5e78a45108600cc1ec830f0bba177c624857b0cf2212c584845d0c82086423b484b8c7e291422a8bcf1056093412f8b50908b15642a984550a7e18fc4228849030a212c311882b164209bc50e484b908a15642a984550a7e08c4424c2dd0ec518963b182d30eb203bc312484588ae2ecc42186790eb5210e19c893a907f2c0c41ec3350f6d20ee3af8833833a23f2415c429084e15643078601058e0a0c05c82488cf3067449d46558ab2154c22a853f05ba1f32321c64303ce07944cb4643931a07a4561464187c624ea307c427084a183a31fc03702a918963b182e10e19188e3e682d30f61187e30f81e703ca27ca30fc9c903d22f02307c20502e6003c0e446018ab20b0c16282050bff019c0e441c7840a071a126c429084a0a0c0ba8011049907760ee861e848310f41204099888a0262203cce319c105362038cc8805b00b40a643e580fa32d2074c0e907c9127e1cf849e8b37050c64c41b383ba06ca240c0d70b350eee01383ba8153034c054418d99ca06340cd88fa8367017424081b28bf70f9c1a445f9806e043c06545e5815a032a198c4fd04fd0cbe198833b065e2532198cc05066225822e5c04b064116ce0938112869712141a545b188c20c8a2d0c0470265166e0b582908b1706646724589810204ca194c59b0652162c19985888653166c1948941065e25122cdc5a10b16166c2c445a1865224fa2cdc58b06762f422c4c58917cd162e19b858a82c311740b045998b32096c1388b708b3329cc12e8a2a8b23164412e825b14c51646514827116c916362c68b7b04e228ba2c6c25d04b62a022c5c339065a2ffa2c4c33b06622f52194c32912b20cac4a54329866a0ca44a7458589b6092a2c1c085026509d611c827487df01a41f783488b03154c2ac853c8aff06dc63e457d88aa13d22bacc490b091336141824688eb331423a449189da20aa23fc2010b15108e016844903c2064461643e388ba00fc0c581608777112462a434189ae0c06058824a85ff002c19242ab81620b2417741db89ae092a0ecc6310a15057615982ea828300dc0ae413b85d2150a062c04d0c8502a615382908133067443c40438086058203ac5cb056101b6036825d04be233a036c8d504e223ba02fc0050621014e28d83f2804312341a44005807600e4010800b0012001c18584430852114c001800507a20aac000896b0c7e01b44664001800e00240058021000a0f44155800100a6280a02cc2e903f9014e1e8844307962664213842513fa065c0298c2d0b3615dc2d085890b3a15ec02c830513c501660a0841913e9014e0e781db03da26b44e881cb05660312000c0070012002c010800507960f440008af515de10641b48ae48003001c004800b004200141e882ab084e110c21281970002014c60c834706e6017c616859b0b4215dc2c4831d18160dec611833b0132016202fc009039e07ac0ec8bcf1686072c159825b16f9014e0f0805f07a2065c09d80a90042001c1808c2d0b3615d402083051815000600380090016008400283d10556065c22181ef185a16842c4858d012e030c029800100e90aae054842908860c042bf406f810a0282002c4290886188c180800500dd06d606e8132800b10a42138443084a001415581b505fe2864536819703de0d1c61683730b3615dc18e8a6306f60da453942ff884e110c21282ff141a0d1c0ce837306d2283c2d68a0b0666010418e88770bd1))) (q (q (ReplayFast.packedGroup 6 0x2640aa8377052a12ec16584ab096608cc35682a70d5213f411981750a16046c31b85f70d56127c358417585f6175431881750a190dde2ef822319121ea2129c31b07c105561428162813b088c1188756813300f422a8457097202643e582a1013a124c496409f89fa142204ec4b90bc6124c5c84099806600f40aa84b90f960a9c3d684fd050a15b425c82950cda19c41658443093a1ad411081390f4e0bec25985d70ba21ef42c785f7082e185c04c839d00f6027c1ae8376813311f403d84b9013a0de422d83330132187431086150c4e143c24d4155897203663af822f01570a1435a403d815600f45d180d905421f2a06cc03d17461154615842b01b2054c0aa825304d22de453f80b119ce02820aacba30542177a06ccba302aa00dc1348a7e807b03640bc81a1163a259c01f85dd0c02024c3e584551856312c22185590aa613b4275803d0f9a0cdc29e8419183d18064b386b5012e27fa2eec28508aa1774615417589da08cc35740d988aa30ac212863f02aa29fc00389ff12ce025c142868f0306097c58e817516f102ae06c80ab0f96115c1508b8f1256178e19c87b6815703640558285850a139e09680a0877f0ccc19c8bd680ab320c02a40ab8f961ad421284550156068422b8221077e124e27687c0815718fc3af8155030a0674003896b120e02ac47340d981b2139c249450784461e72249c4550aa612fc2ac85df0a0e124c2f0c4190a79124e2ef8493054213ac5d345df84661ada283cb9d0a0e308a06cc0d90342115422b85df09cf322427345df895607fc1df85dd84661adc27686ae89cf088c3d4846d0f3912ae11182330d4d124e11986b88827067463a43bf97f62c84501896b030a025c2ba40d982c6088c1188c890ead02ae12f8175123d00ce01980d901550b1e0b280a881b3036422a8453159a0dbc4ca4285884e10942b088570142160c04184b481b315642a9853f01b20a140f382c70f9a14b457942c781b20a14579852d058d0c3e27e850a858f15642a9853f03ce088c3d58233058d0a1606c8ac082c708cc118868e81b30a142ac85530a7e036432a80d9092a088c1198163058f322435c40d988ae0362142c1e903ce273206ccbb106de2732055c0331796036405582f91745036622a8af0815700cc5e580ab01b22bc20cdc083041503662ac85530a7e30ac06c81a1085215842ac8655099a088c0b1819b040e0b7416d826f04b21ccc53f8b7901de0efc142813283370b1c094820a82c70b743d540d983ca27fa055c03317962bc431f8c2b04de29fa019c0330156058c06c80ab0066058c2ac85530a7e075c0f384b903360c3c10a84930356081420944938ffe03dc40044139666141c24c882e861f079c0f489b4833715740eb81e709720c3c0cd8793053a141c3bb8b3301a6183c148430f83ae079c25c8b270c1e2bf40c2830e82c712e4213816308a611542558ab3156a139c0d2883b082608140e4806b0925139e22a84ab15661d7c0c28a870c1e104c41d44ab88aa066c0d6875e87131ad40e9c2210f4d058e25c85530ab214fc3e687cb01ee0be42968655157903de27582a1170502ae05580d9015600cc0b182d90aba10ac2148559179e2e04283819b03a6054c129826916a2291405883010492120400f80f7058e070411582150ffd074e1158792815700cc055816395860be455d40ab8aa6109c2ac855d08ae115429f80ab0956195426684bf09ce177417c8b8f17320d5c4e040ab8aa611542ac853f0156058c0e983890ebe1d84236875a89cf0be45ce44cd85ba0b343d944ab979e2e0428387cb04460a5c3d487af02ca186a1c4c18503362c020e9c4550aa602ac2ac853f0c1e0b1c312819b033a24aa0b1c62304621d8c169875881572f3c5c0850703361d82019c0330156058c32180ab0066058c0f381e9084e115c0d081d30712177423ac9c706aa27121c4c1e703d2187c1b089c483a7079c0f489c506c2187c31e8355138d058e25c842702c60e240e98453108a11d42ee849315920d744c7449386de0d544c8447595960dbc4c944138ab232f416d872e83a70e2421385590aa614fc3e681d30a5a104c2ee8adf06ba2662209cae506d226621c4c38908a620ec55f836f13190e262ac85530a7e1f3431181d3958a13bc3e04163897219b43388179084e110c2ac855308ae11540d086550a7e1f3424984750826074c2f085dd068e058c25983890955074e22184b90ce219b42ac85530a7e1f342498475082618f40e94475976a2c0c27384eb08ba11d2209c49306aa2c144998bbd08ba0ce42738cc50131074e22181631356104c5ed83611755058e24984b90cda19c40b18361107e24bc595845d007e027423f4163926a2c1c5e18b2f007e1174273820102c6058206cc4550c8502ae06c80330c86109c22b80ab03a6177416c824d90562eca0e9c2d908ae2ecc5e08363139d02ae14a82d908ae05e42218bb30bc624ec419884308ba2cc410080ab0c8103660198427049a1f3c2298acf01b2074c33c8ae283a712fc41e41c78852109c21285590c020a0c124801101e605dc10282c681b309342298acf158620ec25f8ae301b218f42ef40d988a62b3c5618429084e10942b085590aa6071c54f84cd155e074c2a18257142e265c1ab8add06fa0fbc25a820901b1074e16e81d290770b343d847cf8066) (ReplayFast.packedGroup 6 0x142230cc2810f3e12cc25487bd00f612742ae82c70f5a1edc3e2856b8742161a298c4e50a7d0a06644828088bf0c345fb8be708322fc41b889da86ef10142b584e9092a0b84298861905f50c3e20c837685031e7c259855d0502177c163875909fa15ac236845f05420c3c31b860904661ac63588253819a094a271c63109c613945ee479f89521ae6644816289c713fc06685590aba181c2e284e28d6f2b541968acc8d670e8403d85868ca3051c0a2819a89c70f7c66583b7046e138a2c5c6510c9e11020c6c58b0319124e10a8820805b00b41cb87b4805b00b42e7802d0952124c10a82290d1e1b2441084a70d82109418f86c50d860c6c18686b308aa1eaa359c4a9107a20ea249c02d09260ecc3da4493805a130c249845708aa00b4254879d0d1e129c2128419063e1e7c2c086ad0d621abc35c831b061a100c5e946a78d6e08843d44493884a00b425384a90d1e1e7426184930ab212742ae8419107a1e7c35386ad0d621abc03e831b0b0e0c345e986a907fa10141538c5f0d6620cc33e479f805a129c2548559093a1574110879f0f461e8403d831b0b0e0c345e9879907fa10141538c5f0f4a20cc38f483d862606b40d38007054e05da3cec79d04421aaa3d5c457061a13b43d581e913bd20ee56381e317ad20ce1e18c3a8bc3154c2ac85e0905f03c408945f981a6317c07080b10bf120ae15381ac904308a435f481989da13ac3c747cf80c607222f9c82109da2062074c0e90be60f923e4c07d0b0f033418d84ff0b0d1eee11382150ecd1ed6261802c82f706440bd89048927124c0d347b3833a060c0c78a908f57115c22a8bfa8b4b30dc2d241df83be190a324c40f0c911e9e110879e8eef1bd41cc86e88ebf005400880908d1f1d7c347822704361a9a347c75f0d1e0854348475f845e08a467c46798b1a1644199806c8c4f03341ef460182ca06922c6c58d0c4e19e457945998b322b94507825f155101b603686008eb7231c4f8833913ad19e612f82711559161e65283788af3161c2bc43f387ee0fcc07a8c848c570c6c27d83e08c4f163450a45918b22189a255c30d0186292446d833314a5048609083788713163c2558388813b19e430f809d04361e9a2e9c33906662b1a1d1c5070f6d071e020805500c105560e3895a81f718ac2e94033979227044db8355137100b621682850066055407d84b30b1e12cc016838881f700cc0aa814b084e109425a80fb074630da07dc3b50066055401686b50f6e109c21284b502aa00cc0a580fb035900b60a5802d186e163c1d1c205034d00b625584b307460a040ff81790296110c0d382050eb612e41da89f1167600b463581b28eb712cc0a581a702ce16c41da895b183e0ccc600445f84661ab21d5c96717ee0cb460343a387561ed41d186aa838f2fa41968c008087117c02140fb89661ef41d087cb054e1eb421480fb034e071c3d88247107608e45a643ab87560e7c356475984661aa23abc41906b20d6c60a8bdf06d6304206cc0b901b105560b1803302aa30dc30f8207014105560b181550ebe086c64487a68cf3187c04e875e80db052c03688e904b62482336c8e504b6247232ac1e303c2273a0b1c50f02c61d7c11786b4807b0c8c045820a806700cc01e866d03560a142c78165040a08ac32a8229052e1b5232ac655138207545944671938607a45d3466d850a143a32ac1e903ae26922c7c22b0b1d19063208929030a2402320c19d03062bfa31ecaf111fa0ce4567460f974624ac19c8b8e8b4b183c2d2462795b2282c12f8aa48bbb08ac2ee462583d2263a287c22b0a1d188e4228acf06c6265a310c22b0c41187e115861e893f08ac24f4033850a00ca310c2150fc9126624c881e8c3f089c10a876e8c2b01340b945e391d6061447d449f844e1e02019c033007a08ac2f1849f0b1d026630a809903ae2a741998a988b4b2a7c0ea899687c711741f185a508ed185647e81d711d9183e0f481d7130d180603688fe8bc708ac2c7850f0bba12cc0d38167040a16c404c81d7153a2a6c19d88ec892313ac248450d92a625a41958948864f012c18240d9856a092a019c50d006600f414284570a1e163c0d084b30bba036421283268bbb08a437345938b7a164a2c7c229042a1b1a287c229044e1a82256c51319a10c9e259856106460c9c00784ac87ff12e45f4437787fe0dda286c22b00790ffe25f84bd14fd0dde53884b914dd03661da8328807b00f41bb80d9035a1d7c3e582a519c908262b284eb0a110366019803d06ee036421281a70f960a9c07d87a702ee088402283fe81f70a9c3d681a702be0a542ac8209040a03ec09c83ff81421ad207dc4fd0ada0b2c17d85d50bae17142ca827d19d608dc3d882c901de03ec39787c907fe1f0206cc37701b1142e15082970f5d12ee2fb8636895b012c2568c510415127e25983b4893712543dd4377807a0dda249c381009a0c8a1bbc285095612cc1bb828115e211b42ef4377897a12e41da8ae081332bc404c88fc850308cc35541d984461ea2055c62d0c7217042ec828102320bea04cc33315ad00f601e809908aa02ac3e582a109262e92055c03d006602643e580d9054e1eb427e87cb052a0b2c055856d027205d617d81d90ba900f60ba803d01320a141bb447d8bb20bea1bbc4570bbe0a845c6836f137d05d61428033007a)) (q (ReplayFast.packedGroup 6 0x157407782e3197a044416281bd0192031c6538c3f0de6337a37ac23f06ee0acc0b5814f03f91aa611986a88de7011404680a90bfe092236cc02b0cca142427e860c86b719dc3454359985e1b8205dc35901760d6c1b8836d17c103ee20480fa8dab05440fe44bb863612ec5ee444f889e0822314cc771376025c49341f5828e050c0fa45c38dea08843f744bb8976322a03ac0750b851836314860c8cbb19742758cef0baa18c42b5468185b60b3434046b38ada1b6437b870702361baa2b5c2210ada2f742b58508871711841c5831e8d6312fc25e8c2a81a3034c068456589d6159409c82a119de113c5ee430f8ab2154c18785428d4f08cc35346ad8c5a0822354c22110011a9e11087f48d1b1bec11186c28c5308cc3144677844619fa339c40b0a7919961508cdc8cbb1f6c3f887e90d661fea306c60d0da9194e27584ed0dfd0f9637286c50dde0f94380462f85ba0b6c346456b89fa1f5203cc22100f21f643f387ef0ad61fe2314c2210fad183611186ba8c171b2c111870a8b7708cc2dd4175826e05d22dec5bd0dcd178630585e10d89182e11082330fed178611187028b7b088c35f402b8b7a00ac11087fe8b7b00ac384424184f21a2a0bac2db02e900762ae8241051e007461345bb84421f922c5ca7915d6096c5ba413b8ab2154c208813a8a1f15642a984f50a7d12d60338438892715b417d447d89ea14f200ec01d0495117e1ab8a5484f709ec50b416b8c1a05ac21c434b89ae09220bac56d02e90126024834a889713ec27e880a8873121c0e644338012053c5f2416b802a092a06ac461063d004e009800f000e05ac06a804e823713f408d4241890209021bbc147028607e2163c2a110090aae0fd82c503990a16079844a81ef0b7407b4157826e0b6c65c827881a3034406e8156817f00b42ae80a1025a020403f80850b9e0b1c0a1814f0866007c05f82a718be08f430880e084e70b6c1668734817f028404080a50b9e0a1416382ab10ae0d2c0d580df02220a54016814f010a17fc1cb807f025a01dc2ac849d09ea311c23e841907860fdc05f83770872143a05fc5590bfe0f0c1fb8309028610cc00f80bf046e052c21c8272886710cc3d2443988be10e223ec5590aa610642a0445f84460b6c16e873e88730b6c16e8754858f15842ac8553058d0d2e2b085590aa6124a155c5cf050a0284042807f010204b442b80a5005a15640a1814f03e611f41a5845f01c212d421c801f194e0aaa1a5c0a1010a00b40f9814f029601fc03b8295054e037c1a543c3890a0d1a1a5c2cb072e156424e8c470832044c17782c9046e0f0c1fa834b04e60ddc287c2230ffa1fbc401852f0e790dde40e8823105a161c406427384e6088c28787370fc61fa409b837684e715b424882730b7a16ec2ea862f04f22f743a8450f88da1d5a23ec0a1010a173c2ff828509ea178405242c7835a074e0d382a70925055e22f87b4815f135c637402d83a600b40ab84a90a1e02ba146c0b9056a0912023c0470645055e0e9802d0d1d048627d831b02420f82016cc8903a602bc01680a100fe055c2d284870391085611c8cca813302640e881e3167e2cdc199890a813b0284041809c83a70a34057822b03a608a4384855d0b1e0b1c36a84b30bba13f414e856d0de6127416c87030732046a0e9cc89005a0a3428a8295015e085411581d3093a18843ff87d7014a15b427e8397075e0b643f687f70237161c129811b08fa182a249c46702ed117e23181aa851b02bc016855d094e12a425284a30b9e0a34249831f08be0a9c0698759051e08a410a858b0d821b14220831b09ae0a843148b9488bf12a424984a70452085422f856d0d761b0436284fd04a618143168bdd0c5312a427686c28b27078c598458b8452194a22fc229053a1aea161c5a5015d0a3610a82290d910a0607284ed018609d42c9810083b32e5c4d341d381a60a9c3d540af83b20a0405787cb0b9e1a9a057c1d30b9e02ba0e9c281015e1e7422f84a709da074c150865c83a702bc0e98281094e1e7422f84ed0cca0a842ae8c5f090202a4140802d0aa619cc210858b0cee135c1468411058618a2339c55d18be120405482810832162c33b84d70b020a32332c295054e19762b6865d09fa142431b86090cca1e9c11082530f45199635886ac84f304dc16d82fa83a702bc14085cf0d1d02be0ec8281005a15842a9855d013a074c35a87c10f6e15b4339866f054213b413c872f06220c3428a82a70f5a13f428486370c12199427984f513de10c421b83af015d19965fc8949066631843e2427989da15b409b80c305b60bec2ea85bd0c6209e4284814b09fa06b415387ac8cbb1e6411086a88a2b14540d6462985d62e0a30cc13705c231b422784e887cb0e641f245ff886210dc25a458b894a128c140802d0b1617fc11086628bff12942518281005a162c61382210cc9117e3d082210d5d0b0e28382cb09461564161845f05b6197222fc5610ab215746138629028e052422f450785b60b34391428d85da13345c140d7851e0a3406b8172858708fc16185ff0589117e3cf829283b300b4140850703b211b430c8311074a117a28accb30a291ed60bb81aa813f0a8404f47ab81c232cc0d647a5887212d23cfc12705911d660a281490519186611187a08503322425482810c321ad2274c56509d2) (ReplayFast.packedGroup 6 0x158a107c087041d105e26984d10ac50b2628e82c887cb0eb42538573098d0f864b6825f13110ec61d884a70ade13121dec3bd07f10e2e1c5876f04421a821efc6a70d190ad615a877c81ab0c7c06a83dd88ca158a1a8c427086e0d421a7c819069d0f362dd85bc871708cc1118690816713dc28d80b30a790d6e0628211096603521acc0c9018e0bdc64b813301da329a1a8c51908f90d3e3c684ef0f2d0d3635182330f250cc606980e085ab0b5411982290f810cbe2ee86ab04661eda187c70904521f2a16ac6fb04561aba162c431008d0ad63c6846d0f150a962448342853715642a784c0850b034c149412f808212e4222819d08b60ccc09742818e1e088c38c427f8942322a13ec51b0c9109de234861484eb186c0cfc19f054a0a6c4024273870216c211fcbdb047e0d841b4834f13a9094e129827306c20da44db427393760dbc5c44253973a2e3c1b189c0848312141a1423f847e0d441b18be0847f27741a689ea82330464118821b0fc908de10d82310fe9068e1978c1b17fa0ccc4ab417188c605c20cfc783053a1dd20cac92b16022e3c08d8ba2832722fc19c89b68313231419588c8830f0ce41968c08830311cc238882882fb2b9c50983d115dd05ee3d9817b0bc505ae3b582230f1504ee0b5813b11f623ac0c488f0827704ec0ca817d120904ee09d892882d705ac0cf818703262a420b5c16b150e062c55c416b832e05fc57f413b8302240208dc18b0ae904663b382230f0103ee5c4892706722e6a079ca53066e2392068c0d1127224bc19a893481a3034419d8339175903465d88337177d02fe2b080b7816e0c9203bc0770e5e0b3c3a140ab94ea0f34528407d89fa09f203cc32d13c101de16f82d10f6101d627d83dc809306dc17281f6803b0b7407d8278803300b42ac855d06ee012425184a7003210cc03a82a701a6317c24084b50c7605ac0fd81f9003a005407085f9188e032c61d8343017501d60168049003202fc03c8075094e088409c82a1046e04ec13984930baa181c2e2863100ee01f43ea87df0e7208fc3f9407d89f608842b584ed0fc6094c3e940778fd61f4410a87dc80eb1994253802d093a01d409d868100ee01f437286f909da0e6408c407d8346046408d84ed00fa1b8c2c386d080ef15b436e86c10dde1b3c376823909f602aa03ac56d094e127403a841700ee1c1c36f80d10da501de0d1849d094e15b403a865309f6105c2b685090c6e18b430485f70c2e048437585130db501d637b86dd0dde12b436740198092129c05f802d0ac2157403a82a701a6317c24080f30032024409982bd056a07ea03ac0750092129c03c8077046f127411081390542197203bc07900ea012405f802d0cca01da03ac049094a129c18f802d06ee156409d82e50daa323c0fe81fb0a1e01d40a781bd087a135c37f8c73034204a4142407780ee068e1cb84c280ef129c2b08559093a09040d182e318f603bc206865303fa01d408882c5029604cc060823700ee09dc2df85b90bee17041bc83e50636332c36641a3893a129c31786b309d604662b6811b03461b4c34484fd0231068e2b684bb17ba1a0c0d18638823715b435d86c502361afa120c56d0dee1bbc36784eb082a13ec0668bdd0c6e18b431c86090c2e17641ef851104f20edc3788685081a149a03cc049094e127403c80bf0092129c2e186c900fa1c1437486d70eee12742c3416b88560ddc214815102d607e211fc071050108f61748c62815713b428484fd0ada18b405585c10b920804198811d055d068e2ec8278824724b404b89c281e708fc1bb80f2823f113c67740d185ba034208cc4cb04f103ce37a85cd184d0346289854c80eb07f40a780d3019e049c1bb81fb058a06f4124843d187d012601681190092034425a81f9055a04ec03a80bf0b76047c20c80f30652003c2308304823f154c21083b506fa02ea079c56108161064194846107160c14099801101f901262a98119005a04ec03a80bf0cb200ac1bb8559047a0b94306853f03fa07ec27e829909ca053c0a881bd0a1e012426b86ff058a068409480f3003e013c2f08319019a0f84302862d0ad5046603a80bf00561aa42b285e0809302fc32c802d187e01240a780dd03450416242837d068501d605f802d0ac212742ae824106b2041409d860b05ae144c03a82a701a6317c24084b503f607e40a780e102120c043088133011217fa03ac02b0ada199430682390a9a048c08f80750661041605f855304820d6401685590aba0d6c187868d080a041415380d318be12d40fd81f90bf203841a0853c820b030c01584ed05aa0394332860d09fa09d411c85bf0b7216542e08105023209fa187c359005615b4016849d0c160bbc28981fb096a034c2f0866519a21832120c0bf0aa600ac2b68659005a0ddc2b085590de60d6c11e86650c1a1b64172853f03fa1a340a781510186143c26b82c5025217942f084e3061e1754120423d8aba0a9c0698c5f090208f437a81f9029e032c07046d9817e00ac30584eb005a0ddc32c86f306b615b433286d904821a3427980c30e0212545d34701892a037c54146d98056182c275856d0baa18c436c45cd82a207e225ac561090e073425a85c780c604ca2a6c4fd053208e42a685c70b9a0ac6198811d05611bfe2ac85530a7e158426b82c50252179464646f38ab2)))) (q (q (q (ReplayFast.packedGroup 6 0xc1419443b38b76164c1d9821b0c990ece0a18145034d012e02585a0839303ac089406b80d612340e44111991a04420eacac504be2a82046c08d003d06ce3dd822901061a5a002c1d5000a06ca1d8c2e9022d0e6e23083dc823f0a8408f43038606333a0b0c30302c10d7e181846281d70c0c075435986060d62009c30300250c761818ce6862f0c0c65342d3860612c2161c3030a2d09f61818c3e803f0c0c00f4241860611020fac1f51869083e264831d0482083a136c3e11331088e10281f90585078e0f081e313b907d60f081e3140504ae095856283a30b2c1364175872e0d7a0a3c4dd07d103d607a83bc81d30c0c0ff8593192d00762b4801c80370a840ba40178a8207441698593002e0ec427840178286051c0fb82d3003610ec00b834704fa03a42c98145028e19a4335833f165a080458241d183a207d4111866e83a303a40e842238446164a168c117022a30cc05d83170a890b3e042839081d30b3407441b1875a27ba074c149028e0b4c64381f505b2199a00dc0e90292051c1698c870cbe0b3c00d82d10b2606c40fa865a85a305240a18147164610fc54b401b8036003406540e983ea16ec0a4814705a6321c074864f05a20742074c42d002e10ec00685bd00de19a41a380e9076612ea074c149028e0b4c64386670b2619bc2df839b0cd6100407445bf8ae232c2167c149028e0b4c64381f5059d16f60a4814705a6321c16781d08b7708842c944f183ea16fa21fc25b143d0b4e2a08149028e07d433a843f05a60b8416080ef0cb510fe21f842d09e216ec2de45bf8442193a2dec593028a051c2de45bb8b76164c0a18145028e097454b8201151116f65858201166516ee2c98149028a051c591820115ed0b7e50b8251155d0b2616482ea85a3195c168864a85a70b4c33342cf859e196c1688666859f0b3c16f865e8b27051c2c98ced02860ddc161459386ee198c2a0c143028e16920e8c143028e07444c681d5152d07460e8859288ff146c2a041d783ae11fa2dcc1290225115e61289f706ba303a1c5c45707151386270823304621a6a2dac5b5125e0ccc5d845b5865a0cac49c45b186662e122d7c925065624a22d6c32d06722e4a271c4ff09c515e65c389bc8a1f21444f68be306ba277a02bc57900ad138e1dc862685630ac4260420985420822183c50f09c50c0e18183070125169e5f8894306662f4a2a3c08f0a8d168e26e83088b0f0f0408945778ec603dc3b04575836e0bbc0fe456b8016002408680fc84db15ac13684e28ad715ac50c8259140915ae12b826f1561153611087668a470b8c64d40a3810a028a21ec36f06ae22b215dc48b0576073219ec30d0679056621e8158897b33341e184bc8a231a2c110873a897f0d1411f44bd899208321ffc06300ca123a1a6c34d097e0ffa1a6cbe7097a2fda187c34d046208bc384422b861e08ac2ef44e18df608bc3c544d989b227fc26c89f109b20d844ed44db843608bc36144ad942a095c5564161886e058222bc231043608bc36343d1810a01fc1a342b18952006202fc05f0625077e16581de82b305645684161837612c2002c5af0b6a08d2000c00106de0ac457c800506d22d641ae8b57122600fc011816116aa13845924161830a136c10085af0b4e0582158c00506ba0dbc0008b5706d22d641b98b551226008e01182b086e70dec026431d804219141a2400586de2d6c000c37100020da41e08a2b083228b2001c5ad06f6311c00380090bce0c8a000c00100160c4a000c4ad0a220ab4060836906ba0dbc0008c8506220c54189800316da00145b34001895a321428880c106d20d74000831108a600145b883d116d9001621382ad0b5a0c4c0048005068e2dcc5b0837306660c72000c2ad16ce0c4418a800106250c762228aab16c2065c22b831c8a230d741b885108a270f9c1e2451186220c4c213891b122e002400285fb1231143e12e826d04e22892271c4e304b609ac5a944e3948e095451944db840206ca157c0e5055d02b605680cb01b6328214cc2d705310fa61f4830886cf136c50189df06c227d21b2c36706ca277226dc4db06c60dbc61144db97f60da45f544d989b20d8c1b78c1e89b32fdc1b48be686bf0d841af44d383e2262a23dc10f03f905660a5843d16be096c52b40bd86c60dbc571409b85ee15cc2548562812708fc20c80ba8087213c01a8043030a228a021c0bd10fe229426981b30b5e169c01a80431136056444e85b50136073c2b085551146130425c8093046905661ae88a4817b229417982f719ee02f204dc8a505e6026c4d580bd913a0d74427409b914a0bcc17a82f710fe134c0eb879b0f32026c66980bc81370bd417b879905e61e6c42f809b017b08e4444409b85e60bd417b80bd08f6228445383d10f41024e049809b02b2227a269c035040221fa1afc30b0c260d8c1af89fa894312843e442b1812e04ba14cc299047213f428986ad0b82172415844cb88163132263c29d0c3112ee623823e895b10a418844638a3e148c22044578bd215dc2d1861d0776125c030403b8076115c622402180d60082026c04d08c512060188176887b10f4138825d144d116e22d85d30d6d11f606f867888c711a4191445b91f623d419588f6889f0aec66b443d9412097c551443389b6091a083c5f309de13ac40b40e781ce041a215c4dd09b2) (ReplayFast.packedGroup 6 0x59a0e2c55d0389087e2128c9e82cf164c330821f0cdd02d605a845e82a7058c61e868e8157054c05583d702cd0a065c3857905020d4c4dc424d946e2ae412d8b46845b08b4126835d06de292a1a5c57503f1091e5068adf04be2a9a113c5fb086e144a05cc34b09ae02e405a8227048d12160ec8348817b2b2c05e899288ef17fc20b41d9890a0762140cb87136d062617a8188846f11dc118828082d708dc0b543e187c21d4c239871888ef0a0410d873a88cf14a4193440f881e09ac12a8a2e881f2d3c12d8a4287cf0b64283435985b20d6204fc56d013d0c0e676830282c3109c0b042d387c60b4a11ac02904690c1e17b830681eb147c07a43e38ca20eca1e2c3e7084e0d2400a842907890c9e0af83268167103c059418b83160f8a231c4db0d3608843b543d3845e0f4a0e6c1f9056607320b3c3cb02ce2fba159c1f9056607f2163c297058d117e05c81328883010c220836b06da2162220c8b106de215220ec3150175075e01f845d03ad0f3e100800482a70f3c0a98bed01550f461e880ba880f0a843dc43f989ae035a149c7af0f721ea43df82930f8d05c62548170868b01a41a243d9806205ca1eac2b70b090e662ac854286b30b7416d873285930b241784327806a119a15cc39b01210a4e1cc84a084fb32141fc422785e604ca07dc0fb044e0cec19b8b8c844f248c19a8928840b0d1c11f41eb83d627020f6c1ed03de26d20f4cb81136a0dbc5bf41e783c6317a0e2c55703890786113853c838b123c0f14029839e00a40168ca8814710ac642409982620282048c04b0609011e00a80908077105c27a84250a0900a601482ad008e00ec415861e8053011c01d862103d2026417a858f10ae139c0528029014216241c182270ae2079a04cc03b0c4207a42c784e7008e026417a8857014a00a40e782f105da02842c4838304e60c8c02684250a0608146598563083a044a04cc03b01461882023c047055a00ec2c788570c42187c0e781a710ba02640e280a0808f00ec2c780a50c4200a40f081e9014204c41c18047044e15c41cd41e18076187c31081e10b1e215c0528029039e07a417682f105e602841c1842d084a32cc20c844083d30eac0f4807883c300ec0d3885d08b6078403c42278a6a146c15280ba840b155c15b829283eb10bc1e841df87ea02ea0e3c4fd098d07160e281c683970fcc18441c78f9e10bc240418983c6158a0b4c557056e0a3a03cc16903120ce403c41c380960c8201dccaf007507061ac80e0807700ec0e786b883672aec0d98a3883371324049416993a6276c19988c282cf0f54055415381560f641e7403b995e00ea043c06d0b1a071c2c8403b839e072c01d8153010e00b432381cf04560a840b3832e810f073c0e5803b02a606840cd820b010e101a035c42f00d5059e0c981e90c1d054e0e58029039e00ec0a9816705ce26ac15c41679912073c0e5803b00520bb40e084070382054c64481cf039600ec0ff859302d2059c101831719be16cc197832703e9054e64481cf039600ec01482eb0382101c0e58c8908be073c01482eb03860acc17881ff0b260bdc0b4820503be00dc0a9824104560a8413e822683bf080c01481cf03be0baa22fc029039e0bac0e0803b0342101e666848c8573104405d42278ce2089c12f8b4903d226ba13ec537082d093622f8a6a845b25dc4c0835512f5089e4b981e9147107d620c832883cf0e6c19141e583ca294c472832d14bd07960f28339065623720f2c8db066629220f1c5030a0209020efc1ff0b260bdc0e082b904fa04ca0ecc4890ac5072e0d385a5040606b464482f70052073c0da82b900ce072c2138437039e08ac16a84f509da07d20d9c25b1691028e20385fd0672078c312863c80d710dc28240558a0a158a014c0550052073c0ef87bb12c6125202ac1df039e00a44b1806b00aa028c61e81e70365028e0e781df005201ac4b1822d08ee127a02ac06b03be073c014896303ca0764116847700aa028c264822683cb01ac0ef81cf0052258c24f80d1042e0dcc126406b80d600a4644805480d7077c0e7802912c60792014c1cf08c6076403581df007600a4113449583ca079e23b822c83cb079c0f289dd11960ce44ff4463995e00a40e781df007608b423b8c89065d00a601482f908c500a60f281e7039e077c01d81a113ba27fc01483391195018e0318090877f15542b084c087570eac1df894706562542246c3b5097a08fa23bc47703d2273419c89c488ef2f2c19c8bb288eb036c09942178b6a085c5d44193832626fa116c93b03d2230210cc4c9047d00a60f381e5119627fc4d089dd045a086401444718ade00b4260446388c6079c0f289c088c726d40f48b80849b077c0e78963044f09340f4847480ab089c02a422d805208b408d41b3844e06ca10bcbb7067224c202ac2290d2d00a601f845d033a00a422383e308ee085c02a41df8c86077c32a40b18162007a220c0ef022510fe366829d0dd10f4e35f821b0d2d0f1e17a80d302650c1e041813283ab0c1c0ea8a06815702ac1e38a7707a6293a1e3c3c70792295a055c0ab14f910ee21d849b0f6d10ee24b849887eb0d1c1a2848907e910b6025832280c316742bd806087d310c427a43e188da11c438d43dd86260c440038c5284f713fc313413d84f609c409e401d854213ac24a801c877b)) (q (ReplayFast.packedGroup 6 0x1ce02a80c7019201ca03fc055018e03241d5814480e70ddc13a406f87360c1202ac0a500de173c041805506620f041d784190522322408c816b046e101426e406f8b9e020c0378c89023101be1d780550106139c07083c100dd01a61ca806907e204aa037c6330ef201ca02ac05500fe0c540418c8906ee01bc040819b03f10206679857d08aa0fa4003843709ae05cc0f1407f8b9e01bc06f807f055a0284040832101ba215c1838083023205ac255823680ff01bc05080a5083e173c20c807f0132037442b83070106037c02a81fd03f20b2c15d84c907b214f41fb817b080e13242e78085039a06a40b54085813a02140a681c0810b0f84389874b08de1d22041c0a1025a020c07083c1029200dc62180a5010a01fc09481308293020c0d641318832077a041c0a5054e02840428083010201fc098812d0252015420f8419038605240a182ad02a2068400c81df048210ac1af85570a0a07d41fb414983fa07e415d81d28163100c25c858a813b0ad40c0832a80ab027405080830132029405887cf029210bc213843709161454153841f00a902c6050808100fe139c42b80a50b9e107c20c817701c20f040d68037028202c421882c906b210b421d4177814202140408321014a106420f80830132173c06f82a702ee0ab40f084770af907862e7802905260e8c0f2815304de13ac276821703c21f0a0bbc0a50832020404181a702ee1094217831107a110ee1ac810708762f3a09ec13d16fa2bd412d8a82889700ec2b144318a7a127c2a243f187e20d221f4c42507d10fce28d83f2885b06ac0628216881f259c0c18b1c84cf12c422d826702a50f1e20784ad09110eae0a18274833f067c1ae8bde828b069c0a282748387026442b81c281fb14b41d5406785ea0f1c05a806701f907364fc8c2906ba30420b7c2b302de073204ec5cf0139101e3bd8781091e1c4a201caed14f6096c5bb43e381da30cc035848484bf2ed45a5825f14750f561b088ca87a700b41c482f70ac50efe138897c8723086c362435f8ac611ac1af40638406018a0ebc18303ad0d6e2a7839082c30f8c0b04149890e0d6a058c1490161021e33c80868077154401d41d78972075a1c8c55907a90d4e119867c84270d4c109420d805a08341c4438f8ae2102c23f435b840e1f3a1abc2a706610cde1c8838f095e0c12036c58d0b320cec03641e383c60aa215bc4b50729082e14382b70ac507560ea8aca837306e4105432b902a11bc40b41c38b06070a169c32b1229086610c808d811a0cd419b8968852f1aa4305403d8c8a00f2047cccd018a0b32045c35b0116023c190424385a6090c105404d949a29bc19c88de807b0a5c02684250079082e074820a869f01c4387431d863a204c2008744863b0ff420287468607106405540478c66179402380ca858b0b1411782310dcd0b3632280210a8d0b1634b82330f0107c6166871083c7078c0f842ab8832044a14bc645009a0b4c162820a850b05940d34275863a0282046c94906762fe2044c089011908666108beb067225720f8c285055107b6225880d09fe20b20f5c3a90dc507a628d85a283cf119c0b941c198261e520d4c40508061c720cfc35706de30520b6c16d01a607020c9c425085e10c418081e6830f09a40a9c50d030e2f641998bf8822308640fc40cf861a118a039c3210961007e0d584db003d016614d8c8e803f067c039845f06da067c00f81ab00e601646348429084e036c06480c70216140c14d83bf03f60c0c12485c70555016600f819f00b204ec00f81ab033e01cc23d84f3069e2e9c5c8836b174101ce0cf84f109a5007e23881ab09b6067c067845f00e6064c06780db0c1e12c40cf80c9018e173c1d98111035207a465981f1084a133417980ef003d044631f813b096607a2087c2a1052e2022067c33107a60384067807319e23234258809108620cc4124821f0c1e064c1b781ec80e7043c2e784f30222041c203842d00e6280c4fe836b13bd04461b6810f835609d40cf8111021e054a088c11109e618fc09d81eb0aed0f4e0d58778833f06ac2818779033e03ec0c984b1075a10642628b86833f140c0d5819f0356173c25b86410e261a5c03889bf136e22fc4cd822107a509d667482748a0733a430d45018e820a743a544f18832094a26dcce909b5137618685a689b7186c3bc43f58266028c03283f489a73234089445f821e0db2216c2a10dd106fe29081bf08bd054e2e78c8102a5007e0258133085a022400f44c783c6186a22fc52108bd01e61d5807906e20dbc2d344c5863e0c8421785a8896312c42d685ae897700b426244b385b22122258cb8d0b62248a250c06506910f4e223818a86db0f4c250836d06de2e7a250c9c106d626f224fc51d05d5126e4e589c517660dc45d743d3971e2e2c1b889b686130f4c24d424188560c220dfc1bf0481126e2a68696893308843b8430389520c0a24bc0070609125614f82a10f05123e3c2852f0efd0f6619383d88523013418f85cb08ca0a42109c4b3011e084a22fc525048107b65c88a3504be2d120f5c1ed08be07ac55d40fd857a03f20f6c45f03da134a246c0b50495117e4da8ab303de2e021b2c45f060905d6309817506ca2fcc1b489d883ab2fac12e8b5883a307440ea4489881e2b0205ec6230179117e294839a86a700842d541678052) (ReplayFast.packedGroup 6 0x4c1d6838a801f0f0406480c700aa0ecc0e680890062103420c800f062e019411f400f801e12fa018c19b085e109c06480c7039a03a402a83b301120f0406f80db042e0ed420f801f094600c402281b903c20c5c08a83ff026205a40e24217878205d20cdc0550766031c06481cd03360f0405d40cf8a8e033a105c04b0641082600884f280930254024420780aa1382100c05507bd07de2488828829b096c02d410392be008c0a688e2806b00d4081403f806a00fa04ec035013901be01a806e83eb00d410541ef806a0f8a023c035008d078e01a824083c300d41fa41df806a0d92051c0350145077601a848c83b700d424240b5806a02d20ecc03503b1074e01a82b8812300d404841cd806a11d2018c0350061012e01a804a839300d41cd41b5806a06d205bc035016d071601a8584838300d420b40d5806a03520dcc0350901061601a85e4830700d42b14133806a04ca0bdc0c309da008a0a7c24f04ca28ba0a0c055071103f60a980fd042d04be095805b04de289c46a8339145d04ae12b8259004504860048120824b0b8c0db81f7012b06840a8814f0129048600a81b882370c9c0d5410986f61312067ccf7056d0206067810906de0202084c17b02f204240ce818318e22c3a084c17b02f204240c28c71120504260bd817918e22512067c99f019e061445e40cf933e2322002c0df02822e2400281f300c30be45d64005994605e459a834d13ae2fa44a08c65012e0f3c0028b0d03fe2f9c0978bd110ba042401a84550256317a001ca43148a000c520836912e9000e52284b9148a000c51f835d12e9000e46c811b140e033c51d8a45000628f403081ef12e9046e0e080cf948a0dbc4ba4099803e0e2a04ac1b70485010e0db82c10252025201ac0550ac2155417b811b008600d40af81a680870ab402182f705e6033c04c411b89820e2a04cc84700860bdc04c8837067205f204cc5610aaa211c260803504021174021844705fa0bcc17a82f7013204843068239023620c442088390906077208dc5610aaa211c2608043006a046c19c8097047604920e1c05507a5033e67b80ce81e700a45728c2312ba308460184b900c102a6679800b03b5013602680f3009a0cec05441c1855a28ea0dfc21702a609bc0f241b18586150a0cfc3c5188e00240058226833701940448346832f065c1aa835d13b6066c0cf83c112fd067e18a82711401066e0cb835d06aa276c0cb835d06aa3104188419793d2067c1e089e9033e29a41568adb062a09c460b403b8aba00ea0bbc0550715018e2b88176808b011403141938ab60d6a00bc017037d00ee2af803a830310d40c9417f87520e74408417d80aa05aa0bbc51b0ce505ae1e681450611059e17285be829b0f24470414982fa052450c83cb15d105261e483d7142102a6472833511b5027e25782cf0b56052426184af071a0b3c2d585e1005611942348319015218341ef8c7909da1814316809e8293130c1c54023829229cc541802306c2295a0a4c02314ae2a0c1b5841914f9008e474898315022a0c0118a6306d20d74539800314d905162b982b08263071462f412b8aa2155c2ae803e824b00d40928201110a21ec44184b9044211e2092c2f505ee183401a8121047220e4447888d088a12e40c5412185e60bdc35e87e08213115466d40e3840e07e2059c01f071102b6496825d121d02562b385da80c311240cb83bb0666018202dcb7d000226ca01fcc5b0ac5009e01f817f004d00460598411002215c414d853c802302cc0d880ad0822173c008805b09ee025420e40118766002c00881c8816702b44f785710822038c1d7811702260ec407680b3062a14f4227810882330c441898425092d02ce056841113de0ec407183af017602cc084c645071103e62a2854307d2115416140e393de033602a83b4815b0f0405640b38ae20084631823d05ce26aa056c571082202b42a1851905a102b620882e9005a11042b880b3021203342b889ef082202b46488cbb06860dfc23a40ad8ac60a941bf8485001202b2066c3c1012502561a2811280f731742938cd480a31cc404a87270e521c9407c805100f6033419e407b8e4a0254393807b019b0c6c395407b8bd617c402a867d012a1c9c03d872501f20dd41bc833f0a92152c396812100aa19f409c85ed0c6a17bc2ec872905f6142427482cb09ca0e3c399409582321cbc2b983ad09750146398872900aa19f439280510e1a04ac399872b01c602543908331054213b411081230e3e050414240958e56033414e856d082a015433e81390129038e20a80550cfa04e414a82a70e621c842b680cd012b13b404a8bdd0c6e1824092827b09c6038c1db84cb0e5904ae398872b00aa159433e412185421cc208cc05506a5040e2798533089503e61d0839f0e5e173c33e40cf887a114442940a18aa60e6203ac5cf0d3a130c1cb8ce90536173c3518573075a026c26086970d321a44050831b04fe1a6c2fa860700ea0edc1dc869f083203e41e180528143173c35284c3019e173c35184a70d32127405040cf8d4613ec31b820881430e5c30485f702421a5a04ec563050e10ca013c02710e502160678308810704d403881028103104c207407f927a2ed419c8bcc80e7163425c813c80ab029402a807300fe015602a8857055501ce0398055018e03242e7816704e9))) (q (q (ReplayFast.packedGroup 6 0xd340ce80a882072fa45f384c300f1040604b81d681f31d24119868281eb0b7c55d40f384ca093c51840f1887e01c4280405b84be04ac02d826f144d039e1f784a103690306079882901e2175c2ca85d50c6215b4412800f0e9a015437d8bdd03ee0b6c06083fb0816039c41340f18ada003c13c874c8183015437d800f0e9a01c402a82d500aa1bec0788829104a13ec11780a9001e1d3409c80f305f6133c2ea85d709ca17142ca854505ca203c07282150202201c060835681e70a8441440f18ada20a2077c3e70a3a0d6206ac52b01a903b6194817c81d703ac169891c81d70cb419c8b6281d30ed410240a98152003c38c40a98f2200e427d878b00aa1a8409a84ed05b60a8426740898ada0a840ab406580ca144203ecc2f0fc208843704079897200a4016407791860f5460e402d816a01dc1538141016a01dc0b2802d042204b414580550d6a04e4661855709f2330466387cb0542047c3e680110112057429880a880ef03ac03b851d0022022407440778f9603ac0088051026e01e414a87ad00ee1ec424985d50ba208e402a85c50b9201f4157815f035e0832074c02d01d615c40c184f90022014409b8079052a1f2c07487c081d701e43e682dd052a1eb43e584fd09d6015405486b480f31eb403c829d0f9501e602a800f00a204dc3d687c10f9607b40e387cd0ae201e4074c4ed099d01e605a82cb00ee14741e9853f09a2046c2824053801e00fc0d4871508121e3a01fc05500a6101420087890d3600e43c384fb04521d740b3803f00c60a8427280a880a71c4c01c871507fa1c5c1fd84ed019215c4210851b01d6014c1f980f501d2028c03c815281d703242b884210212004a064c31500c500ce287822d04d200ca056c4fb0151029663881fc81130b6c16c8050810f080c0da407988c2021a033c14301f101161178390807300dc2e786a30ae6327424c403780aa0c3a009c329083201e2006c1f9099202ea003c0df000e02940768039001a0b141c5808b0651003601c801f018a001c05280ed006e06341948697092a18a2003c0ed002600e4003805501a600345fa828f018a15442ab8089193a0b1418782a109610036064805501da004c0758037007200340038045058a0e2c103830f031a13b41598341060218ec01f8267086e10a426f807f052209cc1c1837b007a062417780670a72014a022c0eb006e0acc01c801f019203b400980eb006e001c0c08173095232dc1a54013802600dc022401381be03bc075803703f200e4005877901e2303409d8055071607fc0db8ccd048a004c05686a10d2a1a4c0ca823909722d1a009c007002503c601c8779096203bc02a82c481df00e406f801f02e232a2076c0370359023e031808e81d7037c01b81ad016903a626a81ca81c7015411540db97962f1c1b889cc81b31ba4119881c81ab13cc2778022815b02b40918097135e09744c540ad815a23c2068c16502c2131c0a88600819f07f405a404f809e0ca4025831306220f141f5800b085209f2063c537038102fe09084bc816f0c5401140b580aa058c657868e80d304a403440b384460062054c139099d027617782b305e101961198676807f0b6c0f8401580aa019426b82e5049602d401f806505ca135c299853701b200541a08c80802b135c1258015013a06d415380a903f2038c21c4065807e0044175853700ca00b40fa4065807e336c22a802d00ca32dc14481a502c501ee1bf80ba807f135c12480150a7601ec05981750a7614dc29980bb06920414213803e8167135c04fc45309e902261938172810f0e0418f40658a6e14cc0c1404581be06b2013c26f01a10096007863280270fa4191400f8026009420c8065004e011418983110b0e0024213812906920e5401680270026009420c80450b0e04a4077800f0b66019418980090622109c1a480cf055a07e2022c087004a009c1d68055083e0194022800f002213cc1818089054e1382044c00f0661021e012841f00ca1064007811303de024a013c055004a0ed4013841f1939009e0128055076a0514008800f004a106408b811301de015404482ed039e13cc043841f00ca011400980910606040c15683130622017c0a48007088610a40f381dd08fa041c0138b1a812301542314089801e009420c84d2810f009420c800f0b71011605b81e3070a0ed4254804480cb003c0324025801e0094032c40d105d00960098025009f0ca402582ff0625009610484c30026003c0088055058a05ac0bc82cd020e013c1568313062206b40d380f3004a002c2218429106a1ac40bf8086809f01540b58013059a083c00881070412143a025c32900be068a022c0bf0ebe0c92009c011002610640278091081a106c022804b070e027a025c04f01221094188801308360044206804b03be106406280450426003c02a81b50a4602ca027c013081a004420d800f024e03bc08681df000e038402783ef03de0764213844d054e0a1c0ad81d0809f004c20d8011081a03bc0ef80070626024a022c20b063e035407785288027003c0898013083e004407780f103be001c1898030802705d41ee858706260c4409480ed01e2001c2138349066d003e1e0800f0216004c0ba810b0063042405d4013801e042c1e080bb01b60f04007810b01e2015406f8175083e03241d980eb0252013c0f78c3902da) (ReplayFast.packedGroup 6 0xf0418a811906260324028801f1902160400480250729006e29e81e90155001600d857100221084003800d061a012c08c804d000a030c1d383a500b5006e2b8801100de010c1d280990842006c038874f08da136408c804a803701bc008810d0222042c23684fb0035010e03780eb0022026406c8112805f00bc021406f805e0302035c02f01510196017807880c300bc032405f805e049202ec02f0fed016e017810080b300bc3ff4057805e03da02ac02f0e75014601780cc808f00bc400404583fa00a2020c02f024a0b5c03e4037805e00dc10384ed0046030c020802f046208bc0804041805e049a015c02f00ca08040bd802a807702cc063403988320c4c02f800b0146115a017c14519d20a6c04d80388027004c006401f81a60384003c0df001a001c1e0801f018a004a010c419083e0d440498c910b0204241bf802e800f00841e080cd001e1064003807b030900be0348132804b076c035834880430f040ba80250782008402a802f001a0e941d384ed01f100be006808d07d20ef2010c41b004a0f040308099008a008420583ed00de02e4279810706cd008604c8061005e0bf401283c1001e008401d8253183a025c1b780f1053e04fc02e808f000e30040658041014e015a01dc3c1007501164f280608033006401c403b89b2001419c8076804f0864013804c805b04bc02d80bf067203a2014c0b5028a00b4014800f00a2038c0a080df001a022c09180c309da02dc0f2402d816a051402c804701c60044014802d008a02d42b8812309da00340d5846d02ca02fc28580ef174a00ec0e14059808e038c0088029005a011405a82eb0a3a15c409181c309da00340d5846d02ca142c01d8ba4808f00a401680d101c6003c1ac80bf08da0032022c0b5028a0502021c12509d600aa01fc269009900f616381e504a2036a01cc03d0552010c01f8039008a020413b8283001a11cc05f80db01be095c0f24045808a05dc11080748073011410d8038808702d401f80a4807b00fc05a81fd008a011c10e8225015200f42cd8042807b0114023821d044a02a4674803f016a00f465b805903fa1294042403d801a0114023821d044a02a4674803f0206020c6388089007a03f2044c21f015e035a042c45507f213d2041c03f019d011e022821b00ea05da022c047020a05dc022803f001a11cc041811505ba02fa041ccb7014210642614047845e01160bb8121001a014c1f28769007215b40078047069e039c13c80890baa0474303862b0ed900fe007803f045e020c042803f020a0a8c2b682790baa18c404884ed17ba0112042c21b007d020e01f821b022d00fe01f800f008f1c3c110811e807f05dc07f8039016a024427680c307ca011c172811b01ca00fc048808507b601d430185970105011e048810301aa001c02341038ee60884081411b8eca088408d4127815208cc08f407780ee0d8c60e40eb8752044a02ac05501d500f602a803c81e30154078407d80aa01f2027c04f0361019602a8064810b0154042404580aa0112092c055052d011e02a80468247015416a402b80aa00aa090c0550d21047e02a867a8237015434a411780aa19fa08ac0550d95044e02a86e282230154343410d80aa1bf2085c0550df1041602a86c882070154352410180aa1a2a07cc0550e1103de02a86c681eb079412d80da809f01541d9404b809e051c02540f386b203bc2a140ed836603cc07a40eb81820e940f540e9927623040748371083224da074c93b01d224d2001c25b000503a61b488c081cf0a7c150803881b703ac5ad8b550666244a06cc0710e89034600782f0817f2f2c4e680bf1796065c06d819f00be2f1205fc36f176102e61b7815481330264185875b0019026604c89d701720ab44c940b993ea01841df4099862a275a047c0c5060a119430d404982de07e40de8458801b01540068caf02f9010e638801e801b010c11980d9001a207c2b2881a801b0034162404381b205f4162832f0092023c02186eb0dce02e4092809881730364024817d065e023c02186eb0dce13cc07b82e30133007407c40438afe0b9428e8129008632ac05c853e811f0124162800d01310126162832f02fa0ecc06882a7058900360a2832f02fa02fc00681a1055a04840b08ccd01d1003605f8145065e05f402481f903fa06ec153800d011e15c4210806301ce069c11f8203062615ac0da408f811e0ed2006c1fd0a760c5429b80bb02ea00341be8034817f0514197817d076603b40d682ad017d03b606882c6817f13c41b640998d9a1ba436d82990dd5025e59e836f135101861e08004807b09dc04c400589860d340028be70206040401e823f00c2068405f4061820205e44eb81ff1596108c2cf85b7046a025c4a0403d800a03b45f3803d020206b408181f300c22e22080c0a9033a2502002c005020607f4002810302ea08fc0fc8cf7056625940ea4005820605dc5f48be700aa00145d681f313ae2cd40808b89054200aa080c1a1128204045864005820605dc0a88005149a09bc12b8beb19b62d62002c00501be2e22002c26304c22fac0028a4c81db03b40ff810b021a2fa408281a117ce0ca41a68941161a11140c5410592822f9c2618104821b01545c4810d13ae25040cc809706521a5a086c9d706522e2402a89410356025c0b2843e82170e4c0888102820b)) (q (ReplayFast.packedGroup 4 0x400d805300d600740a5801f01be000c4b280b0803f001c000801b00d600740a580728037037c00d4015802a12e4076401b831e064400f40038006006c25c80308003052c0d68023000200c600e814b01be0f1a012c4f30076027a011c001029607f4003800300ca006a001c2550005006e00e8b5104d628c2000c001000e006c4b2814b034e001c05d817506e6008c0064001800e0c540a5801d0001008e00e80f4803f0074336401b803a006c0a5813d0046056412e836f12e1007600f814b001e0072010c283051a012404381f8803f052c022401d800a0272000c13d0036008c12e897104ba000200dc271029900560a5814f0499004e0078013000a005402f801d00c1005600982330209004e0098005008d004e295800f00aa0b8402c8057005e0a84056805c802300fc10c4009801212c2005c00509e500260c381e4800b001420c80090ae2002c03381fc801700242b880110a8a0fa4027845301e6126a004c00500a215c4009853d0b02324400480dd06a20054189800b0326046400282ad00c615c40088069036a0dfc01c847d0639005601080048027001418a8013062a00c2004c00500a2001c0048571003e323400d8533002a074c012837d007a0a02012c571003e00d200dc007001215c400d801f021e0db2004c571000a) (q (ReplayFast.packedGroup 3 0x9a001c001055a000400481a1002200340fd8151005a06fc002841f002a004c15e82bf0006072400b4015801a0064011801f00fd004600080090022004c171802a8023001400782ee801300041568009001a004407d400983560034004837300650006000801d002a00060fe81ad001a069c0128000802b07f40d6800d034e00541b980bb12ca000200cc01900a1000600381fd034e00840368679027a006c1b9835d000100ae0ff802a804707fc020401f83fe00ba009c095002500060008246803b000405e401b800209b200ccccd00250056000845a800707fc00c4001800e00040a58003031a01ac00e80148007) (ReplayFast.packedGroup 0 0x14800b000e000400780368003001c00284f30002000c0068011055a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17561 : (runProg 6 (evenMask 217) (s17561,get4 s17561 0) p17561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h38 h68 h70 h76 h88 h90 h96 h100 h102 h108 h112 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u76 Z2275 76) 108) 112)
  have u106 := (R u112 (R u108 (R u76 Z2281 76) 108) 112)
  have u124 := (R u112 (R u108 (R u76 Z2287 76) 108) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s17561 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z5507,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1130 24),(R (R Z7035 u70 70) u116 116),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u38 Z2357 38),(R Z7780 u118 118),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3706⟩,⟨⟨(R u79 Z331 79),Z6314,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1366 u31 31),(R Z7171 u116 116),(R Z1366 u31 31),(R Z1366 u31 31)⟩,(R u49 Z2707 49),Z4756⟩,⟨⟨Z692,(R Z6767 u68 68),Z692,Z692⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7341 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z3057 127),(R Z4889 u107 107)⟩,⟨⟨Z974,(R (R Z6899 u70 70) u118 118),Z974,Z974⟩,⟨Z2009,(R Z7641 u118 118),Z2009,Z2009⟩,Z3327,(R Z5274 u100 100)⟩⟩,⟨⟨⟨Z35,(R (R Z5788 u100 100) u124 124),Z35,Z35⟩,⟨(R u32 (R u24 Z1190 24) 32),(R Z7079 u116 116),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨(R u112 (R (R Z2504 u80 80) u111 111) 112),(R Z7831 u116 116),(R u112 (R (R Z2504 u80 80) u111 111) 112),(R u112 (R (R Z2504 u80 80) u111 111) 112)⟩,Z3795⟩,⟨⟨(R (R (R (R Z400 u68 68) u70 70) u80 80) u88 88),Z6546,(R (R (R (R Z400 u68 68) u70 70) u80 80) u88 88),(R (R (R (R Z400 u68 68) u70 70) u80 80) u88 88)⟩,⟨(R u32 (R u26 Z1407 26) 32),Z7216,(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,(R u63 Z2826 63),Z4781⟩,⟨⟨(R u15 Z735 15),(R Z6817 u68 68),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z7397 u118 118),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u127 Z3163 127),Z5075⟩,⟨⟨Z998,(R (R Z6930 u70 70) u118 118),Z998,Z998⟩,⟨Z2037,Z7684,Z2037,Z2037⟩,Z3495,(R Z5320 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6022 u68 68) u118 118),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1277,Z7121,Z1277,Z1277⟩,(R u113 Z2540 113),Z3875⟩,⟨⟨Z459,(R (R Z6720 u68 68) u70 70),Z459,Z459⟩,⟨Z1494,(R Z7245 u116 116),Z1494,Z1494⟩,(R (R (R Z2907 u88 88) u116 116) u118 118),Z4805⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6841 u68 68),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1874 38),(R Z7487 u116 116),(R u38 Z1874 38),(R u38 Z1874 38)⟩,Z3226,(R Z5117 u100 100)⟩,⟨⟨Z1063,(R (R Z6980 u70 70) u118 118),Z1063,Z1063⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7716 u118 118),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3572,(R Z5400 u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6170,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1300 26),(R Z7143 u118 118),(R u26 Z1300 26),(R u26 Z1300 26)⟩,(R u113 Z2632 113),Z4190⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),(R Z6742 u68 68),(R (R u76 (R Z612 u68 68) 76) u80 80),(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨(R u32 Z1516 32),(R Z7275 u116 116),(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R u113 Z2958 113),Z4846⟩,⟨⟨Z940,(R (R Z6871 u68 68) u116 116),Z940,Z940⟩,⟨(R u38 Z1936 38),Z7599,(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u127 Z3261 127),(R Z5206 u124 124)⟩,⟨⟨(R u24 Z1088 24),(R (R Z7006 u70 70) u116 116),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R Z2214 u44 44),(R Z7746 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3639,Z5451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5636 u106 106) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1174,Z7043,Z1174,Z1174⟩,⟨(R u38 Z2368 38),(R Z7795 u116 116),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3722⟩,⟨⟨(R u79 Z341 79),Z6410,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1382,Z7177,Z1382,Z1382⟩,(R u113 Z2743 113),(R Z4762 u107 107)⟩,⟨⟨Z703,(R Z6778 u68 68),Z703,Z703⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7351 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z3094 u44 44),(R Z4901 u124 124)⟩,⟨⟨Z979,(R Z6904 u70 70),Z979,Z979⟩,⟨Z2019,Z7645,Z2019,Z2019⟩,Z3357,(R Z5293 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5850 u106 106) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z7098,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨(R u113 Z2527 113),(R (R Z7849 u116 116) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3830⟩,⟨⟨(R u1 Z415 1),Z6570,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),Z7220,(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,(R u127 Z2841 127),Z4786⟩,⟨⟨(R u79 Z748 79),(R (R Z6826 u68 68) u116 116),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1819,(R Z7432 u118 118),Z1819,Z1819⟩,Z3175,(R Z5081 u106 106)⟩,⟨⟨(R (R Z1020 u68 68) u116 116),(R Z6939 u70 70),(R (R Z1020 u68 68) u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨(R u38 Z2046 38),Z7688,(R u38 Z2046 38),(R u38 Z2046 38)⟩,Z3501,(R Z5325 u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6038 u70 70),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1285 u90 90),Z7128,(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u49 Z2545 49),Z3886⟩,⟨⟨(R u76 Z496 76),(R (R (R Z6728 u68 68) u70 70) u116 116),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1499,Z7249,Z1499,Z1499⟩,(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z4811 u124 124)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6847 u68 68),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1922 u102 102),(R Z7576 u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u63 Z3234 63),(R Z5154 u100 100)⟩,⟨⟨Z1072,(R Z6985 u70 70),Z1072,Z1072⟩,⟨Z2142,(R Z7728 u118 118),Z2142,Z2142⟩,Z3589,Z5409⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6226 u118 118),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1304 26),(R Z7149 u116 116),(R u26 Z1304 26),(R u26 Z1304 26)⟩,(R u113 Z2636 113),Z4282⟩,⟨⟨(R u15 Z634 15),(R Z6747 u68 68),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1546,Z7282,Z1546,Z1546⟩,Z2977,(R (R Z4866 u100 100) u124 124)⟩,⟨⟨Z950,(R (R Z6882 u68 68) u116 116),Z950,Z950⟩,⟨(R u38 Z1940 38),(R Z7610 u118 118),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u63 (R u32 Z3268 32) 63),Z5214⟩,⟨⟨(R u24 Z1092 24),(R (R Z7013 u70 70) u116 116),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2327,(R Z7752 u118 118),Z2327,Z2327⟩,Z3651,(R Z5472 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5765 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1180 u88 88),Z7047,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u112 Z2390 112),(R Z7812 u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3756⟩,⟨⟨Z349,Z6454,Z349,Z349⟩,⟨Z1392,(R Z7185 u116 116),Z1392,Z1392⟩,(R u38 Z2756 38),Z4769⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R Z6807 u68 68),(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z7360 u118 118),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,(R u63 Z3127 63),Z5061⟩,⟨⟨(R u24 Z983 24),(R Z6909 u70 70),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z2027 u111 111),Z7651,(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z3420,(R Z5300 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5954 u68 68) u70 70),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z7105 u118 118),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,(R u113 Z2531 113),Z3860⟩,⟨⟨(R u65 Z440 65),(R Z6694 u118 118),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1470 u31 31),Z7226,(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u127 Z2850 127),(R Z4793 u107 107)⟩,⟨⟨(R u79 Z754 79),(R Z6830 u68 68),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1825,(R Z7442 u118 118),Z1825,Z1825⟩,Z3203,(R Z5086 u124 124)⟩,⟨⟨Z1025,(R (R Z6969 u70 70) u118 118),Z1025,Z1025⟩,⟨Z2066,(R Z7694 u116 116),Z2066,Z2066⟩,Z3524,Z5360⟩⟩,⟨⟨⟨Z160,(R Z6066 u70 70),Z160,Z160⟩,⟨(R u26 Z1291 26),Z7133,(R u26 Z1291 26),(R u26 Z1291 26)⟩,(R u49 Z2551 49),Z3988⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z6732 u68 68),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u32 Z1503 32),Z7256,(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R u113 Z2940 113),(R Z4831 u106 106)⟩,⟨⟨Z903,(R (R Z6854 u68 68) u118 118),Z903,Z903⟩,⟨(R u38 Z1928 38),(R Z7586 u118 118),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u127 Z3249 127),(R Z5180 u107 107)⟩,⟨⟨(R u24 Z1077 24),(R Z6991 u70 70),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2146,Z7734,Z2146,Z2146⟩,Z3614,Z5435⟩⟩,⟨⟨⟨(R u38 Z262 38),Z6254,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u26 Z1308 26),(R Z7156 u118 118),(R u26 Z1308 26),(R u26 Z1308 26)⟩,Z2666,Z4303⟩,⟨⟨(R u79 Z648 79),(R Z6752 u68 68),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z7290 u116 116) u118 118),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,(R (R Z3013 u90 90) u124 124),Z4878⟩,⟨⟨Z965,(R Z6888 u70 70),Z965,Z965⟩,⟨(R u38 Z1944 38),Z7617,(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R u127 (R u112 Z3293 112) 127),(R Z5220 u124 124)⟩,⟨⟨Z1096,(R (R Z7019 u70 70) u116 116),Z1096,Z1096⟩,⟨Z2341,(R Z7763 u116 116),Z2341,Z2341⟩,Z3680,Z5487⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5773 u100 100) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1186 24),Z7052,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u112 (R u108 Z2491 108) 112),(R Z7817 u118 118),(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,Z3773⟩,⟨⟨Z366,(R Z6486 u118 118),Z366,Z366⟩,⟨(R u26 Z1398 26),Z7193,(R u26 Z1398 26),(R u26 Z1398 26)⟩,(R u38 Z2773 38),Z4776⟩,⟨⟨(R u15 Z727 15),(R Z6812 u68 68),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1765,(R Z7381 u118 118),Z1765,Z1765⟩,(R u127 Z3152 127),Z5070⟩,⟨⟨(R u24 Z987 24),(R Z6916 u70 70),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u38 Z2031 38),(R Z7665 u118 118),(R u38 Z2031 38),(R u38 Z2031 38)⟩,Z3465,Z5314⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5978 u68 68),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1236 26),(R Z7116 u118 118),(R u26 Z1236 26),(R u26 Z1236 26)⟩,(R u113 Z2535 113),Z3864⟩,⟨⟨(R u65 Z449 65),(R (R Z6713 u68 68) u70 70),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1481,(R Z7235 u116 116),Z1481,Z1481⟩,(R u24 Z2872 24),Z4798⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z6836 u68 68) u116 116),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1834,Z7460,Z1834,Z1834⟩,Z3219,(R Z5096 u107 107)⟩,⟨⟨Z1052,(R Z6974 u70 70),Z1052,Z1052⟩,⟨Z2084,Z7704,Z2084,Z2084⟩,Z3563,(R (R Z5380 u100 100) u124 124)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z6094 u70 70) u118 118),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u26 Z1295 26),Z7137,(R u26 Z1295 26),(R u26 Z1295 26)⟩,Z2594,Z4040⟩,⟨⟨(R u76 Z594 76),(R Z6737 u68 68),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u32 (R u26 Z1511 26) 32),Z7264,(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,(R u113 Z2952 113),Z4837⟩,⟨⟨Z913,(R (R Z6866 u68 68) u116 116),Z913,Z913⟩,⟨(R u38 Z1932 38),Z7590,(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R u127 Z3254 127),Z5196⟩,⟨⟨Z1082,(R Z6997 u70 70),Z1082,Z1082⟩,⟨Z2156,Z7740,Z2156,Z2156⟩,Z3619,(R Z5441 u124 124)⟩⟩,⟨⟨⟨(R u15 Z308 15),Z6290,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1314 26),(R Z7167 u116 116),(R u26 Z1314 26),(R u26 Z1314 26)⟩,Z2671,(R (R Z4561 u100 100) u106 106)⟩,⟨⟨(R u79 Z659 79),(R Z6756 u68 68),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 (R u24 Z1617 24) 32),Z7322,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,Z3018,(R (R Z4883 u106 106) u107 107)⟩,⟨⟨Z970,(R Z6892 u70 70),Z970,Z970⟩,⟨Z2002,(R (R Z7630 u116 116) u118 118),Z2002,Z2002⟩,Z3319,(R Z5245 u124 124)⟩,⟨⟨(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R Z7031 u70 70) u116 116),(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨(R Z2347 u111 111),(R Z7767 u116 116),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3697,(R (R Z5497 u107 107) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5508 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1167,(R (R Z7036 u70 70) u118 118),Z1167,Z1167⟩,⟨(R u38 Z2365 38),Z7781,(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3715⟩,⟨⟨(R u79 Z334 79),(R Z6338 u116 116),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1369,(R Z7172 u118 118),Z1369,Z1369⟩,(R u49 Z2719 49),(R Z4758 u100 100)⟩,⟨⟨Z693,(R Z6769 u68 68),Z693,Z693⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7343,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 Z3062 127),(R Z4891 u107 107)⟩,⟨⟨(R u24 Z976 24),(R Z6900 u70 70),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2010,Z7642,Z2010,Z2010⟩,Z3328,(R (R Z5275 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5835 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 (R u24 Z1191 24) 32),(R Z7080 u118 118),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨(R u49 Z2524 49),(R Z7832 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3799⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),(R Z6558 u116 116),(R (R (R Z404 u68 68) u80 80) u88 88),(R (R (R Z404 u68 68) u80 80) u88 88)⟩,⟨(R u26 Z1409 26),Z7217,(R u26 Z1409 26),(R u26 Z1409 26)⟩,(R u127 Z2834 127),(R Z4782 u124 124)⟩,⟨⟨(R u15 Z737 15),(R Z6819 u68 68),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1814 u100 100),Z7412,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u127 Z3164 127),Z5076⟩,⟨⟨(R (R Z1017 u68 68) u88 88),(R Z6931 u70 70),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2040,(R (R Z7685 u116 116) u118 118),Z2040,Z2040⟩,Z3496,(R Z5321 u107 107)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6026 u68 68),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1280,(R Z7125 u116 116),Z1280,Z1280⟩,Z2541,Z3878⟩,⟨⟨(R u26 Z478 26),(R (R Z6721 u68 68) u70 70),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1495,(R Z7246 u118 118),Z1495,Z1495⟩,(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z4806 u106 106)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6844 u68 68),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1918 u102 102),(R Z7488 u118 118),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R Z3227 u118 118),Z5135⟩,⟨⟨Z1064,(R Z6981 u70 70),Z1064,Z1064⟩,⟨(R (R Z2133 u106 106) u107 107),Z7717,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,Z3574,(R Z5402 u106 106)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6194,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1301 26),Z7144,(R u26 Z1301 26),(R u26 Z1301 26)⟩,(R u113 Z2633 113),Z4254⟩,⟨⟨Z618,(R Z6744 u68 68),Z618,Z618⟩,⟨Z1534,(R Z7276 u118 118),Z1534,Z1534⟩,Z2961,(R (R Z4861 u100 100) u106 106)⟩,⟨⟨Z941,(R Z6873 u68 68),Z941,Z941⟩,⟨(R u38 Z1937 38),(R Z7602 u116 116),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u127 (R Z3263 u111 111) 127),Z5207⟩,⟨⟨(R u24 Z1089 24),(R Z7008 u70 70),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2295,Z7747,Z2295,Z2295⟩,Z3642,(R (R Z5466 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5640 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1176 u88 88),Z7044,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u112 Z2377 112),(R Z7796 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3724⟩,⟨⟨(R u79 Z343 79),Z6414,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1388,Z7178,Z1388,Z1388⟩,(R u113 Z2744 113),Z4765⟩,⟨⟨Z704,(R (R Z6791 u68 68) u118 118),Z704,Z704⟩,⟨Z1712,Z7352,Z1712,Z1712⟩,(R Z3096 u44 44),Z4902⟩,⟨⟨Z980,(R Z6905 u70 70),Z980,Z980⟩,⟨Z2022,Z7648,Z2022,Z2022⟩,Z3359,(R Z5295 u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5851 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z7100,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R u113 Z2528 113),(R (R Z7852 u116 116) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3854⟩,⟨⟨(R u1 Z426 1),(R Z6594 u118 118),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1447,Z7221,Z1447,Z1447⟩,(R u127 Z2846 127),(R Z4789 u100 100)⟩,⟨⟨(R u79 Z749 79),(R (R Z6827 u68 68) u118 118),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1821,Z7434,Z1821,Z1821⟩,Z3177,(R Z5082 u107 107)⟩,⟨⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R Z6944 u70 70) u118 118),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2049,Z7689,Z2049,Z2049⟩,Z3506,Z5326⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6042 u70 70),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1286 u90 90),Z7129,(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u49 Z2546 49),Z3978⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R (R Z6729 u68 68) u70 70) u118 118),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1500,Z7250,Z1500,Z1500⟩,Z2912,Z4812⟩,⟨⟨Z864,(R Z6849 u68 68),Z864,Z864⟩,⟨Z1923,Z7578,Z1923,Z1923⟩,(R u63 Z3241 63),(R (R Z5155 u100 100) u124 124)⟩,⟨⟨Z1074,(R Z6988 u70 70),Z1074,Z1074⟩,⟨Z2143,(R (R Z7730 u116 116) u118 118),Z2143,Z2143⟩,Z3591,(R Z5415 u124 124)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6242,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1305 26),(R Z7150 u118 118),(R u26 Z1305 26),(R u26 Z1305 26)⟩,(R Z2645 u116 116),Z4294⟩,⟨⟨(R u79 Z645 79),(R Z6748 u68 68),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z7287 u116 116),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,(R u26 Z2978 26),(R Z4867 u100 100)⟩,⟨⟨Z951,(R (R Z6883 u68 68) u118 118),Z951,Z951⟩,⟨(R u38 Z1941 38),Z7611,(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R u63 Z3269 63),(R Z5215 u106 106)⟩,⟨⟨Z1093,(R (R Z7014 u70 70) u118 118),Z1093,Z1093⟩,⟨Z2328,Z7753,Z2328,Z2328⟩,Z3652,(R Z5482 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5769 u100 100) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1181,Z7049,Z1181,Z1181⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7813 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3763⟩,⟨⟨Z353,Z6458,Z353,Z353⟩,⟨Z1393,(R Z7186 u118 118),Z1393,Z1393⟩,(R u38 Z2761 38),Z4771⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R Z6808 u68 68),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z7361,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,(R u63 Z3128 63),(R Z5063 u100 100)⟩,⟨⟨Z984,(R Z6910 u70 70),Z984,Z984⟩,⟨(R Z2028 u111 111),(R Z7657 u116 116),(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z3454,(R Z5310 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5958 u68 68),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u32 (R u24 Z1202 24) 32),Z7106,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,(R u113 Z2532 113),Z3861⟩,⟨⟨(R u65 Z441 65),Z6698,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1478,Z7227,Z1478,Z1478⟩,(R u127 Z2852 127),Z4794⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R Z6831 u68 68),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨Z1828,Z7443,Z1828,Z1828⟩,Z3210,Z5087⟩,⟨⟨Z1046,(R Z6970 u70 70),Z1046,Z1046⟩,⟨(R u112 Z2076 112),(R Z7695 u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3525,Z5362⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z6070 u70 70),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u26 Z1292 26),(R Z7134 u116 116),(R u26 Z1292 26),(R u26 Z1292 26)⟩,(R u113 Z2575 113),Z3992⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z6733 u68 68),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u32 Z1504 32),Z7257,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u113 Z2943 113),(R Z4832 u107 107)⟩,⟨⟨Z906,(R Z6855 u68 68),Z906,Z906⟩,⟨(R u38 Z1929 38),Z7587,(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R u127 Z3250 127),(R Z5190 u124 124)⟩,⟨⟨(R u24 Z1078 24),(R Z6992 u70 70),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2153,Z7737,Z2153,Z2153⟩,Z3615,(R Z5436 u106 106)⟩⟩,⟨⟨⟨(R u38 Z263 38),Z6278,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u26 Z1310 26),Z7157,(R u26 Z1310 26),(R u26 Z1310 26)⟩,Z2667,Z4304⟩,⟨⟨(R u79 Z656 79),(R Z6753 u68 68),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7291 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R (R (R Z3014 u90 90) u106 106) u124 124),Z4880⟩,⟨⟨Z966,(R Z6889 u70 70),Z966,Z966⟩,⟨Z1977,(R Z7620 u116 116),Z1977,Z1977⟩,(R u127 (R u112 Z3298 112) 127),Z5221⟩,⟨⟨Z1107,(R (R Z7020 u70 70) u118 118),Z1107,Z1107⟩,⟨(R Z2342 u111 111),(R Z7764 u118 118),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3682,(R (R Z5488 u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5776 u100 100) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 (R u24 Z1187 24) 32),(R Z7065 u116 116),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨(R u112 (R u108 Z2492 108) 112),(R Z7820 u116 116),(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,Z3774⟩,⟨⟨(R u24 Z369 24),Z6534,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u32 Z1399 32),Z7195,(R u32 Z1399 32),(R u32 Z1399 32)⟩,Z2775,(R Z4777 u106 106)⟩,⟨⟨(R u15 Z728 15),(R Z6814 u68 68),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1770,Z7387,Z1770,Z1770⟩,(R u127 Z3153 127),(R Z5071 u124 124)⟩,⟨⟨(R u24 Z988 24),(R Z6920 u70 70),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u38 Z2033 38),(R Z7670 u116 116),(R u38 Z2033 38),(R u38 Z2033 38)⟩,Z3488,Z5315⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5982 u68 68),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1254,Z7118,Z1254,Z1254⟩,(R u113 Z2536 113),Z3866⟩,⟨⟨(R u65 Z450 65),(R (R Z6714 u68 68) u70 70),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1482,(R Z7236 u118 118),Z1482,Z1482⟩,(R u24 Z2874 24),Z4800⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z6837 u68 68) u118 118),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1837,(R Z7471 u116 116),Z1837,Z1837⟩,Z3222,Z5099⟩,⟨⟨Z1053,(R Z6975 u70 70),Z1053,Z1053⟩,⟨Z2108,(R Z7710 u118 118),Z2108,Z2108⟩,Z3564,(R Z5381 u100 100)⟩⟩,⟨⟨⟨Z194,(R Z6098 u70 70),Z194,Z194⟩,⟨(R u26 Z1296 26),Z7138,(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R u49 Z2597 49),Z4126⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z6738 u68 68),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z7269 u116 116),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,(R u113 Z2953 113),(R Z4839 u100 100)⟩,⟨⟨(R Z914 u90 90),(R (R Z6867 u68 68) u118 118),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u38 Z1933 38),(R Z7594 u116 116),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u127 Z3256 127),(R Z5198 u100 100)⟩,⟨⟨Z1083,(R (R Z6998 u70 70) u116 116),Z1083,Z1083⟩,⟨(R Z2162 u44 44),Z7741,(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3620,Z5442⟩⟩,⟨⟨⟨(R u15 Z309 15),Z6298,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1341,(R Z7168 u118 118),Z1341,Z1341⟩,Z2700,Z4751⟩,⟨⟨(R u79 Z660 79),(R (R Z6761 u68 68) u116 116),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z7330 u118 118),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,(R u63 Z3024 63),(R Z4886 u106 106)⟩,⟨⟨(R u24 Z971 24),(R Z6893 u70 70),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2004,(R Z7631 u116 116),Z2004,Z2004⟩,Z3320,(R Z5269 u100 100)⟩,⟨⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R Z7032 u70 70) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2348,(R Z7768 u118 118),Z2348,Z2348⟩,Z3699,(R Z5498 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5615 u100 100) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1168,Z7040,Z1168,Z1168⟩,⟨(R u38 Z2366 38),(R Z7784 u116 116),(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3716⟩,⟨⟨(R u79 Z335 79),(R Z6342 u118 118),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1370,Z7173,Z1370,Z1370⟩,(R u113 Z2738 113),Z4760⟩,⟨⟨Z694,(R (R Z6776 u68 68) u116 116),Z694,Z694⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7345,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z3068 u107 107) u124 124),(R (R Z4892 u107 107) u124 124)⟩,⟨⟨(R u24 Z977 24),(R Z6901 u70 70),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2013,Z7643,Z2013,Z2013⟩,Z3351,(R Z5276 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5840 u106 106) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1192 24),Z7096,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u113 Z2525 113),(R Z7838 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3800⟩,⟨⟨(R (R (R (R Z405 u68 68) u70 70) u80 80) u88 88),(R Z6562 u118 118),(R (R (R (R Z405 u68 68) u70 70) u80 80) u88 88),(R (R (R (R Z405 u68 68) u70 70) u80 80) u88 88)⟩,⟨(R u32 Z1412 32),Z7218,(R u32 Z1412 32),(R u32 Z1412 32)⟩,(R u127 Z2837 127),Z4783⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z6820 u68 68),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R (R Z1815 u100 100) u107 107),Z7413,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u127 Z3165 127),(R Z5078 u100 100)⟩,⟨⟨(R (R Z1018 u88 88) u116 116),(R Z6934 u70 70),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u38 Z2042 38),(R Z7686 u116 116),(R u38 Z2042 38),(R u38 Z2042 38)⟩,Z3498,Z5322⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6030 u70 70),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1282 u90 90),(R Z7126 u118 118),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u49 Z2542 49),Z3880⟩,⟨⟨(R Z481 u12 12),(R (R Z6722 u68 68) u70 70),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1496,Z7247,Z1496,Z1496⟩,(R (R Z2909 u88 88) u118 118),(R Z4807 u107 107)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z6845 u68 68) u116 116),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1919 u102 102),Z7568,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R Z3228 u118 118),(R (R Z5150 u100 100) u106 106)⟩,⟨⟨Z1070,(R Z6982 u70 70),Z1070,Z1070⟩,⟨(R Z2134 u106 106),(R Z7720 u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3575,(R Z5405 u107 107)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6198,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1302 26),Z7145,(R u26 Z1302 26),(R u26 Z1302 26)⟩,(R u113 Z2634 113),Z4256⟩,⟨⟨(R u15 Z621 15),(R (R Z6745 u68 68) u116 116),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1535,Z7277,Z1535,Z1535⟩,Z2965,(R (R Z4862 u100 100) u107 107)⟩,⟨⟨Z948,(R Z6880 u68 68),Z948,Z948⟩,⟨(R u38 Z1938 38),Z7604,(R u38 Z1938 38),(R u38 Z1938 38)⟩,(R u63 Z3265 63),Z5210⟩,⟨⟨(R u24 Z1090 24),(R Z7009 u70 70),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2319,Z7750,Z2319,Z2319⟩,Z3644,(R Z5470 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5650 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1177 u88 88),Z7045,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u112 Z2378 112),(R Z7801 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3735⟩,⟨⟨(R u79 Z344 79),(R Z6438 u116 116),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1389,Z7180,Z1389,Z1389⟩,(R u113 Z2745 113),Z4767⟩,⟨⟨Z707,(R Z6792 u68 68),Z707,Z707⟩,⟨(R u38 Z1723 38),Z7355,(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R Z3097 u44 44),Z5057⟩,⟨⟨(R u24 Z981 24),(R Z6906 u70 70),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R Z2024 u111 111),(R Z7649 u116 116),(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z3378,(R (R Z5296 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5860 u107 107) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1198 24),Z7103,(R u24 Z1198 24),(R u24 Z1198 24)⟩,(R u113 Z2529 113),Z3858⟩,⟨⟨(R u65 Z434 65),(R Z6622 u118 118),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1452,(R Z7224 u116 116),Z1452,Z1452⟩,(R u127 Z2847 127),Z4791⟩,⟨⟨(R u79 Z751 79),(R Z6828 u68 68),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1822,Z7436,Z1822,Z1822⟩,Z3195,Z5083⟩,⟨⟨(R (R (R Z1022 u68 68) u88 88) u116 116),(R Z6945 u70 70),(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨(R u112 Z2064 112),Z7690,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3517,Z5349⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6050 u70 70),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1287,Z7130,Z1287,Z1287⟩,(R u49 Z2547 49),Z3982⟩,⟨⟨(R u15 Z531 15),(R (R Z6730 u68 68) u70 70),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R Z7254 u116 116),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,(R u49 Z2920 49),(R Z4828 u100 100)⟩,⟨⟨Z887,(R Z6850 u68 68),Z887,Z887⟩,⟨(R u38 Z1925 38),Z7581,(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u63 (R Z3247 u31 31) 63),(R Z5175 u106 106)⟩,⟨⟨Z1075,(R (R Z6989 u70 70) u116 116),Z1075,Z1075⟩,⟨Z2144,(R Z7731 u116 116),Z2144,Z2144⟩,Z3596,Z5416⟩⟩,⟨⟨⟨(R u38 Z251 38),Z6246,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u26 Z1306 26),Z7151,(R u26 Z1306 26),(R u26 Z1306 26)⟩,Z2664,Z4301⟩,⟨⟨(R u79 Z646 79),(R Z6749 u68 68),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z7288 u118 118),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,(R u26 Z2981 26),(R Z4876 u106 106)⟩,⟨⟨Z960,(R Z6884 u70 70),Z960,Z960⟩,⟨(R u38 Z1942 38),Z7612,(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R u63 (R u32 Z3271 32) 63),(R Z5216 u107 107)⟩,⟨⟨Z1094,(R Z7015 u70 70),Z1094,Z1094⟩,⟨Z2329,Z7755,Z2329,Z2329⟩,Z3656,Z5485⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5771 u100 100) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 (R u24 Z1184 24) 32),(R Z7050 u116 116),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7815 u116 116) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3765⟩,⟨⟨(R u24 Z359 24),Z6462,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1394,Z7190,Z1394,Z1394⟩,(R u38 Z2767 38),Z4772⟩,⟨⟨(R (R Z721 u70 70) u80 80),(R Z6809 u68 68),(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R (R Z1761 u100 100) u102 102),Z7369,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u63 Z3140 63),(R Z5066 u106 106)⟩,⟨⟨Z985,(R (R Z6914 u70 70) u116 116),Z985,Z985⟩,⟨(R Z2029 u111 111),Z7659,(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3456,Z5311⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5966 u68 68),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1205 24),Z7108,(R u24 Z1205 24),(R u24 Z1205 24)⟩,(R u113 Z2533 113),Z3862⟩,⟨⟨(R u65 Z446 65),(R (R Z6702 u116 116) u118 118),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1479,Z7228,Z1479,Z1479⟩,Z2855,Z4796⟩,⟨⟨(R u15 Z760 15),(R Z6832 u68 68),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1830,Z7446,Z1830,Z1830⟩,Z3213,Z5090⟩,⟨⟨Z1048,(R Z6971 u70 70),Z1048,Z1048⟩,⟨(R (R Z2079 u100 100) u102 102),Z7696,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,Z3546,(R Z5374 u100 100)⟩⟩,⟨⟨⟨Z164,(R Z6086 u70 70),Z164,Z164⟩,⟨(R u26 Z1293 26),(R Z7135 u118 118),(R u26 Z1293 26),(R u26 Z1293 26)⟩,(R u113 Z2576 113),Z3997⟩,⟨⟨(R u79 Z550 79),(R Z6735 u68 68),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1506 26),(R Z7262 u116 116),(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R u113 Z2946 113),Z4835⟩,⟨⟨(R Z911 u90 90),(R (R Z6861 u68 68) u118 118),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u38 Z1930 38),Z7588,(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u127 Z3252 127),Z5191⟩,⟨⟨(R u24 Z1079 24),(R Z6993 u70 70),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2154,(R Z7738 u116 116),Z2154,Z2154⟩,Z3616,(R Z5437 u107 107)⟩⟩,⟨⟨⟨Z268,(R Z6282 u116 116),Z268,Z268⟩,⟨(R u26 Z1311 26),Z7159,(R u26 Z1311 26),(R u26 Z1311 26)⟩,Z2669,Z4310⟩,⟨⟨(R u79 Z657 79),(R Z6754 u68 68),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7292 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R (R (R Z3015 u90 90) u106 106) u124 124),(R Z4881 u124 124)⟩,⟨⟨Z967,(R Z6890 u70 70),Z967,Z967⟩,⟨Z1999,(R Z7627 u116 116),Z1999,Z1999⟩,Z3317,(R Z5237 u100 100)⟩,⟨⟨(R (R Z1123 u70 70) u88 88),(R Z7021 u70 70),(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨(R Z2344 u111 111),Z7765,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3683,(R Z5491 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5786 u100 100) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1188 24),(R Z7066 u118 118),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u112 Z2494 112),(R Z7828 u118 118),(R u112 Z2494 112),(R u112 Z2494 112)⟩,Z3793⟩,⟨⟨(R u24 Z372 24),Z6538,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u32 Z1401 32),(R Z7199 u116 116),(R u32 Z1401 32),(R u32 Z1401 32)⟩,Z2806,(R Z4778 u107 107)⟩,⟨⟨(R u15 Z731 15),(R (R Z6815 u68 68) u116 116),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1788,(R (R Z7395 u116 116) u118 118),Z1788,Z1788⟩,(R u127 Z3154 127),Z5072⟩,⟨⟨(R u24 Z989 24),(R Z6921 u70 70),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u38 Z2034 38),(R Z7671 u118 118),(R u38 Z2034 38),(R u38 Z2034 38)⟩,Z3489,(R Z5317 u100 100)⟩⟩,⟨⟨⟨Z88,(R Z5990 u68 68),Z88,Z88⟩,⟨Z1273,Z7119,Z1273,Z1273⟩,(R u113 Z2537 113),Z3868⟩,⟨⟨(R u65 Z452 65),(R (R Z6715 u68 68) u70 70),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1490,Z7237,Z1490,Z1490⟩,(R u24 Z2875 24),Z4801⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6838 u68 68),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1840 u44 44),(R Z7472 u118 118),(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R Z3224 u118 118),(R Z5100 u124 124)⟩,⟨⟨Z1057,(R Z6978 u70 70),Z1057,Z1057⟩,⟨Z2128,Z7711,Z2128,Z2128⟩,Z3566,Z5394⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6106,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1297 26),Z7141,(R u26 Z1297 26),(R u26 Z1297 26)⟩,(R u49 Z2598 49),Z4128⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z6739 u68 68),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u32 (R u26 Z1513 26) 32),(R Z7270 u118 118),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,(R u113 Z2955 113),Z4841⟩,⟨⟨(R Z915 u90 90),(R Z6868 u68 68),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 Z1934 38),(R Z7595 u118 118),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u127 Z3257 127),(R Z5201 u106 106)⟩,⟨⟨Z1086,(R (R Z6999 u70 70) u118 118),Z1086,Z1086⟩,⟨(R Z2210 u44 44),Z7744,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3632,Z5446⟩⟩,⟨⟨⟨(R u15 Z320 15),Z6302,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1363 u31 31),Z7169,(R Z1363 u31 31),(R Z1363 u31 31)⟩,(R u49 Z2705 49),Z4752⟩,⟨⟨Z669,(R (R Z6762 u68 68) u118 118),Z669,Z669⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7332,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u63 Z3025 63),(R (R Z4887 u106 106) u124 124)⟩,⟨⟨Z972,(R Z6894 u70 70),Z972,Z972⟩,⟨Z2006,(R Z7632 u118 118),Z2006,Z2006⟩,Z3324,(R (R Z5270 u100 100) u106 106)⟩,⟨⟨(R (R (R Z1128 u70 70) u88 88) u118 118),(R Z7033 u70 70),(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨(R u38 Z2353 38),Z7776,(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3703,(R Z5501 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5635 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1171,Z7042,Z1171,Z1171⟩,⟨Z2367,(R (R Z7794 u116 116) u118 118),Z2367,Z2367⟩,Z3719⟩,⟨⟨(R u79 Z340 79),Z6402,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1371,Z7176,Z1371,Z1371⟩,(R u113 Z2739 113),(R Z4761 u106 106)⟩,⟨⟨Z695,(R (R Z6777 u68 68) u118 118),Z695,Z695⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7346,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3086,(R Z4893 u107 107)⟩,⟨⟨Z978,(R Z6902 u70 70),Z978,Z978⟩,⟨Z2016,Z7644,Z2016,Z2016⟩,Z3352,(R (R Z5292 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5844 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z7097,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨(R u113 Z2526 113),Z7839,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3813⟩,⟨⟨Z406,Z6566,Z406,Z406⟩,⟨(R u76 Z1428 76),Z7219,(R u76 Z1428 76),(R u76 Z1428 76)⟩,(R u127 Z2840 127),Z4784⟩,⟨⟨(R u79 Z747 79),(R Z6822 u68 68),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1817 u107 107),Z7423,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u127 Z3166 127),Z5080⟩,⟨⟨(R (R (R Z1019 u68 68) u88 88) u116 116),(R Z6935 u70 70),(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨(R u38 Z2043 38),(R Z7687 u118 118),(R u38 Z2043 38),(R u38 Z2043 38)⟩,Z3500,Z5324⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6034 u70 70),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1283 u90 90),Z7127,(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u49 Z2544 49),Z3881⟩,⟨⟨(R u76 Z486 76),(R (R Z6724 u68 68) u70 70),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1497,Z7248,Z1497,Z1497⟩,(R (R Z2910 u88 88) u116 116),Z4810⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z6846 u68 68) u118 118),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1920 u102 102),(R Z7575 u116 116),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R Z3229 u118 118),(R Z5152 u100 100)⟩,⟨⟨Z1071,(R Z6984 u70 70),Z1071,Z1071⟩,⟨Z2141,(R Z7727 u116 116),Z2141,Z2141⟩,Z3579,(R (R Z5406 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6222 u116 116),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1303 26),Z7148,(R u26 Z1303 26),(R u26 Z1303 26)⟩,(R u113 Z2635 113),Z4266⟩,⟨⟨(R u15 Z622 15),(R (R Z6746 u68 68) u118 118),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1536,Z7279,Z1536,Z1536⟩,(R u26 Z2972 26),(R Z4865 u100 100)⟩,⟨⟨Z949,(R (R (R Z6881 u68 68) u116 116) u118 118),Z949,Z949⟩,⟨(R u38 Z1939 38),Z7606,(R u38 Z1939 38),(R u38 Z1939 38)⟩,(R u63 Z3266 63),(R Z5212 u100 100)⟩,⟨⟨(R u24 Z1091 24),(R Z7012 u70 70),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2326,(R Z7751 u116 116),Z2326,Z2326⟩,Z3647,(R (R Z5471 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5690 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1179 u88 88),Z7046,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2384,Z7804,Z2384,Z2384⟩,Z3739⟩,⟨⟨(R u79 Z346 79),(R Z6442 u118 118),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1390,Z7181,Z1390,Z1390⟩,(R Z2750 u118 118),Z4768⟩,⟨⟨Z716,(R Z6806 u68 68),Z716,Z716⟩,⟨Z1736,(R Z7359 u116 116),Z1736,Z1736⟩,(R u63 Z3125 63),Z5058⟩,⟨⟨(R u24 Z982 24),(R Z6907 u70 70),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z2025 u111 111),(R Z7650 u118 118),(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z3397,(R Z5297 u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5872 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R Z7104 u116 116),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,(R u113 Z2530 113),Z3859⟩,⟨⟨(R u65 Z437 65),Z6650,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1468 u31 31),(R Z7225 u118 118),(R Z1468 u31 31),(R Z1468 u31 31)⟩,(R u127 Z2849 127),(R Z4792 u106 106)⟩,⟨⟨(R u79 Z752 79),(R Z6829 u68 68),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1824,Z7437,Z1824,Z1824⟩,Z3201,Z5085⟩,⟨⟨Z1023,(R Z6959 u70 70),Z1023,Z1023⟩,⟨(R u112 Z2065 112),Z7693,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3519,(R Z5350 u124 124)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z6062 u70 70),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u26 Z1290 26),Z7131,(R u26 Z1290 26),(R u26 Z1290 26)⟩,(R u49 Z2549 49),Z3986⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z6731 u68 68),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u32 Z1502 32),(R Z7255 u118 118),(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u49 Z2932 49),Z4830⟩,⟨⟨Z902,(R (R Z6853 u68 68) u116 116),Z902,Z902⟩,⟨(R u38 Z1927 38),(R Z7585 u116 116),(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R u127 Z3248 127),(R (R Z5176 u106 106) u124 124)⟩,⟨⟨Z1076,(R (R Z6990 u70 70) u118 118),Z1076,Z1076⟩,⟨Z2145,(R Z7732 u118 118),Z2145,Z2145⟩,Z3613,(R Z5417 u124 124)⟩⟩,⟨⟨⟨(R u38 Z256 38),Z6250,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u26 Z1307 26),(R Z7155 u116 116),(R u26 Z1307 26),(R u26 Z1307 26)⟩,Z2665,Z4302⟩,⟨⟨(R u79 Z647 79),(R Z6751 u68 68),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z7289,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R u26 Z2984 26),(R Z4877 u107 107)⟩,⟨⟨Z964,(R Z6886 u70 70),Z964,Z964⟩,⟨(R u38 Z1943 38),(R Z7616 u118 118),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u127 Z3292 127),Z5219⟩,⟨⟨Z1095,(R Z7018 u70 70),Z1095,Z1095⟩,⟨Z2330,Z7758,Z2330,Z2330⟩,Z3660,(R Z5486 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5772 u100 100) u106 106) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1185 24),(R Z7051 u118 118),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7816 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3767⟩,⟨⟨(R u24 Z365 24),Z6470,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u32 (R u26 Z1395 26) 32),Z7191,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,(R u38 Z2769 38),(R Z4774 u100 100)⟩,⟨⟨(R (R Z723 u70 70) u80 80),(R Z6810 u68 68),(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z7375 u118 118),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u127 Z3151 127),Z5068⟩,⟨⟨Z986,(R (R Z6915 u70 70) u118 118),Z986,Z986⟩,⟨Z2030,Z7663,Z2030,Z2030⟩,Z3458,(R Z5312 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5970 u68 68),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1235,(R Z7115 u116 116),Z1235,Z1235⟩,(R u113 Z2534 113),Z3863⟩,⟨⟨(R u65 Z447 65),(R Z6710 u118 118),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1480,Z7230,Z1480,Z1480⟩,Z2859,(R Z4797 u124 124)⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z6835 u68 68),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1831,(R Z7459 u118 118),Z1831,Z1831⟩,Z3216,(R Z5092 u100 100)⟩,⟨⟨Z1051,(R Z6972 u70 70),Z1051,Z1051⟩,⟨Z2083,(R Z7702 u116 116),Z2083,Z2083⟩,Z3547,(R Z5379 u100 100)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z6090 u70 70) u116 116),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u26 Z1294 26),Z7136,(R u26 Z1294 26),(R u26 Z1294 26)⟩,(R u113 Z2577 113),Z4002⟩,⟨⟨(R u79 Z555 79),(R Z6736 u68 68),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1507 26),(R Z7263 u118 118),(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R u113 Z2947 113),(R Z4836 u124 124)⟩,⟨⟨(R Z912 u90 90),(R Z6863 u68 68),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u38 Z1931 38),Z7589,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u127 Z3253 127),Z5193⟩,⟨⟨(R u24 Z1080 24),(R Z6994 u70 70),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2155,(R Z7739 u118 118),Z2155,Z2155⟩,Z3618,Z5440⟩⟩,⟨⟨⟨Z300,(R Z6286 u118 118),Z300,Z300⟩,⟨(R u26 Z1312 26),Z7162,(R u26 Z1312 26),(R u26 Z1312 26)⟩,Z2670,Z4360⟩,⟨⟨(R u79 Z658 79),(R Z6755 u68 68),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7321,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R (R (R Z3017 u90 90) u106 106) u124 124),Z4882⟩,⟨⟨Z969,(R Z6891 u70 70),Z969,Z969⟩,⟨Z2001,(R Z7628 u118 118),Z2001,Z2001⟩,Z3318,Z5244⟩,⟨⟨(R (R Z1124 u88 88) u118 118),(R Z7023 u70 70),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R Z2345 u111 111),(R (R Z7766 u116 116) u118 118),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3686,(R Z5496 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5787 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1189 24),Z7071,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u112 (R u108 Z2497 108) 112),(R (R Z7830 u116 116) u118 118),(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,Z3794⟩,⟨⟨Z375,Z6542,Z375,Z375⟩,⟨(R u32 (R u26 Z1405 26) 32),(R Z7200 u118 118),(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,(R u63 Z2814 63),Z4779⟩,⟨⟨(R u15 Z734 15),(R (R Z6816 u68 68) u118 118),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1812 u100 100) u107 107),(R Z7396 u116 116),(R (R Z1812 u100 100) u107 107),(R (R Z1812 u100 100) u107 107)⟩,(R u127 Z3162 127),Z5073⟩,⟨⟨Z990,(R (R Z6929 u70 70) u116 116),Z990,Z990⟩,⟨Z2036,(R Z7683 u118 118),Z2036,Z2036⟩,Z3491,Z5319⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5994 u68 68),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1274,Z7120,Z1274,Z1274⟩,(R u113 Z2538 113),Z3874⟩,⟨⟨Z455,(R (R Z6719 u68 68) u70 70),Z455,Z455⟩,⟨Z1491,Z7238,Z1491,Z1491⟩,(R u24 Z2878 24),(R Z4803 u100 100)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6839 u68 68),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1873 38),(R (R Z7486 u116 116) u118 118),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R Z3225 u118 118),Z5101⟩,⟨⟨Z1058,(R (R Z6979 u70 70) u116 116),Z1058,Z1058⟩,⟨(R (R Z2130 u106 106) u107 107),(R Z7715 u116 116),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,Z3569,(R Z5395 u124 124)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6130,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1298 26),(R Z7142 u116 116),(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u49 Z2610 49),Z4142⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z6741 u68 68),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u32 Z1514 32),Z7271,(R u32 Z1514 32),(R u32 Z1514 32)⟩,(R u113 Z2956 113),(R Z4843 u107 107)⟩,⟨⟨Z917,(R Z6870 u68 68),Z917,Z917⟩,⟨(R u38 Z1935 38),Z7596,(R u38 Z1935 38),(R u38 Z1935 38)⟩,(R u127 Z3259 127),Z5205⟩,⟨⟨(R u24 Z1087 24),(R Z7000 u70 70),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R Z2212 u44 44),(R Z7745 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3633,(R Z5448 u107 107)⟩⟩,⟨⟨⟨(R u79 Z328 79),Z6310,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1364 u31 31),(R (R Z7170 u116 116) u118 118),(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R u49 Z2706 49),Z4753⟩,⟨⟨Z671,(R Z6763 u68 68),Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7340 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u63 Z3037 63),(R Z4888 u106 106)⟩,⟨⟨Z973,(R (R Z6898 u70 70) u116 116),Z973,Z973⟩,⟨Z2007,Z7633,Z2007,Z2007⟩,Z3325,(R Z5272 u100 100)⟩,⟨⟨Z1129,(R (R (R Z7034 u70 70) u116 116) u118 118),Z1129,Z1129⟩,⟨Z2355,(R Z7779 u116 116),Z2355,Z2355⟩,Z3704,(R Z5506 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17561 ok17561)
