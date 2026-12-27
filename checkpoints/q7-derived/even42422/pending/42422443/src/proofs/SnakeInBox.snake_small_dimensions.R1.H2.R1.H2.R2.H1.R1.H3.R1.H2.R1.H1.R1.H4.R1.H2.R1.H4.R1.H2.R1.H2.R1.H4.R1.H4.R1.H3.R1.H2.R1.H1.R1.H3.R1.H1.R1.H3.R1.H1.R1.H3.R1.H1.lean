import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s23609 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119858042454056) (lf 90117) (lf 90117)) (node (lf 26940786663461) (lf 105015306682418) (lf 26940786663461) (lf 26940786663461)) (node (lf 63228026200147) (lf 7674692292762348781588) (lf 63228026200147) (lf 63228026200147)) (node (lf 1153058410315284664) (lf 1098992666073170000) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11476885643) (lf 116560447045686) (lf 11476885643) (lf 11476885643)) (node (lf 59927477723173) (lf 134155384815720) (lf 59927477723173) (lf 59927477723173)) (node (lf 2040023) (lf 936849882931986468) (lf 2040023) (lf 2040023)) (lf 17249018097)) (node (node (lf 10182981046450943836164) (lf 122604674154504) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7852236821) (lf 7674692286165279014920) (lf 7852236821) (lf 7852236821)) (node (lf 1990887) (lf 9002947950159027896362) (lf 1990887) (lf 1990887)) (lf 3457359)) (node (node (lf 88521223348365) (lf 122608700391460) (lf 88521223348365) (lf 88521223348365)) (node (lf 516151) (lf 76973062094860) (lf 516151) (lf 516151)) (node (lf 62129454063665) (lf 936846586007912498) (lf 62129454063665) (lf 62129454063665)) (lf 100065222246416))) (node (node (node (lf 1409392645) (lf 9298239969427482083368) (lf 1409392645) (lf 1409392645)) (node (lf 31339370061833) (lf 1004410481660166204) (lf 31339370061833) (lf 31339370061833)) (node (lf 1089990970819895442) (lf 9002902902068126203924) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 68727329366109)) (node (node (lf 774698310208405636) (lf 123159664394326) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403384971407) (lf 6789068426640514777096) (lf 131403384971407) (lf 131403384971407)) (node (lf 9224371956382669815962) (lf 107759387836452) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522833)) (node (node (lf 12282159251) (lf 891817738975625228) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 909801898499457032) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892455) (lf 945857082320945200) (lf 1892455) (lf 1892455)) (lf 3375457)) (node (node (lf 221207) (lf 1004400584578973734) (lf 221207) (lf 221207)) (node (lf 5839052807) (lf 9002956940865608237068) (lf 5839052807) (lf 5839052807)) (node (lf 16577880275) (lf 936849884811231288) (lf 16577880275) (lf 16577880275)) (lf 136349106503696))) (node (node (node (lf 9597689991) (lf 119858310889516) (lf 9597689991) (lf 9597689991)) (node (lf 10994736874783114616842) (lf 909835989198389318) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 16443416787) (lf 891803990382395428) (lf 16443416787) (lf 16443416787)) (lf 1153060609204125884)) (node (node (lf 44531361882121) (lf 131955757547606) (lf 44531361882121) (lf 44531361882121)) (node (lf 11216124826914795126824) (lf 891787497707962376) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 139103053766813) (lf 134148204068900) (lf 139103053766813) (lf 139103053766813)) (lf 3309867)) (node (node (lf 12416458889) (lf 1004403881905946644) (lf 12416458889) (lf 12416458889)) (node (lf 103916399648923) (lf 7305577262904345001996) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925227) (lf 107759119401008) (lf 1925227) (lf 1925227)) (lf 3309933)) (node (node (lf 1826959) (lf 882810541734133802) (lf 1826959) (lf 1826959)) (node (lf 1477237857751449608) (lf 1098959680723779604) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 136905641205973) (lf 936852083834486844) (lf 136905641205973) (lf 136905641205973)) (lf 100066027552796))) (node (node (node (lf 11342520455) (lf 116559910174766) (lf 11342520455) (lf 11342520455)) (node (lf 33538393350187) (lf 1004418179583852624) (lf 33538393350187) (lf 33538393350187)) (node (lf 134704470204565) (lf 108856349163556) (lf 134704470204565) (lf 134704470204565)) (lf 2023647)) (node (node (lf 936836693155217544) (lf 122604673597448) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 3825623061) (lf 828737101985349640) (lf 3825623061) (lf 3825623061)) (node (lf 1585337444088905760) (lf 846770192460939306) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 3547567)) (node (node (lf 14698111115) (lf 122605479493652) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860077) (lf 76972793561100) (lf 68723570860077) (lf 68723570860077)) (node (lf 1957999) (lf 120953259130928) (lf 1957999) (lf 1957999)) (lf 3219847)) (node (node (lf 10847144912192706764806) (lf 122609640030256) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 6510223377) (lf 81370840170516) (lf 6510223377) (lf 6510223377)) (node (lf 16577781943) (lf 1098986069003403332) (lf 16577781943) (lf 16577781943)) (lf 6420241649148895789096)))) (node (node (node (node (lf 155659) (lf 138549740404776) (lf 155659) (lf 155659)) (node (lf 31339370061863) (lf 1098983324385181746) (lf 31339370061863) (lf 31339370061863)) (node (lf 12470512453668972429395) (lf 846758101054357524) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 16980599027)) (node (node (lf 80999653353768227677749252) (lf 123157785346106) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103365704237196) (lf 630578717038575624) (lf 103365704237196) (lf 103365704237196)) (node (lf 136354475983060) (lf 882808885621522468) (lf 136354475983060) (lf 136354475983060)) (lf 3195139)) (node (node (lf 10537312389) (lf 1099000913752653832) (lf 10537312389) (lf 10537312389)) (node (lf 93696104730989123407855654) (lf 7305793433487435923464) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7315726437) (lf 1098971775352242218) (lf 7315726437) (lf 7315726437)) (lf 3277139)) (node (node (lf 121506840682637) (lf 122609103093796) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564847) (lf 846753703007846412) (lf 1564847) (lf 1564847)) (node (lf 16175186128) (lf 7674692312553558081592) (lf 16175186128) (lf 16175186128)) (lf 116557896908816))) (node (node (node (lf 4630683653) (lf 100067101294636) (lf 4630683653) (lf 4630683653)) (node (lf 89464347826477860678582280) (lf 891820491177246788) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 64327672045651) (lf 936830093601931284) (lf 64327672045651) (lf 64327672045651)) (lf 114852675792886373586534460)) (node (node (lf 1171471) (lf 138553095848026) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 7748299118475156291592) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53332555816989) (lf 108858631045156) (lf 53332555816989) (lf 53332555816989)) (lf 3522847)) (node (node (lf 14429905047) (lf 122604942622732) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136297) (lf 945830695518486536) (lf 66524279136297) (lf 66524279136297)) (node (lf 7047274535) (lf 1098979471933243440) (lf 7047274535) (lf 7047274535)) (lf 3490145)) (node (node (lf 1319063) (lf 1004410480183771174) (lf 1319063) (lf 1319063)) (node (lf 126458200121478) (lf 1098955282677858316) (lf 126458200121478) (lf 126458200121478)) (node (lf 16309182643) (lf 101162318364728) (lf 16309182643) (lf 16309182643)) (lf 8855391997673941401616))) (node (node (node (lf 11208351879) (lf 8855392013067104190508) (lf 11208351879) (lf 11208351879)) (node (lf 129204361732267) (lf 1004418178912763974) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510330785941) (lf 828755793682972708) (lf 121510330785941) (lf 121510330785941)) (lf 1007727)) (node (node (lf 79724190736521) (lf 138553095848026) (lf 79724190736521) (lf 79724190736521)) (node (lf 7717969971) (lf 74774038741000) (lf 7717969971) (lf 7717969971)) (node (lf 1135030266232520916) (lf 936839987327270950) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3244337)) (node (node (lf 828750302433935496) (lf 1004410478975811604) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 102816351084699) (lf 666609717644263436) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040943819) (lf 108858631045168) (lf 16040943819) (lf 16040943819)) (lf 3457393)) (node (node (lf 6509830161) (lf 1098983323848310826) (lf 6509830161) (lf 6509830161)) (node (lf 15705260235) (lf 6936741465019331723284) (lf 15705260235) (lf 15705260235)) (node (lf 1135043461982863572) (lf 1098981670956892220) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 119857237147676))) (node (node (node (lf 11342585993) (lf 131953073193006) (lf 11342585993) (lf 11342585993)) (node (lf 24741897609229) (lf 122609506025552) (lf 24741897609229) (lf 24741897609229)) (node (lf 1540295949585891350) (lf 7248150564) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 1827007)) (node (node (lf 10134659219) (lf 122604673695752) (lf 10134659219) (lf 10134659219)) (node (lf 7852236851) (lf 936823494652854280) (lf 7852236851) (lf 7852236851)) (node (lf 17248821469) (lf 93465468076074) (lf 17248821469) (lf 17248821469)) (lf 3293509)) (node (node (lf 33537050976269) (lf 122606686879780) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389107741) (lf 765688905688498188) (lf 8389107741) (lf 8389107741)) (node (lf 909415) (lf 6936804531906789441586) (lf 909415) (lf 909415)) (lf 3359103)) (node (node (lf 100616656707719) (lf 14966161456) (lf 100616656707719) (lf 100616656707719)) (node (lf 7583965201) (lf 7305712375291212873748) (lf 7583965201) (lf 7583965201)) (node (lf 66528306077753) (lf 9002947965552190685254) (lf 66528306077753) (lf 66528306077753)) (lf 7895981175048344272936)))) (node (node (node (node (lf 1204357) (lf 123156577386536) (lf 1204357) (lf 1204357)) (node (lf 57728185999399) (lf 1004410481391730744) (lf 57728185999399) (lf 57728185999399)) (node (lf 12470512453668972421138) (lf 7748515297854340235284) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 16846315739)) (node (node (lf 95117487743115) (lf 1753174) (lf 95117487743115) (lf 95117487743115)) (node (lf 103365704237196) (lf 7305541231908302716936) (lf 103365704237196) (lf 103365704237196)) (node (lf 12765696388745191374874) (lf 103361072824356) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3318163)) (node (node (lf 1237015) (lf 122604942032908) (lf 1237015) (lf 1237015)) (node (lf 135802102669491) (lf 882780301003620360) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852630117) (lf 936846584397054000) (lf 7852630117) (lf 7852630117)) (lf 3359063)) (node (node (lf 121508719730829) (lf 122610311200804) (lf 121508719730829) (lf 121508719730829)) (node (lf 15302557893) (lf 882782500026875916) (lf 15302557893) (lf 15302557893)) (node (lf 1990771) (lf 7674728341350577111096) (lf 1990771) (lf 1990771)) (lf 131951059927056))) (node (node (node (lf 13221568645) (lf 116559775957036) (lf 13221568645) (lf 13221568645)) (node (lf 12349415590) (lf 1004418178778546244) (lf 12349415590) (lf 12349415590)) (node (lf 64327135158293) (lf 9003001981259928535060) (lf 64327135158293) (lf 64327135158293)) (lf 141304224719037)) (node (node (lf 9731956875) (lf 117661971955796) (lf 9731956875) (lf 9731956875)) (node (lf 62125695688749) (lf 9002677715489687502856) (lf 62125695688749) (lf 62125695688749)) (node (lf 68725987057749) (lf 1098989367538040868) (lf 68725987057749) (lf 68725987057749)) (lf 3309861)) (node (node (lf 12416376969) (lf 1004393986301149204) (lf 12416376969) (lf 12416376969)) (node (lf 16711622825) (lf 74774039298056) (lf 16711622825) (lf 16711622825)) (node (lf 16577781927) (lf 990895278289027120) (lf 16577781927) (lf 16577781927)) (lf 3228003)) (node (node (lf 1269911) (lf 1004418176765280294) (lf 1269911) (lf 1269911)) (node (lf 7047094343) (lf 846758097832935444) (lf 7047094343) (lf 7047094343)) (node (lf 8389599349) (lf 7674728343549600366652) (lf 8389599349) (lf 8389599349)) (lf 92369446043676))) (node (node (node (lf 13356032135) (lf 9150666019036560490540) (lf 13356032135) (lf 13356032135)) (node (lf 129204361715851) (lf 122608834936902) (lf 129204361715851) (lf 129204361715851)) (node (lf 16443482325) (lf 936842186350477348) (lf 16443482325) (lf 16443482325)) (lf 2105583)) (node (node (lf 114908697043081) (lf 138555109113976) (lf 114908697043081) (lf 114908697043081)) (node (lf 133603213598867) (lf 747672311913824264) (lf 133603213598867) (lf 133603213598867)) (node (lf 1135028616763703452) (lf 882796793409601574) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3506487)) (node (node (lf 6107389979) (lf 1004413777510744084) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029082) (lf 765688905285795852) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15772246187) (lf 945870276460675120) (lf 15772246187) (lf 15772246187)) (lf 3252619)) (node (node (lf 1319057) (lf 105015977410608) (lf 1319057) (lf 1319057)) (node (lf 5436432455) (lf 801722100888240148) (lf 5436432455) (lf 5436432455)) (node (lf 8121147479) (lf 891820485607211076) (lf 8121147479) (lf 8121147479)) (lf 116558702215196))) (node (node (node (lf 5033271307) (lf 1490998) (lf 5033271307) (lf 5033271307)) (node (lf 59926403964941) (lf 1098993770618060882) (lf 59926403964941) (lf 59926403964941)) (node (lf 16577650887) (lf 882803388063301668) (lf 16577650887) (lf 16577650887)) (lf 8658067569)) (node (node (lf 12013723795) (lf 1004410478170505224) (lf 12013723795) (lf 12013723795)) (node (lf 4094107685) (lf 801715507442368520) (lf 4094107685) (lf 4094107685)) (node (lf 876645) (lf 9002857878166480322602) (lf 876645) (lf 876645)) (lf 3539273)) (node (node (lf 85837127537679366701088780) (lf 14965669924) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 139100906021021) (lf 765688909446594572) (lf 139100906021021) (lf 139100906021021)) (node (lf 16175194287) (lf 7674692309255023198258) (lf 16175194287) (lf 16175194287)) (lf 3539327)) (node (node (lf 127005875364007) (lf 860290894866645042) (lf 127005875364007) (lf 127005875364007)) (node (lf 15034097808) (lf 9002812830075578630164) (lf 15034097808) (lf 15034097808)) (node (lf 13872528070710259417144) (lf 1098987168515031110) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 95668786282536)))) (node (node (node (node (lf 80273610948740) (lf 8855392010868080934952) (lf 80273610948740) (lf 80273610948740)) (node (lf 57727649128485) (lf 105015709368376) (lf 57727649128485) (lf 57727649128485)) (node (lf 133605092909203) (lf 7453376399873705295892) (lf 133605092909203) (lf 133605092909203)) (lf 9298289549712696230074)) (node (node (lf 95118293082253) (lf 2031736) (lf 95118293082253) (lf 95118293082253)) (node (lf 91277957943850287122169870) (lf 666607514057605128) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9224371956933029675210) (lf 936856480001851428) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244301)) (node (node (lf 1237139) (lf 860285394758287372) (lf 1237139) (lf 1237139)) (node (lf 7010591510958326464662) (lf 7748524298456525225992) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852564517) (lf 882806686598234160) (lf 7852564517) (lf 7852564517)) (lf 3490135)) (node (node (lf 8117414157133615939724) (lf 14966161444) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125358554259588) (lf 9002920912068589207564) (lf 125358554259588) (lf 125358554259588)) (node (lf 16577896691) (lf 9002902921859335503928) (lf 16577896691) (lf 16577896691)) (lf 117657408552976))) (node (node (node (lf 882786900221427845) (lf 136350985551916) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 12349415560) (lf 107764958199876) (lf 12349415560) (lf 12349415560)) (node (lf 64327135043605) (lf 765703198936973348) (lf 64327135043605) (lf 64327135043605)) (lf 1153060609606975676)) (node (node (lf 11745222791) (lf 136353669906516) (lf 11745222791) (lf 11745222791)) (node (lf 26941055115281) (lf 801715503818375176) (lf 26941055115281) (lf 26941055115281)) (node (lf 139103322218715) (lf 990907372917112868) (lf 139103322218715) (lf 139103322218715)) (lf 3227943)) (node (node (lf 1319061) (lf 122605479002132) (lf 1319061) (lf 1319061)) (node (lf 94902964506261946789871642) (lf 6272559594774731063308) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8121098345) (lf 891820483057057840) (lf 8121098345) (lf 8121098345)) (lf 3211625)) (node (node (lf 1237135) (lf 105014769352746) (lf 1237135) (lf 1237135)) (node (lf 5436383241) (lf 945837291111481364) (lf 5436383241) (lf 5436383241)) (node (lf 139104933028083) (lf 891816087292264508) (lf 139104933028083) (lf 139104933028083)) (lf 94568469331996))) (node (node (node (lf 2751602697) (lf 102266258800686) (lf 2751602697) (lf 2751602697)) (node (lf 1053944578930204810) (lf 1004423676739420234) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 16443416725) (lf 97859890708516) (lf 16443416725) (lf 16443416725)) (lf 2056431)) (node (node (lf 7674566190327676371080) (lf 122610311200831) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 133053390676114) (lf 7305676339897124077576) (lf 133053390676114) (lf 133053390676114)) (node (lf 1827031) (lf 936839988938145830) (lf 1827031) (lf 1827031)) (lf 3440955)) (node (node (lf 14698127515) (lf 1004423673115541524) (lf 14698127515) (lf 14698127515)) (node (lf 4094124077) (lf 846753699786424332) (lf 4094124077) (lf 4094124077)) (node (lf 13429734148749317144620) (lf 1098992666072973360) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3449251)) (node (node (lf 10773348923201055662084) (lf 108864469516336) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 794705) (lf 909808493555744788) (lf 794705) (lf 794705)) (node (lf 16712130743) (lf 8117513256112264724548) (lf 16712130743) (lf 16712130743)) (lf 131951865233436))) (node (node (node (lf 11476770955) (lf 123157516910646) (lf 11476770955) (lf 11476770955)) (node (lf 33538393350157) (lf 122610311331932) (lf 33538393350157) (lf 33538393350157)) (node (lf 15101255893) (lf 97863783039012) (lf 15101255893) (lf 15101255893)) (lf 8657969249)) (node (node (lf 14161436819) (lf 1004413776705437704) (lf 14161436819) (lf 14161436819)) (node (lf 7852204069) (lf 828737105206640648) (lf 7852204069) (lf 7852204069)) (node (lf 1892581) (lf 891806191956049962) (lf 1892581) (lf 1892581)) (lf 3293515)) (node (node (lf 103914386186389) (lf 122607894986788) (lf 103914386186389) (lf 103914386186389)) (node (lf 138551150198940) (lf 846753699786522636) (lf 138551150198940) (lf 138551150198940)) (node (lf 1974385) (lf 9002893911361545863218) (lf 1974385) (lf 1974385)) (lf 8855193839290336739344)) (node (node (lf 1035923583082487942) (lf 891817741525762098) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 131956429430928) (lf 9002839851673342902292) (lf 131956429430928) (lf 131956429430928)) (node (lf 16712130745) (lf 9003002010946742485066) (lf 16712130745) (lf 16712130745)) (lf 102265856147496))))) (node (node (node (node (node (lf 155653) (lf 123156577386536) (lf 155653) (lf 155653)) (node (lf 31338833174565) (lf 122607492726834) (lf 31338833174565) (lf 31338833174565)) (node (lf 63228026216531) (lf 7748479269057321205780) (lf 63228026216531) (lf 63228026216531)) (node (lf 8389615707) (lf 990907373722501202) (lf 8389615707) (lf 8389615707))) (node (node (lf 13624369291) (lf 1523770) (lf 13624369291) (lf 13624369291)) (node (lf 59926403915789) (lf 134153237332076) (lf 59926403915789) (lf 59926403915789)) (node (lf 1843413) (lf 101162049536036) (lf 1843413) (lf 1843413)) (lf 17248952545)) (node (node (lf 10537312403) (lf 105012488142856) (lf 10537312403) (lf 10537312403)) (node (lf 7852040213) (lf 846751503716155400) (lf 7852040213) (lf 7852040213)) (node (lf 1990891) (lf 945849387484594218) (lf 1990891) (lf 1990891)) (lf 3490127)) (node (node (lf 103914654638229) (lf 108864469516324) (lf 103914654638229) (lf 103914654638229)) (node (lf 516143) (lf 9002812825677532119052) (lf 516143) (lf 516143)) (node (lf 111225898279995991999184976) (lf 9002947954557074407474) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 102264245534736))) (node (node (node (lf 2483134469) (lf 9298275998224501112872) (lf 2483134469) (lf 2483134469)) (node (lf 57728186064937) (lf 1004411581171810364) (lf 57728186064937) (lf 57728186064937)) (node (lf 1089990970954113170) (lf 9002920916466635718676) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 68727329366077)) (node (node (lf 774704907479523466) (lf 131955757547606) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 131403384938639) (lf 6936642379230459625480) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810525) (lf 1098986069003108388) (lf 1810525) (lf 1810525)) (lf 3326229)) (node (node (lf 14429642899) (lf 1004411577950584844) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 7748569334452799012872) (lf 1515577) (lf 1515577)) (node (lf 7449944167) (lf 990893079265738800) (lf 7449944167) (lf 7449944167)) (lf 3408225)) (node (node (lf 188431) (lf 860288695038050342) (lf 188431) (lf 188431)) (node (lf 15436792007) (lf 9003001976861882023948) (lf 15436792007) (lf 15436792007)) (node (lf 16577880243) (lf 9002947957855609290808) (lf 16577880243) (lf 16577880243)) (lf 138548129792016))) (node (node (node (lf 10134560903) (lf 123156845821996) (lf 10134560903) (lf 10134560903)) (node (lf 10994736881380184383498) (lf 1004413780866187334) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14295916693) (lf 91266444738596) (lf 14295916693) (lf 14295916693)) (lf 1056887)) (node (node (lf 44533509398541) (lf 123159932829786) (lf 44533509398541) (lf 44533509398541)) (node (lf 91882494582086001678942224) (lf 909801896485879816) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709890928797) (lf 134148204101668) (lf 123709890928797) (lf 123709890928797)) (lf 3326251)) (node (node (lf 1319049) (lf 860290892853379092) (lf 1319049) (lf 1319049)) (node (lf 138001394393267) (lf 7453151215494289850380) (lf 138001394393267) (lf 138001394393267)) (node (lf 7315742795) (lf 107759387836464) (lf 7315742795) (lf 7315742795)) (lf 3342701)) (node (node (lf 8191210140627507527822) (lf 1004410480452206634) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 6936723450620822208532) (lf 1663051) (lf 1663051)) (node (lf 139104664461525) (lf 9002947960054632546364) (lf 139104664461525) (lf 139104664461525)) (lf 102265050841116))) (node (node (node (lf 9731907717) (lf 117659421818926) (lf 9731907717) (lf 9731907717)) (node (lf 26941055131661) (lf 1004423677142073424) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002017000365523092) (lf 114354578391076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023615)) (node (node (lf 1204243) (lf 1004393985495842824) (lf 1204243) (lf 1204243)) (node (lf 7852204083) (lf 846751500763267080) (lf 7852204083) (lf 7852204083)) (node (lf 12987084341976316379168) (lf 882798990016774186) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3178821)) (node (node (lf 14698373275) (lf 1098983322371915796) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860061) (lf 76973061996556) (lf 68723570860061) (lf 68723570860061)) (node (lf 7584211047) (lf 1098999263142838320) (lf 7584211047) (lf 7584211047)) (lf 3391869)) (node (node (lf 100617059377319) (lf 12818645040) (lf 100617059377319) (lf 100617059377319)) (node (lf 7583965201) (lf 1098959680723877908) (lf 7583965201) (lf 7583965201)) (node (lf 16577650871) (lf 9002920943954426413126) (lf 16577650871) (lf 16577650871)) (lf 6715389554328785485864)))) (node (node (node (node (lf 1161938600137375748) (lf 116559507521576) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 26940786663433) (lf 1099000916571226162) (lf 26940786663433) (lf 26940786663433)) (node (lf 12470404365078758055954) (lf 9002857866071852417044) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 16980599019)) (node (node (lf 9887652990688889487364) (lf 138550948364346) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12617883818) (lf 6272523563778688778248) (lf 12617883818) (lf 12617883818)) (node (lf 1794139) (lf 891816085010481188) (lf 1794139) (lf 1794139)) (lf 3219847)) (node (node (lf 14295474325) (lf 860268902083624972) (lf 14295474325) (lf 14295474325)) (node (lf 93696104730989123407855638) (lf 7453367386077380771848) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852597349) (lf 1098971775352274986) (lf 7852597349) (lf 7852597349)) (lf 3293523)) (node (node (lf 103914386137229) (lf 115461539381284) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 9002857861673805905932) (lf 1613893) (lf 1613893)) (node (lf 140753663541456) (lf 846777892263657528) (lf 140753663541456) (lf 140753663541456)) (lf 117657408552976))) (node (node (node (lf 4630814725) (lf 102266124582956) (lf 4630814725) (lf 4630814725)) (node (lf 89464347826477860678565896) (lf 1004411581708681284) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 51132995624981) (lf 9002947938064399990804) (lf 51132995624981) (lf 51132995624981)) (lf 139105067245789)) (node (node (lf 3154255887) (lf 131956428636256) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664227982) (lf 8117233999950018412552) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725718605909) (lf 108858899480612) (lf 68725718605909) (lf 68725718605909)) (lf 3178789)) (node (node (lf 10134659209) (lf 105013292859412) (lf 10134659209) (lf 10134659209)) (node (lf 8120639529) (lf 9002956938666584981512) (lf 8120639529) (lf 8120639529)) (node (lf 16040911047) (lf 882808885621522480) (lf 16040911047) (lf 16040911047)) (lf 3514795)) (node (node (lf 1319055) (lf 1004411579695415334) (lf 1319055) (lf 1319055)) (node (lf 5436399685) (lf 81367081975828) (lf 5436399685) (lf 5436399685)) (node (lf 9224480056519836713138) (lf 1098979471933636664) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 9150539902853831098384))) (node (node (node (lf 13355835527) (lf 8855401020266358947884) (lf 13355835527) (lf 13355835527)) (node (lf 102815948431499) (lf 990900782491205702) (lf 102815948431499) (lf 102815948431499)) (node (lf 134704470319301) (lf 846770192460890148) (lf 134704470319301) (lf 134704470319301)) (lf 14093889000144529899582)) (node (node (lf 114908697059469) (lf 131956428636256) (lf 114908697059469) (lf 114908697059469)) (node (lf 7718002739) (lf 1098953083654012936) (lf 7718002739) (lf 7718002739)) (node (lf 1008927827197329564) (lf 91266444820518) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3359031)) (node (node (lf 1269787) (lf 891817739512496148) (lf 1269787) (lf 1269787)) (node (lf 138001260109979) (lf 666609717912698892) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040943787) (lf 108858899480624) (lf 16040943787) (lf 16040943787)) (lf 3482023)) (node (node (lf 1319069) (lf 105015306240048) (lf 1319069) (lf 1319069)) (node (lf 14631395466) (lf 765693307493105684) (lf 14631395466) (lf 14631395466)) (node (lf 1117027414004498644) (lf 1098981670956924988) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 131951865233436))) (node (node (node (lf 756683911430455428) (lf 136351119769646) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59926403964965) (lf 1004423677276291154) (lf 59926403964965) (lf 59926403964965)) (node (lf 1540295949585793046) (lf 134148203610148) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 9445859000902036996286)) (node (node (lf 10403094675) (lf 860285394489851912) (lf 10403094675) (lf 10403094675)) (node (lf 3422855189) (lf 74773770403848) (lf 3422855189) (lf 3422855189)) (node (lf 17248821457) (lf 93465736511530) (lf 17248821457) (lf 17248821457)) (lf 3342661)) (node (node (lf 51129237020685) (lf 105014769303588) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570745373) (lf 6936741460621285212172) (lf 68723570745373) (lf 68723570745373)) (node (lf 909359) (lf 7674674294856513683506) (lf 909359) (lf 909359)) (lf 3383707)) (node (node (lf 127005875314855) (lf 134153237332016) (lf 127005875314855) (lf 127005875314855)) (node (lf 62128917192721) (lf 7674647256766074994708) (lf 62128917192721) (lf 62128917192721)) (node (lf 13872528070710259515496) (lf 945864780378947654) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 8264916056523206393896)))) (node (node (node (node (lf 1138823) (lf 131952670539816) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 1004411580903374904) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410953392339) (lf 8117450179329202356244) (lf 120410953392339) (lf 120410953392339)) (lf 16846315707)) (node (node (lf 95118293049483) (lf 1785946) (lf 95118293049483) (lf 95118293049483)) (node (lf 12617883788) (lf 630578721601978376) (lf 12617883788) (lf 12617883788)) (node (lf 138003542139091) (lf 103361341259812) (lf 138003542139091) (lf 138003542139091)) (lf 3350935)) (node (node (lf 5838659603) (lf 1004393985764278284) (lf 5838659603) (lf 5838659603)) (node (lf 135802102669479) (lf 9002893888271801679880) (lf 135802102669479) (lf 135802102669479)) (node (lf 7315693637) (lf 990889780730806320) (lf 7315693637) (lf 7315693637)) (lf 3408215)) (node (node (lf 6936696433977169445004) (lf 12818645028) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14228693124) (lf 891789699013197836) (lf 14228693124) (lf 14228693124)) (node (lf 7852679251) (lf 882806689014251576) (lf 7852679251) (lf 7852679251)) (lf 136349106503696))) (node (node (node (lf 10000375941) (lf 119858310889516) (lf 10000375941) (lf 10000375941)) (node (lf 11342758024) (lf 1004423676336767044) (lf 11342758024) (lf 11342758024)) (node (lf 64327672045637) (lf 81371109064724) (lf 64327672045637) (lf 64327672045637)) (lf 141304224522429)) (node (node (lf 9731956871) (lf 119860995244116) (lf 9731956871) (lf 9731956871)) (node (lf 26941189333009) (lf 747672307484622856) (lf 26941189333009) (lf 26941189333009)) (node (lf 53332555767837) (lf 114356189265956) (lf 53332555767837) (lf 53332555767837)) (lf 3326245)) (node (node (lf 1237129) (lf 860280997248581652) (lf 1237129) (lf 1237129)) (node (lf 136351858475176) (lf 1098953083654569992) (lf 136351858475176) (lf 136351858475176)) (node (lf 15503777959) (lf 103361072824368) (lf 15503777959) (lf 15503777959)) (lf 3260771)) (node (node (lf 1269903) (lf 122606687453222) (lf 1269903) (lf 1269903)) (node (lf 5436399625) (lf 882786895388770324) (lf 5436399625) (lf 5436399625)) (node (lf 8121131093) (lf 882808888037507132) (lf 8121131093) (lf 8121131093)) (lf 7822176177757792567324))) (node (node (node (lf 7305658333200028598407) (lf 100067235512366) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 837765199746654346) (lf 1098987173548294214) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14832803989) (lf 93465468026916) (lf 14832803989) (lf 14832803989)) (lf 2105567)) (node (node (lf 114909770817677) (lf 8855401042256591503444) (lf 114909770817677) (lf 114909770817677)) (node (lf 102266796662930) (lf 9002758780282980319240) (lf 102266796662930) (lf 102266796662930)) (node (lf 1135030266232471708) (lf 891803992664358950) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3522871)) (node (node (lf 10537361555) (lf 1004417076045676564) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150619963546) (lf 76969035464716) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1126030764498567338) (lf 990906273405468720) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3375481)) (node (node (lf 1843361) (lf 122608163455024) (lf 1843361) (lf 1843361)) (node (lf 1504262754050588686) (lf 828743699055116308) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 8121147447) (lf 9002902928456405270596) (lf 8121147447) (lf 8121147447)) (lf 117658213859356))) (node (node (node (lf 5033517067) (lf 116560447045686) (lf 5033517067) (lf 5033517067)) (node (lf 33538393350181) (lf 1099000918718709842) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430036119) (lf 891810587452260388) (lf 14430036119) (lf 14430036119)) (lf 8658067553)) (node (node (lf 14161207443) (lf 891817738707189768) (lf 14161207443) (lf 14161207443)) (node (lf 4094107669) (lf 9002812823478508863496) (lf 4094107669) (lf 4094107669)) (node (lf 942183) (lf 7305793452179133595690) (lf 942183) (lf 942183)) (lf 3162443)) (node (node (lf 85837127663781805736280084) (lf 105015306240036) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100905906333) (lf 765688909715030028) (lf 139100905906333) (lf 139100905906333)) (node (lf 16040943791) (lf 846774593728774194) (lf 16040943791) (lf 16040943791)) (lf 85771570872336)) (node (node (lf 127005338427527) (lf 1004406082942500914) (lf 127005338427527) (lf 127005338427527)) (node (lf 16107839632) (lf 6936804515414115024916) (lf 16107839632) (lf 16107839632)) (node (lf 13872528070710125199416) (lf 1098987168515063878) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 95668786282536)))) (node (node (node (node (lf 1089541) (lf 9150539916047970631720) (lf 1089541) (lf 1089541)) (node (lf 31338833158153) (lf 122607895412792) (lf 31338833158153) (lf 31338833158153)) (node (lf 1089990970954121427) (lf 7674737328758622568468) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 2072701)) (node (node (lf 95118293049477) (lf 2064508) (lf 95118293049477) (lf 95118293049477)) (node (lf 91277957943849737030778894) (lf 6124985639985762959368) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8191345281055680184474) (lf 945863679390810148) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3293453)) (node (node (lf 1237127) (lf 1004403881369075724) (lf 1237127) (lf 1237127)) (node (lf 9076653869361651925158) (lf 891787499989942280) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6778560549) (lf 891813885987192880) (lf 6778560549) (lf 6778560549)) (lf 3359067)) (node (node (lf 8117414155484147122316) (lf 134153237332004) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630279) (lf 936825695555420172) (lf 1630279) (lf 1630279)) (node (lf 16846332147) (lf 909828286778523704) (lf 16846332147) (lf 16846332147)) (lf 119856431841296))) (node (node (node (lf 1105927) (lf 138550008840236) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 122608700719172) (lf 1400875) (lf 1400875)) (node (lf 12544308438262509879316) (lf 91262686642212) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 9445872513900345000124)) (node (node (lf 783705509597364358) (lf 138552693194836) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62125695672361) (lf 828737101985251336) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709890977949) (lf 1098993765584617508) (lf 123709890977949) (lf 123709890977949)) (lf 3326247)) (node (node (lf 12416360585) (lf 860285395295158292) (lf 12416360585) (lf 12416360585)) (node (lf 94905178124558541550665754) (lf 666609713886167052) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7584161833) (lf 936856480001851440) (lf 7584161833) (lf 7584161833)) (lf 3178861)) (node (node (lf 1564823) (lf 122606955397162) (lf 1564823) (lf 1564823)) (node (lf 7046995977) (lf 990873288056274964) (lf 7046995977) (lf 7046995977)) (node (lf 139104664576213) (lf 891816087560699964) (lf 139104664576213) (lf 139104664576213)) (lf 94568469331996))) (node (node (node (lf 9740061023700435124228) (lf 102266258800686) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1053944579064422538) (lf 122609103339594) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 134705007206597) (lf 101158828245028) (lf 134705007206597) (lf 134705007206597)) (lf 2056415)) (node (node (lf 936828446616682632) (lf 860268901815189512) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1089973376620322962) (lf 765686710423339016) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1843297) (lf 1098969576328986662) (lf 1843297) (lf 1843297)) (lf 3506491)) (node (node (lf 12550627475) (lf 105013293416468) (lf 12550627475) (lf 12550627475)) (node (lf 4094124061) (lf 882782497342259212) (lf 4094124061) (lf 4094124061)) (node (lf 13429788193594314407980) (lf 990907372917112880) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3506553)) (node (node (lf 1368103) (lf 122608834625584) (lf 1368103) (lf 1368103)) (node (lf 925777) (lf 936830091722620948) (lf 925777) (lf 925777)) (node (lf 16577880279) (lf 9002956971651933814852) (lf 16577880279) (lf 16577880279)) (lf 138548935098396))) (node (node (node (lf 13624254603) (lf 131953610063926) (lf 13624254603) (lf 13624254603)) (node (lf 59927477755949) (lf 12818677864) (lf 59927477755949) (lf 59927477755949)) (node (lf 1761493) (lf 1098976173398310948) (lf 1761493) (lf 1761493)) (lf 17249050873)) (node (node (lf 7748434236364146507923) (lf 1004418174752014344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852204053) (lf 9002839845076273135624) (lf 7852204053) (lf 7852204053)) (node (lf 1925349) (lf 9002902914162754109482) (lf 1925349) (lf 1925349)) (lf 3359055)) (node (node (lf 121506572230805) (lf 105015977410596) (lf 121506572230805) (lf 121506572230805)) (node (lf 1135011022429847708) (lf 936825693676109836) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 62129722695761) (lf 7674737345251296985138) (lf 62129722695761) (lf 62129722695761)) (lf 94567664025616)) (node (node (lf 1035927981128999046) (lf 1004411580500721714) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1728595) (lf 7231970434992514236436) (lf 1728595) (lf 1728595)) (node (lf 17249018101) (lf 1098989367538319434) (lf 17249018101) (lf 17249018101)) (lf 1376296))))) (node (node (node (node (node (lf 90119) (lf 131952670539816) (lf 90119) (lf 90119)) (node (lf 22542605918217) (lf 105015306715186) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033618214931) (lf 8117414150532183326740) (lf 50033618214931) (lf 50033618214931)) (node (lf 8389615675) (lf 9003002015344788996178) (lf 8389615675) (lf 8389615675))) (node (node (lf 13624500363) (lf 116560715481146) (lf 13624500363) (lf 13624500363)) (node (lf 59927477723149) (lf 134155384815724) (lf 59927477723149) (lf 59927477723149)) (node (lf 2040021) (lf 101162317971492) (lf 2040021) (lf 2040021)) (lf 1157563659344281824)) (node (node (lf 14295408787) (lf 122604674187272) (lf 14295408787) (lf 14295408787)) (node (lf 1499191) (lf 846751503984590856) (lf 1499191) (lf 1499191)) (node (lf 133056612319460) (lf 990885383758381098) (lf 133056612319460) (lf 133056612319460)) (lf 3162451)) (node (node (lf 121506840682645) (lf 122608834625572) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564859) (lf 828739304498331660) (lf 1564859) (lf 1564859)) (node (lf 111225898279995991730552880) (lf 1098976173398753330) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 102264245534736))) (node (node (node (lf 4630618117) (lf 95669054717996) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128457) (lf 122608163815484) (lf 57727649128457) (lf 57727649128457)) (node (lf 1744981) (lf 8117504222524730900500) (lf 1744981) (lf 1744981)) (lf 68726792364093)) (node (node (lf 774704907278172292) (lf 136353804124246) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 855780147877691534) (lf 7231790284410349322248) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332555817045) (lf 909835981346619428) (lf 53332555817045) (lf 53332555817045)) (lf 3391773)) (node (node (lf 12282159239) (lf 1004417075508805644) (lf 12282159239) (lf 12282159239)) (node (lf 3825655849) (lf 936823496263729160) (lf 3825655849) (lf 3825655849)) (node (lf 7986815079) (lf 101162049536048) (lf 7986815079) (lf 7986815079)) (lf 3440993)) (node (node (lf 10551816850932691550222) (lf 1004403883113906214) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 14362927238) (lf 76973062553612) (lf 14362927238) (lf 14362927238)) (node (lf 16846315731) (lf 945857083797553208) (lf 16846315731) (lf 16846315731)) (lf 8043735258429244735504))) (node (node (node (lf 11208302727) (lf 131952938975276) (lf 11208302727) (lf 11208302727)) (node (lf 102816082665643) (lf 1004417079401119814) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510330785989) (lf 91266713174052) (lf 121510330785989) (lf 121510330785989)) (lf 1056879)) (node (node (lf 82209907356971112272592904) (lf 131956025983066) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1466419) (lf 936823494652755976) (lf 1466419) (lf 1466419)) (node (lf 139103322218653) (lf 801731996492890150) (lf 139103322218653) (lf 139103322218653)) (lf 3359023)) (node (node (lf 1515681) (lf 1004406080929234964) (lf 1515681) (lf 1515681)) (node (lf 103916399583387) (lf 7748299120674179547148) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315742763) (lf 1098986069003108400) (lf 7315742763) (lf 7315742763)) (lf 3285391)) (node (node (lf 2214830097) (lf 122606955855914) (lf 2214830097) (lf 2214830097)) (node (lf 7181393995) (lf 747678908983590932) (lf 7181393995) (lf 7181393995)) (node (lf 9298276040563618513108) (lf 9002956967253887303740) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 1277980))) (node (node (node (lf 92918464454789) (lf 119858445107246) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926672416811) (lf 114362027933776) (lf 59926672416811) (lf 59926672416811)) (node (lf 1761367) (lf 120952453464100) (lf 1761367) (lf 1761367)) (lf 1958111)) (node (node (lf 5570207763) (lf 860280996443275272) (lf 5570207763) (lf 5570207763)) (node (lf 4094058533) (lf 882780298319101960) (lf 4094058533) (lf 4094058533)) (node (lf 1585337444088807456) (lf 891806189405732906) (lf 1585337444088807456) (lf 1585337444088807456)) (lf 3227973)) (node (node (lf 8043618171440365453450) (lf 1099000914557960212) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094009373) (lf 1098955282677268492) (lf 4094009373) (lf 4094009373)) (node (lf 925807) (lf 7248609328) (lf 925807) (lf 925807)) (lf 3416479)) (node (node (lf 96218610196615) (lf 14966128688) (lf 96218610196615) (lf 96218610196615)) (node (lf 7584096337) (lf 6936777493816350752788) (lf 7584096337) (lf 7584096337)) (node (lf 9150697582724241866934) (lf 7748569368537659473990) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 94569274638376)))) (node (node (node (node (lf 1106053) (lf 117659019165736) (lf 1106053) (lf 1106053)) (node (lf 57727649128487) (lf 1004406083345154104) (lf 57727649128487) (lf 57727649128487)) (node (lf 12470512451469814947858) (lf 7305793440084505690132) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 16980599003)) (node (node (lf 9887652997285959254020) (lf 116560715481146) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11611226252) (lf 630578717843881992) (lf 11611226252) (lf 11611226252)) (node (lf 51133398278219) (lf 909830483788398628) (lf 51133398278219) (lf 51133398278219)) (lf 3285391)) (node (node (lf 14295408773) (lf 1004384090159480844) (lf 14295408773) (lf 14295408773)) (node (lf 93696104730989123407757334) (lf 7674728314962298044424) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7047258181) (lf 828760191729549360) (lf 7047258181) (lf 7047258181)) (lf 3342675)) (node (node (lf 121506572181645) (lf 122609640030244) (lf 121506572181645) (lf 121506572181645)) (node (lf 1459221260487139332) (lf 7305793435686459179020) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 140753663541456) (lf 9002857885863061717048) (lf 140753663541456) (lf 140753663541456)) (lf 119856431841296))) (node (node (node (lf 9463472261) (lf 102266124582956) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335497) (lf 909834889686761540) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327135158341) (lf 8117513229723985657876) (lf 64327135158341) (lf 64327135158341)) (lf 139105067245757)) (node (node (lf 139279) (lf 136354475212896) (lf 139279) (lf 139279)) (node (lf 26941189365801) (lf 666607518621007880) (lf 26941189365801) (lf 26941189365801)) (node (lf 51133398294557) (lf 1098987168514752548) (lf 51133398294557) (lf 51133398294557)) (lf 3195173)) (node (node (lf 12416376981) (lf 122605478903828) (lf 12416376981) (lf 12416376981)) (node (lf 12416639145) (lf 990866691792273416) (lf 12416639145) (lf 12416639145)) (node (lf 16040911015) (lf 891816085010481200) (lf 16040911015) (lf 16040911015)) (lf 3539297)) (node (node (lf 1564833) (lf 1004413778718703654) (lf 1564833) (lf 1564833)) (node (lf 7047012421) (lf 801722100888141844) (lf 7047012421) (lf 7047012421)) (node (lf 2007157) (lf 1098979471933669432) (lf 2007157) (lf 2007157)) (lf 9298113855443775946768))) (node (node (node (lf 11208417415) (lf 8855419034664868462636) (lf 11208417415) (lf 11208417415)) (node (lf 129205167038635) (lf 1004423676470984774) (lf 129205167038635) (lf 129205167038635)) (node (lf 134704470319253) (lf 882798990016725028) (lf 134704470319253) (lf 134704470319253)) (lf 2105595)) (node (node (lf 114908697059465) (lf 138553498501216) (lf 114908697059465) (lf 114908697059465)) (node (lf 133603213631667) (lf 747672308155727880) (lf 133603213631667) (lf 133603213631667)) (node (lf 9298167940976811344028) (lf 7674674288259443916838) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3408183)) (node (node (lf 3959660571) (lf 1004411578487455764) (lf 3959660571) (lf 3959660571)) (node (lf 138001260044443) (lf 9002677717688710758412) (lf 138001260044443) (lf 138001260044443)) (node (lf 16846250187) (lf 936859778536783920) (lf 16846250187) (lf 16846250187)) (lf 3506545)) (node (node (lf 10805813393) (lf 105015708942384) (lf 10805813393) (lf 10805813393)) (node (lf 15705137290) (lf 765693307761541140) (lf 15705137290) (lf 15705137290)) (node (lf 1135041812513980628) (lf 7674737355146901635140) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 136349911810076))) (node (node (node (lf 1138699) (lf 138550143057966) (lf 1138699) (lf 1138699)) (node (lf 33538124898317) (lf 122609640210514) (lf 33538124898317) (lf 33538124898317)) (node (lf 14430134471) (lf 828760191729549348) (lf 14430134471) (lf 14430134471)) (lf 2105473)) (node (node (lf 12013707411) (lf 860288693024784392) (lf 12013707411) (lf 12013707411)) (node (lf 7852154917) (lf 74774038839304) (lf 7852154917) (lf 7852154917)) (node (lf 15101206689) (lf 8117414162626811232298) (lf 15101206689) (lf 15101206689)) (lf 3457353)) (node (node (lf 51131384569877) (lf 122606955348004) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916399599773) (lf 7305676342096147333132) (lf 103916399599773) (lf 103916399599773)) (node (lf 16175194347) (lf 828760194950823986) (lf 16175194347) (lf 16175194347)) (lf 3441023)) (node (node (lf 127004935774343) (lf 134155384815664) (lf 127004935774343) (lf 127004935774343)) (node (lf 132506252353681) (lf 801722104512135188) (lf 132506252353681) (lf 132506252353681)) (node (lf 13872528070710259515448) (lf 990900776652734534) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 8855211866882985787432)))) (node (node (node (node (lf 1204359) (lf 138549740404776) (lf 1204359) (lf 1204359)) (node (lf 31339370061861) (lf 105015709335608) (lf 31339370061861) (lf 31339370061861)) (node (lf 120410819158163) (lf 882786897804951572) (lf 120410819158163) (lf 120410819158163)) (lf 16846250203)) (node (node (lf 86321394720901) (lf 1835104) (lf 86321394720901) (lf 86321394720901)) (node (lf 1433647) (lf 630578721870413832) (lf 1433647) (lf 1433647)) (node (lf 121510733439131) (lf 1098981670956531748) (lf 121510733439131) (lf 121510733439131)) (lf 3293449)) (node (node (lf 3691175943) (lf 105012756086796) (lf 3691175943) (lf 3691175943)) (node (lf 100617327796375) (lf 7453376393276635529224) (lf 100617327796375) (lf 100617327796375)) (node (lf 7315693605) (lf 1098976173398310960) (lf 7315693605) (lf 7315693605)) (lf 3424599)) (node (node (lf 8117288054694580748428) (lf 14966128676) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15302434948) (lf 891789699281633292) (lf 15302434948) (lf 15302434948)) (node (lf 7852679219) (lf 7674737348549831868472) (lf 7852679219) (lf 7852679219)) (lf 138548129792016))) (node (node (node (lf 13221601413) (lf 123156845821996) (lf 13221601413) (lf 13221601413)) (node (lf 101166412513416) (lf 107764958167108) (lf 101166412513416) (lf 101166412513416)) (node (lf 51132995510293) (lf 1098959680724336660) (lf 51132995510293) (lf 51132995510293)) (lf 139104664395965)) (node (node (lf 11745239183) (lf 123159530176596) (lf 11745239183) (lf 11745239183)) (node (lf 62125695688745) (lf 765686706262540296) (lf 62125695688745) (lf 62125695688745)) (node (lf 68725987057693) (lf 114356457701412) (lf 68725987057693) (lf 68725987057693)) (lf 3162407)) (node (node (lf 1515671) (lf 1004396185324437524) (lf 1515671) (lf 1515671)) (node (lf 1531963) (lf 1098953083654602760) (lf 1531963) (lf 1531963)) (node (lf 1108016365720617126) (lf 103361341259824) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3309923)) (node (node (lf 1564827) (lf 1098983323579875366) (lf 1564827) (lf 1564827)) (node (lf 7047012361) (lf 891794094777729044) (lf 7047012361) (lf 7047012361)) (node (lf 8389566549) (lf 882808888305942588) (lf 8389566549) (lf 8389566549)) (lf 8855193845887406506012))) (node (node (node (lf 1122313) (lf 100067235512366) (lf 1122313) (lf 1122313)) (node (lf 1053944579064430763) (lf 1099000917913403462) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16443416773) (lf 93465736462372) (lf 16443416773) (lf 16443416773)) (lf 2105535)) (node (node (lf 114909770817673) (lf 8855446078252865290324) (lf 114909770817673) (lf 114909770817673)) (node (lf 133053390700723) (lf 765686706665242632) (lf 133053390700723) (lf 133053390700723)) (node (lf 1843423) (lf 9002902911963730853926) (lf 1843423) (lf 1843423)) (lf 3359035)) (node (node (lf 10537361547) (lf 1004418175557320724) (lf 10537361547) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 801717702841630732) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13429788193594314408036) (lf 114356189265968) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3408249)) (node (node (lf 15100813457) (lf 107764957872176) (lf 15100813457) (lf 15100813457)) (node (lf 1504262754050555918) (lf 846758097833033748) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 7986667575) (lf 936856481612562500) (lf 7986667575) (lf 7986667575)) (lf 119857237147676))) (node (node (node (lf 9597722763) (lf 117659958689846) (lf 9597722763) (lf 9597722763)) (node (lf 26941055082509) (lf 120959097700444) (lf 26941055082509) (lf 26941055082509)) (node (lf 135804116164759) (lf 936846584397053988) (lf 135804116164759) (lf 135804116164759)) (lf 8658034801)) (node (node (lf 12013756563) (lf 1004411577682149384) (lf 12013756563) (lf 12013756563)) (node (lf 7852236857) (lf 7231952413996934955016) (lf 7852236857) (lf 7852236857)) (node (lf 942187) (lf 882798992432857130) (lf 942187) (lf 942187)) (lf 3244363)) (node (node (lf 85837127663781805736280076) (lf 122607492284452) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916332482716) (lf 9002776796880513089548) (lf 103916332482716) (lf 103916332482716)) (node (lf 16040911023) (lf 9002857882564526833714) (lf 16040911023) (lf 16040911023)) (lf 92368640737296)) (node (node (lf 819750800968704134) (lf 882810542271004722) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 131956429430928) (lf 7674674278363839266836) (lf 131956429430928) (lf 131956429430928)) (node (lf 16712130805) (lf 9002947967751213940810) (lf 16712130805) (lf 16712130805)) (lf 100066832859176)))) (node (node (node (node (lf 872488965) (lf 8855419032465845207080) (lf 872488965) (lf 872488965)) (node (lf 57728185999397) (lf 1099000916973879352) (lf 57728185999397) (lf 57728185999397)) (node (lf 981902380739747986) (lf 891794097059708948) (lf 981902380739747986) (lf 981902380739747986)) (lf 68727732084829)) (node (node (lf 6346382602072256233604) (lf 131955623329876) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 96218744414351) (lf 6272559592575707807752) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956933029675162) (lf 990899676335603748) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326221)) (node (node (lf 1499287) (lf 882810539720867852) (lf 1499287) (lf 1499287)) (node (lf 9076653869361651925142) (lf 891787500258377736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443547845) (lf 909828284765110320) (lf 16443547845) (lf 16443547845)) (lf 3391835)) (node (node (lf 8117414157133615890572) (lf 134155384815652) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 712775) (lf 9002947933666353479692) (lf 712775) (lf 712775)) (node (lf 16443662547) (lf 9002920936257845018680) (lf 16443662547) (lf 16443662547)) (lf 123154966773776))) (node (node (node (lf 2617319431) (lf 116559775957036) (lf 2617319431) (lf 2617319431)) (node (lf 32438747504683) (lf 1098986074036666436) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832804051) (lf 828753594659684388) (lf 14832804051) (lf 14832804051)) (lf 1153060609606779068)) (node (node (lf 1187857) (lf 119861129461846) (lf 1187857) (lf 1187857)) (node (lf 62125695672337) (lf 846751500763168776) (lf 62125695672337) (lf 62125695672337)) (node (lf 139103053766869) (lf 1098999263142838308) (lf 139103053766869) (lf 139103053766869)) (lf 3522857)) (node (node (lf 1220745) (lf 1004400583371014164) (lf 1220745) (lf 1220745)) (node (lf 94905178124558541550600218) (lf 6567707499954620760076) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8121032745) (lf 945863679390810160) (lf 8121032745) (lf 8121032745)) (lf 3195245)) (node (node (lf 1826967) (lf 860285396771553322) (lf 1826967) (lf 1826967)) (node (lf 7047094281) (lf 81370840072212) (lf 7047094281) (lf 7047094281)) (node (lf 139104933028069) (lf 9002902924058358759484) (lf 139104933028069) (lf 139104933028069)) (lf 9297933718055750565916))) (node (node (node (lf 9731907719) (lf 8855274920576303972398) (lf 9731907719) (lf 9731907719)) (node (lf 1417261) (lf 122609103372362) (lf 1417261) (lf 1417261)) (node (lf 121510330671253) (lf 103358119936036) (lf 121510330671253) (lf 121510330671253)) (lf 2056383)) (node (node (lf 936836693155233932) (lf 1004384089891045384) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 4094107699) (lf 765686710691774472) (lf 4094107699) (lf 4094107699)) (node (lf 1585337444088905808) (lf 1098969576329019430) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 3522875)) (node (node (lf 14698111123) (lf 122605479460884) (lf 14698111123) (lf 14698111123)) (node (lf 8389107771) (lf 891789696731217932) (lf 8389107771) (lf 8389107771)) (node (lf 13429788191944845590572) (lf 115455700910128) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3539321)) (node (node (lf 30239724216359) (lf 122609103093808) (lf 30239724216359) (lf 30239724216359)) (node (lf 663569) (lf 945837291111579668) (lf 663569) (lf 663569)) (node (lf 16577880247) (lf 9003002007648207601732) (lf 16577880247) (lf 16577880247)) (lf 8043735265026314502172))) (node (node (node (lf 11476787339) (lf 136351656640566) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416781) (lf 14966161512) (lf 59926672416781) (lf 59926672416781)) (node (lf 16711950551) (lf 846777889042399268) (lf 16711950551) (lf 16711950551)) (lf 17249050865)) (node (node (lf 1220629) (lf 1004423672310235144) (lf 1220629) (lf 1220629)) (node (lf 4093943829) (lf 7231970428395444469768) (lf 4093943829) (lf 4093943829)) (node (lf 1990885) (lf 9002920928561263624234) (lf 1990885) (lf 1990885)) (lf 3408207)) (node (node (lf 103914386186381) (lf 122608163455012) (lf 103914386186381) (lf 103914386186381)) (node (lf 138551150084252) (lf 990868890009862156) (lf 138551150084252) (lf 138551150084252)) (node (lf 62129722695729) (lf 9002902918560800620594) (lf 62129722695729) (lf 62129722695729)) (lf 95667175669776)) (node (node (lf 1035927981531652230) (lf 909832140035276850) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 50033618231379) (lf 7305757411287486660628) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712114361) (lf 945870277937086544) (lf 16712114361) (lf 16712114361)) (lf 116559507521576))))) (node (node (node (node (node (lf 155655) (lf 136350717116456) (lf 155655) (lf 155655)) (node (lf 57727112241189) (lf 122607492759602) (lf 57727112241189) (lf 57727112241189)) (node (lf 63228026183699) (lf 846758100785922068) (lf 63228026183699) (lf 63228026183699)) (node (lf 8255135803) (lf 134148204101736) (lf 8255135803) (lf 8255135803))) (node (node (lf 1155085) (lf 119859250413626) (lf 1155085) (lf 1155085)) (node (lf 103915460059277) (lf 5460866824533992112136) (lf 103915460059277) (lf 103915460059277)) (node (lf 2040033) (lf 1098979471933243428) (lf 2040033) (lf 2040033)) (lf 3162371)) (node (node (lf 117108525670547) (lf 1098983321566609416) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772796967) (lf 9002857859474782650376) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876069) (lf 93465736970282) (lf 1876069) (lf 1876069)) (lf 3227987)) (node (node (lf 103914654638221) (lf 111063492804644) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564855) (lf 9002839847275296391180) (lf 1564855) (lf 1564855)) (node (lf 17181843694) (lf 1098976173398786098) (lf 17181843694) (lf 17181843694)) (lf 1179664))) (node (node (node (lf 2483200005) (lf 100067101294636) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999369) (lf 1099000917242314812) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132995625029) (lf 936830093333495828) (lf 51132995625029) (lf 51132995625029)) (lf 114852675792889672658288700)) (node (node (lf 774704907479523460) (lf 138552827412566) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1071961176664260774) (lf 7305577260705321746440) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725987057755) (lf 936857579513495588) (lf 68725987057755) (lf 68725987057755)) (lf 3522845)) (node (node (lf 14429642887) (lf 122604942589964) (lf 14429642887) (lf 14429642887)) (node (lf 8120639543) (lf 8117513223126915891208) (lf 8120639543) (lf 8120639543)) (node (lf 7047274567) (lf 101162317971504) (lf 7047274567) (lf 7047274567)) (lf 3473761)) (node (node (lf 1319067) (lf 1004406082137194534) (lf 1319067) (lf 1319067)) (node (lf 15436669062) (lf 1098955282677825548) (lf 15436669062) (lf 15436669062)) (node (lf 16846315699) (lf 990893080071340088) (lf 16846315699) (lf 16846315699)) (lf 8265096187314162008080))) (node (node (node (lf 13355786375) (lf 138550008840236) (lf 13355786375) (lf 13355786375)) (node (lf 96218878664843) (lf 945864786217418822) (lf 96218878664843) (lf 96218878664843)) (node (lf 134705007206611) (lf 93461709930532) (lf 134705007206611) (lf 134705007206611)) (lf 1007735)) (node (node (lf 82209907429036952849072136) (lf 136354072559706) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3959873587) (lf 74773770305544) (lf 3959873587) (lf 3959873587)) (node (lf 139103053717661) (lf 828753594659766310) (lf 139103053717661) (lf 139103053717661)) (lf 3408175)) (node (node (lf 1515657) (lf 882810540257738772) (lf 1515657) (lf 1515657)) (node (lf 138001394393259) (lf 8117234002149041668108) (lf 138001394393259) (lf 138001394393259)) (node (lf 7181262891) (lf 936857579513495600) (lf 7181262891) (lf 7181262891)) (lf 3441009)) (node (node (lf 6509830173) (lf 122606955888682) (lf 6509830173) (lf 6509830173)) (node (lf 1486246157188947978) (lf 9002758786880050085908) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 1135043461982863588) (lf 103361341620284) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 117658213859356))) (node (node (node (lf 11342520453) (lf 123156980039726) (lf 11342520453) (lf 11342520453)) (node (lf 33538124898341) (lf 122609505992784) (lf 33538124898341) (lf 33538124898341)) (node (lf 1540295949585891398) (lf 6979715108) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 1958079)) (node (node (lf 5570453523) (lf 105012487651336) (lf 5570453523) (lf 5570453523)) (node (lf 4094058517) (lf 891787497708060680) (lf 4094058517) (lf 4094058517)) (node (lf 15101305041) (lf 936842186350526506) (lf 15101305041) (lf 15101305041)) (lf 3260741)) (node (node (lf 1286173) (lf 105014500835364) (lf 1286173) (lf 1286173)) (node (lf 8389107757) (lf 9002758782482003574796) (lf 8389107757) (lf 8389107757)) (node (lf 7584210991) (lf 134148204101680) (lf 7584210991) (lf 7584210991)) (lf 3539325)) (node (node (lf 127005338443943) (lf 12818677808) (lf 127005338443943) (lf 127005338443943)) (node (lf 6510223377) (lf 7231925398996240449556) (lf 6510223377) (lf 6510223377)) (node (lf 2039929) (lf 936857581124190278) (lf 2039929) (lf 2039929)) (lf 94569274638376)))) (node (node (node (node (lf 1138821) (lf 119858042454056) (lf 1138821) (lf 1138821)) (node (lf 31338833174537) (lf 882810542673657912) (lf 31338833174537) (lf 31338833174537)) (node (lf 12470512453668838203410) (lf 7674728321559367811092) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 16980598971)) (node (node (lf 86321394720907) (lf 1736788) (lf 86321394720907) (lf 86321394720907)) (node (lf 103365704237196) (lf 7231754255613330292744) (lf 103365704237196) (lf 103365704237196)) (node (lf 67626072694859) (lf 936852081955274788) (lf 67626072694859) (lf 67626072694859)) (lf 3293443)) (node (node (lf 954848892909928580) (lf 105012755988492) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957927) (lf 882780300735184904) (lf 101717107957927) (lf 101717107957927)) (node (lf 7047258149) (lf 846774590507466800) (lf 7047258149) (lf 7047258149)) (lf 3391829)) (node (node (lf 121508719730837) (lf 120959097602084) (lf 121508719730837) (lf 121508719730837)) (node (lf 125908377182341) (lf 882782499758440460) (lf 125908377182341) (lf 125908377182341)) (node (lf 17181843664) (lf 7305793459875714990136) (lf 17181843664) (lf 17181843664)) (lf 123154966773776))) (node (node (node (lf 10000343173) (lf 1409068) (lf 10000343173) (lf 10000343173)) (node (lf 101166412513416) (lf 1004413780731969604) (lf 101166412513416) (lf 101166412513416)) (node (lf 46734814781461) (lf 9002956945263654748180) (lf 46734814781461) (lf 46734814781461)) (lf 141304224719069)) (node (node (lf 385039) (lf 136355548954736) (lf 385039) (lf 385039)) (node (lf 26941189365777) (lf 666607518889443336) (lf 26941189365777) (lf 26941189365777)) (node (lf 68725718605853) (lf 111057922768932) (lf 68725718605853) (lf 68725718605853)) (lf 3227941)) (node (node (lf 1237141) (lf 860278798225293332) (lf 1237141) (lf 1237141)) (node (lf 16711622839) (lf 9003001974662858768392) (lf 16711622839) (lf 16711622839)) (node (lf 16577781959) (lf 936852081955274800) (lf 16577781959) (lf 16577781959)) (lf 3162467)) (node (node (lf 1826977) (lf 1004417077253636134) (lf 1826977) (lf 1826977)) (node (lf 4765294601) (lf 828743699055018004) (lf 4765294601) (lf 4765294601)) (node (lf 68727597867093) (lf 7305793462074738245692) (lf 68727597867093) (lf 68727597867093)) (lf 92369446043676))) (node (node (node (lf 13355901063) (lf 9298140892434703007788) (lf 13355901063) (lf 13355901063)) (node (lf 102816082649227) (lf 108864469794886) (lf 102816082649227) (lf 102816082649227)) (node (lf 14832804037) (lf 891806189405683748) (lf 14832804037) (lf 14832804037)) (lf 2105591)) (node (node (lf 88520417976457) (lf 136355548954736) (lf 88520417976457) (lf 88520417976457)) (node (lf 133602945163411) (lf 6789149491433807593480) (lf 133602945163411) (lf 133602945163411)) (node (lf 1135030266232520860) (lf 828753597881057318) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3424567)) (node (node (lf 6107144219) (lf 909832138022010900) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150620029098) (lf 747674506507878412) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16846250155) (lf 1098989367538040880) (lf 16846250155) (lf 16846250155)) (lf 3277173)) (node (node (lf 15100813469) (lf 122607894986800) (lf 15100813469) (lf 15100813469)) (node (lf 128657491845258) (lf 9002776801278559600660) (lf 128657491845258) (lf 128657491845258)) (node (lf 1135043461982748884) (lf 891820485338775620) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 138548935098396))) (node (node (node (lf 2885787659) (lf 102266795671606) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723179) (lf 122609640243282) (lf 59927477723179) (lf 59927477723179)) (node (lf 16577650899) (lf 846774590507466788) (lf 16577650899) (lf 16577650899)) (lf 8658067577)) (node (node (lf 14161191059) (lf 882810539452432392) (lf 14161191059) (lf 14161191059)) (node (lf 7852154901) (lf 1098953083654111240) (lf 7852154901) (lf 7852154901)) (node (lf 9445746397716005126304) (lf 846770195682263082) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3490121)) (node (node (lf 51131384569869) (lf 12818186276) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021037) (lf 7674611223571009454092) (lf 139100906021037) (lf 139100906021037)) (node (lf 16175194343) (lf 9002839868166017318962) (lf 16175194343) (lf 16175194343)) (lf 3473791)) (node (node (lf 100617059360903) (lf 1004403883919212594) (lf 100617059360903) (lf 100617059360903)) (node (lf 16107962577) (lf 801722104780570644) (lf 16107962577) (lf 16107962577)) (node (lf 13872496543863466164280) (lf 108858899759174) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 9150359772062875484200)))) (node (node (node (node (lf 1204363) (lf 8265096200508301541416) (lf 1204363) (lf 1204363)) (node (lf 26940786647049) (lf 122607895380024) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410953375891) (lf 9002893894868871446548) (lf 120410953375891) (lf 120410953375891)) (lf 16846119099)) (node (node (lf 95117487743109) (lf 1966192) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941189349415) (lf 9002641686692668473352) (lf 26941189349415) (lf 26941189349415)) (node (lf 120410684874907) (lf 891820483057057828) (lf 120410684874907) (lf 120410684874907)) (lf 3178765)) (node (node (lf 5838921751) (lf 122604942131212) (lf 5838921751) (lf 5838921751)) (node (lf 135801968418983) (lf 7674737322161552801800) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852564549) (lf 846777889042399280) (lf 7852564549) (lf 7852564549)) (lf 3473751)) (node (node (lf 8117414157133615939732) (lf 12818677796) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125358554259588) (lf 9002902897670079692812) (lf 125358554259588) (lf 125358554259588)) (node (lf 7718199347) (lf 891813888269008952) (lf 7718199347) (lf 7718199347)) (lf 116557896908816))) (node (node (node (lf 13221666949) (lf 131952938975276) (lf 13221666949) (lf 13221666949)) (node (lf 101166412513416) (lf 122608700686404) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327672045589) (lf 1098959680724369428) (lf 64327672045589) (lf 64327672045589)) (lf 1153060609606975708)) (node (node (lf 11745222795) (lf 131955623329876) (lf 11745222795) (lf 11745222795)) (node (lf 62125695688721) (lf 74770012209160) (lf 62125695688721) (lf 62125695688721)) (node (lf 68725718556701) (lf 1098992666072973348) (lf 68725718556701) (lf 68725718556701)) (lf 3211559)) (node (node (lf 10805747849) (lf 105013292957716) (lf 10805747849) (lf 10805747849)) (node (lf 33539064487979) (lf 666609713080860684) (lf 33539064487979) (lf 33539064487979)) (node (lf 7584161895) (lf 1098981670956531760) (lf 7584161895) (lf 7584161895)) (lf 3342691)) (node (node (lf 1826971) (lf 1099000915765919782) (lf 1826971) (lf 1826971)) (node (lf 7047094341) (lf 936830091722522644) (lf 7047094341) (lf 7047094341)) (node (lf 112434676557187077582389332) (lf 9002893916859104002108) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 9150341751067296202780))) (node (node (node (lf 1140924423) (lf 8855256906177794457646) (lf 1140924423) (lf 1140924423)) (node (lf 1053937981860438154) (lf 1004418179181199434) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14295802005) (lf 1098971775351734308) (lf 14295802005) (lf 14295802005)) (lf 2056439)) (node (node (lf 720655664502898824) (lf 122608700391487) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133053122240658) (lf 7231889363602151653384) (lf 133053122240658) (lf 133053122240658)) (node (lf 1827035) (lf 9002920926362240368678) (lf 1827035) (lf 1827035)) (lf 3391803)) (node (node (lf 12550643867) (lf 990896931314827284) (lf 12550643867) (lf 12550643867)) (node (lf 1548349) (lf 828739301008506892) (lf 1548349) (lf 1548349)) (node (lf 110016824881924623630630956) (lf 114356457701424) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3424633)) (node (node (lf 3020234789) (lf 122608700391472) (lf 3020234789) (lf 3020234789)) (node (lf 1712209) (lf 882786895388868628) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 9002947964452679057476) (lf 16712130791) (lf 16712130791)) (lf 123155772080156))) (node (node (node (lf 10403029131) (lf 119858981978166) (lf 10403029131) (lf 10403029131)) (node (lf 59926672416805) (lf 122610311299164) (lf 59926672416805) (lf 59926672416805)) (node (lf 9076798001593970114710) (lf 97863514603556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658034785)) (node (node (lf 14161240211) (lf 909832137216704520) (lf 14161240211) (lf 14161240211)) (node (lf 3825508373) (lf 7305739390291907379208) (lf 3825508373) (lf 3825508373)) (node (lf 1594336947366314084) (lf 891806191687614506) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3260747)) (node (node (lf 86322065875085) (lf 105015708942372) (lf 86322065875085) (lf 86322065875085)) (node (lf 138551150198956) (lf 828739301008605196) (lf 138551150198956) (lf 138551150198956)) (node (lf 1080995317913796782) (lf 7674728338052042227762) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 92368640737296)) (node (node (lf 1035927981531660455) (lf 1004410480989077554) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 131956429430928) (lf 828743702276407316) (lf 131956429430928) (lf 131956429430928)) (node (lf 136905775554745) (lf 8117513259410799607882) (lf 136905775554745) (lf 136905775554745)) (lf 100066832859176)))) (node (node (node (node (lf 2483101701) (lf 8855446054063609479208) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 882810542942093372) (lf 57727112224777) (lf 57727112224777)) (node (lf 1089988771796639890) (lf 891794097328144404) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 70926889558109)) (node (node (lf 702640716170477700) (lf 136353669906516) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403384971431) (lf 6567707497755597504520) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956933029609626) (lf 107759119400996) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3457297)) (node (node (lf 1761431) (lf 1004410478438940684) (lf 1761431) (lf 1761431)) (node (lf 9076653869361651826838) (lf 9002902895471056437256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16376438980) (lf 936849882931986480) (lf 16376438980) (lf 16376438980)) (lf 3318163)) (node (node (lf 270359) (lf 860285396503117862) (lf 270359) (lf 270359)) (node (lf 5839052807) (lf 8117513225325939146764) (lf 5839052807) (lf 5839052807)) (node (lf 16443662515) (lf 936849884542795832) (lf 16443662515) (lf 16443662515)) (lf 131951059927056))) (node (node (node (lf 4764803079) (lf 117659287601196) (lf 4764803079) (lf 4764803079)) (node (lf 10994736881380318609451) (lf 1099000917779185732) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 14295916741) (lf 846767993437601828) (lf 14295916741) (lf 14295916741)) (lf 1139548161054572732)) (node (node (lf 26939175837705) (lf 123159664394326) (lf 26939175837705) (lf 26939175837705)) (node (lf 62125695639569) (lf 882780298319003656) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510733455517) (lf 7248609316) (lf 121510733455517) (lf 121510733455517)) (lf 3162411)) (node (node (lf 1515669) (lf 860288693830090772) (lf 1515669) (lf 1515669)) (node (lf 103916399648939) (lf 6936642381429482881036) (lf 103916399648939) (lf 103916399648939)) (node (lf 108807751488355205487820840) (lf 990899676335603760) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3244397)) (node (node (lf 1564815) (lf 860288695306485802) (lf 1564815) (lf 1564815)) (node (lf 1477237857751449668) (lf 81371108507668) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 139104933028053) (lf 936852083566051388) (lf 139104933028053) (lf 139104933028053)) (lf 95667980976156))) (node (node (node (lf 92918464454791) (lf 1425454) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941055131685) (lf 1099000918181838922) (lf 26941055131685) (lf 26941055131685)) (node (lf 134705007206549) (lf 107756703318052) (lf 134705007206549) (lf 134705007206549)) (lf 2023663)) (node (node (lf 936836693155233928) (lf 105012487553032) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 3825623077) (lf 9002776794681489833992) (lf 3825623077) (lf 3825623077)) (node (lf 1585320401323032608) (lf 828755793683021866) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3350935)) (node (node (lf 12550627467) (lf 105013293449236) (lf 12550627467) (lf 12550627467)) (node (lf 33539064438813) (lf 936825693676011532) (lf 33539064438813) (lf 33539064438813)) (node (lf 13429788193594314358828) (lf 1098993765584617520) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3187075)) (node (node (lf 10847144907794660253702) (lf 114362027737136) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7584096337) (lf 990873288056373268) (lf 7584096337) (lf 7584096337)) (node (lf 16577781975) (lf 107759388131396) (lf 16577781975) (lf 16577781975)) (lf 9150666010240467468316))) (node (node (node (lf 13624270987) (lf 138550679928886) (lf 13624270987) (lf 13624270987)) (node (lf 33538124849165) (lf 134153237332072) (lf 33538124849165) (lf 33538124849165)) (node (lf 1843415) (lf 891813885987192868) (lf 1843415) (lf 1843415)) (lf 17249050849)) (node (node (lf 5704491029) (lf 105012488110088) (lf 5704491029) (lf 5704491029)) (node (lf 7852236837) (lf 7305757404690416893960) (lf 7852236837) (lf 7852236837)) (node (lf 1925351) (lf 936842188229836842) (lf 1925351) (lf 1925351)) (lf 3440975)) (node (node (lf 121506572230797) (lf 107764957872164) (lf 121506572230797) (lf 121506572230797)) (node (lf 516155) (lf 76972793659404) (lf 516155) (lf 516155)) (node (lf 62129722499121) (lf 9002920932959310135346) (lf 62129722499121) (lf 62129722499121)) (lf 100065222246416)) (node (node (lf 1384489) (lf 990896933328093234) (lf 1384489) (lf 1384489)) (node (lf 63227757764691) (lf 7453331363877431509012) (lf 63227757764691) (lf 63227757764691)) (node (lf 17249018041) (lf 9003002014245277368400) (lf 17249018041) (lf 17249018041)) (lf 117659019165736))))))
set_option maxRecDepth 524288 in
private def p23609 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d9438746d78eca1b5a399c76b0e651c6e3b5871a8e231dac38846fb8ed61bea36ac76b0da91b2e3b586ca8e8b1d143a746f58ea21bd2364c7510d911a663a886988e5f1d7c39746878ebe1a1a382c75f0e09192e3b7864a8e6f1dc432547358eda192a399c7690c9513de39984f68e631cc427b472f8e5e13da354c73709ed1a3e39a84f6834b1aa40d2400b8d1e002a344c68900151a1e343800a86730dfc19c433b86fe0cea19ec37f0679157e26b855e9d3f0e1474f4e8383923a0a742c5471d0939ee2d48e7a9dcf011c7294e6b86fe39aa2c7c3890b1d3b9601a83949c5313047144e33806e38ca153c389054d126626b849886370e1c18d431f870e0c7a190c38706410d561c28354869f0e141a7488980fa222223bc4d908ed0c661c38318863b0e1c18e44a189ae128224ec4d70939126e26b849a893f135c24f44ef89aa13ba768c32f1da139161c38e449dc700dc37c4ee181be01240fc42a983ea07ec29682a88e331cac38c46cf8eb21b3a76fc04903853b762b885869db7074406f4ed982ae064a76bc66b0546070a76ac0510a660ea2769c0b9016e0062768c3870bb2047418e4b7d97be34c40b48b7c9d9f0ae415d87909d9b0e2405a858e9bb310c46ec4ecb82c202c40e141738cee12cc70281c70e5a05cc353c6e10d4d3b260a8860707fa124274ec1d10291327674e8c9b176610ac64e4ec780620e5a762c4d909aa1222761c56f0ada1412760c387023a0c6275fc15300313af639287578eb21d5a702c1c7096613826eecc311bba10bc7024ebb8c9e195c31b4eb58b523ad275cc1550126064a6e2c67d0c7136de6058dc5085e36da75bcd4517c610bc6af4eb581f2107a759c67d1cd23a9c2824351870a0d42758c1a703620522361c6df0d853abe0d781bd02913ab67538eab808a07ea754c4d709b2106a753c5310a5a19aa752c1cb02913a8e15b886a96a709ec1428b529d4303bc20f4e9f8c1e0d4274ece9d1772109c5dd4e9d886a10bc65c4e698cfa39a234ac71f0d293a6e08e831e9d3313dc0f086930e6d0d4e1c283529d2f0e1430783529d2b055c0cc4e938aa2021412c4e91898a0fe2747c66f0b62189a746c1cd01320372155c38905552dce7468b7316d609945c44b739c1609845b94e8d96d22de4137c26f170120d613c88349d170a9c744c5750ae61412121c06f04851afe13886be9d0f00945974e8580e6090a597c51307191afe289854500de009412186bf07191ba638f86e8965718d422885c8964f1bac351c6df0d45186630c843708562caa30ccb2708622cba2e7c4ff0a0218622b3c5330b9d0a662b38383056e02ac14c4e838cf20fac27146418132024c32080490031188e28886230ab93a0639c86aa9ceb39d433d866a9cff13641d440e180e6090206dc0e10356036a73ec2b50ef939ee07c842286170e0418542cf803238b4167831c80f701ec1e54e7989b2049c00c815303851b163b586c482e3138c0b88e778e461a963b286a49ceb182c3048504814f02d406f40a38146003c0534e7380f60f32738c60d098218f2737c07b079d1ca639587289cdb00cc07480189cd7181c0a8833a9cd315b43354e67806e0e52732c5a901f20b5a0cec5990a0a175c2e5419b8336069c0ce4e638ae2162a730c0d1013d397e33e86369cbb1cfc3574e5b843e076272cc6210ab9395e00e80c10115395610c825f03b1394e27c83a69ca3150c2ac4e4f813a05dc0c081c29c9b010c020800d1c82392e1a281c29c931574723c6e50e7f1d4439f4e41830e033c04e46bf9c821afa722c5e302520c72721c1d90a761562379c6f31c831d7c3714e3f8de61d7c3554e3d826e04ac0e14e3b8a2e00a421c838c9c7306ac0d482ab0cbe0c7a2c7c5710555157e306849c8ab7156c13b82751529156e544827d159113c62af84f10ab516262c486510b1d38de2a1855c81d7154404283cc81d303ac07481c29c1f0e24154464182ee060404981c301d2383a31fc63f0c9a1902707c09f003205dc0c08e0e8d7738ac0e146938d261aea71ac75f0de51ce63af86be8e13047c0e1468d8d1a1c22345c68b0e7138ce22b83929c631a4436047618aba156433885848d6f1d8435b46f98a3a11841cb42a587120a92348c6910df11ad63af86b49c5f03bc221810e8d3f1c9c3a5869e824f048c09380189c5b049409080189c57046c08c80189c5318340ac849c8b9f01440fd406581da0b5a02fc05f00ca00622e4c5cf09fa1722713ce2710fa0c944034e27864e0cac3fa4e259c462da41418cea9c4709dc13a825f16e538865a98c6904e2311a444c29d04a5221e6618c6b04fa2d9241ac27d04c633ba419c885110e0d6441984a51069221e44484a5110d22164188359110936a62c0857f1b51387e0768e1d8b3e0b5a70dc6550ca605ec0c281c29ad306ac0d9819898db140416681fc85c731b41718d689c2b385470d82dd05e231d270dcd7105be323a171c2e3192a0b7c6ba4c6d98da0bd416e82f118f5386670c82f505e231aa6b7c6550c9a055c1a842e385c60be46374d699ad231b66b782e905fe31b26b7cc8705ca35ba70ccc5b05fe34a26b4cc7d1ad20bb46c64e1787b6232c1f3879e9c2b35ac64082e51b11384e32a86531c230124707c04d03850e6601a83989c1b00cc0874e0b850a09ec1378b689c1309bc13d8281188d) (q (ReplayFast.packedGroup 6 0xe141c382cb059221ba525c3850712097413b826b04aa26e2514cfc512fe260e1d6898293fb3f141da83bb145124861c28389120f1544042825a91d724bc7e289210a0e14741c4838709f207dc0ff81fd008a0e1427d801309fa005416d88eb001a0e4c4fe8907130627e41768a5293fb264c53f84570606256a483c3850712096c483896b13920bb44de4907920e266c4b9845705de24aa483c527003e241c5048a83087e15141358a7103b2165c7c3490785da115c181893a91d7241c46f82ed11d524864908e67072a0e44018845511b6237c1818906930f0adc42f494f80220e5a4a5c4ff079924864a5892f1f8a0e141c383891cce3b941ca8391001a003c008843f089e3f1c0fe84ff0a020f3c16d894f073a06b40da81951496291c490848d0fa9252e4978fc5035a06d47338ee50722113c7e3847b0906065445e88bf0fa6248425483b514e92486490894b02d6292a4a7c94f130e0bac4fe400b80161ac27e3c65d036a10fc227849c9f8b0e1c1c48fc38a6601440fe4fc189fe004c0fe4fbf8026027a7dec0710d621a6c0464fbb88da3ee602383a89f6f01cc2a383c69f6b01c40464fb38a3a0e427d8c57d0aad116e28e845b0731259e1c283891f5524be49789669f5f14244dac57d0ab1268e2cf82d4933f01bc04646998d321aba497c9b5133e0bac49782df13453eb60c68e0c9f5701e41294fa98a3a3b1a7d3c51d08aa3b1a37cc02f0df126d61c2838705aa3d742cf892f060626d27d2c0310729268e09f89a29f470e1c1c48fa1808a07d278acf1503b1106628083a7083211da2d3c6810b0d168e2d385a29f3f174c163832706113e765fa8da3060632027cdc4e707e1091e00c8ed3048d3e6628e8ee49e5b02bc7964f978c9e197c2c34645815a1c5c38887010e420f543228f8a9f2b058c30b849c9eab19cc7aa4f93816202cc00c4f9182aa054c7c7c06300ba006274bc36f1d2d3e362f083209c27194470982aa9f1707241f384e49f13175408b830c82eb12d40ba46d98d9e1b627c3c6b30d513e166a483af1a813e0e10d8c669f033e047c18c83042e34927c1c225043e316a7c0cae115f2086455d4e6d80f239b2779c1c7029e12a477984e096ff2dfc141827d18cd2dfe5bf827716c12dde7c08b7704ee2d5a7c0c28304fa316a5c2cb8504ea32127bfccbf1aca09d45d247198ba23dec3ad87290e3213940cf8468904714e44114f7d825211da7bdc5d10bd93de60a9819281e703dc07981c29eef066474a815504b13dd6006801301493dce1c2815703853dc60ab83529e73120c1cb4c6d98da3ce27adc1171eb53dbe12b807d00f203727b6c3d70b113cde1b88f369d3f055c74f4f6b8b3e172a14cc60705313cf60ab8f3c821b02e40f782aa820b041408680189ed300b404e4f67807a07827b2c10b032d3d8e2a782589ec31c043934f5f858e39aa7aec0ed05a53d562708e7d9cfa189a19eced305550a6611e82991eaa0cf27adc5d506153d662da80ff18613c6e78d86fe9eaf05740e146a78d4e05d27aac6d70d8d3cae019809c848f091c70747619e560f1a2b1c6970d361cbc3a085630ec214943994f538d3a1baa7a8c00b0d813d3e32e863c9e43073c7904f4d805e010c00c4f4b8366037a7a4c031072533b611e8cec9e8f02c406e4f4589f6140c2e54efb8cfe3bea7a1c1cb03253d0633e8e629e7f047c23b4f3d848a3a5a79dc0951cf11bc60a686f09e47054c0aa80188de30d8c79146a18d421bc279cc31505ad3cde0ab8e96820f054c08381969e6b193c32b863c9e6702342ae8f318d3a1d0a797c103032d3cb62b583d28b47168c3354f2b8d221a3a794c02501193c9e30684b90c793c9625a867309c53c8e302833c9e431a0c2774f1f8a3a0e5a384c4d90e113c76084810300311cd639a8f1b8e2a11aa78cc0b51e093c5e01a83928d4b0a94155857304b1137e0ba86a50e46137a78ac6b30dd53c4e0dc8148849309242a94f119c5a0c7a787c0af07a93c360e984ee9e17185c2504f09812e024400c4f07873a175408b846a9e0b01a4781c1d101ad3c0608e831c9ddf1594777461389fa0b5a168c61302b60b441aa4767848a383a353c6a70ecd2dbe1418b6e9dff096c1464e8d816a3a3277ec04503f13bee0e784c509dd3be60ac849e9def39742ae4ef5816a383a779ce7702e93bc605a8e9a9ddf02b41e94eed8aca0e741ea4eeb8266070a1e0c39d07813ba6021806a9daf1ca43a64ecb816a091474dc5711c1d3a2e34686e69cfb1d3c3914e698426319a72cc6c30d51010e020804303853956005868e818f02b40634e4f885a2f5a726ca9908622b2a720c0b7054938e62b882a696a71b74396477181f216a416c476f801a00540874641806619023b6c3891dad1dae0198e4e859f0e1c1674769802639323b2c3871d351d8e1c48e8a82e3071c0b8475f8cee13823acc5111cb11d4626b8eca8e97182c734472b85022d4a38fc2bf1cf903862a380e08e0706b471c46e1805a39021c0c50f1ca90c361c0830c86130e04184429b87060a6a0d2c6e103491b7637086dc8da71b8436946bd8dc21af2350c6e10d411bbe39587028dbf1cac37746b38dbe1aca34ec6df0d39002e38f800a8d371c7c34d470b8e3e1c2a3a4c74b0e911c063a587008ddb1d2c37647158eb21c523a7c7650ec51c763b2871c8e1f) (ReplayFast.packedGroup 6 0x1a262c986b70d11251e18781fa928714a47b346b786060c0417d82d705b22d8c5ac8b57060a0c3c19f8b4f16a214a4109803d0a8a3a62344c2ef06062d52205c4fd0a0e006c008840b16ca2a5c34486ad85d62e0a344cb6505ee2e1c5d481e1843e0bf416b82d917160c14187833f16ce2dd4294803d04d6078435681d88817039427e801b0022102c6618b35043e0bdc6d682eb1b0e0bf416b82d91b960c14187833f19ba342c294803d00de078435b8688881713f4283801b0022102c565893f85060bac17e8af3160e250c16c8ad3066a0cfc103893f15bd250e17b82d7061e2bea02bc0710d0e015c045440b89fa13ec28384f9001a102c1da83a71959102e072801b00220034141821f03b20bdc35582eb05fa102c01e803f074e36646be8cd509e70c3c16b440b8e0a1ad400d8011001e0034343806f00e2250c16b82d9060a0ed44a383a908ca103420584f3091607841e78cd7061e36724a3ccfb067e36f24a1c00f079a35fa499c4fd0a0e006c008893b01ca250c005ce0719822e9c59982830036004417582fd05ee24cc6c28dc91b560c3c16c8cdb067e081401e8d09001607624a1c01b0022250c1818cbe928713f44a1830316c1250e0728303158e0bbc18082fb18ee324464182d705b20c3c19a833f1886314c01e854504e201bc7a88242927730cc61a8bbd155a2d2414182ed05fe0be449d8bed180e2fdc16c830f066a0cfc5e28bcb040a24fe2a281d91d02090a49dc2ed05ae2fb2499c2eb05ae3612497c5e31ef924ae27d84f9074e004c1e646b98d921ae248cce8b0719242e10081d88d5b1adc3564855847e0e0442a89f505d6251a46dc0170141215642a823f0702236c48c82eb1215243e2fe8b2a91b7243c46d893b086a10e44ff892b1411236e48788db125e10d44ad492f85d624ba46dc2eb11b524be4ab82ed1256258a46dc8db05be24fa46dc14711b5243e490890f1266248417589bc92430a1c4b3490f921e257c1758a04921f146c015826b125e24844a140e781ce243a4a1c51b00560b240ec820712b524be13582eb0a3600ac164838d0dd61acc0ec8207140124ae1c281910c6a0de2487c597081d215611f838110aa27c4175894290ab08fc1c0885490b70e0417289f490ab0b9417e893a8a2f15142ae43078bfa172211fc38112e608fc183892b05ce25ea183c381060e04fc4bb423f870225cc4bf830712ee243c1c2851706ea062c11f892a8a2f25cc48782c9070a0e24143896b12de0a5c42a885a847f145c4978741070a08fc4b3837712d6186c4cb85130a8a1574132896e847f1b04164825d050e265c4b5896f0a8a0a5c11f885585920a1c4b5896f052e0e1c1c482c710a924be01486e9165e265a28bc92f131610941c28517131e06441bc8635133610e449580ef1c1924be217813f1255145e21a892b0066062c717430792e6145c487892b05920c1c1c2838707120b744bd818b06ea0a1c4b5896f052e214a28bc2e112e50e061c0851712fe0e141c3838905a63d7416a801712561644281859f04b6266c4b589970a8a24bc164868f0a52264a497c6e91c7523be35a81de8a2f23bc28b8511147123be1c283871392144c4d18a8287030b141c0851b0a3223ba1c0c92f0702256c1818a3d14fd294e2a28558949f004c0504a4b8022005c04f4a47871a391c2ac4a41870a0ddc04c8378947b0e141c389a293930b14477492f870a0e1c7ae4381870a0e1c7ae8a3d070224bc46dc3bb11b524be1c28387125e268c4b1492f828e24ba1c0ca3d00560b242948385070e0e2418182d305aa005c2c885030b3e096c4e48a41070227aa520c6ab0e5e15145414a3d858a0e141c38f5d11de0c0c4a34a298506076250cc5450eb1283e24683c693fb39742ac49f9811a12bc71b49d9855e21a24dfc59d083d260e22a8396925f0be4181893e92431ac4374838c9207114c08748ff8882107a47bc5471cb23a12475c385070e0e2412a8fc104a50b2647582c911ee143c286897e91ef28d428d8992859323ac164892e90df0adc43045538a06171a005c06f00150b2616488f70aa621bc4c982ed140121be7e2898311ee3f1417683ad13f1154e4bf82ed13e90b26164886f0aa523de1c28387071223ce16a82d30a0200540fe48ef870a0e1c477486f870a0e1c43788ef947a268c4fa486f9f8a0e141c383ad13f2268c5294553870a0e1c53f89a314010b261648a351326154c43788fe91cb01e412d486f9f8a0ebc5274553805629ec33386551f4607fc2c389e304ee076435886e9165e3f1452783ab14ca0fbc2738a75086a04f44ad42cb80de022a164c9fd14520b244778fa3045a0b7c50742c98592240c7d1822d05be2862164c2c910de2484165854511ca3e8c11682df137d0b2e16482cb0b22165c2a9486f9f8a0eb452045538aa607fc43745539f8a154c1d688f28aa700ac2a98fc5070e0e2402281fd09f213fc52581d90d5e1ab439f868b11ee15f41d689d891ef14fc2ab83ad0bce186c5298a4708821712165c2c90056154c1c286a90d6621bc0ff81d905be097413582cb1d2626fc11688e490df0e1c1c481f503ee3e8c00984ff079a23da164c02b0aa60f0c2a182cb05921aa439886b30e7e390a2a9cfc5070e0e24290852703fa011447942cb8cba0e1433383870712097452584ff0aa607f400982528593))) (q (ReplayFast.packedGroup 6 0x1ec493416992e62714037816912ba29f42a2808709aa135c4ca85150506008c2ac82910d2e1d6448084cb1277186c53e81671e65240653e82830eb21a5c3dec4d509ae13223acca2514fa021c32d8653035e06dc53b863d03321d6234bca2514fa0a0c32d865302161a5c22f8a770c7a1d66312816f0f791a5e51282ff15011566011816912ba29f4141851512e6271403785450ab2059c085818f011a29dc34e869b0e861ac42ae875903b2186c54085c90bfa285c10d813d120115660118a7d050614544b989c500de151449d86970d3a1a6c39c87430d6209042ac81d9056a27924b9c4d700170214005493b804605a44ae8a7d05060b2c49d8e33146d24ee26a84d712761094213842d14ee2a044afc635099924ee037854500460a0c28a8e870dc61bac39c86b30482076415989e49267167c16c416994fa03f40b48933146e24ec4af844f12d5257e54080870cb6194c0d781b714ee065431b86210fb524ee22a896a92670084072842f12663a1a0b4c4d509ae059c0b5816914ee289449d8a810c6a133a49dc16b14ee059c218897302d629dc0b384d509ae132c49d895e92e7135426b861b099d25ae26b83cb0792003c27d839692bf113c51b495b89b2135c73d495789b2135c1d183a509fe004c1e74943867e0dd249fc02b1e2a0e3249dc4d700f60f2407589270a82271453e82710a2639247434933964e040247fc8ff12271994329858691ff135426c88bf12260f7c26a88fe924710e42178a810e1629b2489c4d9118123fe1f78a6691ef0dcc31e48879dae1612186c75b0ea6076c39486cb061a067c272475f874a0e8c00684f907291c3626c84d701dd1c2e2ce8ea88d93064c26540ef81de1072361c18f09991b064918ed512251ade02383a48c5319cc31446ad8c2e058c1a946958a86144c5234693896216bc3af8ebd0bd91a26196831e8aaf03cc47f440b8d4604021c7c071141d02fe1348adc80b7016c17682ef1531016e54f83031571015e1fd84a300ad001e003839080af126400dc48d1165002e2a883ce800f00d4018803700360044007800d0a0e13f428e838f00ae016c218800b000e2cd4726893f152d001e006800f0022006c02d84310016001c05f8ba883c30dcc14940bf8862141c2158b6509f613e427e80bf0b2e2e0c17b81e1170d02fe5d1821f017e076435583b5172e0ea423286af0e7e1c14072841109160bac5c1840b05fa2e2a205c3cf0d6e2e642738693173902fe12e826b05022dd45c58259067e1ab2003c00d001e004400d805b085610c40058007198632f444384fb0a0e02fc1e68cb0817f150c05f869d0e861a4c2ac8cb70af20b0e27383ee817f01c40458e57017a3e6c65b4007801a003c008801b00b610c400584fb0a0e13e400380bf079a37ea05fc431017e09d46b340bf80e210c410f80e5003600340ec86ab0d0e00fc1d38df2800f003400780110036016c218800b043e141c14181d90d561ac435787050d2a1a6c364873f086210ac27d850709f20f3416180071bf2358c05f808a85870b0c04583bd1be90b0e05f80c11ab1001e1da868909ce022c6a78de3075211942be808b1a9e0b0c14a800702ce02240378cfd04b6095c1b68292800f134c265861b000e13d42ab400b81ca13f4283800a811701c4045405b89fa141c49d805b081505160a28547826a070a02dc4fd0a0e13e4361854709f613e41e683b5074e3062003c48b0822001c02d4689817a3e6a2a3c689186e2efc3608547179a1c2c5df8c3705fe0b6419f8c088d831b0435585930e5e149c1d38c1e8d83087c360870b85da2fba344c6890a8601c410f828303b21aac35886af1c6a1a6c39f83c71cae022c04685590aba122c25580bd02ce15e430d83f309a23092361c4f9074e0ed45a046938a860e7e2bd855880af13ec28384f900360044007800d12660e7c205805716962cdc5a685930d261aac1e68b430a861cbc29383a716811a4e10f84fd0a0e0bfc17681d9167e2cf413586931671015e27c8057074e0ed460f46c183b209fc1348c09179a1a4e19f82d880af13ec28384f90d121a4c02b83cd1845015e10f828303b21abc39f86b10d361aac71a80710a86015c3608407078d1a4e10f828303b21abc39f86ab0b260f3436083b50d251b062a1872f0a6f14dc2ac46938b26087c14181d90d621a6c355870518320ea4232840d00121a4a35bc4c909960dc416c4693811602fc5ec4689876a0e9c5da440b955e2a645588a870b26102a309c1671f69102e27e850705da0bfc17c8a9f15462a8416b82d9061e0cd419f8a9b153a14a42a28e590d6d0e7e27e84fb0a0e13e400d8011001e0034072840b0b26184c1818ac915120c0455e839f0e1a1b0c1778ab905b20cd419f86b715690e7e206840f08ca122c1d483cf15822b0c29380710a860e7c72a461389fa141c344861306060bbc27c83b5074e31ca309c3030d26164c07284fd09f6141c27c83010c260b641098227076a250c360870b081a103c232848b07520f3c47b494392ae0c3c7c0469389f2141c181859301ca13f427d830105f60b5c16c86930e1a1034207846509160ea41e783b511ef0cd463f8c8b19563294187833f1882313c294827111ed1a4e19a83050d861a4c4a18957061e321463e86b7067e31224abc335188a1adc61f833f18711ade2a282710485) (q (ReplayFast.packedGroup 6 0x187c4cc838f003a000c33286530b0e114c4c6800111c21be41ff40018a12009400084d9145e275c29285430afa09f44da873b1c6a1cbc1e385930806100451f845f11a5188e2f488388c3f266401e80570006199432985870c3e188c212845d08be297c4f68a3f0afa09f434a4623871e262434786230afa25c2347c5430a1213544f0827d136a1d0434d808b017a030c1fb8a608c47021c26c84d712e2267413e84070526212442583fd1099187e02b803d0c3e1a3c4c480030a12135426b85430d221a743a1855d0c4626d430d86c313a51a4603884d509ae02340b384ca8d1f187c01e805709aa135c13e828513a6063c265461f80ae114c01e461d8d561ac4374838d146228fc29285930e5d16de26a84d70d621abc34d873f011a15740b3861b09991116203845f0006111409e88f8888b11141dd8a2e8a6f143c72d450b8a1e0762224ca511daa26ca203c18f09aa135c22f895e871f112438641138a52149c080c9691daa261201ec951007a05a41e88952807b254402b8003129a044c1c7894912c2136476a89310f7a237401e8213003a04044aa80710ac614242a184070d5628a449644078d0e101c397438f8a162532089c94d035e06dc043811303260e3c4a4850b80060f161dd87bd11b90e3e03880030ac6135426b810112aa113c264863512c2259428485430b261d82089c003129a1ef446e811307762522089c4d509ae113c26540578006015c089895912a214dc4b28959129210cc2858025071a1b8c71a8071078a0e3c1e343c58ac610cc2858025071a1b8c26c84d7091a255473d893d0b2a0f14397456389b214a429389311daa253229bc4d909ae253c4aa848d089625341ce88bc889713643af438f8a862582089c0570226115c1ff41138896015c00188ff022614340128537071e295c52f84270b260e34371872f09b214a429389ad1daa290a1c7c0030a1a0e3c1dd8562871f0094213838f0de60e322b1c8ff107914de22580570226000c29b813d077623e229bc13d00ae112c08980030a860eec4824113800628bc51f81130bd204fc508452589b214a4293852393523b545154113947e23fc51881130005102610c89d6822701c42858429091a164c46b85630812103c0898537071e1bdc34887450d1e16dc29185250a4e187430f87348ac71c1c37a83c70a6f150c51d448f89b226dc76a8a548897000c719813d14660eec47e43ff8ca619844cd40578006112c3ee8ee30dce015c5198025000614343858a6b00e2136426b83ff116222cc1c68403080a0f1437186870e5e00ec1d0894287ff23ec01280030a1a1c2c53580710cca194c26a84d914f20ffc24783fd080222fc29b8587118114de2a188d909aa15e42bd86790afa298c26e83f50e421c9c05e87490ac6022a1ffc5430a1a136426b88bd078e0ffc71a86910e7614dc34748fb93220a0c53c40578dce196c4ca805711f5257626a84d7095a257247dc70b027a0eec47d4057884e015a4cac70b010e196c26a81af036e135c518848d00ae230c25884b311921f540cc8373147621041418980907b04f447d46e794ba1c2c52b8a59145e109c32d865309aa135c37388b3116a20f425384a9117623dc3e847dd8e16021c0d781b709ae25644a8819512aa12344ca87dd084e25244bdcfa912f526564a889590e162554246865b00ae135426b895d8966230a225c45912b2254422589608d931234073444b80e2109400185090a8625744aa844b129200941c686e30dd61b9471a869d0e7e0f1c4c786c892bb150c001838f1c6a1cec4ae898f850624b24aec5430a1226d449c49438a4239fc526493b8b3e249e07682d88dcf0a0c4c446c980e227e2351c30f1c3d18964cf8f53165d116e26b807a888b116c26a81af036e135c77186c88817113c4de41698cca194c26a858707dd040626c84d7088a107475480150a0239fa014cebd0be1000e0b48a5b14fa150c4c78a37081629dc49d8a6d091a109c08080291502164c207800900060f1c3798b2e805300a44ca41018a861c1c34686f50dce0f1c0008b2e805300a44ae898f146e102c53b893b14da109c0b48a5b091a29f4289854300562cbc37186e51c6a1c1439f83c701ce01cc50189c50b3e03b416c833f144a1894140855c8053263c51b840b14ee24ec536842702d2296c2468a7d0a8600a40728b2f0dc61bac71a87050d460e3c1e380e70202249c0398a0302ce05b44e28a25050e250a49dc4d909ae39ec50188ff12ba0bac4ca48ff88861c32205c40b11fe102c2288a8106062652491c0471cfd23fe229895c881729f44c78a3711fe196c32984d509ae132426581671276249c0c6819112ba18e401489230e162cbc4598a6d0dd61014205493b89ae135426584c914fa263c51b851302d2296c2a18071004a24ec1428a25031e2574491888e931f23fc4a78a6d131e265c1fe888e937b196c32984d509ae132426581910c71265e4c7894f14da262c54086530cc2265c218895d133704fc3008ec4932f135c459498f929e29b44c58a8102d2296c53e865b0ca6135c2278a770c6e123431088c8929f10fc26b84d9083a3aa427e894e9317147422a8ec71dc625ee75789018bfa3b123dec4d90d6d1d6622887bc8d2f10fc763416982d20a44536455984e22862148c4d909ae0f2c1e480170a06108a0b4c4d702d2) (ReplayFast.packedGroup 6 0x14de29b82ed05d6308229bcbe9060635f2291c5231b0a0c0c5f6452385da0bac61a448f87760ebc6f3445b877a0ecc6e74447888e2c941d68b16888f0edc1d58b1a88130b24103820314290ffe2a8808509820f3a1e2c58d046615bc0fe424380f209620e0c6510cb218da0b4c1d10ea23e3c26b8f56822719dc7bd410186060bbc4ba40e589b2135c25488bc80e713643e9406f8b3e13ca01fc3c5131628ec1e2898b1302143c00e8a3107fe05a4080811304860394013840903b21aac22389c300de247c22d8a2f00e600fa037c3c51316044c080816907fe26042878243088e270c013801d146210240ec86ab01ca01bc01fc687007e07044784447804e0074518840903b21aac4b98a2f0a861cbc2c8859713ee111c17e8a20888f0cfc16a830f05ee2842121c08d027a090a204c27713ad0ffe1e2844707fe03f4247840913010ffe046813f07fd123e22a897a888f087411389811f4e2382222c2f312f9100e3888752880319dc77943ff939e08644bc43c5875a04020b4c10102d20ec44d741c18cd2070418182fd05ee0bac1e289b7144e28745058045045a0c3c4a385010a6d0f1617b8fa7028e284219ac2451d2d090e1da88f08203090c26c81008487090c247830305f20f1420042438486000404683ff08b204fc19a84008487090c17584468487090c20182f70802167c2fe84d905fa111476a855509f20eec2e584550a4511161218445080515761b8863a8a471364291433580660bc416f8335088e062c2acc0ed021d118628e8398889b0e940068396888b135426c83bb091211544d4439f861e0cca19ac4d90899090e3de824302d22912121c7bd0486288c4d58461130a0cd417e808c866b0b9417884470d461002121c7bd13b6160432983d70cca16344d58461073e13fc26b898504321564000808d07fe090c2038335088a2934521848d103a07ac1168e1f08020b7c22345598f7a26ac4c28045073e140433481c105d60bdc2238401061e08b429bc2d5067e0aa2290c18b1e5511863de8985091e0c0c4d5839f0a02023417682f9088e10041878064873f248c4c28521088e14dc20089231356118417c82f1000202342478a23073e0ffa292c02d00f23982290c923028e100416f8984871f0f6440f41138a4214a429385250806248c089808d071e111c2ae813f08010e3e29085290a4e149420189230226023429b84010ab20e3c22c848e8a6f248c29b41138a52149c29284030a4226ac089846185d60bdc22384610801157616f81128aab19940e089ab14460c3c16b82d5002a0cfc70781fc888f136422345258aaa0eec29245558a4e14a429084050aaa10042ac848f08aa0e3c17b8112871f149c2948001011a0ffc08982df05e227ec1c78a228ab30be40894555878a148420285270a52155424784550bfa14742e5859f13f60bac08945558606044a29bc9ab08c308b4022894688bb16fc1be444d94463b544d34449831a132a223c9fb1daa2682222c4d913623b54524440b847207ea202c4d90745100e26c88f51daa238a200c4d914263b544d243ff89b21b021e2c13f0119044e26c8112874301e412b439f81da062c22c8e0c871f03b41c6c18b1c190a4614882df05e227ca148ca0d05ca27ba00dc4270035090e226870c811b25841218965011a0a44001892d0a1e158c000890d0e621cfc1c68949081605a44ac89530c4215ec2aa424380022434001838d048614744a4433589ae39ba148c5430a8a25444b9893484870e344a480351305039e13b8938811b136426b85930b2a255473d893c8113135426b806d88a6132a01ec57d122d0076220870a8003000400e892c804b111c385400180da0074000800312e625b40448991004a00f44c040258a8a09c40378509004a090c4ce88ff131a109c74386bf0dc61bac37283350e0a1a7439f893b011a15744ba84af01cd02260448981075a0eec4ab813d11e9090e21985591c8e3a1a036c01d133100f622b896a803b0004001806d003a2584121803d052229ba121c4d90a52149c224403d871e25cc01e850f09ae090c2a083c8871f25cc01e80230a1e1aac0ec8537043a241409d8a1a84871ce439782430b2e164c19a8a0712762a121c6c3c5075a253200ec06d0a8a01bc0008973007a007401180030a1e021c14684d705220f2c1e489e1002613fc73f89db0a4e136426b8841107e10141d084031ca9022622e896a80db00044b9801d137500f61418269138d0076001801d0d5e1cfc13a850f000225cc332865309aa161c01e893512c215141cf805787de254a01ec003007a015c386801d0d5e1cfc35886e904ea008c28784d712d60f242a089b514f229bc51d84270719015e00e86af0e7e09d428784d705220f2c1e480130a8213fc73f89b5084a1ac437486b30046143c5378a51071a149c51d86a908c2164c542403d8cca194c2c3800308a60074357873f0d621a6c13a80230a1e135426b83cb099613241e4806d02ce186c2a08089017a030c1fa8fb114d1000600184d509ae015c01e80010046100413a801d0d621a6c229838f14ba184c265438f8006143c0118275003a114c1c7844507fd100602b803d0002008c001850f13ba27a41418401071f150c038838f0b6e109422e845f0c3910065148537043a23a409d89ce803b008c287827504320762000c057007a)))) (q (q (ReplayFast.packedGroup 6 0x25ec02284fb09f2257c1d383b11341017e3f7882f00be17a433386650b021de405a82630e1a235c34880d51dd51a462c08779016a074406e45e980be20bc2a387ef005a199c33285810ef2034406480cf0d2217a43a288d700f21aea45ec2230412310a2f4c4fb0e1a257c4bd85e90a3a0edc4c145e992f6194432f860112d623642f489728d2300b43338665190a0994624870d00f21a4446b80190232070a3f7c547105e22f411c89b10b0224d43f749b181b616043e9822f053e098a45ec547047222f24d7cda91b4215f46cf47d38fa60af43c349ad809a07ea4b8c1d1127122f641785810ef202d402f84fd0cce19940e880df12e2235c38481c3117a00d401983ef0a3e120c2738557193a223a4d5ccbf15920eec650496b900e0aec457426392d6098a4d4c90f0a3e269e2278392934b32b45da82ef18e5260e4c18ca09343313c1328caa8d2b268437b83ad0d2a09f45ad49a196ba09f465545818b023b3c15e87748a8f051c2a3499b996a09f45af49978562217a4c1c26518991de63bc82b105761fc22a3c82f0a8e13ec27c857709f208cc47c829f11d1255e0b183548a8f260c4ab882f0a8e017a4bdc97b197d151e2a387798ef220124cac05103f1151e3338665016a25c446b81d10a8d2646559820d158d262e1ec88aa93071c9c417495792ae20ba4b8c4f90e1a23e4474c97111d2099462983b5189d255e1f9895684c731541318b6292f70994629497384ca315a426c0b7109925c65648265156925ae13e826516a125a602d8aca92bf32d44ac827d053e0e845af4959996a0994628495791c61f4c4ab85808f3f0f743cf49578466079414f85b711d209946298c51077a2ad24a9c5d30d25254645588af039202b41f0867707aa3d8427248d78366235c152494f963e2ccc1d68b12928f013c23983a892870d0416c47d393b21e423bcc2ad10d116063e98ecf0ef115fe4a185810afe30ca4a1cc290afa309a49cc3ef01bd24d60ea83ee926319bc2d885ec92470cfc190491f890e0fba34accbf0d2a32aa48bc33f04852416377875a91ff003447a48e391fe15fc47148ff997e160465a48fb889e3c5a47cc051074d23d603b817d014923c623f83a291d332fc45f8ac891c715f465948d9997e17a466148d7868a020435248d3868a0962460c39d0fd122fe1da8caa917b06e4715884d80f20a92425c39d08d521263f282b5104921060dc80d6907b0ed41dd8dd0813b005c04e47dd904a0adc3bd470b81e6108a02fc05f0fba1c2a40fc02909c920760f186888fbb1f7464847ef89f613e406b80b50aed17c62e985f08fbb09ec41747d3857220123cec77b057e1f923b4cebd09c91d2633a85d30b0617c43ab87468e8b02d4152472785761fea385c05f197d188e39387490b05017e27d805f0c4615f43a2827b04ca09e463e8c4b00f2088c12b829f0462204a311c05f09f6188c385851d1942324c13c8c8504c2088c62a807904ae0a7c11888050b020af465a83bb0eea0344564470b8c46194402f865f0c02324c6428cc304c2088c2f48c55100e22bc118829f056221aa311c05f190a088c3f282391dce32ac311851d0d2b0eb46504623990a194432f8cc30c02188a1a9c7ed0a721fba02fc4fb0cce1c2c02f874504f6099413c8c4b00f2095c14f80eb046632343a88695191e0f44645405f8e1613ec333882f00be1474649827904c2315403c8257053e08cc3a886950d6232d202fc82f0e1613ec32c8665192609e428f8261006a3154121807906a6028405282330192017c06781571ee603c41a8472f80f202821a9c659006a1cbc1a94761834e06cc06b4743908e0d74416435386a63dc40af80a48e171c2c2be88968e171c2c3a1858110251c2e649820d044a31143868c5504c21c2a3a1ccb51926196432887e704f2098462a80790e8618e428e8ca10ea20eec56447438e86324a3a8c0d1005a02823a2c57d10891d0e1b388088e83011c1d3473b81ea0b5a13cc73b04f609e45b1473b96b209f4649470d89f613e4386470b89f613e456480451dfa251c14f870b18f2315419b882a8e6b073406b472f853e0e82386c29f03f2004c12b470b8cb20d3c1a8829f0102095a383c15301f5155e00e85568d2719bc349464587ba191237cc04d18d91bde5bf8f7e82eb071c0ba46f3896e3d62375cfa31d591ba60118a288dcf144c71b46e58172384a371c3db1dd907a609281e88d13047434446c386de3cf2360c1c71e491afe26b8e288d67069c0d980dc8d630ec41db8c968d530ddc351c37d02ae0d5234ecf81042a088c563469b87c2204234ac4f9005a011c05280a10752033c0648e788d2301e41438041008a1da4347c6a504a5043e074810e882712fc209430b8ba60c2a343c4e30cd33d841ea44138826187e0ac849c8c3b197c32c85ab1d850ece1d983bd07622c621d9cdeb07662ca2309c04f074910660d881a90329048e00a8123083116de29583a68b2f012c0e1459587b20f743ce459187ce0f943cf41e983d20c7a247c221044e3e0a22dc1cd0166070a223c591088e123c1da845a888f16442238b0d07622c3a2c8c595091e164422d4595888e2c222c8c48f077a373222dc45b1ba9123e1dc848e8b1b0eb41db8ca68ac7158c1d683ab1c01158e6f883b71bd114a629481de8aab155417583031b05155661582ed17d5) (q (ReplayFast.packedGroup 6 0xb641904a699ede0fb2533c1a71e9529962a48e7294c320bc33386590cca194430e8ea714bd187613180d1046510f616985bb0c3a10f40e04a5f84c603441198f7503f90b461688ec2949315b42b786590cbe06cc0dc80b314920d5252dc88f1126220c252835919d929661ec8894947706a451d4a5790d60abc3c9496994ae20ba0bac4b512d205d24a9c1c912a5295e685825f19851e7e2a582548d2b1a5413a879e94a3099462549ed96ee2e12014c9ed0ba200a2094c65f03d239140948a498b6e1a7423b4a4780d22892522c0af07b2270a4ddc39d044a14f458d45638ac626ea18dc5010a0615da092c31d063604940fc4a438372037a51dc1b901b928c632c865f059a28c419044e18cde138251bc1fd046d28ce08f848889c3071c2704a3183620d52517c54b074128ae75e85c089c30da425a85b114321382234c4e508d21c92507c66f0b5e17b24acc3dd13851ee61b487b892730d5c31e4719822e212a234c75708d216b47bd46cf83a201a449c469d8b521412234c5d5022e196432f87150d9e11a2248c60702a21242321cca9075e327a2f9c3dd0bdf02b44e145ab8a7214f43f6446988d23d6c1fd82c50b5517062f986430bdd088634e82211f010ab642f82ad0ff50fb6507895880bf1c6402f858907da170444a49e587da162238cc78700be15c44178629855e217a30fc78f055e219a2e0c05f1eda017c2b8882f0e32187c2e087fb00d2269444c45c1905e187c02f85710ca2158432f89e514560abc3c98331015e18042d685bd0b8208c43ca878903b619cc1b384b10c5128ae32885610cbe21ac3be8331039202b430085bd0b821204436886110c619cc258839d0d0d28a60ac8194944316bc313461f80be15c430f882f0e330ab442f461f80be3db4510861f0ff601a438c8069144a19dc32c865110e2174c18686370946137439287150eae3c1c2f688910b6611ec447430d8ba619dc2d685ed061a08ca30fc82f14421fec034861f0e330c8c11c461f8cb2226c209c6770b620d9c50d84a3096212d425388930f8a223c209861f0e322242512c32d04711d3e1d0825700fa3c12394c7290dde13747028f2d094a1dcc1e189f70f191c8e05d81c28c53137439087230d8a1d3c14d82650c511c661fd8718944701a411c4a2180be162426d83f0906f1d5c41b419f8ba617c4163881f0ea6067c365830a943719dc2d884dd14331c9439187570e9e17b43238e8e942f01f412b4a0f84ee283a50ac0af1387045c4e14a0f99fe097c65a49c3873a17544e14a098742095c03e80d6940f08641008ad0940b0f644214a039b3e36541d68d9091f323e43a082328ac7158c6f083b11ba5280632f88f903fa013423b49ff9dfa3b82112c2250416085c62142639c46098a4fdc39d1bd127e625a84b1094e1dcc3c484130f1927de2608ef893e70cfc12a49f187e216224f6c67709c927a61fd847693b7005c00a80ba8ef7276c4f2877b055a1df24f2c77513b7276c15c82b31049276e3f282af0fe1276609483208d37136c34d49d78a4614dc1da805a93a7045c234484d909a1a924e4c3f50aa926be0f1823092d339dc27045238a4626bc4e48cc08aab155465b8bb705de31d202dc05b12d1273e61a83b7182d1d2629c874893930bbc1818c76938f0eac64f447d87ca11f24e2c673096213824e1cf1b07a91b7e2c68cb28b070f6c33a85390b061b7c1e049bd828e18024ddc5631bad16362c68c98936f02d44b849b5936a089410c8ac4936b32cc10b8b2493671d3c3aa49b18cf213924d7c5231779269619882388a6f14dc4d249a18972127a41bc5b30bd9068e0d183d48fbb1f4c3ee883690931de4424883690270eec1da8c968c472b1464c83bb196511f629c862280bf204c23e806900be204c41789af134208ca46bc8d70385268613b825f053e26824d7c05f105e09d412f8277102613ec27c823313420e8447c86e0934313e456e8d07076a23e467c49838692070a311c6790c4613922bfc0f5038511f602f88130afe13ec27c857708fa388c14f897b8e7608ca4b9c129063d11f602f88130afe11f441b473b828e08c223ec73b105e0af413a827709f21d041ed8b9517360e741fb878b0dee14e423e869091df23bc35546df8dbe1d323cfcba517220eb45ca473b905e388c39d87d28dc32e9454a83b5172903161f3867701891aee5988ddf075e37ba34fc3710c7915fe1f9805f102615fc37089730fa609cc13b825f00c21a7c3cf86ba92e7097c13b83f30fa61e7c4b946e18afe1f4c02f825f04ee09cc40983db12f6018434f83f30d7700b433386651b8233fc03c82a10dc21aea4bdc3db07e625ce67f873b853e08ca2bfc8370e76017c0a383f30afd1a7e01680771d7e3da2062c1c909ca1a7c062457f935e0bdc09e857e8e7720dc1f988130472204c02f873b0465257e0c881c08e771f741ed84fd0cce19940f182a303ca257c2db8447026a04fc28e81c30e7615524afc1cb014524d607a89428597008c16586998d320762409c82f00be075c393c82f0e4e204a02dc05b15620bac57948d99c7e0f1a013c02703b11fbe1758af082e703fc0b9479d84e609dc13a8b888b0316043ce88368bd30e9c05c82a48a8f0c9c3bf405f80be1fbc034882f0a8e1fbc2f4805e8e1b0af43c445e987e617a2348c2bd0f2517a63e98231053e) (ReplayFast.packedGroup 6 0x12240948669012215b41e2828b04b604d409f832d0ade074433386650196070c11988f90692056c0b18a01084216744eb43c593ca04d409f832d025219a40ba80910ade02640e886670cca12241e281c3046623e45008e65087a17244eb443d8be600540a5835706de059424a8899061b07041968323112a0c343e0817310e50f1632880b301960f12200c5cb0aa905d67b681290cd2162423d8483012e02640e886670cca032c11c85f3065a04d400a81c3064615842c185f10cee05d42f685ef09c2071c27282b18e4a1c8438a86fb034505d633b814b0646021c2b08357056226a421e83790bde058c27081c7080205d4454443d8b860702158cec305620dbc21e42b18ac217bc15884e18f7e29143e042b18562138443f45838b0622b22f8c867114202bc2f842cd823604d416646699e0a187e05985f28c3b22944e1887c8be7199c32c86650ca217ca168c6670cb2199432882d08a9315241e645f3847208cc19682d0859b0b3451b45f1938621e22f7c8a709c21f1a2f6c6590ca23714228863c8b0721ac4528a4510f911f63338665055b01dc03a81c2847b1a6c3bb412982520ab411e85710b0111ae3338665053e0a8446b44138cce19943cf8a171c950f86006800f01750b3e02583a6834717441ce81a308d50ab60e88129105e017c33386590cca194432f82ad07c2018c02e823d0ae202d423f85b712d63a2420981470266070c03b8019059e056c37586a4882720bc37b85ef0a7a201211ec12904790f8615683e108fe15d41d181290ae220bc4b585ef077e2014451829f13750f860e8882f13ca11fc1f084ff0a5628241df42ad82520ab42bc882f0576104c2f680b512d6200c29c847d04ee2dfc06888e288fb01540e886670ac211f42c181c70ffe1ebc7c887088bdf0aec3ff8539073a32a413b8dee8bdb04a42bc884888d3152c12b42ad855a104c094882f12d6201429e832b03ae051c6414413855a26dc094884887c320bc2bb83a30a960efe474825f04ee341c67c83b515b90d6606b80b510910ab609482ac856319dc0e38468855f02040e142ad8ae208f6156882e825308f441782b10d22197c09487d3103a0af43bf85d30cea0abc2ba847f07b614e43c583a3073a1c646f387170e22120c27386ed0ea61c346f683bf086617aa158c2af105e04a411e87d30cbe207443d8791015a158423f83dd1386228a157c65f025220bc11e87d3103a158470b83f7055e0af4348877f064e1d2413b88e2855f197c094882f047a1f4c40e8561115e22ac43d87910cee174c19389511f160e743928837056108f611e8129055e01a4119829f03b611fc2ba83a3144a20bc51183590646224444c88710cea3e2436587530a7217c21acc8a311d20e7412f827719f108f6417899703a201a40948a2506b208f443443598cce1964332865101be08cc05982d19d4e07f211ec12900d2289443d856107ae02bc4e1823d11450ac644e847b11450abe1578129016a1b3a157c2b1025220bc4cb8868847b08f415742cd8a5a08da158c129105e0ac444b423d88f608f2157c29500d215dc2968232847b152c2818129115e20bc02f889d0b9616cc4b4826504ee315a094c82f0cbe15c409482d114ae11fc1578689065a017c2b6856f0cbe047418e869d058a15c441786590ca2158411e877d10c614141ee80ad0ba20e74166859f07aa216437f86fd06b21c5436b884b1cd60684432833b0c0a21b425c86bf06ea18ea11ec65f023a0c74417805f047a254a157c47f0ae21584157877d07b3214c2f98862855f0abc3c342d193ca04a62b8882f00be197c16885ef14ae0f64344832d047a187c2b8877d07c202b433b856d0ade017c2b0812910c63e2c1ce8668847b15b42b7865f1e021a7416281db0cce19643328561055e02bc75982cd0f060d6411e829b0d8e1b5c73583390f1a053435f877287b320bc1ec85710c3e19dc2b885610efa214c2098f8b064e174c23d8725106e21821ecc82f055e1e3c3bf85d3064e19dc32c856107b229143c5847b0f1216cc394875b0bd917be0348a2505a2296c2b8856d0e9e07442b7882f0cce196433286510c3a098c52f81fd0196046c0e1817d02fe18f2168c56d0ade15c4417805f0cce199432f82d114ae27e42f78f0103d2047428282cd0f3e0ddc41a8b730472019c167807700ea050c0e149538ada15bc2b8882f00be0abc3ca850506ce16c42cf82cd0f3e0ddc3c1823d19e117be2b8882f0bde254c19388528bdf20bc157878f0f2a1dfc1b383270bdd27e61968323105e27e44a9c5710c3e254c2b0847b082527e61968323105e0abc3c787950efe0d9c2f7c6590ac20f645228a1b13f21e2a209c77d10a629242f742d1944615c419182d1105e196452d83d710ce21b4209886a94b715b42b8882f03a229645344a4987b2219a168ca231132017c2b8832d105e15b43a786590cca158452d82d114b20fb4530815706aa29d478280a91492122453888791386228253ac06903a2032c11986f91ee529c61968323105e196423d8a7114e9296e2b8832d064620bc034856d0e9e15bc33386590cca0ddc52c883507da2dcc1198a5f03fa046c22d815902fe225453a8a7108f6296a53bc25f04e609dc6774a75882621fa538c6590ac2104c52288a68bdf17bc43149538efa21b4429895310c129b60bb80a494d7))) (q (ReplayFast.packedGroup 6 0x19643268586880719d41f2840292b30474190403f807e000a0b7c16b02de2f524a9cc0f075a306a2f9ca030be6364c1d58d9692a308241118cd88df303c437c48a184c62282286c51b0a19176e30689a08247176c09146e98a2a1ba24a1c60d13ed24e62f18972926314cc4ca490586e23a7a47ccd251a320eb468d48f79996080c63348e98f2a202a471c207198d235e6cf8ccd040e3202455c1d509dd221e06885888a8f221c2a348a19c42228471282691701229645288ab173609a465a48879c16221a3beccbf0efa2e92443c88716b209ac5b548878506221a467c0f502c922be02385b690b30114432484b909621645e0484b885a10e45dc43d990960f6475b48ad915a2f8c2198bd6915b10dc21a8d4487670ecc6fe8de5076a2c8a455c8a519fd22a605a80d6908314b40fb4225844a2102452c8a504d62dba452cb5f04e23142451c1d101ae02d450442bb8576225a450ce2104d63892443c271050a312a3bfc77f04e20a0c55a4879915a0ca443c487d838e1eba43dca91075a2a4a43bc3bb075e37c243accb9177610c465e486f9c563a72112c225140e2642435c329104d218e1098227158e2acc1088aba844f089c10e820315a1089e4318af88427084c113820f0436310a109c513187a084c6414513843e0814667450d8a26143465f48678a1e145428d8dde90cb14b40fc4863840e2b3a42cc42f1975210642c8aeb10822ada42cc8591cd230ea42cc21f040a332a429caeb043a2ada425c84b1d6d006e5ec8bdf17ae006c5ee484b886210e469e4841843e081c566483799362ecc2188ca2906b2bb455b826b15a9207e6ab826b19cd137e0e384de8fa71f4c5748d55077634ea3e9c7d3076e0ef457247d395d60ee46a047c9859e037a3d6c7ad15d62b9c1d68ae48f5b3e141da83bb1a711e8679f84888f2b14f429d88ce8f171e2c5818afd076e2c023c5c78b077a0eec6d8478b9b660ee46df477f951609ac544477d84d2341a05fca95017e2b223b4c29f08d11cde1418ef68e1316a438447179a86352c1d78aec8e23266c13b8b9b04ea266a344cc6305062dea332c6890cc91c066338ce904d6359237fc263105d1bc6671826b18bd1b06630826b19c90f5636083d51a820eac6a446c19a76351c1d68d548d133824675826718d119966708d3504d63172325c4a91165187651981488be7280c1db83b11b1d151e5c48cef04d2324a23ec6670cca119e079841c880726c429c888687f730b42168c1287b3393c5ee43d587620edc69c4383875e2e4a165c269059507a60d481b901b1074e122836f051505d61f78e8c82831b045a986f0822f019c11c40af83d204a43be81d3015e1cdc0948717028202be0f481290cbe1f2408b83dd022e1c5c3be847f0f5a17cc2b080af015a19bc0ba832710a621d41ce83830ba20f5437f87010e2a192c233860307f621dc3448f9482eb1df423f87ad0be6045c2b080af07b216c4448866f08f9045e2f987ad0efa05d42a3847f0f2a1dfc3c585d3022e212c20189308be71df423f85610c3a1e82166c3731ce105060f482cd0ade15b4146871104b6187c00981410be511f62b0847c822719dc3b481128f4305d43d047ad825207a43d647c9865a1e4a39bc11d0dbb0a3430fc6670cca152c12d861f00fa070a369c37f0ba60c9c16387370da61b740d0c30b03420cea3d6c36f05251e4e780878f851a0cfc14944bd897a18da3a7c5af09623d5238cc35d11051a26273858888fb0e747bd89051e1d07a60ba812908fa026c04981cb0d120cb40f4468988fa04a438b81750e9e1c64344474f8e2e11f4094809302ea072c344828b0e9e055c2bb47198396024c0be874e88fb05d438c811d0efa074c23e471982ea1c623c6c35b06ba1f3a38cc7190d111df60ba89f10e2d11f623e877c859b047409982cc8efb1b3c3be809e8e2f1c5c3c1c987112d1df603385f28ee70bf4615475b90de22723a9c75312611d3e196856f0cce19942c1823300c204c43914749894e1f2238cc6cf0be600b40a081310e311ca6436835d10b11c6623e809e8e2f05d43c34689847208c402282d083d3197c0f48f0101761a2400c4711847208c403081fc8b07199c33285831dbe07f2014c67700511c2607c84208dfb0c9c43845478a8e1e4a057c87f10da02bc45346fb8b6216cc3d646ed8ba219dc1f3881e815f02bc4ac461d815a0f7430e41a7834e13ba375c7931d4622ba367c00d1f7d1b1e52582d882eb01a40ba429b815e0a6a352c3ad0a6d1a6e07c892e8d23199c332865f0642070c4a186898cce1994078857e8cd3196432884c511ed187e04085768be312a444945ef8166014a2c1c04d05a115de2a5825a89c306a4420443d89f21382125c24b06f10f160d48a42861b0f6c4c54175825207443348099078a197c186843d02e90c36196811d1e0205240768e0c82eb22642bb82cd0cbe04a4334817508fe160c23b83c50c3e074404c82cd0bde399409f86670cb2199432881c301e6052c4eb85c90b3a108424a8939061915de2f683c5025207443348099059a17bc09f81750cce196433286510be6005405980531d4e15dc18d84fb0b960b5c4eb45ef829208dc16880151c1917b629583a28b0714ac1678970887b0f5c21e44e189f615da21ec61f01bd0f1624181750be602cc4b8417584723db44f2858902ea) (q (ReplayFast.packedGroup 6 0x8461648993042225da28dc1b50d9112f6213851a88d70d5c4fa42278c1a12f2015c02b1215086e10d8226882711ac20946b188aa3eca2cec079147116363378a188827152c20945578d621632289c59d0aad086e10d85128b0714b42c14a75903e318a14cc151053109be1378b6894e319d40a3822494d319fc7934a6382b2072c7b244d18906134219bcd11066e339a500ca0106e9298663a8c8105c22eda528c32106651c4e1df87ac8bab1754389498394a2324a261c1d1098601747c78f091e8d130e06d8edb01663c220e7c1cf0986065244ec06910dd1e262fa85fb0cd51c7e76a89830ec9175e1b881968a6b35645ed830318c5134e2eb8534894300c4035416d82da2df215bc71f056d126e250849b0c1a134a120c89d04821e2252fca5f15fa0ed46d94a5f875e0eb45814a4d876a363a352c85b0d4a148a522c56b148928e61438a24946b2bdc1d68af8941f0ebc1dd8d968eff1a0430040bf8efe02fa31dc6590c75274e1dd8cf68e3b174c1938a0e8e27274c389871c93a70ff44e949c19382161a4fec4c708c5246666f8c5b04d6349a364c1b70cd5146e015851b12321b2249fc51b127d24be00f851513fa0762471c6570c7119d633a88e28f8724bc3e14645862607ea1cec39d0c8a3c1a2afc9330ee203d42af4a2d89f2140416d4a299e2e15340ca4a1f8d063b72433c1cb1ee500be51b802e85730ae43c3402f90ce00bc76685891dba1a0c1f84a15839628a2504cda3196e0bc46e1440188da1ada017c86707121ef40238a3713b21adc1d385b7036606ac05a84f90a020a9c7748011005e282412282d9090211fc23d83f71c2e1002504c04710ce276405a85809407302464983031b9527d64fa82ff0f8527d64fa8bc105d22eb24fac2e7060231ea4ecc5b70555219e3fd893110cd0ace42f82b30f0d27561b68ed893870c7c4c1c52f0bc63ee245ec47b1f710d1e2a7834704b5219e0a386758cea22f44e148159016205437987b090b7282442d4723855a1c8a18ac315130514362a4850c8aa71e1c4ec87fa8a5313ec2a9450d81d60a9a284c59d08410afe433850d1942142464f42978b7216f428241d583aa0372120c2bf0ff9001613282970a8a14a4002824090c3218415a889c90d3218415987888e3f1c7c4ea886893b30afc44b49d585661e424e1c675187a08346414675843219d24e0c571015d1b8e14980790515001e003839287d702b43718f6107d526ee33e8edc935b04744d6472b86ae1cac13982788e571cac634827f170125fe2f189d8929734541758be290b7216c651419f8a72067a36cc35d058e3d7c36c8f5a925724ac1ca800d001e252c1d3492f85da0bfc1818be48f871f0c17582fd1ae91f0e60582e517e11e9e2ec89ba8f1b13ec28185cc882b1e343e1415d82ba105424d419f8cf20f940cf43e78f4e0f9c1f287a884a70bbc635412584a6095400b8124923b13e428085cc83430d740d042af84a601f4157412589fe140c16c81248c2b185450149078e1224ba42cc65f10b20c7a47ec3db0aca270a42ec7fb10be0ad444b485b941235e41758c168aff13e41d44121870e04842bf85d90639215e791819285b73b0c2c34201870227d44ea820111fa28e41c286670caa0e1c1c48a350b0e15f442e82c710ad08064bf89d510b624741008389070a241c5168a390a860b6c12e89210afa28d2100c9d5059208044bf49218a2a27f4374485b92fe248442d8a1e85b7275451c89c112ce247413e8387104e0e14415838904aa140c129801705b629324e0ca3913aa270447e82651429293616389f4942b0e2441248fd85920a5c4e048ef805e043c0bd8e3c82df15ac50a416d82de2cec0b68b7891ab1f4445d84b511691d4e26a89130ea6000c46a8a4d0f7a0ef447e48d58006244c26a83b10ea70fbc53146d58b26103a365c8ef03b1068619382c70ba618143a986cb0daa068238ec4ab1d911c4e38e87128d4f0e242ba866a82c3058452f46278d4e189a3d3c8d507d21e9a4d9c1630c2e0d422f5c9b30bd5297e0ae801891a3058c78541a78cfe12e40d385da8c2b16cc2da88d08c23184430a850494b7020c1e743c78a860f1a485c51b1215295e1c385d90cd5292605a858f146f014451b48db8022236a519ce1103f92826504830305da2f9a409ccf319ea0ed456b46439466204c3214a43828e275e09f89d6946f14cc1d34a33958e2afc1d68ac0944b0d1c7b14a0997660bbc6384a078b460b522d2c287014516862d285a10cd5280e45d85b11171166e2cd85990cd5280630783548ce719cc25885b50c0a39f426e49f983a2018c04b88a893ef15c42d349bb865e1d92272c5d910390fae33c81c907d613922c5c67d0b1526de0ca88f7810e215215bc2b710091d6e3ad878891c7238c47b821d042230ea2f6c3a30bda26a6297866a856f1fc415b87748e9b3b542f682aa8e8f042408183891da6070c0aa8f1c8e2b00647698045055519d61008215199d161627c83968347159433a85390b0a1d1c3a687150345268608e814892a7254c61341a38dde068a4cdcd3b1aa610d45ed470d90621c3444e49958a020b3a456c8ad1a7e358c21c8bde932310d469e498b861e03ea471cd2511c6316a4c3c04700d525ce6ae8d41085e2f824b8cd3f1ab610bc5ef454d806e0e4a1e4c54d079125ae263863e92d3) (ReplayFast.packedGroup 6 0x30da061c4f50a82103c24583ce8117030c0118699011519ae078808c8117008c04546618a862362312c08300fe101a1f6c3ed14e9164e1818c008a230f1c16b44f78c4a13dc5ca826919f113de135828316d9127e308849e869b0d3412d40098a22150c24685930e6213dc37a868d0011196e0af80188ca70bf417f8be28c83190417b82df17d519065fa82eb1ad518965ae8cab04e2313a2f8c0dd0d6617b607d8f92896f057c0ad8018808700cc0958137055a12dc04f8177008517361ea88af0fa503667c980d8807f073405a803f01ad16a60d58f128b470e1c08e808c869f1a8c1a745a181620fda2cdc1cd05dd030658380c11b8514ae0e880b5011913ce3e187c717610e3e1ed838e896f0ab40198f1d013d01b625b806c89b30134024808c81f303e42d484f289af043c0bb808c87f70fec26b8c2f0866304226bc4270852305a1fdc3fb18610c5606a80cd023a0cbc768808d02d2048418a8f910102059226ac08101190a7e06982e8809f0a7c2bb40018002013a266c0010a5512d600087888953000450344a780021c8a252c00110cd0c560008314828b00040a242af80020aba247c0010d4d119e00088ee82430004090445f8002119a22dc0010e8d0ab600082ac88a700042d0444f8002166a226c0010bd9112e0008a328893000477444458002295a087c001021d101e0008e3c880b000422d43c78002168a177c0011ee50ba60008e6c81e7000407942dd80023d32021c00100850b16000876c856300043b5429180021d2a110c0011d65070e0008ea6837b000432041af800239d2074c00101d10406000866a811b00040e140738646123c110885280db19bc510403f800202540478e2b0132072c1c480b50386219c79181e51099009600085a10e150086000804f074d007672e8e50800714042e54001800204fc010801d0ea606bc012803f00060eb44c0844f000d00fe01280010006051c1da803e804b01cc03687bd000600fc22583bb004901ce00e875309b226143de800311c20eec4c08405089e13e4226406d804225341818a54807f0084484830311b900960108a3f06062522010c101004200743a984510042240400040218042267451382fd007e2592010c02112fa0c0c012403f827e0002010c2ff060201b2000c021007e287403989ef003a1d4c4bc830312820004076891b08a63eb2044c01704b100fe010807313de00743a981bd09b219842cf8003007e076c18f8e1f05ae00541588635011213e428e83a914220eb450940898b3e00743a984510b9901ce03982e705ca0ba44ce801d0ea6135426b808d0002117c224891080e7008403982ef01122834513801d0ea61144480408980e6022401082ef143a040600e87530c6a1d62044c07301fa0b1400e80890ea501ce1628021003a1d4c01280731282022648787d480e700743a98407004204fc0808a1c80db00840394025928a008409f8a0c804300743a984d509ae008416e8025133a0bd44be818f00d9009601082dd05f20bc4513801d0ea6063c0444021807e0c8c0de866103b60c7c1488323056200743a982dd0c6a009426a84d708a21334046816703220bdc1708911131a25d4010859f0b9a0b5428e8999067e26044b6842f04e2189216ec2dd133a0bec49642dd85ee0be44b24291864619840de81db063e194c1488601003a1d4c2298ec485230c8c00e87531c3e101c148897505ba25f2176c26b0a2d0ac615882ed12820bc44a242ed85ee0bf450642b192f2111449641b784ee085c49741af89ae13643ea8e7b127a2552004c3c700121b5202bc5390a761eda01ec4b1094a213a00ec03d0cb6007432984a30c7900f600e8057094606bc0db84d701ce3d9401e401d80ae135c1588057003a135c1b9816a80e701cc49642b18be21f1200ec913003905ae44984a71135039601680a1002601aa039c13f12f1007626b801d02ce039402b87d100e612a44628565038e135c24288c7056226c2080c2ed12f100f626a84d7007a230c46684ab116900763e2801d0216015c44784d7094a224a02bc4d5112900f601e84b1094a232201ec8bb094e22ca00ec4a3035e06dc00e81950f8a128c0db81af003a065401e84d70fa2015c26a816b07de249201ec057094606dc0d7801d032a13543eb816b119624a401e800281cf12d43a487da80af128c0db81af003a065426a84d700ae007448684d51086263c4b0401d803a039a02bc7d100ad039e496896101ce20ba00ec989003a256c08044b5895212d4464498993c2135c03d8a5d1312135c03d89dd04ee20ba4f0c9e1091a135c44949e194de2634417827713c124f6539830313191f66246842b11651f560808965125a0bb449e41018202282c175899c8fa30f7c3ec84a91189039626b80e50c971f44259864a8fa31f5425287d092bb003452740e589aa1f5c26a895d116901ce072807288130e4c1c8800d1ca50846204821094333a2419e48f9828e23e24fac3a9088d067e193819e936f2f8c5e882ed1755165e0da81ad136d013e027859693533c8c0ca4993810a154412b45d782ae175a485c1cb1d62064a3e3cc9505de31ba3a7c1c90e9d15ae04780951c5512fe25f8a62853715ac14d47c18f7e1f040b787c68eab01dc536470f9ce62342364c65f0ca21802295c52b135110ee2e0843b0e1e1d52129c25318b1))))) (q (q (q (ReplayFast.packedGroup 6 0xe760e1844a84c323ac0d582608707034c065808c84ef23ac3b08735039a098650b84ff089504a6094839d04c209dc7788571070601ac0168262873b0f4413b812904ba16041ce874487a309dc71c839d84ee1b221a1c65706860c721c1c01307a109d613a837b8fa221ec1dd8382857300041d2427d812a154213bc261073a148415c857102520aac76680b9005e128434a827d04ee1d3a15cc129053a0ae429082611dba19f42c48389009a097403180d50e4e0dec2d2cf910e6114861308edd0a421a0c4f8455b8dee1b842ad42b985721fea290c39d04c23b7433e804d04ba02d439a837c873b098476e867d0c9e16241c4804d04ba01e43c48751073a047429585a50396168c1bb829d12450e7612e804d04c23b7433e878900f21a0c340857102520d5c32285210fc60aac1128809100617fc3fa87ff073a1dd23f1c25d009a01e41308edd0cfa1e2432281290fc517fe2d4832308f617fa322ca490c8a00d435d47e384ca159c35d4261825209823f0c17d012a1912370c275076a1b8413b8b5c84eb09d413e86f7117e156a2ffc7750bfe201a3a7c74f16b51f465c68b8f076a2a3a2ffc6930ff904a60948edd0bfe1a0c39dc5891de20fc221ac43507f51a761fd84391bb917fe09489bb0bfd0f4600683d08bff17fc026825d06fa0ddc033869d0e751f1e28182588e9f2d741d68b608d2707243a786470d2517fe09489bb04ba0134119829d04720e242ff83768f87114c23147bd81e6107a3c4c34502fa0dea3b6c76d182a2ab41d78c1c8edb1db41dd83ad154d1db655283b5181917762f085dd0a091c9e1c4824f068a0aee715808c825304a415d470f89060fe2094c06902511b2651b83be8d77190c13b85a682531aec11c825d066204a235dc04d1dea08e405a838904ba00fc2ff83748d3b0a7412787888cd7179408045ff868a05122fcc5f90bfe0402326c75904ad19161c48e2b0a5518a60d681bf01bd188e32a86670b0d049e09386128b4f1aec41e8b11075a2c7224bc813092e274c56c4497875a0ebc56d43b9825e04e404642bd94be1f846d742bb8f0e0af444b429f8d92169a13dc5310c8909ce314878684c3097415d872684bf19ec31c404d84ba013412f829f00f209cc13083b904f6099464487510f8d0ee612e804d04be0a7c03c827304c209943a889aa84c309cc12f804d04c2097405a80d107720aac02f8ee5092e09ec3e38c88892f097c139825d04c202d41dc82ab00be3b94068804d13550ee612f827304c202d414f8079009a0e2412e849704f60ee22a8c1fb1e4638b404643b981a22af40698c910f8e0ed46448c8b006a0ee224bc0d11592034c65f89ab076a00d465583b9814a3b540288f3a84e7097c14f807904ba0ee4016827301410f4600a871484e709842a883b9092e013405a82ab115e09cc3f18c9084e7013412e855104c202d4155805f0aea097c14f80790772196413988af092e09ec65583d1195d154624b804d0aa209ec64883b1146e322a2a8ccbf076228dc6554497809a323c13d8cb4877301341dc827b0f7a32421dccac9196a0ef465f43b7836606ac0cb43518cae193430042e98c460ba455f83bd193d0ba61db83b9158d0ac60c4817f011909ce2a883cf04e6125c2a88e9304e61a741a8429f809a1f444c142798d822eda139c0790aa23a4c38783ce84bf013413c406f808e28dc4ec404d84ee09cc13a8b8904c209746e3804d04be02d4155805f00de1db212fc27304ee371c12f8cef04ea2e2403c825d053e09943e18db4853f371c6e0858907620ef470b8dbb160a11fc35b406f876e0eec6e080d116090136026827704e6097c677826104ea2e2412e829d071201bc06982b100660a7a158cc0914060bdc1758d8b1ae60c3c2cf82d505ae0d24335429f853e1d5426c406f80de0a7476d406f853a0e2402280cf05d230240a382f71b15013613b827304ba09d45c4825f19de098414e83890146236c03780790562060402682e880df302450182f705d6362c0378d728fc336e41dd8afe8f3b36341818bf28b27164c6e147899c5612923b5c03501411cbe4cb889684cb00d439742618f3a097413c876b04ca098413d8c55074213ec77289aa84cb1e7413c825d1926099462583a109f61dac3e387888ed71e7413c87e104c209ec62a825d074213fc65f876b01a232d43a083b119551dae12e876a8fc31e7413c825d1926099462583a109fe32443f080d1191e1d043f1c3b119151f863ce827904ba324c132876b18951f560fe844b02ae3dd23e8c26104f63152239c47307491f1e64883bb15791ef664783bd15791e763ce87bd04ee097c139825d19de371c1d0807909f63b946da825d0f870eec3a88b048f7b1e7413b827304ba29dc1d08dc11b8e13fc1de83b1160a1d046dd47b7865a3f0a3c4cee519111db67728db48ed700b4397475981021cc23a9c2fb19291d2e0e181fc8e9304cc3a3c2ad01411cc60a1872382660232388c2ef01491a8e33e85868c4f3c8c046460381da00620a7c14f0c06189a129c6a304a51c2e17b82fb18d51bd617b8c628d131c443448d568dab058424e4611835a06fc06e44998c22126207dc11901f51b0617b82fb196d1a9e146834505251a8e181894a8d331b046a5451993da1462346c7eb0fc61fa452287e08a332ddc693408b84ea022a207c5150a32) (q (ReplayFast.packedGroup 6 0xdbc30f858681cf16342a3844b0b12032c1eb8135027e0cc4378809906460a2c311814502ba3b2c073834908d6172423d84df0f8105762c685470896162406586f10c460514443828b07ae0244119804f146e161c336815d1f323b9427e82d5148505761198a3703b6052c37880eb0132021c14d81e51e12057415e841502e20bf4321429b84761c8c23d84b309ba1c8436282bd05361ca22c6c44b05261bc226fc3690b6d112e397844b0de202641ab8323026a29041bc858901cf021c1eb83830296058c07384df0f9e286c3e6444b86ae151c19186f10e5e1cd406d81ad0ec213841eb896903a23c0c29580b10e4611ec119828d073a112c33684ff04b60db425984dd0c2a226c2c688988e6b01a42a344b18962226a397c3310a8d057625180e702ba12ca395c08104b51a766ee869d1bb20fea259c4db09651c9e26f87ae8a8f151c199472390e2217c0b788908a8f051c3408a2d1dba07dc2a346dd8de2138436e44b391aa12c425987da853f19f43118f97145a0a7c14882968e2f3b0c08040d581aa0334046425381fa094a388c7b91075086e4d681d109b214ac0fc420b8436316c55d820b18790d160ed82c903a2299c1a246ff8c861db417e82bc8df3086410b87ee8de300fc417408381060f2a239c8d712a211ca370c4d903f1164e2c98c8e8b370df42cd83768927124c26446df8c1e3712360c6b71e9217ca354c6590c79083e079842082b7056c7c7420594020df2101c2c9040a083c10188de8d3321ac41c44b7870a12da102c2c911da08144bb46919262270a0f4c1490ad607a20e1c2c90385193630989311f1a0e8a325ca170c9912de25b87308bff0e1c7168019011a03d419045f182c2296a2e2ca3b0be116de43f88a7148a21b22adc2d70d51155e32588c3116a12b43eb407380e63e0225ecd191a3a348c6868d21097a316a239cc631992080c68f403f807e1622234c2970c71043e019810e875f09ac1418b7086cb13e428085c486bf013440f43458a5627fa12ac04d0bfd049e2a7825481a7153c080403f824e1a0401f835f075e161c2b780d301a20e1c026825d06890d7e093868104ba0d7c03c8edd08d2161a1afc277024e00fc340825d1dba161c2b689f31da100fe0938681009a097401f80d101a6188c76e85870ade28bc1a2c4050e0219941a283b50d310d162db88ff004100fe450803f06890d3e28e8394868b049c340825d0b0e15b4451427196c209c46294281800211cc046403f84fa09dc0938681145a00fc12e80cd01aa3aac766855684fb013448a89e7050625ba109cd3315c60eec695412786ca049c2028ef1009a19941d780cb01a600fc12e82130b46047447a817d001a0dd4370886514621a42109c04d0cca0974199834f04261fea093c6231f2e0ebc06580d306ca00fc026825d024e1b042d1811d068a0d9c13e8157077e00d4140427d80f200fc12e8fab04861a3c0f881ef052209f41af8414868b0d142ad82428d830ccc36080730ff51b065708d1b076a34922ffc6c11a8510160268834824f01e406580d31492049c12b800d09fe0e9a1d7c365007e09740d6876109c209dc45083af09fe152c3708735080a02d40fc8547844a1fea1d7c8a106ca0974451436b8102096412b815b0ae21c521b2c0d5019a034413b88a106ca0e141a2872286cb0344450827704ba3e5c3118377137617fa1b0c88306c2226a1afc36b06be222a100c20111ce0eec4f1412780f23eac0938710814b2f541818d36807f01a41198365007e013412e85890cca032c0698a3700f21da42c383af1dca00d427d80a50742090c0f282ef1ade03c400c43af809a1eb21b3cd3315c60ed46964281809a1c5c1408ab718c20ebc62f4365807e09da133c04d1372099c4b7427f86ca0d9c3e7426f809a151c137827f04da311a137c04d04dd09de026872b18ba2de41418d34807f07440348277007e097411c8233065a162477880cb069f25a436f86510cfa1b841bb82ef0df20d3a36fc1db05921d2c47f839c8d83013437846bb809a246213bc8a1007f097413b85710d76221c01f86e08d773c6413bc25d00d2074413b896707423eac27f83450d760cb422582328d773eac19f83a109fe259c0e880691f2e08dc78087d484ef0744034825d09c2104c13b86e08bff09542adc29106ed09e613c86c105f230aa117c13d045d14de04088d285770cfc16a8503048509ce23d85e5089e1f0a117c13f045d098e040825880b714dc42d83af00b504a6019875480bf0e841f6404d84ba04a4139877b009a09cc02f8129110e1de2067c0c9019e00b47c8808f05750136139812904ba1dec13981290ef20974026812900be074413186230b1203342abc1330e620d14157427384e601a402f441f8c2e255a1e8c5570dbe271c65443bf855a029202fc05f04e704a4139427588a6107a02fc05f04ea1cd4094825d04c6285c27f82cf0ab509de12e823304720cb413b4275825217fc02f808f012a01340be85890c460e0c12e8275024e0f4213ac1270d75017e2ff8129009a0974370805f0ada0efc37f8257001e004c1ca85b704e90efe12e804d0bfe1b840948a2f1eea16dc1df41ad835a06fc06b46e18b0e19f41be46c9889613e477243a980020ea234ac4d903e919161c182ad02c917fe094872e8a4307340ca43d1877e0e8401a84fb0729) (ReplayFast.packedGroup 6 0x20de49a81948f530f6c3d4449f9ab62f7c2188d6281df03bc0ac849e906b0794123482395d2351c1da8d54903f207c5ed8d51104310bc69d481f9a7624fc6314813870a0b4a3f4c7e90a91204633f88aa8ec72c5459083ad16151d363a680b9074917a63b18a3709f217a2353c6a705fa0b945f54809843e318a3faced305491fbe27383fa8fd734f46a284291a7d1fa60758e408fc725c43f0c42b13211f7e18788f285cf0b9c37c8c588f6f1edc11947db84660cb43a547d78586148224fcea101de140424f4763946e1d8c4ca82a48fab06cc0d581928fa3076c16447cf936a318c6aa821f15d119367698e0e8c273e4c781434b870e0e8c326844d0c260e94280804b06951f361738bb68c77194431d459392b20cca17fc59305fe0bf44e74185830a05ec046434b811a0d2c39747cb9046208234ec1cb03363a5449345938b261a7465b8301176d06060c087468f8706240bf84a68f331e64485420b84161f06243879c8f7f253c43b8dd3076a3782356c3a50d591ee64b48dc4864f21cc193889e844308843fe47b5888e0c7c713420b846e1ed4713823704161fea3dacf970ec91ebe03e83b88f4701f400c45dd8bba1d923cdce2713991e6604d80930f2f38ac75247858dfa226226ac07d09a91e06452882e813b004404e46ad8d5a283c51a45d58f461e5c3c287810f3217543cd479d807e27c23c7c62d09691d0e4d984c881a7259c06982428d5b364c5268af487933dc435683c886c30d843a145058b76170c2824789855a027a229c45308351de62b8833c8d331a643f247738a7621423b4c1c30dc111d623a87bc8eb30634051431f946e0c7a3aac2d105ad1d461fa86888e6b00fc1f847299c3214be39487351a6d0c7e49c83a30c2614bc18f44cd820213342f241658026059426c474f85fe36223a2c79d18f91cd617c8c5c8e5f0b4416c47299c32345a38cc719113507c62ec81f08e4f35ec6bb83ad1b0107c674481f08d4f35c41758c008d3b0bfc3b9458d909620da1f1c3e30f0d13ce0b0808283e307c40d7446b88d613ca1b4c89b06d21f120d8c1b10b19061e0c3817d011910d63538baa85a303c416843fb8d3a0fec21b84348e232fdc64182eb1ad907c60f884d28e172f5c2138bdc8d8b0aa43a243ab8d8a0eaa29cc7950a711be617e86f88e03228419f82768df30bac68746f58cf61802378cc5b17a60bac68646dd8636113a24ec393134e0f3c21f849c8d8b1c2c5d582f917c51a9e1808c6a8d4b088c10a8cb2839b07344ea46738dea2f6a336c3d91d6a094a052c0a518b919962de81ae8897112c640464597b60c0c6ac425384a626da29cc53910090ad615a87ca8c3f178477e45c790c21ff22dbc1570e5516c65ed84371ab10f7e42283df1085015e02b87df0a7a1ed229cc53b0a72201a15ac7af056a1efa154cfa3008a3e8405a82a881c303847188fb68b1b06a40c9456d823a29aa22dc1cb08b5151e026870084ff09fc38842bb850e0aea295c08f0fc1098614e826085db145417641a387b6068a26fc04d0cc913760268fae8583013416044b3871214aa24cc3e31ddd00ae026802a8387076c0e14175807e05d224ac28312410d761ae867287572f4c62d83031a510ca6026882e847b08f440842b385661fea13cc2fd05fe2fe2110c8730652227a0b1c07d0102101a07ac8690ff9039e13c8f9c807f279407380f51da21624073811d01ea3e5c1908a371e0204fc01f822101a2058c7cc86fe82c7039c08e80f51f2e0c8451b8a431e0100fe3788221050e039c08e858901a203d401f85791f2e3c041908a37027e290c7cc87ad0c861db437c8162844f38b418e422187561d84073838709c203d41138f9712d23c04190821b146e13e428082210b8e275a1d5c0e701ea3e5c0a38f0086830a34353872a86571fec195889882970a343c7825a81eb1624073811d070e1bc41a0858907ae039c08e8227070e1bc41d580870132025c04880d10706052c07a81650ee20b64280850309fa39cc24c84a3092a0c3c766822504b60a2c1ab8727100512564818e9c87573e5c2c480e7023a089c1c386f1007e15e414683ab092a150427f84fb0a061d84781821b059e29ac1128011072a190c1bd89210b4d0d063c7838306820d2414543ab83a20a3424a8f0311520eaa24ac0cd01aa05a40408f91119d10d621584351bb5112e10c8d9e844f291c073c22701ce288a20ac36f04b5089e3fd82270cfa3b742c3884101ce19d2168c0f501190a6e44c85b11135089e11388870535089e14d86f1044e0e142c486a7019a1cc2113c2d1044e039c03982bc875702c412d42d181ce089c15e86750ace3aac09e84f90a023e9416a85c70d490af640387f50ff20684404429b81ce01cc3fd42278de21a042c38edd0ada089c04c88e506f20a2a113c6810b0e3b7431186f105260a341bc8577039a02c43ac86dc81cf279407341718756334a0b1c2bf0b4e190c24b876d004e1abc39f8a5281cf039c44a415d85a6048c16a40e78a8e039c0ae888703a20cc409a86f10122026433e84db0b1225a43118edd0b0e032c04681711b8a18f422884cb02c615dc14541718de2162433e8edd0b0e02bc0658623011a3e5c04c84db06de08cc51b82d1002a19140b886b10f5905c60e08227092a1e820aec0e703a2051c09a88a90de2074433e8293051a))) (q (ReplayFast.packedGroup 6 0x4cc13e804d019a01a401f81690996155c29c8d608253241c72240f9872e228413b84fb0a6d02a60e88a67014e18a42438481005204fc198832f0bfa1f3434a82250fca0d141c7407387320d6403987e706b200a40548f1701f212040e8804d04021eb43a68255128e0ea4094814884ab13fc1d08255080a0eec2a3439984720d6601480a91e2e03e42408323027e0cc419785fd06b213dc2b3880686b301341c782250ace210207cc35901f201cc3f3804d005202a478b835903a23dd41cc847f074a1eb21ccc61d006604bc10083be86b307441ac8629026a03e405487cd077e00d43e9438f8cda1ff21a2c1d101be029c014803f073213e427d8345142e08941c783ec838f205c40d87b31032071c2b284028b3722b4289897089ef08943f24359815200a478b8f750df211fc1d28806840b14e44b940f9847202a407c847f04660b2c76a880681f3074401f80f907de029a07cc0a9065a08cc0148489026a04fc3db8f7503fa13fc2ef8003074211dc07c86f914ce081423542cb80523c5a054c0a9090e052a054c1d101ae02cc27080a9029611fc1d282cb029238cc1ac87ac8597052c23f80db09ce13ac054813f007e00a40e880d7016602d42cd83a509ee08941658a1709f6140c2a785cb0c6e2052165c0bd059513de0e880d7016a02cc014803f03f2000c1ac84f685970afc165459b874a3ecc1c884f909f607e450b822511421a92054c1d101ae02d40d680db0152285c3a284ff0a06153c11c832d029611fc275866a8153052c11c81d101ae11fc19680a889ef22b413840a9815200fc4508829108a23f441f41cf81e6073a1a4c05100310c6e2f785fe84eb13dc16b416f8fee05bc4064271916e22c40d188b881d304bc07483b90cb60aba10dc9390f4e12220e7c7bd063609d2001c4f90005058e04083490f8e1cba082c2d10d9100a601481cf02c6074404c847b00d2041401f87ff0d66184474685c4839f073c4278162839f058c0348029021600fc10d86b31476073c259830d090a212429c8d548437058c0998485019a0744014821b00d200fc7c887310966168c424879a8437051c0b14215813206440c3859b0caa197431b4163820a086c043802902162154138402990a6051c014847b0e3e04f4241816301a20324034806300ba04740e88387055a041401f83d107aa17cc10a801905a20e3c320485380520e1c082827183a200fc23d84830df2299c15c827090a321743d6480786521eb2014c163005203440348105100e11ec24286b71c4e17ca427c32901a2041423d88138d6e0f52403c1470051200e32a8f4e80531214241880308f600fc40380730051201e401823880530e3c0144803827e051c0e8847b020a058c04388550ffe1dce53387558572111a388c855077d16ae01f85aa82c71c440b182928e23058c13b882e8d931d5427bc31b09190c7618c831d0a6227fa1bdc64114c1058e10d816306f604cc1c380d509ee11ec38f84b3007e01a408285aa86f7086c0348163026612cc01f847b020a07441bd81bf019a171615c85ab90ba0f521bdc21b00d2058c09984b3007e121427b873110ba1e6a165c64306f60b2c24b435386a616ac3b94163890a1d84034805d036a06cc27b81d1007e056c1ba828d02c602047c782d1065614e438844f7828e086a22bc1ad0ec20ae2138c3ef088d086e241814b807e0fbc06d410584e20414068803f0d9211542418457061a039a082c2711f4a13ec27c803f00d2018c02e86c908aa07443ff80dd0d66184405880b5059e086c082867508f6120c242843f061a1714344814b0d490f1624183ee8053389c014427183a21b2413884830df20f12138c457029102fe13880bf076a13da364c13f028e1ffc06d80350c52299c0e880a701be10fc09a86c903fe089434a898b1f251b263ff87fb028e0cb40e880db0c52299c05386c904651ffe24186f88d4b0d4c46086a48f9b00fc053884886b300fc1ac4029900621f43ff88070a7200a23bece0119660c0c61346f9807e0fba1d7c1471e0509c63be8271075e1df2353c65d0c711a966f88c1d060632a2154c0691f423aac15484b309fe098a0afc6a718ea1f34647415b82be056a126c24d0515062605181890e8d099e13389d08a230b945e844b1911e12c444a448f97aa1be462e448d902614420c0c0a300660602219cd4f1ac612346af44278866109c6af444b8bc2123a10ec21d0d4a112a10ecd5518c6087468f484d98c634bc17e8bda9097040c0de442d9ab610b46b1416382c60412106caa3180e087c5d84005841a00121e4c0eb0791073604c81cc84c306cc13047458a961d12139c64f04e50c5618a87a6868b26b41a2414f895e053a004c4290011135e01984d6908323e43d644698cf611a241ec879100520ee33d89bc81df03bc27e8ea084db01346978b7b04da339a218cb47174610c45cf47539e4606623a2c2a1142d0cde19689a080cb249c032811d09490c060f1893885e70cdc69741bd83b60b240de427984f220ec179875317610bce17a82f3178109e63a28279190e0c045d7474f8e9e282417a82f9191d1d3e504874f190120e670b80e685f70bec41c483b85ee0bc417c8c0a80a707b402942fb85f62f8c1798d3685f70bd417d8bd49073345c694830117a50f8e1f18896818303045c544a1808a12822d8c5b11aa5) (q (ReplayFast.packedGroup 6 0x9c06b847f01b604cc0148f49027a1b04713803f0052074418e8eb50209035e01f80b30102009c01481d10912047c0878123027a037418680d70b55048e04080da821f00a42a68f491d3903de7d083d50be6088c104817119a1035e01786b7059e11b45ed8d5509f235444748ec71041029e29c8d9e810300fc48f8027016600a40e8803f01020e1c08e80a700ba018c09e80cd0e6203dc23f84e702d213cc22f832b01ad041629c885d12e609c207bc0a7019a020408e8387004e00a4244821b02d2048a053c0810166009c0e889a11c660c7c01f885103a2268408e8387005222a405a84d6810300a404080cd027a04cc01f80b3004e074437c847f09ce029c1c486c502d203ac22f8e2701af14e46d38d9b17ee1f646d240a7814e0204013805d016607d433a40a78df2139c23f802700520204066813307ae02cc01f80a7071205a471385390f62202c40784ad1b4d035605987fa810300a405980270df211fc06a8f170036024404b808110dd035623f8027016600a40e884e1029238cc04040a782de1fca040c76f1c4e1ab2039c32510e5009e01481d1028e009c240807301b618a45338f170ea901ce01384870df1016e040851b0a9e0d3202bc3a5074600342c24027828e02cc00d802903a200fc02b86b1004e18a40538a6700e60a2c26180eb01ae1224186805b0996155c42e8d5280e702cc02b8147004e074453380a70c521ac401f813f0052243c2e480031022008418680d51045009e02b86b1004e1be409f81470052000c47886fe804f01cc09a813f010e015c35880b30036025c42a8383019600fc0a3825d00520744487828706661724001861b07de11fc47885130f5a03541528e0f03de29940b086430eda009c10c82170ec62cb43ec8b2880e700fc02b86b1016604fc0a3802903a222a40a5847f08ae03543d6405b882e126a02bc057026a016c0e8813f010e00a478b88550706051c03980d788fe1d52039c05700b604d41c180291e2e12cc01f80b3027e0c340398d55184e38046ea84390b8d03562e382b501fe1db202bc1d1028e052c06b80db09d600fc16180b1035a04d402d84b3016604fc00d802905260a341a387690c6e089401f80d511d2015c37987ca81ab148c19f837880e702cc0ad405b836607440da805b05a202cc00d8073028e0744053803f07de051c0e888a91e1204d423f874d073e17ba039c05b028e02cc00d876114ce024404b81b5036604d40a381d1007e0fbc23f84eb020a0d2c18783110635016e0d980d500e6051c07b847f00523c5c09f874d00b503de01f80b303660354039847f00523c5c09f814703a2299c27584e701ee0fec474852281ef06d40d981ce80e7051c03940d583660eba059c069134a01a411c80d5037e07440d980b308fe0ae403480f701b603e60148f17088d02ce03480d5016a02cc07b803f061a00a4196813f01f2399411981fd0006155207cc06901aa02d405987b7005206fc3d0864f0cae1f6a07bc0d5016a02cc05881bf0036032c37c84eb00d20a4c14683470fb5035600d80691e06025c048802903a203541988237113a1f4408740d580d2006c0148f031db63c5c04381ff03a208e4119813f065a215406a847f09d63b5407b8f0905a2016c2e4861b04ba009c14386fe81ef3b54034802903a200fc00a81ed03ca041402d85c90dba172c2f2843d02021834307816481ab01a4039c6f91db5009e15f876d0b4e190c24b80270d5e1cfc176401b807e01cc03480f9016a0354424848103a206fc0d982b901ee121c00d81470052048477e84f91d8e0f52090c7a70cea1a3207cc01b03a2037404380d501ee01cc09e8133028e01a4031805d096e071c42a82ad1f1e048415480f8838f006c0e882cb01b903de06a8073038e12040e881bf03660ae406480b5009a006c031802901ee0f520e3c0730036074406e80d505960134240881281ab20bc039806901aa032437b815b807e14e206ac0d5003607540438073027a04cc03181d10e22035400d82cb03a903560398069003604cc0a38029091204a406a8344825301a403181d1025202d47c98a371f421a6c18e412980d23e8c02e8169025207ec2b385010a62056c23b41298052048e51b812881ab00fc0398069028e19d4014821b009a006c06a89df139a20f41f2880481ab00fc0398069028e19d402680290912006c09e806301aa02d406481c701ee0f54167846d09f20f640148f930246172a07bc397114213ec50b40d580e61cc4099803f00d2051c00d81d101ba0ab4014821b009a04f47c780f707563e9c10280d482b700a40e88169041d035602682210ffa1e54692401b80e6033409e8133028e01a401481d10036120424380d501f23e8c0b4832910623d2412a40f98cea1f9206ac07300360344099827d01aa03e40ad82a9062a0dd413740f9805201cc03180d1026609f406a80f90036051c33a8133009a121c24080cd027a01a401481d102d21ff412ac4cb0aae166a00dc82f00e600a406680d104aa3d2423f84e7027a04cc034806300ba074401f804d04fa03540b484f308be006c29c82710fc2358212ac073028e01a412a83591f460d121acc073007e01a412a8353005212240998147068a035406680690052056c0b482a90996155c094802f1ac10d1601f83530052086c19486991a490956014807301a2) (ReplayFast.packedGroup 6 0xdc40b784c90c2e2344075855b02e313f41c8844682df055c0b6ca29088d057600d8169090a12040ab8385039606e40ae8195145225743a383a5005a111a0aec16902ba0dc4243801b0b2a12141c284c90c2e234403f85490bf212d4073415d837212142438157070a072c00d819703260f240c4815d11a200b426485a90c1e3cdc15085f882d31214240848702ae072c00d836d13aa3ae40cb80d501363ad471584a507922344264860f0d86018c12f85fd0b51059624086b706520f520b0c681070a1b7c31585b90b7a17d438b415d92ba1f0c0514139803604e4097878882b7110c750401d8a2a013400e802a8297176437a412d8cfa1602052c0a50ca610d2094c101096a3d140ce410f80e21b9c7988f2881ef182c12440df81ee078428e845501bd0416744857681f318fc0c28e1b0d4d03de1b9829306e625ac78b40ed82061c1a072c64f11c501ce03987fc81bf026c1cb40918b7a16e416d401381be1314009867f12d218da02dca370415004e0768efb09da016c35880f9021e19fc23f812d070e04741578013069604a2009c11d070e3bec06f803f002613b433f84c501ca051c0488859078e0412076c05b1df61ac400984ed01da0cdc09640ed9df6004c27684c500ce01844d480ed01ed04b607c847f1df60f5c391405b9df603e400984ed0cfe13141b98669032e3cd402d828a82531c4c41741238022005446d89a8821f19fc262860f0d3d041641b819a81f3037c33f8edc81d3090c07440f789da00b4068874881db004c262859681d314dc0ca40df9df6006c1f940938fd6109c21640139df6004c06f809302ee00cc243813f06e613b433f84c50cd2200c31f863d1e6a1164001844f0c1e249c113813d01d2136420540e9846a218c3fd40df83c2004e09f8487002502fe1a886368027004c0bc818b1df613b4084813d08fe040c06f8ed5010202fc41740df841608d443185390dee1f9a009c67f098a18f4401860b003604bc009818104de20ba04bc0231f7a025a06eca250e8a040206cc5fd1ed5020e4cf8f310a2d01ee03d80830329033e137816d0f75033609681b08197076c1648664819319cc68f40b58e6a0fba044c8a10e02022416940b3851a092c37140b19a3224fc62d405f80be1a22054c6510d5101ae00d806a814f16bc51589c48133040418884a8812f008c0ec408f9c56023a04ac1090206006479187ae802704bc08481030396023c009807d08b603a2047c25904ae3b4c252408191d613643d183b880d3004400a806a80c7010405d405d89b209ea017c57f072900a620484790ebd008627388ac8037017409e805d00d2008400d81030052018c101802f0132259c1c6832904ce1f92034c06900420b240ed823700c704fc02ec01b004206d402e8f43010e00a478b885480bb0084014805d00c6021c7a4885480c7008402e814700d2018c108827d0fc9018e00d8021036a14840318b2b090e008401f83ef0c21018e02e801b06e6051c0348021070a19541c386630422180415e405d8042006c014802f010e025402e8021037606fc10a801a80bb3c7c42a402f835a008600d8021019e008409e802100523d24010805d03a2006c0318857012e0204034802901ba1acc05a8521005e023c5958635123a1e3424084870dc2192c4508120811f00bc04b81d101ba00840348081016a00fc42483aa805f006c04b81d101ba02d4058802100ba018c42b802906e600bc3c6808e805f008403180690102025c0e880dd14761acc00d81cd014e00bc1ea40a7816a1adc348846d02ba17b2017c02f0be6158c17c83d0812f006c01080cd0b49023e0e68efe8103051c010c08f003600a40e88021012e042408180c901b10086047801b005207440108109020604b405980d88043032c047802903a200842fe80030f91008601080a7011e00a478b878b05fe0ba2010c1d10036029c06581350132023c014803f02fa061c29582b9004202a423f84ff00060c341d083ed0efa02041a940cb811e03e4053c0db011f029c065801b0052074406f80a70036023c04a886f020a03b405380cb0036023c04a8029026a17f40a284a5030e0ac42e48153126603dc79a834914a1041605380cb003600a40e880df020a029c00d808f012a21ba082c01b014e00a478b80cb026a061c37f40ed81da029c065801b026a061c158801b019604d42528099027e00a478b8329115a221410940f78036054c04a808f069208ca076c0a70036032c04780950052074443780df8ad6135a06ac9050e85029e05380d481af194432c863881ab006c01f87610fad00f601e8842819315ac059cf9309ad029e00d81030212184a04bc01b03a207a2048c3190c3e3c02040c0b50f6d009e28a87370dd1006e0138081003606ec0878629027a23dc308401b8036121c0408027016600fc186821d0ff5006e04080270166006c01481d1012202d44fc839301be01bc19585f2812302cc0408027003600a40e880d71e2e035404880a70266032404b847f0d6e041407b4097814e04cc013808101aa00a424481290ce9024604b809103a238ac07680c91f1e11cc168831d1f4103b604b80911c5607444378a6708e6130c34a80ed0639041618e82d10985029e01480d71e2e02040e880a708fe1dca053c02901ae3c5c01f80b30102009c186803f0f6a029a06bc0b30102)))) (q (q (ReplayFast.packedGroup 6 0xfc1948181022e08c411c804500aa0b8c13c80830c0501561ab889b111e00c444c8181047200fc3c3885f015601541948f9702e2162444a83d70d2603141ae86fd010e1e4c441408382de04ac09b84d5051100c63e0802b803605a2013c1bb0a961e3a00fc02d0376006c0a18448803b06ec3a340098d3a1562002cc0717623024004820d005630140028b3f004e00745ff4005805630145d880091546007c1068c090a2a00145fd80310a161abc39f8ee51f3213ec00586211c6e39cc5ff4031976200145fd801b00623022015cc09005600241068bb1181200745ff85430106125459f4083800a23ec5fd403184ba09ac1328bc8803b0024551800517f624ac1da8bfc801300145fd8fa50a3a002c0188bb11812269c602863f0c42002459f82830526211a004cc09000a2fec7d2851d001600745fe85270062269c6028f49087e300c0048bff09f639ca015c57d17a900760028bfb1f4a3d2427c88bc800b301c002808315460eb45fe85330e8100165e18c0917aa301c2be8bb1005600743558bff0e721ad400280eb1791020e1dd8c068047008c28a808280af015c11280db15d20ec451b8ae681b70ef440440578fa6036c1de83b51a8e1a241a984850902015a06dc0db039e2ba455b83e90fda0a0c57640db81b61dda0e7cb7b077a2a320e6c1470fa5071e6ac84e7086506fe39a83f88377006c0df81bb1c66071c0e789cd12de073409e82f7126d073e0a381cd8402071e00d81bf8712199c32a858702d106ee49b81bb147a27ac181896e8377272c175896e804b06cc0ac8024836f18ac31781c2836b114406c41a984821de407a407f80fe0f320b5c4c709821c220b2c16509ad009e28a8026812b06fc04a405d8cc6017208cc1a902d503b608c80ec835b1214139419d870e07c20c6c35705cd05ae0dc847482670dbc53440e38b12136c05a40d183961d4a061c9690cfa18dc2dd82da816307741638cc4811710c4045800b08562e82045c429086e2d12042c429155101c643a8071178210ac65d4071885210dc5dc406b9ab2318c17c8d1e808f072c4d44041912e19c444d403b9c4e02c2017c293082a0a32005c00b185600bc4e7400b801600ec558400b80822d34016800b005e147c0c640418376010461b8bc1050630d40178c17127e0eb41fd84011841010600582c2805f002c01d8ab100822d3401780d10e1e3c5a017cc2b186a00ec55880311e920ec4610804708f600ba020c01b00d630ac0388c23186a2f04287804101162f8a038c03b156200c461b81b7186a2f040ce8c3500d630ac2bd803b15622f0414180310dd20ec424a86ab0d5e308427a85450e0a1cfc0238bcf09e2021400c80e300e23b1c27c8fb91f761194617841109561032038c425087e030c617406b80762ac400583c51e91009e03886e9004e1982020c03b15622f0461a81ff040e12845e340278a860a0c04b84af004d00ee5f18c35186e15f40d68bc080172f0401d8c1700d6308c0058041156101ae0058ab117c6085c026840f003e0764357873f186e15e47284041986a0ed44958c208077002c55883bb1869002e0208bc1186a002c0228bc7040e011c61085270076143c2bc8c3700d62d34011849505061b2c2a28543052a0732035c041001600fc4ae4041807e2f0461a800b008a2f1c10380410af2258c61b81470e6201ac5a684950a82163c1a0406b8d9e05f413c400b8b12071c61081b5006201ac0ff8bc10af230dc099896900162d3414684950a82150c61185f1010a1272005c133038e30840da8c371e2e05ac2a28543179e308c2928287097e002a0b5c1c7184206d478b803100d625a45f18c3703fe30d42938bc10a1e15e426e873d0d1614fc2f3817111f610fc6188e5f0daa05ac44a4133838e30840da8c37006201ac0ff803f178215e44b181430266073c24a87471699073e4b48c37006215042a28543179e308c042836b093907365e789931845071e01f81c7169a00b44c38147146e08c20e3c1bb0af230dc5e084950a8a150c5e780eb184506ee61a819d178106de4d38c30836b305c1d68c34835b0ed40db83bb1842150c60b892b1845067610c8be2831b006c61a83f708fe1adc61083ad1e72305a0c0c01b056505c634189c0819f066c06741399dca1eb207bc18d0c7d010e2b980f6806705940198043046e212c09c416f82ca010a0b4c7830f0d05960b28e33010e08fc1c0813f13960b7c4e641658c460b240ed8389003608bc15b416183d617720aec24304c6064a06ec8bb1166223444086d911610356150828c812b01f406e408182ae0e142438481090a0574081810907723b4c040818f01aa0f2475a88d1099219ec79b8161012a01243d382748103121c00d815d0206055c1c283b9021216541f88ed3025e12040e58165030205a43d380810f0105a62ca872282cb121c00d815d0206055c1c283b902120fc476984850a9a04bc09e81cb06da3a54253804b088d05760ae8487016905760b484850902121c0e5801b02ba3ad40b7816501a905be75a8123083a185c20f80eb1df105960b4815d02de06e424084851d6a24142438157070a072c2498355082617e47528f4902c905be240848502ae0e140e58731050205c43de415d890e05a42428157070a072c0ae82ef0e62168c140811902de065c0c988fb088d05be1c281570502) (q (ReplayFast.packedGroup 6 0x42c2a6418780020e920bac49f02ea2f74214800a830b0f743d440858c32002c0428aaa830301c4045826905062f34682842b1a0505d624f842b086e357a012c1bb004905ce0dd862482e306ec26a4129837604a204cc1bb0131058e0dd816282d306ec0c4415183761b820a7c1bb030905360dd8452829706ec1584119837604620a2c1bb0ed1050e0dd84cc828306ec397413783760b42093c1bb030d04860dd81ac822b06ec1dc411383761cc2088c1bb073904060dd84d881e706ec2a8400183760002075c1bb0951039e0dd84a681c706ec0a240e183760aba067c1bb08cd02de0dd845e816706ec15640ad8376113a053c1bb0899027e0dd8448813b06ec203408d8376144a043c1bb01e5020e0dd82dc80df06ec1484069837606ba02fc1bb0201015e0dd808c808306ec26a825a801b003437a883b0662121c242801b027e010470b801b0b02006c02b853b0f2201641fc8ae880af0fe46aa40419c2e16043fe83f90b62355402b88fb039900362fe81bb0b7a19ec240800d008204040d7878f0c1e134c3a6812714e208c40184041890e16f42dc8e89001a120402084ff0462006c70b83f700be0482020c01b090e385c1fb85bd0b723a240068481052e152c02083ed02410106118800d8376120424385b90b7a16fc33d800500363b5400686590a5a3a241fb81f70e963ecc0308446801b06ec00d80050cf616f42dc800d090e1e3c1fb8e171c2900c626f87e4801b06ec16a8e1d0c1e00540808e890e950016037803100360cbc243800507ee385c11c813d01910016020806f0062006c3d38005065e176437a85bd1da2167c2408ed5033a121c242867b00d2032c0fc800d07ee0e5c2e640698036070c0db860f024e24ec49980cf0022005c0348797013901be002832f053d00160418ed100de24ec0208361065e0ca40024083808201bc1b0832f0bb21dfc018852e80df0104040827f0f4e0cbc19484811daa0d9c09e8005800a345c17b8c5c808301bc768859f003601042fd86b1090e0474197801b0686111419481bf0b9901061bb837505b2249c31a804080df0cbc0a5837d01020dda020c1cb024500c600d858109ca1f72015c04d105e029c018889b008200ac0738871010606844414031808200ac00983730d862254441837f137601bc44b832302ea19e43c38591039200c432f85610ca219642ba857301ae02a416684690b5a128c4498899015a044c741868702a22244390872d0736069438d811113d21242018c02b006226ec0208013112a05d42c8889701ce21c404f8087014f03ac44c409f801e005c05540878082004c44a802b006205d43c381c906e6021c0f282930516026c14e8e2b0189021e2e980410026225433c802b0d86220c1bf83730a1a0aac4a180b90aca224c30387330e42138c78e84a3076d020e1b682450515010600d87c50082186c053404181061f1403780310056226c02080e706d21e1c0e288710662045444c81a11106091404f8617051a224c043814e810700ac04186830166091439d40b3810619f41bc80b304760a2a059c0830cfa1a0c2c483d701c5027e01580a70c36091404f85c909060fd4037802b0d62051c2f48446813f029c08a802b0c36091404f80b3016e0fcc30d802b052a0134070848b095e37fc26884ce816f029c037861b1c2e04fc24180b681c334040708df4816715cc2a48e730165045630d829a816f185444780ff0015027e037802b048a00c43b382a7036602e405b81e303ce08b41aa828d1496027c2468e1d006a04543428483074e04ae30a87be822b06ec2fc40a78056226c0e988831136029c0738870814f0c140758785014d02f60e280da814f036c163814d06b604dc7ad812b022a050436d86ef017a00c40ff802b052a22644488f9f02861b4c33b80a6828715942b482c10d72077a05ec02b0c0e226444989bb017a225c24c83c3033e0fcc0d3889482830b1c7ad835b029a00ac19c8f5f067608ec32383091132224c44881db054e0a943f481b308f6176c4478173112904de163802b052a013436886cd0dde1b5c19c8f5f06760384324801b0f0e1264056889707a615c41eb858a82570c2c44c40eb80de0cc401840e780620cb4037c03100de00ac4fb80ae81c7220c3e288950282226a062c1bb0396189a057c1710f3901be037813d047200c2037c01b07e602bc015847f0e9a006c0378487090618542e4889107c627ea057c06f113600c401580c501b6225c44784b1112a3a0c057872506021d5c438871d0902226206dc01b0f0d031600d80c480df006c0378483018b225c3c3889508f602be1f5889080df00c411c801b065200c4015889707e60f6c057806f03660cd44d78054815f019c055865f103a0dec70e80e680df06ec0158f49112e01bc00d83db07e6050c16885f30e4e0b844a940ab906a0cf2053c47f1129015607389a306f500c601880550107020c01580b51cc501563fd80ab0106029c02a40ab81560152053c03f112a02bc01f88950f0e072433e889b111e14f405340af8f0e072423d88910a7a1bb2055c5e70655020e50f802a80ab226400d855313ee00aa018c01b0aa500ae015803101c6120c44a4031830200c405786a3007e1e1c0188899111e226c0c08083112a07244e287250eae1c74438832d00a9020e0188171030101560dd80310b92) (ReplayFast.packedGroup 6 0x1a8a02ac13d047100d6026800700c6015401a807b0176040c084877903ca02fc068407b80aa02bc01a40558396018c026800706e6045c31d80ab02a63cba01ac095012e018c02680070036004c0e08035054e383c0f281b908b60fdc70b8054806b001c0268063012a18fc0e58e93128602fc0748503006a01ec23d842304622224043407b801e108201ac01b000e013403180950c7e01ec74980bf0176072c07484fb04a205f404b82bb1d76070406986e5006a27f41fd80a4806b00d43cb80190d2e03ea05fc179020604247698114812b072c03181571e6e0dc41278095032e1b9478e40bb8396065420c81b3033a3ac205bc0670039029638683270979025e03180071d76207204ac60f0ab901ee33d80be80c701ec7a0807b00c6013400d80131c2e1d3a042c02b1a9a34bc69d8d5716f60a14087407b80c6006c042406380c6004c05a40638c66063c026801b0026398c41c404d8036004c03d8373009a018c70b8329027e14d2031c01b012e013603d837106e6013409f80070d460ca40e08571098e1e7c450883104a6018c3ef8f49046501ee09f807a80c7018c456404d827e006c057809506e60dc40c880a500ea01343b880b701761c3478b83fa81771dac23140b7812a0dc40268771014a06441b980af027e006c00980b713fa0fd43b8817507ce14d205bc0750ed5013609f8253012a0dcc057813f0036004c02683df1391029604a8135024d025631f8095026a052a04ac13f014a18fc09f846b02d6001c19680b712d602bc0a3809504c208ca04ac095027e001c00d80df04660a74375875b0b66163400582fd1b6d02de09f800700360a2c79b88db065a0b4c23540af8cfa1ee44af8586812b0cc4003408b8b023a6c3bd407d858a0512003c007027e001c03e801b0116035c072809500be1824307892705c5025609687288117022c03e882e8117001c0c78ebb02f2060c1b8806500fa228428c808b0cf6025408a408b9c4e04742d181250172116a044c0af0d75001e00380890cfa013400d80131c2e022a057cf011c4d029e14e80f281170fdc29a4089815e029c0448007011601f400d80130396047420985871c2e1d42057c0a71142001a053c01b000e022c0c8808906e2029c0268253061e0eaa053c35714e2070431b85870c1a167415387750ff2201440082990fe102260538007011601f40e08191009a094c450854b0111029e0458371000e01340758252800f01f4194825301160dc403e87710d7e001c053807d090a20c2003c3d902ea064400340a780fa1f941d5833304a60c3c53840919342047401681688117072c06b808b01221f54707807d0326058c235409180fa006c46d80910c7204b405240918c12183c16c846a811701f400d877b014901f61b987b9003601f40458091056e04240818ed306e6035c07c811b048d025e00983f8812301f41b987b90036004c70b8d2f1ab204fc17a8d1e8117006c1b9863f010b1ee4748407d86e601ee01580a480ef1f8c385897080e309b4179882c80cb062c07b406382d60f6202dc6810121012e03a80770225002649d859f0ab200241b880810b91001e000801b0b2a10941c88393000e06247d984fd0022012c1b882d90002006c0df85548097072c3ea8ed903960504235404987ae162c70b403d8212040c4828f3700ca01f40474029801e10940e5818907223ecc51484fb09fa055c1318421030220ba007c1cb0036040c0914007884a000426481cb02ce006c0c483930722001c7d98f491452048c007850709f613f40ab8421079e098c038808b010a060401e8e031bee087c04b4001803600a41f980c10052139c05b805b0396006c1f9848308fe13ac02584870026018c0ca8157014e0c8c0a385c900020cdc06e80af02e90006009805b0052139c03181cb032a055c00d80a70906121c2e4804908fe13ac05b804b000201ec3f7839109fa0504521407b8906029c0a3805b0052139c0e580b700f6006c07a801b0396120c23f802909d602dc02583d7090e004c05d80ef00b21ff2077c5c90f4a1eac37d81c68177172430a8aee80c700a405b805b0396006c241847f09d6012c24380131e2e17243f7888e809300a427380b700b6072c00d848308fe13ac0258001090e004c0d981b91452065405980ef07c202ec0318015009217243f785c90a3e08cc0d4813881df00a400d83f3005203062758edc809705341f98571009502de01484e70002121c24180130396056451480a7028e172409540a78906004c24385c900b6024e01583aa8053024c2418f490002121c00980288127000424181cb012612ec0ac816c812711fc2418093083a106c00880150a020e4c4fa40938002120c03fc447000e0eca025c47d13b61072014c5c90c2a158a000c47f0026072c00084bb09d2061c1d180a702ae173a000c0290906024c025847f039600040ac80b700b6121c00983a306ca01fa049c47f074901fe1fd8483111d016e23f84870906004c0e5801b027a04fc08485c900b605ec0bb815702aa05e40ac80ef1daa082c1f984ef0c9e185438c8f110182175202dc47f0396061c09e818900b6139c223405b8036120c23f811500fe004c243818900b63c842e4802b0c2a024c0c28d5880b7006c09f813d07e6016c077c189027a00ac3d6407f82b603bc281807e833b019c03080c48313))) (q (q (ReplayFast.packedGroup 6 0x64003801b00f200347a282430c1e055c1b881970c5e236c70e85a301221d14188805e801b001c2cf80190cf616f40028081020a03aa001c0230032001c4828003001a090c27f84fb0a9601a47a2400d80120104001800d00de19f40118009039600cc003862d02fa00e42b8856f028a0a5c2c987651c4e1bc2006c003004600240e580330032001c02086310c5a05f4006800f0de10036191882f001a0222007c01f026a0092001c0090082008c003800f08c2008c0c880070b32000c00481cb0032006c03b8119003a0522007c02302fa06440038599000600240e580330032007c02e83330b9625fc28e8077001e26fa001c0230012072c0198019000e000c00f8333023a0104318862d02fa00941898028804b01f42c9401f8bee016c0064003801200cc00180730de1000e00180230012072c0198f011c8a2684327865f004a007a001c019120a008c00481cb0066001c07680030de201cc0028f0113423b042f08f450cbe00b477e82430c99000e00385fd0032241444280230012072c01980070666047401381b300060174014ca710ff9000e0d980030b2605441518039091d009e0938040804700240e58019000e00d401184a500ae054c0138933006200e420988a11062001c00480350396008c02b8153094a24cc00c8031065218d40ac8509005201da018c0190089009e0038009006a072c01184a50066006400d864f0cbe16642c38581028201040038635001200d40e58023094a006401888a101d2009c7a24031803220ba011c1b30faa18d40ca4009839600cc00c80070206042409780090c6a18bc315817b029e3eb413b8ed3028a29c43f34009803200cc09781090206072c003801b0026059c0188009120a00f402380a91ad206640ac815500463ddc34784ff01963d12011c2770c36022c01d88331a6a31745bc802319c1011e48280330032001c318862d007205e403e832908261fd419088a10fca209441580b1104d00f60848007006200244828019006604bc08181cb0c9e195c79a817900ae3b4c0a280e114e222843f24031825e05dc0c581090206072c0198019000e02cc0b28f1d1da604040188f3701023d1401e40319f5629c4018401d805a007201dcc651a620b9468940398c6218b402f4035836218d420c40338076197c01a8007006600e40be862d0c62072c00d8047028e08cc09a82c4808f0cb42c1823300c204c4073403b807200d40038019006618c4056862d00be011c00d80130d4600ec024847b08e211bc1fa807e8093072c05b403b8396001c31880ad0c5a017c02380b3065a0cc400c801b0bca14c401d8232808f0cc41968131023e17942988232806700cc01c403b80ce028201ac039006a05dc01d8047013a08e2023c1770206072c03a8083047100ee09f80358076072c0cb8153000e055c4998f350036004c023806f1c2e00d2023c1cb0076065c0a9800702ae24cc00c801302ba137c50280b502bd00e601d81cb0032001c02480bb03360cc41b880391e8a012c07488a0807300ec02480bb028e072c0ca81b3000e066c316863106620cb420c80190036004c2dd847b08aa00e4023804d0a36050c0298120809b11542dd85c306523b0c1fb85cc809700ec02480bb028e001c0258fb30071012e01d80490032072c0038a15032a054c2848329069e01dc4184049827e015201ec1cb02e2023a01dc1cb000e006c009861b02ce131c31a862f0c5600ec13b804b02063b8c0bd804d007a017c0248f970472033c04181730b42021201ec4c70032001c32f8051000a3c047a2859f007a24ea028c0190652001c31a84c70396006c0098e1f120a08e406781bf0e8a2814038404d809605ec0848007020600ec31a862f0c56072c19680cd0276015c76981110465012e01d80070c6a00640e581b10faa3de40ce83371c3a01161948041891e06342888baa8077131c003801b0032236c0bf87590c5618bc31a81cb002600cc19683311e8a3874482815d0076019c098801c8077137c119811113760f7c01ac3f502bd00ce019802d047100ce00d80190142012c11c401980560dcc14983730516026c0198007003200d42638f44806b0dcc12685030066001c7a281cb06e600d40cb81531d7238ac1db80c51e6a00cc06f825d000e1094499803b008a01443d6403b94e215b40208593007501060ce823280330dcc0e580351d72026c71580070082131c2e185bb020e14141db81970032129439581f3143101061b981cb006a3ae404d8e2b009a07fc03185b70082065c482816b006a037c12e801b00261e741fc8e17103d018e1b981cb006a3ae47158063018a0a744bd406383ca0184119404d800e00cc001801b06e6072c01a8eb9013638ac009804d1376018c00a80b9029602a438a810d06661e62031c1cb014e29c411e83f5109901362db81cb000e00cc001815114e21fea01ac01b020607840de816f14e208cc3fd4033800e17f400385b90cf616f416d891f000e16e433d801b0b7a0b6c1b980131c2e347c69782f118c5001e0158007006a01341b987b901be006c009861b02ce18fc019828f07fe385c1fc8084806700cc17d4035806a006c0318065031e01ec3dc87dc80f7018c032818f009a1ca2032c04d0125018e031804d003600d40e086a30fba0eaa031c0650036018c00983f51c2e1a2441740638382) (ReplayFast.packedGroup 5 0xd8c008400b884a002a001ca59000500362c4813d09060034015888f0042139c0068483027a11fc447802b002626fc03b40138d06139c276800d090604f423f888f005600fc76e89db011a01da008c60500d900160028487000702d4001400f87821a84063400b8c36002a003c32d000d00362418f48801338cc00440058036121c2ca4003805600140018bdb18c60bdc68f884d0c8a2f6c2128019121e266a002cc63027e347c00a8d3b006e0032001c00317b6008c01b8c63000a347c006c2f9069e3562002c013000703f4631864518c6003407e80030882001428e8d571a761f3c00f802505d60c1c4268b7b001e3442002c0030882005a001c00d003a00446ac845908aa109463180050bfa1f3c00140118b5a14d463182f90021007600e8c630c8a007409f806a804b0a0c49f401d803a00945ed80151dc634ea012cc63003a03f4002401d803a354409f8bdb085e10ac69d8d530a3a243c0da818d1a5d007600687cf003a2f6c7718023827e007e00a8d3a803b03f400c8d3b002a17f400140198a3a005e07e8c630ce60bac68f80d91a21000e69d8c6317b621341758d11000614a449f825d0d12245c1af400d827a003200ac0c9027a0e2c3e94013827e2f6a008c13f1a3d00360a380c8801717242da800a80131ac4049400789f213fc0b040059a3e0bdc5ed40038036003400380030c5a18c42cf893506de006416c8009026e00440898015002e0014146802f0aee13fc27d80390252178c00989f48023167c1b782d9002e1c0c18b828d009e00e2004c62d0c62167c49a800d000e000c1b7801905b203c400b86350abe1dc449d80050356004422583cb001200ac02180770a0a29c44d7880a8023000c1b7893b0c5a18c42cf8935000e00642d481ab05b2004404f800d000e000c1b7859f05b2005c3168631126a006400e8039062e08c200ec577051900662cf82d9002e0264071828d01aa15da009c483037d002618b82c48007001c001800906e9003e00d8006801b006c4d1836f000e0026380882e800b167c00282d900220d3a002c59f000a00441b7851d0006002422e8f1e800b0dbc2cf82d7000a167c28e800988aa172a003c003000e0dbc05140078b3e1b1c001c1cb0006131c08585d70006001c22a847b098e170c06180090036004c006874d07ee0f52006c0030216072c00c8007001a3eac01a80e0801b000c26380070b86030c00d801307f2000c26380070b86030c00485bf0066006400d8013001a385c1f6400d86a60f7c6aa4009800e000c2e184c70066006400d80c30b01000e00c832900460064003801b0006002479b88db1265002601180090396)) (q (ReplayFast.packedGroup 3 0x12e40064001802622440018487113200143fd853d01b6016400087c5017a00ac24180070cfe3c341eb800e800f223c00988911132174400287fb0a7a001c441800300021f1444d86150cde17ac008400781b600143fd8059000600043e2802b0012120c243888f113203fc29e85b3000e1704449875d0d7a08ac11481d703b620bc099889b001604f409f8862801b001c4494009800a000c243832a800f000c00087c5000a004c4488483090e223c44c832b0b6603fc25683fd08750016009800301b600ac00286831dba0f743918007065a0e8c00680090f59001644b802b000a226400981a31121004e23f80028023) (ReplayFast.packedGroup 0 0x3090e000400180050ff6226429e8483000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23609 : (runProg 6 (evenMask 217) (s23609,get4 s23609 0) p23609).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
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
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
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
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h76 h82 h88 h90 h96 h100 h102 h103 h108 h116 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4517 u32 32) u38 38) u96 96) u102 102)
  have u81 := (R (R (R (R Z4518 u32 32) u38 38) u96 96) u102 102)
  have u33 := (R (R (R (R Z4519 u32 32) u38 38) u96 96) u102 102)
  have u97 := (R (R (R (R Z4520 u32 32) u38 38) u96 96) u102 102)
  have u36 := (R (R (R (R (R Z5708 u32 32) u38 38) u96 96) u100 100) u102 102)
  have u39 := (R (R (R (R (R Z5717 u32 32) u38 38) u96 96) u102 102) u103 103)
  have u47 := (R u63 (R u39 (R u15 Z2421 15) 39) 63)
  have good : Claims4 f s23609 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5263 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z971,(R Z6438 u116 116),Z971,Z971⟩,⟨Z2089,Z7121,Z2089,Z2089⟩,⟨(R Z3119 u116 116),(R Z7831 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z5618 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1094,(R Z6708 u116 116),Z1094,Z1094⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z7231 u82 82),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z481 u12 12),(R Z6020 u116 116),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u26 Z1307 26),Z6832,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u113 Z2531 113),Z7473,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3684⟩,⟨⟨Z708,(R Z6196 u82 82),Z708,Z708⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6957 u88 88) u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2878,(R Z7615 u116 116),Z2878,Z2878⟩,(R (R Z4829 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5311,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z987,Z6496,Z987,Z987⟩,⟨(R Z2134 u97 97),Z7144,(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3194⟩,⟨⟨(R Z296 u102 102),(R (R Z5739 u32 32) u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1171,Z6736,Z1171,Z1171⟩,⟨Z2347,(R (R Z7255 u82 82) u118 118),Z2347,Z2347⟩,Z3399⟩,⟨⟨(R u79 Z550 79),Z6066,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1393,(R Z6860 u116 116),Z1393,Z1393⟩,⟨Z2594,(R Z7506 u88 88),Z2594,Z2594⟩,Z3758⟩,⟨⟨(R u15 Z731 15),Z6244,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u39 Z1783 39),Z7026,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2952 113),(R Z7671 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z4874 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5385 u38 38) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1046 u17 17),Z6570,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u108 Z2165 108),(R Z7179 u82 82),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R Z3229 u118 118)⟩,⟨⟨Z366,(R (R Z5804 u38 38) u102 102),Z366,Z366⟩,⟨(R Z1204 u32 32),(R Z6755 u82 82),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2384,(R (R Z7291 u82 82) u116 116),Z2384,Z2384⟩,Z3524⟩,⟨⟨(R u76 Z608 76),Z6124,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1479,Z6892,Z1479,Z1479⟩,⟨Z2700,(R (R Z7528 u88 88) u116 116),Z2700,Z2700⟩,Z3816⟩,⟨⟨(R u79 Z755 79),Z6310,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z7052 u82 82),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z3005,(R Z7716 u118 118),Z3005,Z3005⟩,(R (R Z5116 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z5457 u32 32) u96 96),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1078,Z6632,Z1078,Z1078⟩,⟨Z2182,(R (R Z7206 u82 82) u88 88),Z2182,Z2182⟩,(R u127 Z3258 127)⟩,⟨⟨(R Z405 u88 88),(R Z5964 u82 82),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u26 Z1291 26),(R Z6794 u88 88),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R (R Z2477 u44 44) u47 47),(R Z7400 u88 88),(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,Z3620⟩,⟨⟨(R u79 Z659 79),(R Z6164 u118 118),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1509,(R (R Z6914 u82 82) u116 116),Z1509,Z1509⟩,⟨Z2806,(R (R Z7561 u88 88) u116 116),Z2806,Z2806⟩,Z3868⟩,⟨⟨(R Z941 u17 17),(R Z6380 u88 88),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u39 Z2039 39),(R (R Z7092 u88 88) u116 116),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u127 Z3062 127),(R Z7767 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z5193⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5267 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z975,Z6446,Z975,Z975⟩,⟨(R Z2104 u33 33),(R Z7126 u118 118),(R Z2104 u33 33),(R Z2104 u33 33)⟩,(R u127 Z3151 127)⟩,⟨⟨Z268,(R (R Z5659 u32 32) u96 96),Z268,Z268⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z6714 u82 82),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z7238 u82 82),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3319⟩,⟨⟨(R u76 Z496 76),Z6028,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1363,Z6839,Z1363,Z1363⟩,⟨(R u49 Z2542 49),(R Z7487 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3703⟩,⟨⟨Z712,(R Z6204 u82 82),Z712,Z712⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6990 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z7636,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,(R (R Z4852 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5343 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z995,Z6534,Z995,Z995⟩,⟨Z2142,(R Z7156 u118 118),Z2142,Z2142⟩,Z3203⟩,⟨⟨Z300,(R (R Z5746 u32 32) u96 96),Z300,Z300⟩,⟨(R Z1179 u88 88),Z6742,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2352,(R (R Z7262 u82 82) u116 116),Z2352,Z2352⟩,Z3467⟩,⟨⟨(R u79 Z557 79),(R Z6096 u118 118),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1403,(R Z6871 u116 116),Z1403,Z1403⟩,⟨(R u49 Z2598 49),(R Z7511 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3762⟩,⟨⟨(R u79 Z743 79),Z6256,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z7036 u118 118),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2958 113),(R (R Z7685 u116 116) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4886⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5400,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1053,Z6580,Z1053,Z1053⟩,⟨Z2169,(R Z7190 u82 82),Z2169,Z2169⟩,(R u63 Z3238 63)⟩,⟨⟨Z380,(R (R Z5810 u38 38) u102 102),Z380,Z380⟩,⟨(R u26 Z1239 26),(R (R Z6762 u82 82) u118 118),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R Z2395 u102 102),(R Z7313 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3547⟩,⟨⟨(R u76 Z612 76),Z6132,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1490,(R Z6898 u116 116),Z1490,Z1490⟩,⟨(R u113 Z2738 113),(R (R Z7536 u88 88) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3829⟩,⟨⟨(R u15 Z767 15),Z6346,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R (R Z1918 u97 97) u102 102) u103 103),Z7071,(R (R (R Z1918 u97 97) u102 102) u103 103),(R (R (R Z1918 u97 97) u102 102) u103 103)⟩,⟨(R Z3014 u90 90),(R Z7731 u116 116),(R Z3014 u90 90),(R Z3014 u90 90)⟩,(R (R Z5143 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z5461 u32 32) u96 96),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1082,(R Z6648 u118 118),Z1082,Z1082⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R (R Z7213 u82 82) u88 88) u118 118),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,(R u127 Z3262 127)⟩,⟨⟨(R u65 Z434 65),(R Z5976 u88 88),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1295 26),(R Z6799 u88 88),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u108 Z2492 108),(R (R Z7408 u88 88) u116 116),(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3639⟩,⟨⟨Z688,(R Z6172 u82 82),Z688,Z688⟩,⟨(R u26 Z1519 26),(R Z6932 u88 88),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u63 (R u39 Z2823 39) 63),Z7567,(R u63 (R u39 Z2823 39) 63),(R u63 (R u39 Z2823 39) 63)⟩,Z3880⟩,⟨⟨Z951,(R (R Z6396 u88 88) u118 118),Z951,Z951⟩,⟨(R u36 Z2049 36),Z7098,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3086,Z7781,Z3086,Z3086⟩,Z5202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5281 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z979,Z6456,Z979,Z979⟩,⟨(R Z2109 u33 33),Z7131,(R Z2109 u33 33),(R Z2109 u33 33)⟩,(R u127 Z3162 127)⟩,⟨⟨Z276,(R (R (R (R Z5719 u32 32) u38 38) u96 96) u102 102),Z276,Z276⟩,⟨(R (R Z1127 u82 82) u118 118),Z6722,(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨(R Z2318 u47 47),(R (R Z7245 u82 82) u116 116),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3326⟩,⟨⟨Z512,(R Z6036 u82 82),Z512,Z512⟩,⟨Z1371,(R Z6846 u118 118),Z1371,Z1371⟩,⟨(R u49 Z2546 49),(R Z7494 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3716⟩,⟨⟨Z717,(R Z6220 u82 82),Z717,Z717⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),(R Z6999 u118 118),(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨Z2912,Z7645,Z2912,Z2912⟩,(R (R Z4856 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5366 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z6548,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2146,Z7169,Z2146,Z2146⟩,Z3216⟩,⟨⟨(R u79 Z328 79),(R (R Z5796 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1186,Z6747,Z1186,Z1186⟩,⟨Z2360,(R Z7271 u82 82),Z2360,Z2360⟩,Z3495⟩,⟨⟨(R u76 Z599 76),Z6108,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u76 Z1440 76),(R (R Z6881 u116 116) u118 118),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u113 Z2635 113),(R Z7518 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3769⟩,⟨⟨(R u79 Z747 79),Z6272,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1824 36),(R Z7042 u82 82),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u26 Z2978 26),Z7690,(R u26 Z2978 26),(R u26 Z2978 26)⟩,(R (R Z5064 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5415,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1065,(R Z6596 u118 118),Z1065,Z1065⟩,⟨(R u108 Z2174 108),(R Z7195 u82 82),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u127 Z3250 127)⟩,⟨⟨Z392,(R (R Z5816 u38 38) u102 102),Z392,Z392⟩,⟨Z1280,(R Z6776 u116 116),Z1280,Z1280⟩,⟨(R Z2399 u102 102),(R Z7359 u116 116),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3578⟩,⟨⟨(R u15 Z634 15),Z6140,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1496,(R Z6902 u82 82),Z1496,Z1496⟩,⟨(R u113 Z2745 113),(R Z7546 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3854⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z6358 u88 88),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u39 Z1978 39),(R Z7082 u88 88),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u63 Z3024 63),(R Z7739 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z5158 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R (R Z5599 u32 32) u38 38) u96 96) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1086,Z6670,Z1086,Z1086⟩,⟨(R u108 Z2223 108),(R Z7217 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z446 65),Z5992,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1299 26),(R Z6815 u116 116),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u49 Z2510 49),Z7443,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3660⟩,⟨⟨Z693,(R (R Z6180 u82 82) u88 88),Z693,Z693⟩,⟨Z1536,(R Z6943 u116 116),Z1536,Z1536⟩,⟨(R u127 Z2841 127),Z7581,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3886⟩,⟨⟨Z961,Z6406,Z961,Z961⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),Z7106,(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R Z3096 u44 44),(R Z7795 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R Z5211 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5295,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z983,(R Z6486 u118 118),Z983,Z983⟩,⟨Z2125,Z7137,Z2125,Z2125⟩,Z3175⟩,⟨⟨Z287,(R (R (R (R Z5723 u32 32) u38 38) u96 96) u102 102),Z287,Z287⟩,⟨Z1153,(R Z6731 u82 82),Z1153,Z1153⟩,⟨Z2342,(R Z7250 u82 82),Z2342,Z2342⟩,Z3375⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z6050,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1388,Z6850,Z1388,Z1388⟩,⟨(R u49 Z2550 49),(R Z7502 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3722⟩,⟨⟨Z721,(R (R Z6228 u82 82) u118 118),Z721,Z721⟩,⟨(R (R Z1763 u97 97) u102 102),Z7015,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u113 Z2940 113),Z7659,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R (R Z4870 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z5371 u32 32) u96 96),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z6562 u118 118),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2156,(R Z7173 u82 82),Z2156,Z2156⟩,(R Z3225 u118 118)⟩,⟨⟨(R u79 Z343 79),(R (R Z5800 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1194,(R Z6751 u82 82),Z1194,Z1194⟩,⟨Z2377,(R Z7279 u82 82),Z2377,Z2377⟩,Z3501⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z6116 u88 88),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1468,Z6886,Z1468,Z1468⟩,⟨(R u36 Z2664 36),(R Z7522 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3794⟩,⟨⟨(R u79 Z751 79),(R Z6294 u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1831 36),(R Z7047 u82 82),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2992,(R Z7702 u116 116),Z2992,Z2992⟩,(R (R Z5077 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z5443 u32 32) u96 96),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1074 u81 81),Z6616,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u108 Z2178 108),(R (R Z7202 u82 82) u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u127 Z3254 127)⟩,⟨⟨Z401,Z5938,Z401,Z401⟩,⟨(R (R Z1286 u81 81) u90 90),Z6784,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7380 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3593⟩,⟨⟨(R u79 Z648 79),Z6156,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1505 26),(R Z6906 u82 82),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R Z2776 u38 38),(R Z7551 u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3861⟩,⟨⟨(R Z887 u17 17),(R Z6366 u88 88),(R Z887 u17 17),(R Z887 u17 17)⟩,⟨(R u39 (R u36 Z2035 36) 39),(R Z7087 u88 88),(R u39 (R u36 Z2035 36) 39),(R u39 (R u36 Z2035 36) 39)⟩,⟨(R u127 Z3051 127),Z7755,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z5162 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5604 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1090,(R Z6696 u118 118),Z1090,Z1090⟩,⟨(R u108 Z2269 108),(R (R Z7225 u82 82) u118 118),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u65 Z452 65),Z6000,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1303 26),(R Z6826 u116 116),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u113 Z2525 113),(R Z7459 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3668⟩,⟨⟨Z703,(R Z6188 u82 82),Z703,Z703⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6948 u88 88),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2859,Z7596,Z2859,Z2859⟩,Z4781⟩,⟨⟨(R Z966 u81 81),Z6414,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R (R Z2082 u100 100) u102 102),Z7117,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u108 Z3107 108),Z7814,(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R (R Z5247 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5264 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z972,(R Z6440 u116 116),Z972,Z972⟩,⟨Z2095,Z7122,Z2095,Z2095⟩,⟨(R u63 Z3127 63),(R Z7837 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R (R Z5654 u32 32) u38 38) u96 96) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1095,(R Z6710 u118 118),Z1095,Z1095⟩,⟨(R u108 (R u76 Z2281 76) 108),(R (R Z7235 u82 82) u116 116),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u76 Z486 76),(R Z6022 u118 118),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u26 Z1308 26),(R Z6836 u116 116),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u113 Z2534 113),(R Z7477 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3686⟩,⟨⟨Z709,(R Z6198 u82 82),Z709,Z709⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6970,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2880,Z7617,Z2880,Z2880⟩,(R (R Z4838 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5312,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z988,Z6500,Z988,Z988⟩,⟨(R Z2135 u97 97),Z7151,(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3195⟩,⟨⟨(R Z297 u102 102),(R (R Z5740 u32 32) u96 96),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1174,Z6737,Z1174,Z1174⟩,⟨Z2348,(R Z7256 u82 82),Z2348,Z2348⟩,Z3420⟩,⟨⟨(R u79 Z551 79),Z6068,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1394,Z6863,Z1394,Z1394⟩,⟨(R u49 Z2595 49),(R Z7508 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3759⟩,⟨⟨(R u15 Z735 15),Z6246,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z7033,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨(R u113 Z2953 113),Z7672,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4875 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5386 u38 38) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1048 u17 17),Z6572,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u108 Z2166 108),(R (R Z7185 u82 82) u116 116),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u63 Z3233 63)⟩,⟨⟨Z369,(R (R Z5807 u38 38) u102 102),Z369,Z369⟩,⟨Z1205,(R Z6756 u82 82),Z1205,Z1205⟩,⟨Z2387,(R (R Z7292 u82 82) u118 118),Z2387,Z2387⟩,Z3525⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z6126,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1480,Z6893,Z1480,Z1480⟩,⟨(R u49 Z2706 49),(R (R Z7529 u88 88) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3817⟩,⟨⟨(R u79 Z757 79),Z6312,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,Z7057,Z1871,Z1871⟩,⟨Z3008,Z7717,Z3008,Z3008⟩,(R (R Z5127 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5458 u32 32) u96 96),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1079,Z6640,Z1079,Z1079⟩,⟨Z2187,(R (R Z7208 u82 82) u88 88),Z2187,Z2187⟩,(R u127 Z3259 127)⟩,⟨⟨Z406,Z5968,Z406,Z406⟩,⟨(R u26 Z1292 26),(R Z6795 u88 88),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2478 u47 47),(R Z7401 u88 88),(R Z2478 u47 47),(R Z2478 u47 47)⟩,Z3632⟩,⟨⟨(R u79 Z660 79),Z6166,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1510,(R (R Z6915 u82 82) u118 118),Z1510,Z1510⟩,⟨(R u63 Z2811 63),(R Z7563 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3874⟩,⟨⟨Z948,(R (R Z6390 u88 88) u116 116),Z948,Z948⟩,⟨(R u39 Z2040 39),(R Z7094 u88 88),(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨(R u127 Z3063 127),Z7775,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z5195⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5278 u38 38) u102 102),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z976,Z6448,Z976,Z976⟩,⟨(R Z2105 u33 33),Z7127,(R Z2105 u33 33),(R Z2105 u33 33)⟩,(R u127 Z3152 127)⟩,⟨⟨(R Z270 u38 38),(R (R Z5662 u32 32) u96 96),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z6716,(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2295,(R Z7239 u82 82),Z2295,Z2295⟩,Z3320⟩,⟨⟨(R u76 Z498 76),Z6030,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1364,Z6840,Z1364,Z1364⟩,⟨(R u49 Z2543 49),(R Z7488 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3704⟩,⟨⟨Z714,(R Z6210 u82 82),Z714,Z714⟩,⟨Z1712,Z6991,Z1712,Z1712⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7641 u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,(R (R Z4853 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5352 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z996,Z6536,Z996,Z996⟩,⟨Z2143,Z7157,Z2143,Z2143⟩,Z3209⟩,⟨⟨(R u15 Z308 15),(R (R Z5747 u32 32) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),Z6744,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2354,(R (R Z7263 u82 82) u118 118),Z2354,Z2354⟩,Z3488⟩,⟨⟨(R u76 Z593 76),(R Z6102 u82 82),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u26 Z1409 26),Z6873,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2632 113),(R Z7512 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3763⟩,⟨⟨(R u79 Z744 79),Z6260,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1819 36),(R (R Z7039 u82 82) u88 88),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2961,(R Z7686 u116 116),Z2961,Z2961⟩,Z4887⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5405,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1057,Z6586,Z1057,Z1057⟩,⟨Z2170,(R Z7191 u82 82),Z2170,Z2170⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨Z383,(R (R Z5811 u38 38) u102 102),Z383,Z383⟩,⟨(R u26 Z1242 26),(R Z6763 u82 82),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R Z2396 u102 102),(R (R Z7317 u88 88) u116 116),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3572⟩,⟨⟨Z618,Z6134,Z618,Z618⟩,⟨Z1492,(R Z6899 u118 118),Z1492,Z1492⟩,⟨(R u113 Z2739 113),(R (R Z7537 u88 88) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3830⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z6350 u88 88),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R (R Z1919 u97 97) u102 102) u103 103),(R Z7079 u116 116),(R (R (R Z1919 u97 97) u102 102) u103 103),(R (R (R Z1919 u97 97) u102 102) u103 103)⟩,⟨(R Z3015 u90 90),(R Z7732 u118 118),(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R (R Z5145 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5462 u32 32) u96 96),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1083,Z6660,Z1083,Z1083⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z7214 u82 82) u88 88),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z437 65),Z5978,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1296 26),(R (R Z6803 u88 88) u116 116),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u108 Z2497 108),(R (R Z7409 u88 88) u118 118),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3641⟩,⟨⟨Z689,(R Z6174 u82 82),Z689,Z689⟩,⟨Z1520,Z6935,Z1520,Z1520⟩,⟨(R u63 (R u39 Z2826 39) 63),Z7571,(R u63 (R u39 Z2826 39) 63),(R u63 (R u39 Z2826 39) 63)⟩,Z3881⟩,⟨⟨Z952,(R Z6398 u88 88),Z952,Z952⟩,⟨Z2050,Z7100,Z2050,Z2050⟩,⟨(R Z3092 u44 44),(R Z7784 u116 116),(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z5204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5282 u38 38) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z980,Z6460,Z980,Z980⟩,⟨Z2110,Z7133,Z2110,Z2110⟩,(R u127 Z3163 127)⟩,⟨⟨Z281,(R (R (R (R Z5720 u32 32) u38 38) u96 96) u102 102),Z281,Z281⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),(R Z6728 u116 116),(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨Z2327,(R (R Z7246 u82 82) u118 118),Z2327,Z2327⟩,Z3328⟩,⟨⟨(R u15 Z525 15),Z6040,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1376,Z6847,Z1376,Z1376⟩,⟨(R u49 Z2547 49),(R Z7497 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3718⟩,⟨⟨Z718,(R (R Z6222 u82 82) u116 116),Z718,Z718⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),(R Z7006 u116 116),(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R u49 Z2920 49),(R Z7649 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R Z4857 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5368 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z6556,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2153,(R (R Z7170 u116 116) u118 118),Z2153,Z2153⟩,Z3219⟩,⟨⟨(R u79 Z331 79),(R (R Z5797 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1188,(R Z6748 u82 82),Z1188,Z1188⟩,⟨Z2361,(R (R Z7275 u82 82) u116 116),Z2361,Z2361⟩,Z3496⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z6110,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z6882 u116 116),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u113 Z2636 113),(R (R Z7519 u88 88) u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3771⟩,⟨⟨(R u79 Z748 79),(R Z6288 u118 118),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1825 36),(R Z7043 u82 82),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u26 Z2981 26),(R Z7694 u116 116),(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z5066⟩⟩,⟨⟨⟨Z139,(R (R Z5432 u32 32) u96 96),Z139,Z139⟩,⟨(R Z1070 u81 81),Z6598,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u108 Z2175 108),(R (R Z7199 u82 82) u116 116),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u127 Z3251 127)⟩,⟨⟨Z394,Z5840,Z394,Z394⟩,⟨(R (R Z1282 u81 81) u90 90),Z6778,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2400 u102 102),(R Z7367 u116 116),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3579⟩,⟨⟨(R u79 Z645 79),Z6144,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1497,(R (R Z6903 u82 82) u88 88),Z1497,Z1497⟩,⟨(R Z2750 u118 118),(R Z7548 u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3858⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z6360 u88 88),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z7083 u88 88),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u63 Z3025 63),Z7740,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z5159 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5601 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1087,Z6672,Z1087,Z1087⟩,⟨(R u108 Z2224 108),(R Z7218 u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z447 65),Z5994,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1300 26),Z6817,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u49 Z2515 49),Z7444,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3661⟩,⟨⟨Z694,(R Z6182 u82 82),Z694,Z694⟩,⟨Z1546,(R Z6944 u118 118),Z1546,Z1546⟩,⟨(R u127 Z2847 127),(R Z7586 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R (R Z4757 u32 32) u96 96)⟩,⟨⟨Z962,Z6408,Z962,Z962⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),Z7107,(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨(R Z3097 u44 44),(R Z7796 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R (R Z5213 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5296,Z35,Z35⟩,⟨Z984,(R Z6488 u118 118),Z984,Z984⟩,⟨(R Z2130 u97 97),Z7138,(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3177⟩,⟨⟨Z290,(R (R (R (R Z5724 u32 32) u38 38) u96 96) u102 102),Z290,Z290⟩,⟨Z1155,Z6732,Z1155,Z1155⟩,⟨Z2343,(R Z7251 u82 82),Z2343,Z2343⟩,Z3378⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z6056,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1389,(R Z6853 u116 116),Z1389,Z1389⟩,⟨(R u49 Z2551 49),(R Z7503 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3733⟩,⟨⟨Z722,(R Z6230 u82 82),Z722,Z722⟩,⟨Z1765,(R Z7020 u118 118),Z1765,Z1765⟩,⟨(R u113 Z2943 113),(R Z7664 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z4871 u38 38) u102 102)⟩⟩,⟨⟨⟨Z88,(R (R Z5372 u32 32) u96 96),Z88,Z88⟩,⟨Z1023,(R Z6564 u118 118),Z1023,Z1023⟩,⟨(R Z2159 u44 44),(R (R Z7174 u82 82) u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3226⟩,⟨⟨(R Z349 u103 103),(R (R Z5801 u38 38) u102 102),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1195,(R Z6752 u82 82),Z1195,Z1195⟩,⟨Z2378,(R Z7282 u82 82),Z2378,Z2378⟩,Z3506⟩,⟨⟨(R u76 Z605 76),Z6118,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1470,(R Z6887 u88 88),Z1470,Z1470⟩,⟨(R u36 Z2666 36),(R Z7524 u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3810⟩,⟨⟨(R u79 Z752 79),(R Z6296 u88 88),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1834 36),(R Z7049 u82 82),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2997,(R Z7703 u118 118),Z2997,Z2997⟩,(R (R Z5079 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5445 u38 38) u102 102),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1075 u81 81),(R Z6620 u116 116),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2179,(R (R Z7203 u82 82) u88 88),Z2179,Z2179⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z402 u88 88),Z5958,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1287 u81 81),(R Z6790 u116 116),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2454,(R Z7396 u116 116),Z2454,Z2454⟩,Z3595⟩,⟨⟨(R u79 Z656 79),(R Z6158 u116 116),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1506 26),(R Z6907 u82 82),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2777 u38 38),(R Z7553 u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3863⟩,⟨⟨Z917,(R Z6368 u88 88),Z917,Z917⟩,⟨(R u39 (R u36 Z2036 36) 39),(R Z7088 u88 88),(R u39 (R u36 Z2036 36) 39),(R u39 (R u36 Z2036 36) 39)⟩,⟨(R u127 Z3056 127),Z7758,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z5164 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5605 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1091,(R (R Z6702 u116 116) u118 118),Z1091,Z1091⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z7226 u82 82),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,(R u127 Z3291 127)⟩,⟨⟨Z455,Z6008,Z455,Z455⟩,⟨(R u26 Z1304 26),Z6828,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u113 Z2526 113),Z7460,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3680⟩,⟨⟨Z704,(R Z6190 u82 82),Z704,Z704⟩,⟨(R Z1550 u96 96),(R Z6952 u88 88),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2871,Z7598,Z2871,Z2871⟩,(R (R Z4788 u32 32) u96 96)⟩,⟨⟨(R Z967 u81 81),Z6416,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2083,Z7118,Z2083,Z2083⟩,⟨(R u108 Z3109 108),(R Z7817 u118 118),(R u108 Z3109 108),(R u108 Z3109 108)⟩,(R (R (R (R Z5259 u32 32) u38 38) u96 96) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5265 u32 32) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z973,(R Z6442 u118 118),Z973,Z973⟩,⟨Z2096,Z7124,Z2096,Z2096⟩,⟨(R u63 Z3128 63),Z7839,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5656 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1096,(R Z6712 u118 118),Z1096,Z1096⟩,⟨(R u108 (R u76 Z2284 76) 108),(R (R Z7236 u82 82) u118 118),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,(R Z3316 u96 96)⟩,⟨⟨(R u76 Z489 76),(R Z6024 u118 118),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1341,(R Z6837 u118 118),Z1341,Z1341⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z7484 u118 118),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3697⟩,⟨⟨Z710,(R Z6200 u82 82),Z710,Z710⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6980 u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2884,(R Z7631 u116 116),Z2884,Z2884⟩,(R (R Z4840 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5316 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z989,(R Z6524 u116 116),Z989,Z989⟩,⟨Z2136,Z7154,Z2136,Z2136⟩,Z3197⟩,⟨⟨(R Z298 u102 102),(R (R Z5741 u32 32) u96 96),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1176 u88 88),Z6738,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2349,(R Z7257 u82 82),Z2349,Z2349⟩,Z3452⟩,⟨⟨(R u79 Z555 79),Z6076,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1396 26),(R Z6866 u116 116),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u49 Z2596 49),(R (R Z7509 u88 88) u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3760⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z6248,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R Z7034 u116 116) u118 118),(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨(R u113 Z2955 113),(R Z7675 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4884⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5387 u38 38) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1051,Z6576,Z1051,Z1051⟩,⟨Z2167,(R (R Z7186 u82 82) u118 118),Z2167,Z2167⟩,(R u63 Z3234 63)⟩,⟨⟨Z375,(R (R Z5808 u38 38) u102 102),Z375,Z375⟩,⟨Z1235,(R Z6757 u82 82),Z1235,Z1235⟩,⟨Z2390,(R Z7307 u88 88),Z2390,Z2390⟩,Z3536⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z6128,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1481,Z6895,Z1481,Z1481⟩,⟨(R u49 Z2707 49),(R Z7530 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3823⟩,⟨⟨(R u15 Z760 15),(R Z6340 u116 116),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u39 Z1885 39),(R Z7065 u116 116),(R u39 Z1885 39),(R u39 Z1885 39)⟩,⟨Z3012,Z7722,Z3012,Z3012⟩,(R (R (R (R Z5139 u32 32) u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨Z179,(R (R Z5459 u32 32) u96 96),Z179,Z179⟩,⟨Z1080,(R Z6642 u116 116),Z1080,Z1080⟩,⟨Z2189,(R (R Z7211 u82 82) u88 88),Z2189,Z2189⟩,(R u127 Z3260 127)⟩,⟨⟨(R u1 Z415 1),Z5970,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1293 26),(R Z6796 u88 88),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R (R Z2479 u44 44) u47 47),(R Z7402 u88 88),(R (R Z2479 u44 44) u47 47),(R (R Z2479 u44 44) u47 47)⟩,Z3635⟩,⟨⟨Z669,Z6168,Z669,Z669⟩,⟨(R u26 Z1517 26),(R Z6916 u82 82),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u63 (R u39 Z2814 39) 63),(R (R (R Z7564 u88 88) u116 116) u118 118),(R u63 (R u39 Z2814 39) 63),(R u63 (R u39 Z2814 39) 63)⟩,Z3875⟩,⟨⟨Z949,(R (R Z6392 u88 88) u116 116),Z949,Z949⟩,⟨(R u36 Z2047 36),Z7096,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3068,Z7776,Z3068,Z3068⟩,(R (R Z5197 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5279 u38 38) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z977,Z6452,Z977,Z977⟩,⟨(R Z2107 u33 33),Z7128,(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R u127 Z3153 127)⟩,⟨⟨(R Z272 u38 38),(R (R Z5673 u38 38) u102 102),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R Z6717 u88 88),(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2300,(R Z7240 u82 82),Z2300,Z2300⟩,Z3324⟩,⟨⟨(R u76 Z500 76),Z6032,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1366,Z6841,Z1366,Z1366⟩,⟨(R u49 Z2544 49),(R Z7489 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3706⟩,⟨⟨Z715,(R Z6212 u82 82),Z715,Z715⟩,⟨(R (R Z1737 u33 33) u38 38),Z6992,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R (R Z2910 u88 88) u116 116),Z7642,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,(R (R Z4854 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5354 u38 38) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1004,Z6538,Z1004,Z1004⟩,⟨Z2144,Z7159,Z2144,Z2144⟩,Z3210⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R Z5748 u32 32) u96 96),(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨Z1183,(R Z6745 u116 116),Z1183,Z1183⟩,⟨Z2355,(R Z7264 u82 82),Z2355,Z2355⟩,Z3489⟩,⟨⟨(R u76 Z594 76),(R Z6104 u82 82),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1428 76),(R Z6878 u116 116),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u113 Z2633 113),(R Z7513 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3764⟩,⟨⟨(R u79 Z745 79),Z6264,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1821 36),(R Z7040 u82 82),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2965,(R Z7687 u118 118),Z2965,Z2965⟩,Z4888⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5409,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1058,Z6588,Z1058,Z1058⟩,⟨Z2172,(R Z7192 u82 82),Z2172,Z2172⟩,(R u127 Z3248 127)⟩,⟨⟨Z386,(R (R Z5813 u38 38) u102 102),Z386,Z386⟩,⟨Z1274,(R Z6765 u88 88),Z1274,Z1274⟩,⟨Z2397,Z7336,Z2397,Z2397⟩,Z3574⟩,⟨⟨(R u15 Z621 15),Z6136,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1493,Z6900,Z1493,Z1493⟩,⟨(R u113 Z2743 113),(R Z7539 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3831⟩,⟨⟨(R u79 Z786 79),(R Z6354 u88 88),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R Z1920 u97 97) u102 102) u103 103),(R Z7080 u118 118),(R (R (R Z1920 u97 97) u102 102) u103 103),(R (R (R Z1920 u97 97) u102 102) u103 103)⟩,⟨(R Z3016 u90 90),Z7734,(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R (R Z5146 u32 32) u96 96)⟩⟩,⟨⟨⟨Z194,(R (R Z5463 u32 32) u96 96),Z194,Z194⟩,⟨Z1084,(R Z6664 u116 116),Z1084,Z1084⟩,⟨(R u108 Z2217 108),(R Z7215 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3264⟩,⟨⟨(R u65 Z440 65),Z5982,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1297 26),(R (R Z6804 u88 88) u118 118),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u108 Z2498 108),Z7440,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3656⟩,⟨⟨Z690,(R Z6176 u82 82),Z690,Z690⟩,⟨Z1534,Z6937,Z1534,Z1534⟩,⟨(R u127 Z2834 127),(R Z7575 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3883⟩,⟨⟨Z953,(R Z6400 u88 88),Z953,Z953⟩,⟨Z2076,(R Z7104 u116 116),Z2076,Z2076⟩,⟨(R Z3094 u44 44),(R Z7791 u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z5205⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5284 u38 38) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z981,(R Z6482 u116 116),Z981,Z981⟩,⟨Z2116,(R Z7134 u116 116),Z2116,Z2116⟩,(R u127 Z3164 127)⟩,⟨⟨Z284,(R (R (R (R Z5721 u32 32) u38 38) u96 96) u102 102),Z284,Z284⟩,⟨Z1129,(R Z6729 u118 118),Z1129,Z1129⟩,⟨Z2328,(R Z7247 u82 82),Z2328,Z2328⟩,Z3357⟩,⟨⟨(R u15 Z529 15),(R Z6046 u88 88),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1381,Z6848,Z1381,Z1381⟩,⟨(R u49 Z2548 49),(R Z7500 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3719⟩,⟨⟨Z719,(R (R Z6224 u82 82) u116 116),Z719,Z719⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),(R Z7007 u118 118),(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R u49 Z2921 49),Z7653,(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R (R Z4858 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5369 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1020 u82 82) u116 116),(R Z6558 u116 116),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2154,(R Z7171 u116 116),Z2154,Z2154⟩,Z3222⟩,⟨⟨(R u79 Z334 79),(R (R Z5798 u38 38) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1189,(R Z6749 u82 82),Z1189,Z1189⟩,⟨Z2364,(R (R Z7276 u82 82) u118 118),Z2364,Z2364⟩,Z3498⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z6112,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1447,(R Z6883 u118 118),Z1447,Z1447⟩,⟨(R Z2645 u116 116),(R (R Z7520 u88 88) u118 118),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3773⟩,⟨⟨(R u79 Z749 79),Z6290,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1828 36),(R Z7044 u82 82),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u26 Z2984 26),(R Z7695 u118 118),(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z5070⟩⟩,⟨⟨⟨Z141,(R (R Z5434 u38 38) u102 102),Z141,Z141⟩,⟨(R Z1071 u81 81),Z6600,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u108 Z2176 108),(R (R Z7200 u82 82) u118 118),(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u127 Z3252 127)⟩,⟨⟨Z397,Z5847,Z397,Z397⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6779 u88 88),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7369,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3589⟩,⟨⟨(R u79 Z646 79),Z6148,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1499,(R Z6904 u82 82),Z1499,Z1499⟩,⟨(R Z2774 u38 38),(R (R Z7549 u88 88) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3859⟩,⟨⟨(R u79 Z793 79),(R Z6362 u88 88),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R u39 Z2002 39) u47 47),(R Z7084 u88 88),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u63 Z3037 63),(R Z7751 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z5160 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5602 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1088,(R Z6690 u116 116),Z1088,Z1088⟩,⟨Z2231,(R Z7220 u82 82),Z2231,Z2231⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z449 65),Z5996,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1301 26),Z6819,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u49 Z2518 49),(R Z7450 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3665⟩,⟨⟨Z695,(R Z6184 u82 82),Z695,Z695⟩,⟨(R (R Z1547 u90 90) u96 96),Z6945,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u127 Z2850 127),Z7587,(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R (R Z4773 u32 32) u96 96)⟩,⟨⟨(R Z964 u81 81),Z6410,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R (R Z2080 u102 102) u103 103),Z7111,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u108 Z3100 108),Z7802,(R u108 Z3100 108),(R u108 Z3100 108)⟩,(R (R Z5236 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5304,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z985,Z6492,Z985,Z985⟩,⟨(R Z2131 u97 97),(R Z7142 u116 116),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3183⟩,⟨⟨Z294,(R (R Z5735 u32 32) u96 96),Z294,Z294⟩,⟨Z1167,Z6733,Z1167,Z1167⟩,⟨Z2344,(R Z7253 u82 82),Z2344,Z2344⟩,Z3380⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z6062,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1390,(R Z6854 u118 118),Z1390,Z1390⟩,⟨(R u113 Z2575 113),(R Z7504 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3735⟩,⟨⟨Z723,(R Z6232 u82 82),Z723,Z723⟩,⟨(R u39 (R u36 Z1770 36) 39),Z7021,(R u39 (R u36 Z1770 36) 39),(R u39 (R u36 Z1770 36) 39)⟩,⟨(R u113 Z2946 113),Z7666,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4872 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5383 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1025,Z6566,Z1025,Z1025⟩,⟨(R u108 Z2163 108),(R Z7176 u82 82),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R Z3227 u118 118)⟩,⟨⟨Z353,(R (R Z5802 u38 38) u102 102),Z353,Z353⟩,⟨Z1198,(R Z6753 u82 82),Z1198,Z1198⟩,⟨Z2380,(R Z7289 u82 82),Z2380,Z2380⟩,Z3515⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z6120,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1471,Z6888,Z1471,Z1471⟩,⟨(R u36 Z2667 36),(R Z7525 u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3811⟩,⟨⟨(R u79 Z753 79),Z6298,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1837 36),(R (R Z7050 u82 82) u116 116),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z3002,Z7704,Z3002,Z3002⟩,Z5087⟩⟩,⟨⟨⟨(R u76 Z172 76),Z5451,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1076,(R Z6624 u118 118),Z1076,Z1076⟩,⟨Z2180,(R (R Z7204 u82 82) u88 88),Z2180,Z2180⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z403 u88 88),Z5960,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u26 Z1289 26),(R Z6791 u118 118),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R (R Z2475 u44 44) u47 47),(R Z7397 u118 118),(R (R Z2475 u44 44) u47 47),(R (R Z2475 u44 44) u47 47)⟩,Z3596⟩,⟨⟨(R u79 Z657 79),(R Z6160 u116 116),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1507 26),(R Z6908 u82 82),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2778 u38 38),(R (R Z7554 u88 88) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3864⟩,⟨⟨Z922,(R Z6372 u88 88),Z922,Z922⟩,⟨(R u39 (R u36 Z2037 36) 39),(R Z7089 u88 88),(R u39 (R u36 Z2037 36) 39),(R u39 (R u36 Z2037 36) 39)⟩,⟨(R u127 Z3057 127),Z7765,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z5173⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5606 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1092,(R (R Z6704 u116 116) u118 118),Z1092,Z1092⟩,⟨(R u108 Z2274 108),(R Z7227 u82 82),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u127 Z3292 127)⟩,⟨⟨Z459,Z6016,Z459,Z459⟩,⟨(R u26 Z1305 26),Z6829,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u113 Z2527 113),Z7467,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3682⟩,⟨⟨Z705,(R Z6192 u82 82),Z705,Z705⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z6955 u88 88),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2872,Z7604,Z2872,Z2872⟩,(R (R Z4802 u32 32) u96 96)⟩,⟨⟨(R Z969 u81 81),Z6418,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2084,Z7119,Z2084,Z2084⟩,⟨(R u108 Z3113 108),(R Z7820 u116 116),(R u108 Z3113 108),(R u108 Z3113 108)⟩,(R (R Z5261 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5266 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z974,(R Z6444 u118 118),Z974,Z974⟩,⟨Z2102,(R Z7125 u116 116),Z2102,Z2102⟩,⟨(R u63 Z3140 63),(R (R Z7852 u116 116) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z247,(R (R Z5658 u32 32) u96 96),Z247,Z247⟩,⟨Z1110,Z6713,Z1110,Z1110⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z7237 u82 82),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3317⟩,⟨⟨Z492,Z6026,Z492,Z492⟩,⟨Z1343,Z6838,Z1343,Z1343⟩,⟨Z2541,(R (R Z7486 u116 116) u118 118),Z2541,Z2541⟩,Z3701⟩,⟨⟨Z711,(R Z6202 u82 82),Z711,Z711⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6981,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z7632 u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,(R (R (R (R Z4850 u32 32) u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5341 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z990,Z6532,Z990,Z990⟩,⟨Z2141,(R Z7155 u116 116),Z2141,Z2141⟩,Z3200⟩,⟨⟨(R Z299 u102 102),(R (R Z5742 u32 32) u96 96),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1177 u88 88),Z6739,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2351,(R Z7258 u82 82),Z2351,Z2351⟩,Z3458⟩,⟨⟨(R u79 Z556 79),(R Z6092 u116 116),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1398 26),Z6870,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2597 49),(R (R Z7510 u88 88) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3761⟩,⟨⟨(R u79 Z742 79),Z6252,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),(R Z7035 u116 116),(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,⟨(R u113 Z2956 113),(R Z7682 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4885⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5389 u38 38) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1052,Z6578,Z1052,Z1052⟩,⟨Z2168,(R (R Z7188 u82 82) u88 88),Z2168,Z2168⟩,(R u63 Z3237 63)⟩,⟨⟨Z378,(R (R Z5809 u38 38) u102 102),Z378,Z378⟩,⟨(R u26 Z1236 26),(R (R Z6761 u82 82) u116 116),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2393,(R Z7308 u88 88),Z2393,Z2393⟩,Z3538⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z6130,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1482,Z6897,Z1482,Z1482⟩,⟨(R u49 Z2719 49),(R Z7532 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3828⟩,⟨⟨(R u15 Z762 15),(R Z6344 u118 118),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1896 u33 33) u38 38),Z7067,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R Z3013 u90 90),(R (R Z7730 u116 116) u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R (R Z5142 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z5460 u32 32) u96 96),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1081,(R Z6644 u116 116),Z1081,Z1081⟩,⟨(R (R Z2210 u44 44) u47 47),(R (R (R Z7212 u82 82) u88 88) u116 116),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u1 Z426 1),(R Z5974 u88 88),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1294 26),(R Z6797 u88 88),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u108 Z2491 108),(R Z7404 u88 88),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3637⟩,⟨⟨Z671,(R Z6170 u82 82),Z671,Z671⟩,⟨(R u26 Z1518 26),Z6931,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u63 Z2815 63),(R (R Z7566 u88 88) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3879⟩,⟨⟨Z950,(R (R Z6394 u88 88) u118 118),Z950,Z950⟩,⟨(R u36 Z2048 36),Z7097,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3071,(R Z7779 u116 116),Z3071,Z3071⟩,(R (R Z5199 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5280 u38 38) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z978,Z6454,Z978,Z978⟩,⟨(R Z2108 u33 33),Z7130,(R Z2108 u33 33),(R Z2108 u33 33)⟩,(R u127 Z3154 127)⟩,⟨⟨Z275,(R (R (R (R Z5718 u32 32) u38 38) u96 96) u102 102),Z275,Z275⟩,⟨(R (R Z1126 u88 88) u118 118),Z6721,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2312,(R Z7241 u82 82),Z2312,Z2312⟩,Z3325⟩,⟨⟨(R Z510 u90 90),(R Z6034 u82 82),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1369,(R Z6845 u116 116),Z1369,Z1369⟩,⟨(R u49 Z2545 49),(R Z7490 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3708⟩,⟨⟨Z716,(R Z6218 u82 82),Z716,Z716⟩,⟨Z1758,(R Z6998 u116 116),Z1758,Z1758⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z7643,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,(R (R Z4855 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z5364 u32 32) u38 38) u96 96) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z6540,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2145,Z7162,Z2145,Z2145⟩,Z3215⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z5750 u32 32) u96 96),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1185,(R Z6746 u118 118),Z1185,Z1185⟩,⟨Z2358,(R (R Z7270 u82 82) u118 118),Z2358,Z2358⟩,Z3491⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z6106,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u76 Z1430 76),Z6880,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2634 113),(R Z7515 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3765⟩,⟨⟨(R u79 Z746 79),Z6268,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1822 36),(R Z7041 u82 82),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2977,Z7688,Z2977,Z2977⟩,(R (R Z5062 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5411,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1063,(R Z6590 u116 116),Z1063,Z1063⟩,⟨(R u108 Z2173 108),(R Z7193 u82 82),(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u127 Z3249 127)⟩,⟨⟨Z390,(R (R Z5814 u38 38) u102 102),Z390,Z390⟩,⟨Z1277,Z6767,Z1277,Z1277⟩,⟨(R Z2398 u102 102),(R Z7340 u116 116),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3575⟩,⟨⟨(R u15 Z622 15),Z6138,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1495,(R Z6901 u82 82),Z1495,Z1495⟩,⟨(R u113 Z2744 113),(R Z7545 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3847⟩,⟨⟨(R u79 Z788 79),(R Z6356 u88 88),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1922 u97 97) u102 102),Z7081,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R Z3017 u90 90),(R Z7738 u116 116),(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R (R Z5147 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5589 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1085,(R Z6668 u118 118),Z1085,Z1085⟩,⟨(R u108 Z2218 108),(R Z7216 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z441 65),Z5990,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1298 26),(R Z6805 u88 88),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2504,(R Z7442 u118 118),Z2504,Z2504⟩,Z3658⟩,⟨⟨Z691,(R (R Z6178 u82 82) u88 88),Z691,Z691⟩,⟨Z1535,Z6939,Z1535,Z1535⟩,⟨(R u127 Z2837 127),Z7577,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3884⟩,⟨⟨Z960,Z6404,Z960,Z960⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),(R Z7105 u118 118),(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨(R Z3095 u44 44),(R (R Z7794 u116 116) u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩,Z5206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5294,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z982,(R Z6484 u116 116),Z982,Z982⟩,⟨Z2122,Z7136,Z2122,Z2122⟩,(R u127 Z3166 127)⟩,⟨⟨Z285,(R (R (R (R Z5722 u32 32) u38 38) u96 96) u102 102),Z285,Z285⟩,⟨Z1130,Z6730,Z1130,Z1130⟩,⟨Z2339,(R Z7248 u82 82),Z2339,Z2339⟩,Z3372⟩,⟨⟨(R u15 Z531 15),(R Z6048 u88 88),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1382,Z6849,Z1382,Z1382⟩,⟨(R u49 Z2549 49),(R Z7501 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3721⟩,⟨⟨Z720,(R (R Z6226 u82 82) u118 118),Z720,Z720⟩,⟨(R (R Z1762 u97 97) u100 100),Z7008,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u49 Z2932 49),(R Z7657 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z4869 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5370 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z6560 u116 116),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2155,(R Z7172 u118 118),Z2155,Z2155⟩,(R Z3224 u118 118)⟩,⟨⟨(R u79 Z340 79),(R (R Z5799 u38 38) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1192,(R (R Z6750 u82 82) u88 88),Z1192,Z1192⟩,⟨Z2367,(R Z7277 u82 82),Z2367,Z2367⟩,Z3500⟩,⟨⟨(R u76 Z602 76),(R Z6114 u88 88),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1452,(R Z6884 u82 82),Z1452,Z1452⟩,⟨(R u36 Z2653 36),(R Z7521 u88 88),(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3774⟩,⟨⟨(R u79 Z750 79),Z6292,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1830 36),(R Z7046 u82 82),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2986,Z7696,Z2986,Z2986⟩,Z5071⟩⟩,⟨⟨⟨(R u36 Z148 36),Z5440,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R Z1072 u81 81),Z6608,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u108 Z2177 108),(R Z7201 u82 82),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z400 u88 88),Z5914,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6783,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7376,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3591⟩,⟨⟨(R u79 Z647 79),Z6154,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1500,(R Z6905 u82 82),Z1500,Z1500⟩,⟨Z2775,(R (R Z7550 u88 88) u118 118),Z2775,Z2775⟩,Z3860⟩,⟨⟨(R u26 Z875 26),(R Z6364 u88 88),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z2030,(R Z7085 u88 88),Z2030,Z2030⟩,⟨(R u127 Z3049 127),Z7753,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z5161 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5603 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1089,(R Z6692 u116 116),Z1089,Z1089⟩,⟨Z2241,(R (R Z7224 u82 82) u116 116),Z2241,Z2241⟩,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z450 65),Z5998,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1302 26),Z6820,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z7458 u116 116),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3666⟩,⟨⟨Z702,(R Z6186 u82 82),Z702,Z702⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6947 u88 88),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R Z2855 u103 103),Z7590,(R Z2855 u103 103),(R Z2855 u103 103)⟩,(R (R Z4775 u38 38) u102 102)⟩,⟨⟨(R Z965 u81 81),Z6412,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z7115 u116 116),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z3101,Z7804,Z3101,Z3101⟩,(R (R Z5238 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5307,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z986,Z6494,Z986,Z986⟩,⟨(R Z2133 u97 97),(R Z7143 u118 118),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3189⟩,⟨⟨(R Z295 u102 102),(R (R Z5736 u32 32) u96 96),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1168,Z6735,Z1168,Z1168⟩,⟨Z2345,(R (R Z7254 u82 82) u116 116),Z2345,Z2345⟩,Z3395⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z6064,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1392,Z6855,Z1392,Z1392⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R Z7505 u88 88),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,Z3756⟩,⟨⟨(R u15 Z727 15),Z6242,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1774 36),Z7023,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2947 113),(R Z7670 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R (R Z4873 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5384 u38 38) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1045 u17 17),Z6568,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R u108 Z2164 108),(R Z7177 u82 82),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R Z3228 u118 118)⟩,⟨⟨Z365,(R (R Z5803 u38 38) u102 102),Z365,Z365⟩,⟨Z1201,(R Z6754 u82 82),Z1201,Z1201⟩,⟨Z2381,(R (R (R Z7290 u82 82) u116 116) u118 118),Z2381,Z2381⟩,Z3517⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z6122,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1478,Z6890,Z1478,Z1478⟩,⟨Z2669,(R Z7527 u88 88),Z2669,Z2669⟩,Z3813⟩,⟨⟨(R u79 Z754 79),Z6302,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u36 Z1839 36) u44 44),(R (R Z7051 u82 82) u118 118),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨Z3003,(R Z7715 u116 116),Z3003,Z3003⟩,(R (R Z5091 u32 32) u96 96)⟩⟩,⟨⟨⟨Z173,(R (R (R (R Z5455 u32 32) u38 38) u96 96) u102 102),Z173,Z173⟩,⟨Z1077,Z6628,Z1077,Z1077⟩,⟨Z2181,(R (R Z7205 u82 82) u88 88),Z2181,Z2181⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z404 u88 88),(R Z5962 u82 82),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1290 26),Z6792,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R (R Z2476 u44 44) u47 47),(R Z7399 u88 88),(R (R Z2476 u44 44) u47 47),(R (R Z2476 u44 44) u47 47)⟩,Z3613⟩,⟨⟨(R u79 Z658 79),(R Z6162 u118 118),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1508,(R Z6910 u82 82),Z1508,Z1508⟩,⟨(R Z2779 u38 38),(R Z7556 u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3866⟩,⟨⟨(R Z940 u17 17),(R Z6374 u88 88),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u39 Z2038 39),(R Z7091 u88 88),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R u127 Z3061 127),(R (R Z7766 u116 116) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z5190⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5607 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1093,(R Z6706 u116 116),Z1093,Z1093⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z7229 u82 82),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u26 Z478 26),(R Z6018 u116 116),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1306 26),Z6830,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u113 Z2530 113),(R Z7472 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3683⟩,⟨⟨Z706,(R Z6194 u82 82),Z706,Z706⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6956 u88 88) u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2875,Z7611,Z2875,Z2875⟩,(R (R Z4827 u32 32) u96 96)⟩,⟨⟨Z970,Z6434,Z970,Z970⟩,⟨Z2086,Z7120,Z2086,Z2086⟩,⟨(R u108 Z3116 108),Z7829,(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R (R Z5262 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23609 ok23609)
