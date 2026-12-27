import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s23404 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12079972368) (lf 90117) (lf 90117)) (node (lf 129754989936780) (lf 1564767) (lf 129754989936780) (lf 129754989936780)) (node (lf 136904298930329) (lf 8560199058696801173524) (lf 136904298930329) (lf 136904298930329)) (lf 2023663)) (node (node (lf 11476885643) (lf 1116976278525181976) (lf 11476885643) (lf 11476885643)) (node (lf 138001260109995) (lf 1044940128856637490) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 111061815083046) (lf 1925351) (lf 1925351)) (lf 3309863)) (node (node (lf 5838675991) (lf 102266661503034) (lf 5838675991) (lf 5838675991)) (node (lf 8486466154191170060422) (lf 9395339272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726091) (lf 129750157590584) (lf 15906726091) (lf 15906726091)) (lf 3375457)) (node (node (lf 990895282853150860) (lf 9150485882748046737466) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1062962225558880396) (lf 127551134302216) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16712130775) (lf 13556940874) (lf 16712130775) (lf 16712130775)) (lf 1008913529116033048))) (node (node (node (lf 1335435) (lf 900822184887795728) (lf 1335435) (lf 1335435)) (node (lf 6863008549520194945170) (lf 860268902083624972) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9224371956933029609626) (lf 107756703383588) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8657838145)) (node (node (lf 13758472325) (lf 9150548914451132366872) (lf 13758472325) (lf 13758472325)) (node (lf 532543) (lf 13153894463) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 120957688315946) (lf 7852564549) (lf 7852564549)) (lf 3211577)) (node (node (lf 31337759285257) (lf 927851486481334344) (lf 31337759285257) (lf 31337759285257)) (node (lf 128107668906183) (lf 118753161674760) (lf 128107668906183) (lf 128107668906183)) (node (lf 13429788193594314358860) (lf 12617416764) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3244397)) (node (node (lf 1564815) (lf 123152819290176) (lf 1564815) (lf 1564815)) (node (lf 12470512453668972421186) (lf 882782497342423052) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528305946681) (lf 129757942218856) (lf 66528305946681) (lf 66528305946681)) (lf 113262785364046))) (node (node (node (lf 13221601413) (lf 819738698689396760) (lf 13221601413) (lf 13221601413)) (node (lf 65424633258023) (lf 909832138022010900) (lf 65424633258023) (lf 65424633258023)) (node (lf 778331) (lf 1044943972181000228) (lf 778331) (lf 778331)) (lf 3195149)) (node (node (lf 1812111379) (lf 12080611374) (lf 1812111379) (lf 1812111379)) (node (lf 1630403) (lf 1044943978019749958) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 972880879511109688) (lf 15638257863) (lf 15638257863)) (lf 3227973)) (node (node (lf 118757994471572) (lf 14362771542) (lf 118757994471572) (lf 118757994471572)) (node (lf 120410282221707) (lf 118753161838600) (lf 120410282221707) (lf 120410282221707)) (node (lf 13577380161132323242088) (lf 129755526299716) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3252619)) (node (node (lf 1400995) (lf 9150593976835685220424) (lf 1400995) (lf 1400995)) (node (lf 103367511432038939215052822) (lf 8117450174931155845132) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8389615707) (lf 1597504))) (node (node (node (lf 40133852209157) (lf 98966247964696) (lf 40133852209157) (lf 40133852209157)) (node (lf 1405158271937331224) (lf 846767995786592294) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 9445746397716005191840) (lf 1062977062656868388) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3359007)) (node (node (lf 1220629) (lf 15033172014) (lf 1220629) (lf 1220629)) (node (lf 1630279) (lf 15570108511) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860028488) (lf 1062958370958917688) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3162451)) (node (node (lf 14832328845) (lf 1008906378532094006) (lf 14832328845) (lf 14832328845)) (node (lf 59929625468997) (lf 108859436351496) (lf 59929625468997) (lf 59929625468997)) (node (lf 16309182643) (lf 127556637229126) (lf 16309182643) (lf 16309182643)) (lf 12080930832)) (node (node (lf 1900710) (lf 123159932829786) (lf 1900710) (lf 1900710)) (node (lf 48934106505241) (lf 8560262104693537964044) (lf 48934106505241) (lf 48934106505241)) (lf 68727329366077) (lf 917539)))) (node (node (node (node (lf 155655) (lf 12080119824) (lf 155655) (lf 155655)) (node (lf 11142328850567594852366) (lf 105015306240008) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1117015867454570648) (lf 129752305074196) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 1958079)) (node (node (lf 1155085) (lf 8265042148516679974936) (lf 1155085) (lf 1155085)) (node (lf 9224227824150619963546) (lf 107764957872184) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 11141021734) (lf 1925315) (lf 1925315)) (lf 3260715)) (node (node (lf 10268893319) (lf 1008908583192756282) (lf 10268893319) (lf 10268893319)) (node (lf 57729259987013) (lf 81366276538376) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250187) (lf 8117450201319434911804) (lf 16846250187) (lf 16846250187)) (lf 3514795)) (node (node (lf 86441664369572614215221262) (lf 12483166266) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12322920488879339945998) (lf 76969572335628) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577781975) (lf 118761349382226) (lf 16577781975) (lf 16577781975)) (lf 107214597963822))) (node (node (node (lf 1089541) (lf 136347495432208) (lf 1089541) (lf 1089541)) (node (lf 8929061901273685835922) (lf 882810539720867852) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057755) (lf 120952453529636) (lf 68725987057755) (lf 68725987057755)) (lf 3187075)) (node (node (lf 5301739535) (lf 1116976278525575192) (lf 5301739535) (lf 5301739535)) (node (lf 1564859) (lf 945863686705791044) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 846774590507515954) (lf 15638241477) (lf 15638241477)) (lf 3244349)) (node (node (lf 48932092846089) (lf 109963243290696) (lf 48932092846089) (lf 48932092846089)) (node (lf 1044953874296258756) (lf 11140382728) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1957999) (lf 108864805060676) (lf 1957999) (lf 1957999)) (lf 3375473)) (node (node (lf 6509830169) (lf 8322416704) (lf 6509830169) (lf 6509830169)) (node (lf 133605361377491) (lf 972854491232010252) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445145505848) (lf 8707854113463434182744) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 123158390014048))) (node (node (node (lf 2617319431) (lf 963853888912736280) (lf 2617319431) (lf 2617319431)) (node (lf 100617327796375) (lf 105015306240036) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827035) (lf 990902974870536228) (lf 1827035) (lf 1827035)) (lf 3375377)) (node (node (lf 5570453523) (lf 1116992771199516718) (lf 5570453523) (lf 5570453523)) (node (lf 97926681079912863791333380) (lf 13556768842) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 103361878130744) (lf 16577781959) (lf 16577781959)) (lf 3162439)) (node (node (lf 1269907) (lf 16644472952) (lf 1269907) (lf 1269907)) (node (lf 8634058124478226456770) (lf 891820483057057800) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1657395039200706664) (lf 8560262135479863541828) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3187075)) (node (node (lf 1315106069256880132) (lf 123158993305676) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 119311441649815) (lf 7969885229540465754124) (lf 119311441649815) (lf 119311441649815)) (lf 16846315707) (lf 981894683016511560))) (node (node (node (lf 9740205143287027277828) (lf 7527091320773662916632) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1531963) (lf 12819185706) (lf 1531963) (lf 1531963)) (node (lf 876645) (lf 7305676356389798494246) (lf 876645) (lf 876645)) (lf 3490079)) (node (node (lf 151734014066692) (lf 1008923970718318638) (lf 151734014066692) (lf 151734014066692)) (node (lf 98530627489893313900199942) (lf 15838576735) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241481) (lf 990902974870536248) (lf 15638241481) (lf 15638241481)) (lf 3424599)) (node (node (lf 14832378005) (lf 8265042165009354391606) (lf 14832378005) (lf 14832378005)) (node (lf 12249124504285601153092) (lf 14093533192) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1675407239156768882) (lf 8560235114981610897478) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 109964249595920)) (node (node (lf 10994736874783047434250) (lf 15033303136) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 66526963769369) (lf 1044912087149379596) (lf 66526963769369) (lf 66526963769369)) (lf 114852675792889672121417788) (lf 1597564)))) (node (node (node (node (lf 1138821) (lf 123157382692880) (lf 1138821) (lf 1138821)) (node (lf 11289920813158002606098) (lf 111063492804616) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1794139) (lf 891803990382395428) (lf 1794139) (lf 1794139)) (lf 8658067569)) (node (node (lf 1207006482650996746) (lf 117657945423896) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 1423205656265465914) (lf 1826872) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1876069) (lf 107763548586026) (lf 1876069) (lf 1876069)) (lf 3457327)) (node (node (lf 14429642899) (lf 112162266251328) (lf 14429642899) (lf 14429642899)) (node (lf 57729259986953) (lf 1062930883167813640) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 111063291478076) (lf 1941613) (lf 1941613)) (lf 3228003)) (node (node (lf 1564833) (lf 109959484866624) (lf 1564833) (lf 1564833)) (node (lf 131405532717199) (lf 990868890009763852) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528440393833) (lf 14093811794) (lf 66528440393833) (lf 66528440393833)) (lf 1335342))) (node (node (node (lf 4630585349) (lf 13690830864) (lf 4630585349) (lf 4630585349)) (node (lf 12148162708) (lf 12818939916) (lf 12148162708) (lf 12148162708)) (node (lf 12839492374438441861196) (lf 972880879511109668) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 3318163)) (node (node (lf 113259295359110) (lf 102266661453870) (lf 113259295359110) (lf 113259295359110)) (node (lf 11806492703664705601568) (lf 1062972120760156228) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449944167) (lf 108863597101106) (lf 7449944167) (lf 7449944167)) (lf 3375425)) (node (node (lf 84628054252200188107210760) (lf 963882482523619404) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 50033081294923) (lf 11408850952) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584210991) (lf 111063828348996) (lf 7584210991) (lf 7584210991)) (lf 3482023)) (node (node (lf 1319065) (lf 119860189937736) (lf 1319065) (lf 1319065)) (node (lf 981902380672499858) (lf 76973599031308) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 140754200477928) (lf 8707908158857985982556) (lf 140754200477928) (lf 140754200477928)) (lf 878304194132918326))) (node (node (node (lf 13355835527) (lf 837768496938434584) (lf 13355835527) (lf 13355835527)) (node (lf 1107989974220161190) (lf 108864469516324) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12987084341976450695256) (lf 15570108452) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3522833)) (node (node (lf 12013707411) (lf 136347495432238) (lf 12013707411) (lf 12013707411)) (node (lf 112713432342661) (lf 14966997074) (lf 112713432342661) (lf 112713432342661)) (node (lf 66528037642343) (lf 945863679390810168) (lf 66528037642343) (lf 66528037642343)) (lf 3162443)) (node (node (lf 12550627475) (lf 119858848039002) (lf 12550627475) (lf 12550627475)) (node (lf 8634058124478159274122) (lf 972885277557686280) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 8707908145663846449220) (lf 7852679219) (lf 7852679219)) (lf 3359103)) (node (node (lf 10846928735012479320070) (lf 117661569302606) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 9076798002144061571222) (lf 8117477196528920117260) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1130536563082215610) (lf 109964250021960))) (node (node (node (lf 5033271307) (lf 819738703387082776) (lf 5033271307) (lf 5033271307)) (node (lf 32439015923739) (lf 105014769909802) (lf 32439015923739) (lf 32439015923739)) (node (lf 942187) (lf 7748515307749944885286) (lf 942187) (lf 942187)) (lf 3227941)) (node (node (lf 12147925139) (lf 100067638247478) (lf 12147925139) (lf 12147925139)) (node (lf 118211393167559) (lf 1826932) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449976939) (lf 14496235576) (lf 7449976939) (lf 7449976939)) (lf 3211609)) (node (node (lf 14832279693) (lf 123157516910646) (lf 14832279693) (lf 14832279693)) (node (lf 112713566560397) (lf 15838576648) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 8707854103567829532742) (lf 2023543) (lf 2023543)) (lf 13087244304)) (node (node (lf 15771984011) (lf 1015920) (lf 15771984011) (lf 15771984011)) (node (lf 123709622509769) (lf 9932406804) (lf 123709622509769) (lf 123709622509769)) (lf 115457138689183988937637950) (lf 98966247243792)))) (node (node (node (node (lf 1204359) (lf 900819985864507408) (lf 1204359) (lf 1204359)) (node (lf 133602945179827) (lf 127556167467016) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003542139083) (lf 909820588183601188) (lf 138003542139083) (lf 138003542139083)) (lf 8658034785)) (node (node (lf 13758472331) (lf 136349643374616) (lf 13758472331) (lf 13758472331)) (node (lf 12685107381) (lf 12819333180) (lf 12685107381) (lf 12685107381)) (node (lf 7047258149) (lf 8560181056392919564330) (lf 7047258149) (lf 7047258149)) (lf 3227955)) (node (node (lf 7896026202252887867526) (lf 12080513088) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 57730333745161) (lf 107756703219720) (lf 57730333745161) (lf 57730333745161)) (node (lf 13429788193594314408036) (lf 118759872987196) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260777)) (node (node (lf 1826971) (lf 917568) (lf 1826971) (lf 1826971)) (node (lf 1071978770998018190) (lf 8707610877302113878028) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 70926621122665) (lf 14496464984) (lf 70926621122665) (lf 70926621122665)) (lf 102266662314042))) (node (node (node (lf 2483200005) (lf 1015824) (lf 2483200005) (lf 2483200005)) (node (lf 31339772698647) (lf 1044940126306500620) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832853197) (lf 1044942872669356068) (lf 14832853197) (lf 14832853197)) (lf 3227913)) (node (node (lf 1224996691971784712) (lf 113261777895470) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 581699) (lf 13289119814) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 129754318340146) (lf 7449927719) (lf 7449927719)) (lf 3506497)) (node (node (lf 972865490711134356) (lf 13825900622) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 99740291233316286277107722) (lf 107756703383560) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911055) (lf 115461874925636) (lf 16040911055) (lf 16040911055)) (lf 3195253)) (node (node (lf 319523) (lf 13422788680) (lf 319523) (lf 319523)) (node (lf 1761367) (lf 8707709956493916209164) (lf 1761367) (lf 1761367)) (lf 140754200363224) (lf 981891933365026870))) (node (node (node (lf 891803995751956615) (lf 927840489486008344) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 35737953558553) (lf 778276) (lf 35737953558553) (lf 35737953558553)) (node (lf 141302345474265) (lf 1044953867785797668) (lf 141302345474265) (lf 141302345474265)) (lf 3293461)) (node (node (lf 12013756563) (lf 13690830894) (lf 12013756563) (lf 12013756563)) (node (lf 918844288368394372) (lf 14765514844) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13282196226605860044900) (lf 107759924707384) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3359055)) (node (node (lf 14698373275) (lf 837769590544482358) (lf 14698373275) (lf 14698373275)) (node (lf 42336231399437) (lf 945864778902454280) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880275) (lf 8707773038774536716358) (lf 16577880275) (lf 16577880275)) (lf 3539327)) (node (node (lf 15503646887) (lf 13825441870) (lf 15503646887) (lf 15503646887)) (node (lf 53332287348809) (lf 120955675049996) (lf 53332287348809) (lf 53332287348809)) (lf 68727732019261) (lf 113262784806990))) (node (node (node (lf 10403029131) (lf 918817891968090136) (lf 10403029131) (lf 10403029131)) (node (lf 103916399648939) (lf 909832140035276850) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925349) (lf 7748524314949199642662) (lf 1925349) (lf 1925349)) (lf 3162407)) (node (node (lf 12147925125) (lf 1008906384169500726) (lf 12147925125) (lf 12147925125)) (node (lf 118211393151111) (lf 666609712007053320) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449960491) (lf 950328) (lf 7449960491) (lf 7449960491)) (lf 3277149)) (node (node (lf 990879889287708812) (lf 1008906380411404342) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 121509793800333) (lf 1044953867785797640) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986798679) (lf 118760812511306) (lf 7986798679) (lf 7986798679)) (lf 927848735823216664)) (node (node (lf 1941675) (lf 1117010363386036310) (lf 1941675) (lf 1941675)) (node (lf 119311441666201) (lf 103364025614356) (lf 119311441666201) (lf 119311441666201)) (lf 2105567) (lf 10200743952))))) (node (node (node (node (node (lf 155653) (lf 376848) (lf 155653) (lf 155653)) (node (lf 25841409253391) (lf 105012755791880) (lf 25841409253391) (lf 25841409253391)) (node (lf 136903761928345) (lf 115458653700116) (lf 136903761928345) (lf 136903761928345)) (lf 2023647)) (node (node (lf 13624369291) (lf 83571205734424) (lf 13624369291) (lf 13624369291)) (node (lf 7010609527555859234970) (lf 1062954527366152242) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990887) (lf 8707773021182350671910) (lf 1990887) (lf 1990887)) (lf 3326247)) (node (node (lf 3691175955) (lf 900822192135667770) (lf 3691175955) (lf 3691175955)) (node (lf 8486466157489704943750) (lf 972854491231649800) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 7453367414664683094076) (lf 15906726059) (lf 15906726059)) (lf 3408225)) (node (node (lf 270363) (lf 112162668904506) (lf 270363) (lf 270363)) (node (lf 1062970472097464460) (lf 666609713080860684) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16712130743) (lf 8707836091368343273546) (lf 16712130743) (lf 16712130743)) (lf 107212585173016))) (node (node (node (lf 1597579) (lf 109955995140112) (lf 1597579) (lf 1597579)) (node (lf 8929061901273753084066) (lf 105012755988492) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9224371956382669815962) (lf 108856349229092) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249018081)) (node (node (lf 1679501) (lf 1008889886931681304) (lf 1679501) (lf 1679501)) (node (lf 516155) (lf 13154902084) (lf 516155) (lf 516155)) (node (lf 7852564517) (lf 127554758180906) (lf 7852564517) (lf 7852564517)) (lf 3277113)) (node (node (lf 48929945329673) (lf 13423247432) (lf 48929945329673) (lf 48929945329673)) (node (lf 128107668906181) (lf 127550328438792) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726093) (lf 8560262131081817030716) (lf 15906726093) (lf 15906726093)) (lf 3260781)) (node (node (lf 8191210140627507527822) (lf 1117015860944044096) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12470512451469747699730) (lf 909804095509299212) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 70926621024313) (lf 15570206824) (lf 70926621024313) (lf 70926621024313)) (lf 1474723))) (node (node (node (lf 13221666949) (lf 83567179055128) (lf 13221666949) (lf 13221666949)) (node (lf 65424633159703) (lf 12819005460) (lf 65424633159703) (lf 65424633159703)) (node (lf 778327) (lf 108859436351524) (lf 778327) (lf 778327)) (lf 3244301)) (node (node (lf 3422724115) (lf 100059853537326) (lf 3422724115) (lf 3422724115)) (node (lf 1663171) (lf 108864469893190) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 990895278289027128) (lf 15638257831) (lf 15638257831)) (lf 3260741)) (node (node (lf 1269787) (lf 14631207002) (lf 1269787) (lf 1269787)) (node (lf 129206375243915) (lf 129749620293640) (lf 129206375243915) (lf 129206375243915)) (node (lf 1657386792662171752) (lf 13154287684) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3424633)) (node (node (lf 1466531) (lf 113263388508236) (lf 1466531) (lf 1466531)) (node (lf 119311441748167) (lf 8560172032700990390284) (lf 119311441748167) (lf 119311441748167)) (lf 8389615675) (lf 13422362659))) (node (node (node (lf 40133852274697) (lf 1116991673835913240) (lf 40133852274697) (lf 40133852274697)) (node (lf 1405189058732695606) (lf 12819152934) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1153045214564941984) (lf 127551134302244) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3408159)) (node (node (lf 1243006692703223812) (lf 917550) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 47834058006599) (lf 15571083368) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712016103) (lf 108859436351544) (lf 16712016103) (lf 16712016103)) (lf 3293523)) (node (node (lf 14832607387) (lf 100063074844726) (lf 14832607387) (lf 14832607387)) (node (lf 51132458639373) (lf 13556596744) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727597867123) (lf 129755660517446) (lf 68727597867123) (lf 68727597867123)) (lf 13087703056)) (node (node (lf 1400875) (lf 14630649946) (lf 1400875) (lf 1400875)) (node (lf 66526426882073) (lf 8707836057283482812428) (lf 66526426882073) (lf 66526426882073)) (lf 68727329235005) (lf 917571)))) (node (node (node (node (lf 155659) (lf 109963242962960) (lf 155659) (lf 155659)) (node (lf 11142328850567594819598) (lf 12818251784) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1117012018962432152) (lf 9933062164) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 9445859000902036996286)) (node (node (lf 42332338626565) (lf 9150485864056349065240) (lf 42332338626565) (lf 42332338626565)) (node (lf 9224227823600260169882) (lf 111063492804664) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 11408965674) (lf 1990851) (lf 1990851)) (lf 3309867)) (node (node (lf 12282175639) (lf 102266661896250) (lf 12282175639) (lf 12282175639)) (node (lf 40136939708425) (lf 81367618715656) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250155) (lf 8707746011679214305340) (lf 16846250155) (lf 16846250155)) (lf 3539297)) (node (node (lf 1319067) (lf 13422362688) (lf 1319067) (lf 1319067)) (node (lf 12322920488879339913230) (lf 882782497342259212) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577781943) (lf 120960372670546) (lf 16577781943) (lf 16577781943)) (lf 107214866432046))) (node (node (node (lf 872488965) (lf 8322023440) (lf 872488965) (lf 872488965)) (node (lf 103915996995733) (lf 1004410478438940684) (lf 103915996995733) (lf 103915996995733)) (node (lf 68725718605901) (lf 129749620293668) (lf 68725718605901) (lf 68725718605901)) (lf 3219847)) (node (node (lf 5301985295) (lf 83571206127640) (lf 5301985295) (lf 5301985295)) (node (lf 1564855) (lf 1004418178778546244) (lf 1564855) (lf 1564855)) (node (lf 15906676933) (lf 11945836594) (lf 15906676933) (lf 15906676933)) (lf 3277117)) (node (node (lf 84626873552489231146975240) (lf 109963243389000) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 127557845983430) (lf 945847186716147720) (lf 127557845983430) (lf 127557845983430)) (node (lf 7584211051) (lf 7748524331441874059332) (lf 7584211051) (lf 7584211051)) (lf 3408241)) (node (node (lf 4362346513) (lf 136347764326464) (lf 4362346513) (lf 4362346513)) (node (lf 120410953375891) (lf 990868890009927692) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905775456473) (lf 8707908156658962727000) (lf 136905775456473) (lf 136905775456473)) (lf 12080930928))) (node (node (node (lf 4764803079) (lf 1008889885857529880) (lf 4764803079) (lf 4764803079)) (node (lf 135801968418983) (lf 12818251812) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827031) (lf 14093533220) (lf 1827031) (lf 1827031)) (lf 3440913)) (node (node (lf 82814444134824463330082835) (lf 12482723886) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11953940559313576148996) (lf 14966931530) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781927) (lf 891820483057057848) (lf 16577781927) (lf 16577781927)) (lf 3211591)) (node (node (lf 1269899) (lf 1474684) (lf 1269899) (lf 1269899)) (node (lf 8043708269824413548682) (lf 909834881834975240) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1990771) (lf 8707836088069808390212) (lf 1990771) (lf 1990771)) (lf 3219847)) (node (node (lf 1315106069256880132) (lf 13691125836) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 135804116066455) (lf 8707754992490189996044) (lf 135804116066455) (lf 135804116066455)) (lf 16846250203) (lf 1008916280780783688))) (node (node (node (lf 1138699) (lf 100065759117336) (lf 1138699) (lf 1138699)) (node (lf 33539064487979) (lf 11409285162) (lf 33539064487979) (lf 33539064487979)) (node (lf 942181) (lf 11140530214) (lf 942181) (lf 942181)) (lf 3522847)) (node (node (lf 151734215417860) (lf 1117010363385823278) (lf 151734215417860) (lf 151734215417860)) (node (lf 98531217785703672605851654) (lf 15839518828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016073) (lf 1044946171204288568) (lf 16712016073) (lf 16712016073)) (lf 3473751)) (node (node (lf 14832377997) (lf 112162400469046) (lf 14832377997) (lf 14832377997)) (node (lf 12249052438445024641036) (lf 14496235528) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1675405039932162148) (lf 8707809067571555745862) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 1597456)) (node (node (lf 10994736881380117200906) (lf 136354475212896) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 66526426767385) (lf 1062926485658894348) (lf 66526426767385) (lf 66526426767385)) (lf 1056879) (lf 981902379597906006)))) (node (node (node (node (lf 1204357) (lf 12080513040) (lf 1204357) (lf 1204357)) (node (lf 11289920815357025861650) (lf 1564680) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133398278219) (lf 11140382756) (lf 51133398278219) (lf 51133398278219)) (lf 8658067553)) (node (node (lf 1207006482449645572) (lf 119856968712216) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 173731159187514) (lf 115461539381304) (lf 173731159187514) (lf 173731159187514)) (node (lf 7315726437) (lf 8560172049193664806954) (lf 7315726437) (lf 7315726437)) (lf 3506479)) (node (node (lf 12282159239) (lf 113261777895488) (lf 12282159239) (lf 12282159239)) (node (lf 57730333745221) (lf 81371645247496) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727060930661) (lf 8117477222917199183932) (lf 68727060930661) (lf 68727060930661)) (lf 3342691)) (node (node (lf 1826977) (lf 13690830912) (lf 1826977) (lf 1826977)) (node (lf 1071978770998051014) (lf 7231871351402665394188) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66528440393785) (lf 120960775323736) (lf 66528440393785) (lf 66528440393785)) (lf 1597486))) (node (node (node (lf 1409392645) (lf 14630469648) (lf 1409392645) (lf 1409392645)) (node (lf 12617949332) (lf 9396019212) (lf 12617949332) (lf 12617949332)) (node (lf 1567320846287716428) (lf 891820483057057828) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 3350935)) (node (node (lf 18143082815497) (lf 12080119854) (lf 18143082815497) (lf 18143082815497)) (node (lf 11806492703664705568800) (lf 107764958265412) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986815079) (lf 8707755013380910923826) (lf 7986815079) (lf 7986815079)) (lf 3408193)) (node (node (lf 119307280507029) (lf 1008918478797406284) (lf 119307280507029) (lf 119307280507029)) (node (lf 58829174317131) (lf 11945787400) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449960527) (lf 7969903274725300846660) (lf 7449960527) (lf 7449960527)) (lf 3506545)) (node (node (lf 1843361) (lf 123158724870216) (lf 1843361) (lf 1843361)) (node (lf 1089988771729391762) (lf 7231970430594467725324) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140754200477912) (lf 1062977063193772136) (lf 140754200477912) (lf 140754200477912)) (lf 900827140072210486))) (node (node (node (lf 11208417415) (lf 98966247571480) (lf 11208417415) (lf 11208417415)) (node (lf 1107989974220161174) (lf 111063492804644) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 106390194929471084095537184) (lf 15838576676) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3391763)) (node (node (lf 14161191059) (lf 13422362670) (lf 14161191059) (lf 14161191059)) (node (lf 125907571875973) (lf 14497079384) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129454243913) (lf 972885277557686328) (lf 62129454243913) (lf 62129454243913)) (lf 3342667)) (node (node (lf 14698111123) (lf 123157382824032) (lf 14698111123) (lf 14698111123)) (node (lf 1679437) (lf 1062957271447273480) (lf 1679437) (lf 1679437)) (node (lf 7986896947) (lf 1044942873474957380) (lf 7986896947) (lf 7986896947)) (lf 3383707)) (node (node (lf 10847144907794593103878) (lf 123159127523406) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9076798002144061472918) (lf 8707773006888699510796) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 68727732084845) (lf 13691543628))) (node (node (node (lf 2885902347) (lf 7379535382582227583000) (lf 2885902347) (lf 2885902347)) (node (lf 67623924949035) (lf 846774592856358962) (lf 67623924949035) (lf 67623924949035)) (node (lf 876611) (lf 8707745999584586399782) (lf 876611) (lf 876611)) (lf 3260709)) (node (node (lf 10268876933) (lf 900819993112412214) (lf 10268876933) (lf 10268876933)) (node (lf 113812943986823) (lf 115461539659858) (lf 113812943986823) (lf 113812943986823)) (node (lf 8255283307) (lf 14764703800) (lf 8255283307) (lf 8255283307)) (lf 3277145)) (node (node (lf 14832607381) (lf 12214730806) (lf 14832607381) (lf 14832607381)) (node (lf 130306960629963) (lf 950280) (lf 130306960629963) (lf 130306960629963)) (node (lf 8121147479) (lf 8707908146763358076998) (lf 8121147479) (lf 8121147479)) (lf 107212584632344)) (node (node (lf 1053944578863022218) (lf 16644014200) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 136904298930391) (lf 972858889278357524) (lf 136904298930391) (lf 136904298930391)) (lf 2105595) (lf 819738698689216528)))) (node (node (node (node (lf 1335431) (lf 12214255632) (lf 1335431) (lf 1335431)) (node (lf 133603213615283) (lf 129755190755336) (lf 133603213615283) (lf 133603213615283)) (node (lf 138003407855819) (lf 11408850980) (lf 138003407855819) (lf 138003407855819)) (lf 8658034753)) (node (node (lf 13758472331) (lf 10201563160) (lf 13758472331) (lf 13758472331)) (node (lf 1548475) (lf 12617244732) (lf 1548475) (lf 1548475)) (node (lf 7852630117) (lf 891806192492920874) (lf 7852630117) (lf 7852630117)) (lf 3277107)) (node (node (lf 1253401) (lf 136351522422848) (lf 1253401) (lf 1253401)) (node (lf 12101532535098123534404) (lf 108856349065224) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 13429734148749317144652) (lf 120958896275516) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3309929)) (node (node (lf 1237135) (lf 16643981376) (lf 1237135) (lf 1237135)) (node (lf 8781650092016033906830) (lf 93467883945996) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926621122617) (lf 127558113624156) (lf 70926621122617) (lf 70926621122617)) (lf 12080930880))) (node (node (node (lf 4630683653) (lf 123153624596496) (lf 4630683653) (lf 4630683653)) (node (lf 65424767508519) (lf 1062926485121654796) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101305037) (lf 1062957271447273508) (lf 15101305037) (lf 15101305037)) (lf 3293449)) (node (node (lf 1224996691971768328) (lf 1474606) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 614467) (lf 13288333382) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 11946328114) (lf 6912794663) (lf 6912794663)) (lf 3522881)) (node (node (lf 972865490711134356) (lf 1008919578309034062) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 120410416455883) (lf 108856349229064) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407344877774) (lf 118760409858116) (lf 131407344877774) (lf 131407344877774)) (lf 3277173)) (node (node (lf 352291) (lf 8265105225299742343240) (lf 352291) (lf 352291)) (node (lf 48934106587207) (lf 7453367388276404027404) (lf 48934106587207) (lf 48934106587207)) (lf 2056315) (lf 1008913531129298998))) (node (node (node (lf 13745036271623) (lf 12080840728) (lf 13745036271623) (lf 13745036271623)) (node (lf 66524816023607) (lf 1826852) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709890961569) (lf 1062968266563715108) (lf 123709890961569) (lf 123709890961569)) (lf 3326229)) (node (node (lf 14161240211) (lf 13825065006) (lf 14161240211) (lf 14161240211)) (node (lf 8412634141899923931268) (lf 14764728412) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960349040712) (lf 13288128568) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3457359)) (node (node (lf 10403094669) (lf 7379535399074901999670) (lf 10403094669) (lf 10403094669)) (node (lf 59929625469003) (lf 972886377069330440) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577880243) (lf 115462009143366) (lf 16577880243) (lf 16577880243)) (lf 13086515216)) (node (node (lf 15503515783) (lf 123159664394326) (lf 15503515783) (lf 15503515783)) (node (lf 66526963769431) (lf 127552744914956) (lf 66526963769431) (lf 66526963769431)) (lf 70926889558125) (lf 14362894422))) (node (node (node (lf 13624254603) (lf 10201071640) (lf 13624254603) (lf 13624254603)) (node (lf 103916399648923) (lf 12819251250) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990885) (lf 7969885243834116915238) (lf 1990885) (lf 1990885)) (lf 3211559)) (node (node (lf 810731505810817156) (lf 100067638640694) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8486466157489772093634) (lf 76968229961736) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7181262891) (lf 1062970465587003448) (lf 7181262891) (lf 7181262891)) (lf 3293533)) (node (node (lf 990895282853200020) (lf 1116992771199991862) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 130305886822541) (lf 118755041148936) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986667575) (lf 120959835799626) (lf 7986667575) (lf 7986667575)) (lf 13087473688)) (node (node (lf 1548429) (lf 1117012562677792858) (lf 1548429) (lf 1548429)) (node (lf 136903762043033) (lf 107762072190996) (lf 136903762043033) (lf 136903762043033)) (lf 2105535) (lf 1008889885857349648))))) (node (node (node (node (node (lf 286725) (lf 100067638165520) (lf 286725) (lf 286725)) (node (lf 11142112669538808283150) (lf 12818087944) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1117015867454570696) (lf 118757188632596) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 2023615)) (node (node (lf 13624500363) (lf 109961363914776) (lf 13624500363) (lf 13624500363)) (node (lf 9224227824150620029098) (lf 105015306780722) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892547) (lf 118758396592166) (lf 1892547) (lf 1892547)) (lf 3162411)) (node (node (lf 5838921751) (lf 918836590645182522) (lf 5838921751) (lf 5838921751)) (node (lf 1646665) (lf 1044912086343319560) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 107764756545596) (lf 16040943819) (lf 16040943819)) (lf 3473761)) (node (node (lf 270351) (lf 119859250413626) (lf 270351) (lf 270351)) (node (lf 1062970472097415308) (lf 7231790286609372577804) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16577880279) (lf 8707854105766852788298) (lf 16577880279) (lf 16577880279)) (lf 1116999920173121560))) (node (node (node (lf 1597587) (lf 524304) (lf 1597587) (lf 1597587)) (node (lf 8929043885775664726162) (lf 860280996711710732) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810525) (lf 458788) (lf 1810525) (lf 1810525)) (lf 17249009888)) (node (node (lf 1171471) (lf 9150593950447406153752) (lf 1171471) (lf 1171471)) (node (lf 516151) (lf 13154115652) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 129753781469226) (lf 6778560549) (lf 6778560549)) (lf 3309881)) (node (node (lf 48932092846101) (lf 963880283500363848) (lf 48932092846101) (lf 48932092846101)) (node (lf 118760746303684) (lf 7784923144) (lf 118760746303684) (lf 118760746303684)) (node (lf 15906676941) (lf 972880881390387260) (lf 15906676941) (lf 15906676941)) (lf 3342701)) (node (node (lf 2214797329) (lf 123153624596544) (lf 2214797329) (lf 2214797329)) (node (lf 12470512453668770955282) (lf 9395699724) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66527500640313) (lf 15838642284) (lf 66527500640313) (lf 66527500640313)) (lf 1597620))) (node (node (node (lf 107762072780933) (lf 900803493190025240) (lf 107762072780933) (lf 107762072780933)) (node (lf 93696104730989123407855638) (lf 9932890132) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778319) (lf 13556596772) (lf 778319) (lf 778319)) (lf 3293453)) (node (node (lf 5570207763) (lf 927841584031383598) (lf 5570207763) (lf 5570207763)) (node (lf 1728707) (lf 122608835002438) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 1044938474622779448) (lf 16040911047) (lf 16040911047)) (lf 3293509)) (node (node (lf 3959644179) (lf 15033860192) (lf 3959644179) (lf 3959644179)) (node (lf 120410416439435) (lf 7785086984) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200723052) (lf 8707809066472044118084) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3449251)) (node (node (lf 160531180961796) (lf 117661435084876) (lf 160531180961796) (lf 160531180961796)) (node (lf 135804250415315) (lf 8707745985290935238668) (lf 135804250415315) (lf 135804250415315)) (lf 8255135803) (lf 13423370312))) (node (node (node (lf 9740205138888510980100) (lf 98966248063000) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1405189058262908952) (lf 860285396771553322) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1153045214564909216) (lf 129750157590564) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3440927)) (node (node (lf 151734215417874) (lf 16643981358) (lf 151734215417874) (lf 151734215417874)) (node (lf 56630687899719) (lf 15838576703) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638257865) (lf 13556596792) (lf 15638257865) (lf 15638257865)) (lf 3342675)) (node (node (lf 10805747853) (lf 100063880151094) (lf 10805747853) (lf 10805747853)) (node (lf 59928551661581) (lf 1044946171204288520) (lf 59928551661581) (lf 59928551661581)) (node (lf 13724936103172250681444) (lf 13288505414) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 107214597963792)) (node (node (lf 32438747488267) (lf 136354072559706) (lf 32438747488267) (lf 32438747488267)) (node (lf 66526963769417) (lf 972854493111320588) (lf 66526963769417) (lf 66526963769417)) (lf 68726792364093) (lf 1597552)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112162266251280) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466419) (lf 107764957872136) (lf 1466419) (lf 1466419)) (node (lf 9150593986187843141784) (lf 8560235087493820203028) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 2105473)) (node (node (lf 1206973497100812292) (lf 112160387203096) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1548349) (lf 1564728) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 7305793452179133595690) (lf 1990819) (lf 1990819)) (lf 3359023)) (node (node (lf 14429659287) (lf 102266661994554) (lf 14429659287) (lf 14429659287)) (node (lf 57730333745223) (lf 882786895388639240) (lf 57730333745223) (lf 57730333745223)) (node (lf 15772246187) (lf 882808888842813500) (lf 15772246187) (lf 15772246187)) (lf 3162467)) (node (node (lf 1319063) (lf 1008916274136809536) (lf 1319063) (lf 1319063)) (node (lf 131405532717255) (lf 9395535884) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577650871) (lf 127557442535506) (lf 16577650871) (lf 16577650871)) (lf 109964249595950))) (node (node (node (lf 1409359877) (lf 1117002666804314128) (lf 1409359877) (lf 1409359877)) (node (lf 103366241173652) (lf 891817738975625228) (lf 103366241173652) (lf 103366241173652)) (node (lf 68725987057741) (lf 7785087012) (lf 68725987057741) (lf 68725987057741)) (lf 3285391)) (node (node (lf 13892706443) (lf 1116976278794076184) (lf 13892706443) (lf 13892706443)) (node (lf 11806208975238779568160) (lf 1044942878508122180) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 129757943210180) (lf 107764085456946) (lf 129757943210180) (lf 129757943210180)) (lf 3326269)) (node (node (lf 84628054144109948558278664) (lf 927853685504589900) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 127557845983428) (lf 91267250044936) (lf 127557845983428) (lf 127557845983428)) (node (lf 7584211047) (lf 7969885260326791331908) (lf 7584211047) (lf 7584211047)) (lf 3441009)) (node (node (lf 6509830161) (lf 112163608428616) (lf 6509830161) (lf 6509830161)) (node (lf 133605092909203) (lf 1044912086343680012) (lf 133605092909203) (lf 133605092909203)) (node (lf 141303956185305) (lf 1044953868591235160) (lf 141303956185305) (lf 141303956185305)) (lf 13087703152))) (node (node (node (lf 4765048839) (lf 1116976278525034520) (lf 4765048839) (lf 4765048839)) (node (lf 135801968418967) (lf 107764957872164) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827023) (lf 14496235556) (lf 1827023) (lf 1827023)) (lf 3457297)) (node (node (lf 10134659219) (lf 109955995140142) (lf 10134659219) (lf 10134659219)) (node (lf 11953940561512599404548) (lf 1062960575552520266) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15503777959) (lf 909834881834975288) (lf 15503777959) (lf 15503777959)) (lf 3293511)) (node (node (lf 1532059) (lf 1008923976355545174) (lf 1532059) (lf 1532059)) (node (lf 8634004080183119200394) (lf 13153894408) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255348851) (lf 972885279436898372) (lf 8255348851) (lf 8255348851)) (lf 3391869)) (node (node (lf 1315106069256880132) (lf 136353133035596) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 9076798002144061571270) (lf 111060070252556) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16846250171) (lf 109964249923656))) (node (node (node (lf 1812045835) (lf 8264961083723387158552) (lf 1812045835) (lf 1812045835)) (node (lf 33539064422427) (lf 14966669354) (lf 33539064422427) (lf 33539064422427)) (node (lf 876647) (lf 7453367402570055188518) (lf 876647) (lf 876647)) (lf 3178789)) (node (node (lf 10268876947) (lf 1117015860944044078) (lf 10268876947) (lf 10268876947)) (node (lf 98531217821732469624815622) (lf 1564788) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117020816129425608) (lf 1062960569982206008) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3490135)) (node (node (lf 14832607393) (lf 9150503894947532996662) (lf 14832607393) (lf 14832607393)) (node (lf 121509793849541) (lf 14764703752) (lf 121509793849541) (lf 121509793849541)) (node (lf 1675407238955417700) (lf 8560262136579375169606) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 117660831105040)) (node (node (lf 12550758539) (lf 15033401440) (lf 12550758539) (lf 12550758539)) (node (lf 12691900407449987498056) (lf 81367618846740) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 1007727) (lf 1117015865977405536)))) (node (node (node (node (lf 1335429) (lf 12080611344) (lf 1335429) (lf 1335429)) (node (lf 102816619602099) (lf 778248) (lf 102816619602099) (lf 102816619602099)) (node (lf 121510733439179) (lf 882798990016725028) (lf 121510733439179) (lf 121510733439179)) (lf 8658067521)) (node (node (lf 1207006482650996740) (lf 123155503644696) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 173731159212093) (lf 882810542942093372) (lf 173731159212093) (lf 173731159212093)) (node (lf 7852597349) (lf 882798993238163498) (lf 7852597349) (lf 7852597349)) (lf 3522863)) (node (node (lf 14429642887) (lf 1474624) (lf 14429642887) (lf 14429642887)) (node (lf 48933166948361) (lf 91262015537160) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129722662989) (lf 8707773033276978577468) (lf 62129722662989) (lf 62129722662989)) (lf 3178857)) (node (node (lf 1269911) (lf 1117004865827602496) (lf 1269911) (lf 1269911)) (node (lf 999912930287337614) (lf 7453232280287582666764) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528440295513) (lf 127557845188696) (lf 66528440295513) (lf 66528440295513)) (lf 13087146030))) (node (node (node (lf 2483134469) (lf 15033171984) (lf 2483134469) (lf 2483134469)) (node (lf 1499191) (lf 14966423564) (lf 1499191) (lf 1499191)) (node (lf 123709890977997) (lf 13153894436) (lf 123709890977997) (lf 123709890977997)) (lf 3178761)) (node (node (lf 1224988445433233416) (lf 109963242962990) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1597507) (lf 122608700784708) (lf 1597507) (lf 1597507)) (node (lf 7047274567) (lf 118759201898546) (lf 7047274567) (lf 7047274567)) (lf 3440961)) (node (node (lf 119307817394325) (lf 112162266546252) (lf 119307817394325) (lf 119307817394325)) (node (lf 99740291233317385855918146) (lf 1062947375842476040) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449731119) (lf 8117477227315245695044) (lf 7449731119) (lf 7449731119)) (lf 3539313)) (node (node (lf 15100813465) (lf 13422690376) (lf 15100813465) (lf 15100813465)) (node (lf 1089990970752647314) (lf 7453331359479384997900) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 136905708339416) (lf 13087719478))) (node (node (node (lf 13355901063) (lf 900818891721736216) (lf 13355901063) (lf 13355901063)) (node (lf 1107989974220062870) (lf 122609103093796) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12987084341976450695200) (lf 950308) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3195157)) (node (node (lf 12013723795) (lf 1117002666804314158) (lf 12013723795) (lf 12013723795)) (node (lf 125907840311429) (lf 14496292952) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454227529) (lf 990899676335603768) (lf 62129454227529) (lf 62129454227529)) (lf 3391821)) (node (node (lf 12550627467) (lf 123157382922336) (lf 12550627467) (lf 12550627467)) (node (lf 51132458688581) (lf 107759924707336) (lf 51132458688581) (lf 51132458688581)) (node (lf 8255332403) (lf 1062957271984472132) (lf 8255332403) (lf 8255332403)) (lf 3473791)) (node (node (lf 10847144912192639614982) (lf 13825343566) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9076798001593970114710) (lf 115458116829196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68727732084797) (lf 13691805772))) (node (node (node (lf 5033517067) (lf 102264782405656) (lf 5033517067) (lf 5033517067)) (node (lf 67623924949019) (lf 1004410480989077554) (lf 67623924949019) (lf 67623924949019)) (node (lf 106994141370981130044981282) (lf 882796794214907942) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309861)) (node (node (lf 12147957909) (lf 918834391621926966) (lf 12147957909) (lf 12147957909)) (node (lf 127008023060679) (lf 127556167565416) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742795) (lf 15570108472) (lf 7315742795) (lf 7315742795)) (lf 3293529)) (node (node (lf 14832607373) (lf 136351656640566) (lf 14832607373) (lf 14832607373)) (node (lf 130305886871693) (lf 972892974139195400) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147447) (lf 1044943972986585158) (lf 8121147447) (lf 8121147447)) (lf 107214464548888)) (node (node (lf 1548459) (lf 1008923971792142422) (lf 1548459) (lf 1548459)) (node (lf 123709622509721) (lf 91269397528596) (lf 123709622509721) (lf 123709622509721)) (lf 2105591) (lf 83567178874896)))) (node (node (node (node (lf 1597575) (lf 1116992771199516688) (lf 1597575) (lf 1597575)) (node (lf 133603213631667) (lf 12818743304) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191345281055680184474) (lf 11945787428) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8657969249)) (node (node (lf 1155205) (lf 8265105198911463276568) (lf 1155205) (lf 1155205)) (node (lf 1548469) (lf 891820491177246788) (lf 1548469) (lf 1548469)) (node (lf 7315693637) (lf 111062083518506) (lf 7315693637) (lf 7315693637)) (lf 3424567)) (node (node (lf 31337759301641) (lf 12080611392) (lf 31337759301641) (lf 31337759301641)) (node (lf 119310502125765) (lf 294920) (lf 119310502125765) (lf 119310502125765)) (node (lf 13429788193594314408012) (lf 127555966140476) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3342697)) (node (node (lf 1564823) (lf 1015872) (lf 1564823) (lf 1564823)) (node (lf 1728595) (lf 97865930522636) (lf 1728595) (lf 1728595)) (node (lf 66528306077785) (lf 129757136912476) (lf 66528306077785) (lf 66528306077785)) (lf 109964250480712))) (node (node (node (lf 4630814725) (lf 136347764326416) (lf 4630814725) (lf 4630814725)) (node (lf 65424767508503) (lf 1062972117002059788) (lf 65424767508503) (lf 65424767508503)) (node (lf 123160135155916) (lf 107759924707364) (lf 123160135155916) (lf 123160135155916)) (lf 3326217)) (node (node (lf 1204243) (lf 123157382692910) (lf 1204243) (lf 1204243)) (node (lf 680003) (lf 14966898758) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 882808885621522488) (lf 16040927463) (lf 16040927463)) (lf 3547567)) (node (node (lf 118757524684948) (lf 113261778174030) (lf 118757524684948) (lf 118757524684948)) (node (lf 113813212455051) (lf 458760) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129856946281) (lf 120959433146436) (lf 62129856946281) (lf 62129856946281)) (lf 3309941)) (node (node (lf 417827) (lf 9150548940839411433544) (lf 417827) (lf 417827)) (node (lf 103366625961301253300994070) (lf 107761535320076) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 8389615731) (lf 900827140340645946))) (node (node (node (lf 40133852209159) (lf 963869286505037848) (lf 40133852209159) (lf 40133852209159)) (node (lf 66524279136281) (lf 127556167467044) (lf 66524279136281) (lf 66524279136281)) (node (lf 1153045214564942040) (lf 118755041148964) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3424537)) (node (node (lf 14161436819) (lf 14362001454) (lf 14161436819) (lf 14161436819)) (node (lf 1026930679425286276) (lf 14967079004) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196222757368004680) (lf 945864778902454328) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3490127)) (node (node (lf 12684845205) (lf 918834384642506806) (lf 12684845205) (lf 12684845205)) (node (lf 51132458688525) (lf 1044943972181000200) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846315731) (lf 118760544075846) (lf 16846315731) (lf 16846315731)) (lf 107212584452112)) (node (node (lf 1035927981061849222) (lf 14362214486) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53332287348761) (lf 129751768203276) (lf 53332287348761) (lf 53332287348761)) (lf 70926889558077) (lf 14631329882))) (node (node (node (lf 11476787339) (lf 1008889885857677336) (lf 11476787339) (lf 11476787339)) (node (lf 138001394393259) (lf 11946156082) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876163) (lf 8707755006783841157158) (lf 1876163) (lf 1876163)) (lf 3227943)) (node (node (lf 1237015) (lf 1116992775226589238) (lf 1237015) (lf 1237015)) (node (lf 7896134315035445444742) (lf 882782497342062600) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040960235) (lf 120954064437304) (lf 16040960235) (lf 16040960235)) (lf 3342685)) (node (node (lf 990895282853200012) (lf 1116992771468492854) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 130306960629901) (lf 1062970465587003400) (lf 130306960629901) (lf 130306960629901)) (node (lf 16712130803) (lf 127556905664586) (lf 16712130803) (lf 16712130803)) (lf 963859940656201752)) (node (node (lf 1941693) (lf 1117015860944175200) (lf 1941693) (lf 1941693)) (node (lf 136904298930377) (lf 108861583835156) (lf 136904298930377) (lf 136904298930377)) (lf 2056439) (lf 1116976278524854288))))) (node (node (node (node (node (lf 90119) (lf 102266661453840) (lf 90119) (lf 90119)) (node (lf 11142328850567594852390) (lf 105014769303560) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1008925627905540248) (lf 127553281785876) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1958111)) (node (node (lf 7453250302387237781643) (lf 7896107267041817853976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9224227824150620029082) (lf 103360468844600) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 129753513033766) (lf 1990891) (lf 1990891)) (lf 3244331)) (node (node (lf 10268893331) (lf 12483723322) (lf 10268893331) (lf 10268893331)) (node (lf 48933166964805) (lf 1062926485121237000) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943787) (lf 7969876248729490063420) (lf 16040943787) (lf 16040943787)) (lf 3490145)) (node (node (lf 188431) (lf 123157785346106) (lf 188431) (lf 188431)) (node (lf 1695823) (lf 81373255860236) (lf 1695823) (lf 1695823)) (node (lf 16577880247) (lf 8707908148962381332554) (lf 16577880247) (lf 16577880247)) (lf 13087703086))) (node (node (node (lf 7158066364012550996100) (lf 123151745286160) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8929061900174174208146) (lf 860285394758287372) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53332555817037) (lf 118753161838628) (lf 53332555817037) (lf 53332555817037)) (lf 3162371)) (node (node (lf 3154255887) (lf 1008889887736987672) (lf 3154255887) (lf 3154255887)) (node (lf 516143) (lf 14966882372) (lf 516143) (lf 516143)) (node (lf 15906709733) (lf 11409457194) (lf 15906709733) (lf 15906709733)) (lf 3359035)) (node (node (lf 31338296188937) (lf 1008916279774150728) (lf 31338296188937) (lf 31338296188937)) (node (lf 127556839325892) (lf 882796790993436680) (lf 127556839325892) (lf 127556839325892)) (node (lf 130307833233612) (lf 1044938475428446268) (lf 130307833233612) (lf 130307833233612)) (lf 3285391)) (node (node (lf 4362346521) (lf 136347495825472) (lf 4362346521) (lf 4362346521)) (node (lf 102158438020456222074355730) (lf 945832893065134092) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 113643749955258445950812216) (lf 8560262143176444936274) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 117659825102934))) (node (node (node (lf 1105927) (lf 10200924184) (lf 1105927) (lf 1105927)) (node (lf 93696104730989123407757334) (lf 14966489108) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843423) (lf 972888576092618788) (lf 1843423) (lf 1843423)) (lf 3326221)) (node (node (lf 5570256915) (lf 12214255662) (lf 5570256915) (lf 5570256915)) (node (lf 1613893) (lf 13557555274) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 1062952873400696888) (lf 16040911015) (lf 16040911015)) (lf 3342661)) (node (node (lf 6107389979) (lf 1474672) (lf 6107389979) (lf 6107389979)) (node (lf 129207314768011) (lf 12616957960) (lf 129207314768011) (lf 129207314768011)) (node (lf 1657395039200723048) (lf 8117540277710028996676) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3539321)) (node (node (lf 160535408844834) (lf 119860458373196) (lf 160535408844834) (lf 160535408844834)) (node (lf 119311441748119) (lf 108861046964236) (lf 119311441748119) (lf 119311441748119)) (lf 16846315739) (lf 963880284506996808))) (node (node (node (lf 9740205143286557491204) (lf 819738699360550936) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1405189058732695576) (lf 909832139498405930) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 843877) (lf 7231889380094826070054) (lf 843877) (lf 843877)) (lf 3473695)) (node (node (lf 1243006692703223812) (lf 1015854) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 98531217821735768226848834) (lf 15839256684) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16712016101) (lf 972888576092618808) (lf 16712016101) (lf 16712016101)) (lf 3359063)) (node (node (lf 12684894357) (lf 109963377180726) (lf 12684894357) (lf 12684894357)) (node (lf 59929625468941) (lf 1062960569982205960) (lf 59929625468941) (lf 59929625468941)) (node (lf 13724936103172250681444) (lf 7969939304621831503942) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 107214866432016)) (node (node (lf 58827831894059) (lf 14630748250) (lf 58827831894059) (lf 58827831894059)) (node (lf 53332287234073) (lf 8707854071681992327180) (lf 53332287234073) (lf 53332287234073)) (lf 114852675792889672658419804) (lf 16644595832)))) (node (node (node (node (lf 1106053) (lf 1474576) (lf 1106053) (lf 1106053)) (node (lf 11289920815357227327522) (lf 108864469516296) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1117015867454455960) (lf 882796790993436708) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 8658067577)) (node (node (lf 9887797105876965343236) (lf 9150503878454858579992) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 68723839311931) (lf 778296) (lf 68723839311931) (lf 68723839311931)) (node (lf 8929278100447367282850) (lf 7453367404769078444074) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440943)) (node (node (lf 12282159251) (lf 109963242963008) (lf 12282159251) (lf 12282159251)) (node (lf 48933166964745) (lf 9932275720) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444023324234301610) (lf 108864268189756) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195235)) (node (node (lf 1319055) (lf 1117002666804314176) (lf 1319055) (lf 1319055)) (node (lf 113813078204559) (lf 972854491231846412) (lf 113813078204559) (lf 113813078204559)) (node (lf 2039929) (lf 129756465823826) (lf 2039929) (lf 2039929)) (lf 113262784528430))) (node (node (node (lf 2483101701) (lf 109959484866576) (lf 2483101701) (lf 2483101701)) (node (lf 12617949362) (lf 909832137485139980) (lf 12617949362) (lf 12617949362)) (node (lf 12839492374438441861196) (lf 12616957988) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 3293443)) (node (node (lf 13892706439) (lf 100067638165550) (lf 13892706439) (lf 13892706439)) (node (lf 96718788228421268288241696) (lf 1062957277017636932) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892455) (lf 8707746006181656166450) (lf 1892455) (lf 1892455)) (lf 3350935)) (node (node (lf 84628054252200188107210772) (lf 13691682892) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1663051) (lf 882798990016725000) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 8707755023276515573828) (lf 7584211023) (lf 7584211023)) (lf 3457393)) (node (node (lf 6510092321) (lf 117661166649416) (lf 6510092321) (lf 6510092321)) (node (lf 1089990970954113218) (lf 1062926485121597452) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1153058410315186392) (lf 1062968267100749912) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 12080930940))) (node (node (node (lf 11208351879) (lf 819754098428919832) (lf 11208351879) (lf 11208351879)) (node (lf 855784546461073558) (lf 122608700391460) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1843297) (lf 14764703780) (lf 1843297) (lf 1843297)) (lf 3490065)) (node (node (lf 10403094675) (lf 524334) (lf 10403094675) (lf 10403094675)) (node (lf 125907840344261) (lf 14093639762) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 13153894456) (lf 1908841) (lf 1908841)) (lf 3490121)) (node (node (lf 1794203) (lf 117659824783446) (lf 1794203) (lf 1794203)) (node (lf 8634058123378647646346) (lf 945863679390810120) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7852679251) (lf 8707854102468317904964) (lf 7852679251) (lf 7852679251)) (lf 3416479)) (node (node (lf 1368103) (lf 13691224140) (lf 1368103) (lf 1368103)) (node (lf 8191327264458147414166) (lf 7969903243938975268876) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16846119099) (lf 1117002671837872200))) (node (node (node (lf 2885787659) (lf 819738702581776408) (lf 2885787659) (lf 2885787659)) (node (lf 67624059232299) (lf 1062954526829281322) (lf 67624059232299) (lf 67624059232299)) (node (lf 942183) (lf 107763280150566) (lf 942183) (lf 942183)) (lf 3195173)) (node (node (lf 99516071190675) (lf 837769598329110582) (lf 99516071190675) (lf 99516071190675)) (node (lf 98531217821735768159698950) (lf 950367) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 111058459639864) (lf 1925227) (lf 1925227)) (lf 3539287)) (node (node (lf 12684796045) (lf 117659958689846) (lf 12684796045) (lf 12684796045)) (node (lf 130305886871749) (lf 15570108424) (lf 130305886871749) (lf 130305886871749)) (node (lf 1675407239156768868) (lf 972886378948526150) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 13087146000)) (node (node (lf 15772115115) (lf 16643981424) (lf 15772115115) (lf 15772115115)) (node (lf 12691900407449987383320) (lf 882786895388770324) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 974959) (lf 123158389555296)))) (node (node (node (node (lf 1138823) (lf 100059853537296) (lf 1138823) (lf 1138823)) (node (lf 100617462112403) (lf 1826824) (lf 100617462112403) (lf 100617462112403)) (node (lf 138003542139091) (lf 891806189405683748) (lf 138003542139091) (lf 138003542139091)) (lf 8658034801)) (node (node (lf 1155211) (lf 10201464856) (lf 1155211) (lf 1155211)) (node (lf 12685107381) (lf 12616982588) (lf 12685107381) (lf 12685107381)) (node (lf 7047258181) (lf 7748524317148222898218) (lf 7047258181) (lf 7047258181)) (lf 3162419)) (node (node (lf 14429905047) (lf 123157382692928) (lf 14429905047) (lf 14429905047)) (node (lf 57729259970569) (lf 3758391304) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930637) (lf 115461338054716) (lf 68727060930637) (lf 68727060930637)) (lf 3211625)) (node (node (lf 1269903) (lf 15033172032) (lf 1269903) (lf 1269903)) (node (lf 1071978770998050958) (lf 91268860657676) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528440295481) (lf 129756868477016) (lf 66528440295481) (lf 66528440295481)) (lf 100067639058486))) (node (node (node (lf 4630618117) (lf 917520) (lf 4630618117) (lf 4630618117)) (node (lf 31339772796967) (lf 1004421473555382284) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101305051) (lf 972885277557686308) (lf 15101305051) (lf 15101305051)) (lf 3211529)) (node (node (lf 1224996691971784716) (lf 112162266251310) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 565315) (lf 909835989198389318) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 120958225186866) (lf 7047274535) (lf 7047274535)) (lf 3473729)) (node (node (lf 87971199107220) (lf 112162266644556) (lf 87971199107220) (lf 87971199107220)) (node (lf 99740291179273090748661770) (lf 103358120001544) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943823) (lf 8707773037675025088580) (lf 16040943823) (lf 16040943823)) (lf 3178869)) (node (node (lf 303139) (lf 136352864600136) (lf 303139) (lf 303139)) (node (lf 8929206034056095482002) (lf 103363488743436) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1153058410315186392) (lf 963877534855512118))) (node (node (node (lf 13356032135) (lf 918833290231250968) (lf 13356032135) (lf 13356032135)) (node (lf 9076653868811560468630) (lf 1564708) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450662432) (lf 990910671452045348) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3277077)) (node (node (lf 14161207443) (lf 109959484866606) (lf 14161207443) (lf 14161207443)) (node (lf 1026932878649893058) (lf 14967046232) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 66528037642313) (lf 1062957271447273528) (lf 66528037642313) (lf 66528037642313)) (lf 3490125)) (node (node (lf 14698111115) (lf 12080611440) (lf 14698111115) (lf 14698111115)) (node (lf 59928551710789) (lf 13288128520) (lf 59928551710789) (lf 59928551710789)) (node (lf 7718199347) (lf 111063962566726) (lf 7718199347) (lf 7718199347)) (lf 3506559)) (node (node (lf 12282290311) (lf 136353267253326) (lf 12282290311) (lf 12282290311)) (node (lf 1777753) (lf 118756651761676) (lf 1777753) (lf 1777753)) (lf 68727732019293) (lf 13826023502))) (node (node (node (lf 9597722763) (lf 900803493190172696) (lf 9597722763) (lf 9597722763)) (node (lf 94905178124558541550665754) (lf 891817741525762098) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 108862791794726) (lf 1892581) (lf 1892581)) (lf 3326245)) (node (node (lf 99516071190661) (lf 12215287862) (lf 99516071190661) (lf 99516071190661)) (node (lf 118210990497927) (lf 129755190820972) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315742763) (lf 15838576696) (lf 7315742763) (lf 7315742763)) (lf 3178845)) (node (node (lf 846764701211852940) (lf 9150593966940080570422) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 130306960629957) (lf 1044950569250865160) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986896951) (lf 115462277578826) (lf 7986896951) (lf 7986896951)) (lf 900827138058944536)) (node (node (lf 1400973) (lf 9150593984532266614870) (lf 1400973) (lf 1400973)) (node (lf 136903762043081) (lf 9932570644) (lf 136903762043081) (lf 136903762043081)) (lf 2105583) (lf 900803493189845008)))) (node (node (node (node (lf 1204363) (lf 100063880069136) (lf 1204363) (lf 1204363)) (node (lf 133602945163411) (lf 14966226952) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029675162) (lf 103358120001572) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8657969217)) (node (node (lf 13758472325) (lf 963853890657894424) (lf 13758472325) (lf 13758472325)) (node (lf 1564735) (lf 1004413780731969604) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 115460130095146) (lf 7315693605) (lf 7315693605)) (lf 3178809)) (node (node (lf 18143619751945) (lf 918844287226576968) (lf 18143619751945) (lf 18143619751945)) (node (lf 128106595147973) (lf 115454224138248) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429788191944845590604) (lf 129754989428796) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3178861)) (node (node (lf 1826967) (lf 119855089664064) (lf 1826967) (lf 1826967)) (node (lf 63227757748243) (lf 8707664920497642422284) (lf 63227757748243) (lf 63227757748243)) (node (lf 66528306077753) (lf 14764900444) (lf 66528306077753) (lf 66528306077753)) (lf 112163273736268))) (node (node (node (lf 10000375941) (lf 98966247424024) (lf 10000375941) (lf 10000375941)) (node (lf 30239992635415) (lf 882810540257738772) (lf 30239992635415) (lf 30239992635415)) (node (lf 794719) (lf 13288128548) (lf 794719) (lf 794719)) (lf 3178765)) (node (node (lf 1543675923) (lf 12080513070) (lf 1543675923) (lf 1543675923)) (node (lf 1614019) (lf 1004418178912763974) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 12616958008) (lf 16577798375) (lf 16577798375)) (lf 3195205)) (node (node (lf 118757994471574) (lf 113261778272334) (lf 118757994471574) (lf 118757994471574)) (node (lf 129207314784459) (lf 115454224302088) (lf 129207314784459) (lf 129207314784459)) (node (lf 70926084186217) (lf 127556503011396) (lf 70926084186217) (lf 70926084186217)) (lf 3342709)) (node (node (lf 1368227) (lf 1008916275210747976) (lf 1368227) (lf 1368227)) (node (lf 103367511432038939215151126) (lf 7969876222341210996748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8389615723) (lf 13087752250))) (node (node (node (lf 13745036271621) (lf 1008905282778824728) (lf 13745036271621) (lf 13745036271621)) (node (lf 66524816023577) (lf 12818743332) (lf 66524816023577) (lf 66524816023577)) (node (lf 1013431976714764448) (lf 1062970465587003428) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3490073)) (node (node (lf 7748434236364146507923) (lf 14630469678) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1026932878448541828) (lf 15570821224) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282196226605860044872) (lf 972886377069330488) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3539279)) (node (node (lf 14832328853) (lf 12214337590) (lf 14832328853) (lf 14832328853)) (node (lf 59928551710733) (lf 1062958370958917640) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846315699) (lf 120959567364166) (lf 16846315699) (lf 16846315699)) (lf 13086605328)) (node (node (lf 1908903) (lf 136353804124246) (lf 1908903) (lf 1908903)) (node (lf 66526426882121) (lf 9396191244) (lf 66526426882121) (lf 66526426882121)) (lf 68727329366109) (lf 15033983072))) (node (node (node (lf 13624270987) (lf 83570400428056) (lf 13624270987) (lf 13624270987)) (node (lf 102816351084699) (lf 945860937054306354) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 891803993469665318) (lf 1876131) (lf 1876131)) (lf 3260711)) (node (node (lf 3691192343) (lf 100067638738998) (lf 3691192343) (lf 3691192343)) (node (lf 8486430125394151096454) (lf 909804095508938760) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 1062977062656868408) (lf 16846266603) (lf 16846266603)) (lf 3318163)) (node (node (lf 990895282450497676) (lf 900822184887844922) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 990904631520952460) (lf 1062977062656868360) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712130791) (lf 129755928952906) (lf 16712130791) (lf 16712130791)) (lf 963877532842246168)) (node (node (lf 1941645) (lf 136347764326512) (lf 1941645) (lf 1941645)) (node (lf 123709622395033) (lf 111060607123476) (lf 123709622395033) (lf 123709622395033)) (lf 2056431) (lf 83571205406736))))))
set_option maxRecDepth 524288 in
private def p23404 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15841db4e3b858638ea709c2b71c253a1e24f8e1c9c1b070c7064e29857238a2708c0411c2138b615f8e2c9bf30afc6fc42dd89520b721cdc44d07350b6e15f82da85af0afc16b435185860d421a5c2c306950d261618348872b11341ca4393889a0e4a1ccc44d07310946155825084ab0aac12a42578556095a1d7c2c5075d0a2e154828a850b0aa4142428385520a0a0eec1bf03b908860e18220844b070c11243b1858a0ec2180c2c106010f5622583d487a7112c1e943d188960f42127c2ab049d094e15582528453070c11442238386088a113c1c3044d07ce0e081f286070b0418142ff85820bfa17dc2c105f50bf616082fc869b0b0c1a6434f85860d3a1dac2c507690f3622583cc879f112c1e74461888e1182211c4490845107e224841e883b112420e4421889210826e6c2c31b99117e223845e88bb111c22e4463888e118a73dc2c11cf5381e2258e068303070c0c04e158556385232ec7450cb9198e33181889d0b05740d146ed8e121bb234ec7450d393a0e0a681769d0315ac16586c50e7939fe32c873c8997132c26185b08e2f12ac38b4e7d836a0ffc09f4e7b80ae133418142cb856e0b2a229c43f0c42114a6dfc1551b7d0ece16283b29ceb06bc73a4457887e115a73cc2ab0216093a3a1c7450e850ece2b083b29cef052c04b8176876703741d94e75887e18842298e31056139ce161850d091d383e0208e0e850f0aa41434e718316065409b42df86da0b7a737c193033e04da736cdfd036206540bd4e6b81a60ed2734c44b088e1022733c4cb098e182a108c1bd042137f60d881369adb0b1406983b29a930b141d9463b8dfe18ea346cdfd0d192f9e053820a85130aa41444bd3829a05f25e8c49709b92f060dd806f03d52eee5dd8d49062234b25ddc317061635b24ddc3eb137523f61f183dd07c22702431c86311fa2f041ab8be691fb218c47e83551789246e18b8497059523f61ad886397a62f441b08bba909f213c43188f104be23f2431c25904ba246a427c863109e096c4294e658bfa17cc2db4e6386ba0d646a74e5b806e396a730c18b1cbf065409c4e5d837601d40f54e5b893a0b32362c6ff0d891c460c58195027d1a1e06280391c12196e32b80e68cb31bfc32c464d8d5e196a2bbc48109061742081c1ad0c3a10fc29882a7014e09a438087050ea61cc4330868d0ea219343978e59041602dc05c85450a8e078c25b804900de00ac27b849303d61a2c34386ff0e8218bc388867d001a11d40ea81030aee06242f881430b760a2272cc531054e029c1044e57887e187422a4db9812e36e402780269cab126c729c02f0391394624d85e10a3d07a624f84f7037601bc70e81e91c9f1a143364e4d80ea07a234bc7490d2d05060a08d41094236920a0c49b093a350a09ec13d031a05021dbc0dd076d091615282449c970f744464e2f854238ba10fc0271bb2087c1294e499a760d945eb4e4780f60d2a722c7530d19390e086813e9c83141429d4e3d9c7e350471e8d309c7f38fc1ac835717b938fe6bf836517990086284834d069200842e3848e96c72d345b8835716c538f61af8357177938ee03d834e9c732d345b88365160138de71b8d4106c62f7271bc36106ce2ef271acbd91b3a0d9469e4e33887e06bc71784551c631ae4383c7090e0d38be0d782b29c5b010c16d41818ac20374112417f82fe062c0c04e2b818603a20e5c499039538a625d804d05d9389e0e48e2580ca18de337874b0c6d16e60db866d039516d62dc85f50b69388e39086709c43177c1b3851e9c3f177c2b641c7836e071a70ec1b7006a073270dc1b102751b06164851f0d821c863a087209c3317842b646318d8a18c470bc675039118b6316873b0ad938562c6811704a5384e250803b05993846245847b1c1f0de416f4e0d8abe173c1134e0b818a03a2704c4a30399381e2c6811707a1381607486578ce61c9c32b4df980820b6a232c44708c914862d585ad0c1514761618df888d31484234851c9c0713d41ad851e9bf31434042834c85bb0afc19182dc800b00140018e02819f033c06681a28cf313746fc867885b30afc16c4db982b6059404b81a3019a06fc013815b02ca36e2701c55104211a0e0858136872f11341cb46338c661a0a700c6810d9b1bfc3664dff8be2151c3a88dfd8ea61ca2368c7490da11b2615f82de8c5318a43644dfb8d9237e63a487149bef0dec6294df583fe316a60cc4f709ea3062342c7490d0937ce08681a29be312d4175471786ee0b7a315c62b0e2d159626e846f0ac91a6e316869a8d9718ac3654def857e0b726f6c6110a8d19ee3a5867a9bd700bc6f4c02b1719379e3a486789bcb19e43a4869e8d331a646f1c7410d0d378625b84dc9bbf1c146eec7310c99376e0888115004d3766089810f004d041e0848107004d375e05380b885630a841584dd5831a06540be4dd39ba633541ac8ce89ba70d741b18ccc9ba306c46e7c10b027d37360a5814f069d372e6e58ced06ca33326e5c35f06b2335a6e4c3651a05371e0df801d090a07726e2c18f032e05f25adc309062e0c4c5ad41c9836e07226e1c1bf090608740ee4dc18b4a04a44474dbf8bf617cc0f682889b7b17ec2f9814d050d36ee0278db980a6068a5c1cdb71b7200ac0178b829b7336dc584803515f136de016803300722bea6dac1af055d) (q (ReplayFast.packedGroup 6 0xc4425a8f5780960a927aac03901ce195c0e44bd1861212d45e84f53878635b27a8c3c306423d3e26083009e9b034c07d4f4b839215ac38986729e9315442b54f478a6215126c2c3e31b093d1615185c30cd53d0e0c781971e213d06487828f12053ade30f81ab1d6d3cfe1d683d49dc7157c77145e98b8617a279ec03903893cee29885469e73043409c4f37805e128c79ac0670c6f18dc0e44f338c4616ca798c62308b93cbe74d82b284ef170c13b4f2b8c2610a41764331866235ea2bdc621048f06b422b41058af604141234d85820215cc1df4cff8cee199a4fbc72f0be1085e6ec8027042e094a4dec25d01fe15d412349bb937633fc2d08db2937716742d28d0091fb0f8c4ed489d91fa229444483df113923f647e89bb13ed22867958898910f221c1f388a09117045c1ea4887911626f41f4888691170f6c1ee888a91430f941ec88a09b0705240bb4d3590c61d2c69a83651b09036e06d80d703452f8e6c18be306b2352a796c3e7136d3cae1f288849e53053414c81769e4f0aa40a681a29e4b10dc2314f23829a0a2219fc14f067e1082777c0631ddd3a7e0a580ad1d3d3c260828f089e43010c07d46bf8d7e0b2274cc1af1d313c7e0d98bd29e3b06ac72c861f1c8a1ac41594eed8cd63bb278dcddf016d3c6602481d48263018c0984f178b8217a278ac5fd0b0e16346b6841e9c1b17f47068252821f043c1274f1381460a6c5e94f11814605da787c0d104413c3608b83d29e170b14161841c9e1315ec1224f078682055c2104f0586763c1236fc6610dbd3c162f985f70842065c1cb46538cba194a781c2a30d4e18bc13b80fd041a094a780c6470d8d1afe26e862b0d7d3bfe02087169dfb17340f782889dcb0aa47724efb8cba1ad41594ef9829e10dc0be4ef787e20eba77ace451cb23bce0f182009d8f3b1c1654dd78a2e375a778c1490296009a777c0ff02613bb639485449dd707cc1004ee98b0a182a773c3310a6a0e22772c5c9050e3b8e2ad860a9dc314d41044edf89ba3b76315866e9db71ae438384569db300dc0494ed79c8a396276ac5cd0511375e05385311bad3b4e05380b69be7112c6f94ed18c2a0ac42f487270d653b3e07980ed004d3b3603180b88c83024c26e862b0c813a960a78ea49d2b06bc74a4e639cc61512765c32f07113b2602082d89d8f19dc3634ec59c8a1922761c19b026d0abe157865f02613b066ec82549d7f02ac1c54ebd8b9e108a75dc10b04a53a462978e909d7302a41c583110a8d3ade1588e9b016d3ad60c7819b02713ace08582549d6312ac16b4eaf820204c2756c1b30876118a755c14f08413aa629783889d4f13341804ea586761082751c49f1d0e3a86711851e9d3f0cf404345eb867605642e784208a930bc41ca45438a9217ac2a14e9d8c3e0ac274dc64f0d713a6631082b09d2f1c1c3494e958c420ac4749ce3105d93a4605483889d1f1cbc2a34e8d8a5e0b8c1c54e818d761cd2731ce4d08ad197e32f86b89cb70bb4726c7070e6538de29a820a9c6b02e432885469c670d6461a4e2b833604fa713c7270e0538867448e1f9bbe02e2704c66b0e0137c60c4870c9baf02dc2a286518ca21cd26dcc4a11d0136d617883d297cf02a405c491b81ba158411341038552040a3acc03f1b71087e155821e8d830adc3604565892a15923abc02f1c4d1d5624d8e1e8ea7128c70c4751893638823a7c2a11c651d3671b8e348e970d7c731474986ca396a3a2c03112350b7e16182de8e830a9c5f34687836e1a1a39dc4fb1c991cc615c8df08e1300e470446ff894607220e5c1b70395008616180208dbb00ec71541c5836e0712159c2a105650826153820883d706ec0f544558356375a176c43f08a90b9e15c82e6854b0ae41764247854a091a0eac1b903a9074e0dc81d283a306e40e8420b854e082a102c2a704090cde15d8336840f0a9c1034213837a084a107c1bd041d1af61508db4855f0a8415742ad85420ab2164c2b705910b3615b82cc87470af41d142e985720ba2175c2b905d50bbe15c82ee87430af41d043a7857a0e9a1c4c4450711198635e86608d771af435d46958d7a1a52328c6bd0ca1062638481888daf1c2436b46cf8e121b72327c7090c9d1abe38486ce8cbf1c2432f46ad8d5e1ab233bc6af0ced191e35786468c7b1abc31e400d8dfe003237dc6ff0df51bd637f86f48c8b1bfc32246e38dfe1b8a397c7310e5d1b6e39886da8d231cc434846e98e8a1ba2065c74f01951c9e3a7874c8dab1d3c36a466b8ea619aa317c7530c5d1b9e3a986e68db31d4c36c46a78ea61a9a389c7270e751be639386f88de71c9c37946ab8e4e1aaa351c7270d451aa63a086a88c871d0432146f18e961bc2350c74b0d4119a63a486688c4f1d2431346e18e921b822f8c7550be11c3e3ac85f08e1b1d5c2f8466b8ea217c223ac70f08e919a638684748ccf1c4c23a41898cd20622332c6670311198633581888ca719940c4462f8cc20622065c65301950036317800c8c4f189c00641cd836e126c0e64e8b80861b2213bc2a304ed0efe22183be877b110c1de43c188860f021c5c44507150ce615d8338866b0aec19a43a5857a0e92228c43f08a11c5e15f871688a706bc2294e0f857e383a739c1c11ce539ae1628e6a9d1306b472b4e2f8c4238ba72ec4fb1cb9391e1618e46876f) (ReplayFast.packedGroup 6 0x163444546a983920a4c354867094bf00d40178afc94bb07b40aa8282949b07240ea8a438cf619ba51fc4151cd528e62528a2f807a0722513c7f30e191d1e11b82648b4f186c2d387470d760aca500c61b05651bae3758a568ea3379c0e946eb8dd612942518ab28dd71d445008a43144e163c375803d05520aac0e486750ce61964389856b0a9608a405e80e8945300f47c64a27807a3dc415581c90cea196470580eb1526046c4278a0b853a08ca375c03d0dd6282670281c8940f120c23d84ec92bf097412f895e94031d445148a3f03fe2abc50081fb1529280601c8f711552072433987131566153c70c475185520aac52f8f0f0a9608ac3a88a29038e19cc3898a95156607fc3a98aae8ea300f43a889599f161cfa420c25b04be21023a8ca5f0a961d442b58aec908715540d04751807a072433a86c514be11ec24182cb060a163c0d081cf09da07822d1c59f0ad515560e781e089b719d414fc6591c1509d633b81ca837b13dc3a841a1942606f45738a57144e126453181c70cda18a451c866f0c5619d4362863b0d0a3e4c55c84b504ea06dc0d083110096282c26d84dd05d6019455186170a5e0dbc525873b158d09d60de8ae703f229a20dec2750aaa298c7c98ab914d213dc0de427594c63e4c55c8ac709ea06f60de8a7b144e12d415c8a57093206dc0e3866d0cea19a431d854b14be290c01c8a8d142604841888a1c837b295c5138499034228bc50481bd06e20de40e486710e4209d45638ad91c06177c5764275941206840de837b15cd06f65268a2f14ae289c24c82a9053e0aac0e4866d0cea19bc314863b0c56281c15c84b51402284c54683110096019c0de84dd09b60a9408d825f04ba163c2b985a310863d944ac82751ecd281e5038a62949b2b9c0d081f914d228bc52b8a2709320d4c0e486750c8a3d8c5184a09954628bc52b8a270932072452b8a27093206841a98a631f2619d43628a09059128e652b803d1546295c01a81a106f628c2517ca57005e284a505ca57005e06841a98a0a944f289c56f4a0b94160b22512c49f1ca5286625a84da941f003c6f7468b8d1628363228f629417289c5318f93062e0c2c560474582523cda0d0ca6303be068238dc48703e51bae0628f7115e506860d086eb0e36126424b8a4c8e372ab42528a5c8dd72b7c53181a10e36286450682b7007a072433a86c50e8a282a36dc6db0dd5282e38d8f93141e282c5174a0d8342289450681c8944b19bc3158a631f26068454e84b51472289426e4a6f8466297c1174a1994c606847c98a1914dd29c67c4871c94df29bc0d08ab2941b00bc5064a6f94c6068438d803d1efd281623b8a0494bf0aa41558a5181a208a2525cf470d1a1d02502c4810a4d1c6e5268a5d0e363e4c5288a4b14be167c5e8471b94ba1c6c36282b70e8a2812533c5fb0c0a16c2517c03d145e072250ec04b00cd282e50e859f1415299601c81211e69294e01b82c91e023d8a524c00f003203ea51cc59f151128be337862b17a1286650c8a9d144b0c445064a199f2628261848317141d18c631882c8940f3e4c55c45558552154e286808503e506f625a804b037a13dc0e4866d0cea19bc31486690c7618ac39882a50aae15542a9806709b613742978d850c2e1bb438641a194c63e4c15482ab034211dc248847908f612a425581dd008e005c00c81f30452281c50c830514122b0c57a8a8514be2bdc53882b9096a06f401784f7039219b43148669054a155c1dc8d4915e5282618282a9055608a40f98a0914ee29245408a6515060ae425a81b7005e13dc0e4866d0c5219a4152854f1449282655c8adf057215440de8305055207cc25a8a2f0c5219a4504873114de0e1c27a834d14cd28be3368a57143700bc0e54a09896a0ae45044a1994c60684155847703ba003c16c4a098c5219a439884fb09ee0e1c1a68acc940f287450d8a0f143228145038a0909ee0ae425a81b70aa219a433681c6945b13dc3344a2783be298a447c88f132b25b412c825d132906860d08a629447126476f81ca9443077c19547f3888a02ac0c446578fe6096c3fa42bb8186195a0d0cf93055218240d082ab0d920b5c0078011002600a4021804103ba120424184af09ca07cc15d83990699280e371867485770aa415582291406288415d80711486284c55c830514ae012c15482ab045206dc51186290c4e0a9406280c3144b0ee46a48a7e944719b479e4a2194822adc5338a1114a629e415c81bb00de012c0618f951e79280e51c8a21145a289c5178a031446289415c81bd0186012c03a81cb1f2b003433a4f9385563e46266805703b93e3e00b81dc9f1b18c41664f8b8cee0722392c7251f1319dc0e34f878252019a7c2c4a91d153e0e0388f818cea19140494f7f9d8e07227bec07509f60ce27bdc07101253de62ce856a918719cc389856690870aac461825d10853dde1bd86c89eeb0c8c7b9c4a905ad3dc615482ab1edf03742b082289edb14042934f6b83f608ca6fcc4a9064637e27b4c0410d910b7602182dc934f1c8428c408f9eba023a16dc37b05b5258e4d3825d12c53d9e29882070d2a1c3a7b2c29f023a049c7b3825d11a23d944144f67853e0aac46188171ecb029c72c86910cc93d8e03780929ec309ac7afc4f717813d7632186708caf039c32b81ca9eb712ac1bb82d69eb3))) (q (ReplayFast.packedGroup 6 0x3e766678b3d0616336a53cc30f1ac1000601a8a79000131f6639830b18f927e64fe88a907ba27e27cdc9ef1332096c4b94f9987be2242157c1a7055d3e5e1bc82d89f2b313461a831516392de65bc89ee9f2705641454f77963a3ddc61a4b79912e0fa44f44b5b96f22d6c5a84f8d80aa0f2418048a19e5a22827c5c6810d9a38a27bfc35f07113abe1f18eae9ef3015c17f4f77861630fa7b8c3e31c513d9e0168b189ecb0b8c1e04daf81a208925dac311062e34ba04ac4531c621af2048c59f1b5d000604a800101212ece5da835717652ee61ac8bb89e7f154406182129ddf03a400580928eb306fc3ac4a77806a29da10fc48b043d1b0624e86c085ef161417b45a3892a168a15dc0390575292e2988a4a9c2f06947774c41897a385a600cc4118012b8e0d68ae295eb00dc57a4ac1806e2b023f9c2a70fe53cb61f48f2c9dcf02ac7734ed383563b4a78dc4a51e35344e0898d1294bf00f452f4f3d8b0a3cfa792c1b31e490cfe21c833e9df306cc77c4ea588723a923a4c2b70e911c260db87088d7b188435e4f1b807a0b22786c4b5096e31da514c4a514513c06250831505953b7e20a834e85ef12342458ddb004e0bdc1e94eb98b1a3c32753c4bd097e182a122c57504893a3e0a7841e9cff06cc22f43a98b8e0ea2727c05505f938660ca818d02f10ea60a783a90872107a70bc4fd094e123a702c439076936ce02881a29a27075c12a4d0993da26e41f3889a9a07340c6848c41062234fa684cc011699340e6818c011691340e6208d2898b30c2461f4a0981862822620c31706163582600cb6f06122d5a3bfc1a7025d1df63be877f091d2ffe5ff836106ae344a5ffcd0906b6340a591c52f01521ae435b864f0d9e1cbc75c80b88a6f14dc2474ae3814e3c6c744474f8c421d3a56fc0a90a5e0e2a452c25b04b22292568c55104212b364d783dd13652a7e0628f54941300e4504473b836e1c24727873a941f283c17e4a838896113418e82fa81cf00e407346359bce18d2536c02f00923cd216dc4ab00820b6a52ac0411bdd28b60dd84931459104e2098a5a949f153c2b54413949e104c5754a4780921d5a209ca5508262b8c523836706ca2b745668aa6948f00d45238a0d941a19d252ac41315be29b2523c035148d293e2248413089a14041a8806b151200d4571849914f20d4c01a80928c8f0b3478080928827104c5758647159601c41af8f8114b62b8c5758647148f124c0e44647806a296a209c413148e2be45718a9f14aa191c24b8a4e94ab00dc52746478826291c54f8ad10d8e191c5418353012601c452a4ad1888e1124568835308792b4654f8af915c62ffc5274a9f95f22b8c2238449093200d421e835315a21b1c5ff8a9f00e2024c7ae8b2297ff0b2418b8a1695a300d413a49e59e020b22209ca4715262b4456e8acb08262ffc2fc8603089216c44f24bff95c62bc42cf8a908dbf1b7c1c44bfd81a2089a5b2ce4d0a892d762238449138f271c4e48429139d2c8e24c8e1c9627013425d82ea9623153c55b8e0a961701042558f7691fb0fa447e4b05888e11241bc843c8c5b18b43614af986ee2bde2558e8a95eb0d641664af380260ec256fc449089a1436042850d06a12b361b68ac3889211341a58349002211e436443b7889611241db4ac186c60b3255cc0d101f52ade73f856c9567094c12a8219155f07642474aad81563b82554ca9505d92a7632186388c6f18dc1594a959c9a151a31bce8f0d6d01a631b80689527112c2248a8d81a60ec21dbc2c5076d2a26224844d150b14041a44a83888e112421e4a818b9e05641444a7f80ae3a9a371c4951ef10e8e32c86e301ce0f8c1d141d3809a074a53cc6451c2d29de7028e868e7b06dc39e465b80862c3c5b98b1d0052196a3e1c50106991cf633b870885ab22341f489c885a714341a740098082010c25582d505a612a4004406d857a031c03686268c9b053c21e451b887a0b9e0a78422853f103c2c08406801300a4008800f05ce0a7c39e8b87181211e4248847717e2302c0e486710e4219b40db82bd0a9e00245ff84f506be19a428d84d3135900262a781c90cda1b84314834f069a10441c383a5074200241dc83010c9a2ff219bc07109ea0cda39ec49116222c245898af90a9e3a1c33987130ad6167c585429f80520a7c3e144db896a0c4402582ea853f136c14f873c89b7124426d854f0ad6298e2cf8c2489b7136c0e44667896e3c62319c6330ccd280e25a831109b91f0e2488c55018a00a4504433786be0cda326c3110e610b9e23c8477005200440078c0705ce368c014864d18b2196e0db84db0e111936248864c8777039c2b583a302360eea326c64d18a10e9e08d83a68c9b153c06281b70d0e1c2408d866d0ce61b8438983a30ad60eee1dc83a78b1e102a174c4f70392393c5e042e785ce0c041dc83bb05d22dfc1d38db287772fa458283a782460e9a174c0c50776048c17443bb818a0e9c631865b1d0d0e9e062854f07461b9432680e685cf0b9c6208d7516ba048c34342e7818a0eec173830f05d32e04591854f036e0e8c501870885cf0eec1eb839d0f8626b44d783cf021a22140918b7f17022c8c582835f05ce19d438442e787760f341e7860103360434173834d110a30040918b6485cf1b8c366838707360ba4173834f001211bc20883a69117) (q (ReplayFast.packedGroup 6 0x18347898925120617141468949102a243448e895183560ac2486c6b70e5e26e447389f109ae3cea2e2c40112920ffc4ab892b1df206cc231860d07ea135c48e890d1182253c4a882a10a623cec22185730b8a27da492c29d01ea05fa481c43b03663c4c1ff83f5124a240c4a3891509ae06cc231860d054222ec4a089070a623cec22185730b8627da481c43b03663c4c231860d12523d0448188b4924b10044a44903a0b6240c49285311fc61ac2591c1ab0c3e2c8c158505b921e202c0d58e9c8d1b14c4105868d12ed2eee29885450d1a082a4bbc61712ed1cb6297861709ae151c39687330dd22eea82ccf2f016d415e15f82c11a052eee3678bbaa0ab13042765053887639fa828c30100a20e5a526c2591499413e02182d8869314241a44dad8d9e1a4a54fc1b5080203ae311846481cb129454f400381d6000c0724d6f9b5a0c446b7504d832a066c04349a98c3a184c4d4415583da0552263c507098d1276252849c92f7185c4bd4fd58b0e3f52122c25d04893afe29a8ebe9e0300c47804fa98b1a3ea279ec1111e790cfe2e5833e8dbf111436f43a3818a0e8a816d02d1f85407667b8ba506ca333a7f7c363174923f647e901d13d523f647e8fee935f26cc4db83db135d412e2828348a08f411c694830d1a7d412669d836317ad411e18383131ac112f625e853aa08b0bc475c4ec79d8e27a27e0c355179905560aa90069f6f36346ad831116d12d9630e8b651f8115062a090269d8f3edc44b4e5b8c3a396c2a24e819d8e409a263c4c70a7515067408540a0873a74763ce812049318e51c84a5007a3b1a630c4a118c5127624e849718c1410624c849f094a354281fcc5306ae31126dcc54f1b7140f62a8856ca077153c2b64aa98c3a2aa2651cccf167a0c5c67a4b3199462cc281ccb471a3a0c5c6824e41893e1d5a5f9cbf30242309a1c6c38d1c8140de083813ea06b00ec6dc50338a9e159a66cc56119b12c3601c8b0ca063127c0e4502f8096012463b48a59f322292816c61d152940ae1fc8e42a05304dc09e810d08093ff60d3825f204d301606d83b092ef135c2a348a5910a3ff44db486d914a25dc12f886c914322846028894a04f187c1594631894a18c2434c25b04be21a2812c61f0a89408e7e08e4d9c9a150a76dcedb1c5d40860df81e09cc718747314feb93363fac43d501f835e3a6631084571c623a622a0c61f0a8140764ef83dd1131406e25b8a22a0330cec1ca50178c3e150480ace811d393fbe7f7889495673f7c5594aaf9fbe045c7d48fd5155d404e16082bf0651404616082bf06491b5636a870292ef22944bb4829905208ca4bec8ad04b225f27d7c35919c934de2628fae9a6b0c2c5df4863832a066c04381068e97218c69a874b06ce0d8c69b500f9236222a806c04d03a9402e67a859d19f140266788d990b3e3652803c297051140160d78456a0071c9c2f34cd981ba0ed25a2cb45061633627f6c9491012097c3f84fcf9a8635941858b72915f096c4574fcb9012252412d88049f4303d46fe4829852e3f2a40ec29d01ea08ca40bc5ff0c020a5c10a8fed050d1ff67d084648caf1ff432b825f04ba205a3fec8290ffa096440e4f2d83661192602c11b11423cb41f589b291d70f7447548e987d20f8c4744a5d85e601624fccb6b180a33c24fac5ff0c023f3a4d0c297042a2972451c40f19e1227e4fc89a1113e228a4d0c3e907c627d244fc3db113d25ee30c861b134121be437825b10fd258e4bd89629c4b00bc71281c498f7012c0248c7aa0032dac6ae83111b293ffe68982169fc7110c7f14ffd87c626ba7cccf9907c20fac4ef4f999f3222627fdc50703e53fe65b58d3b061635727fbcb6b1a760c5c6ca4c0582423012304c4770c11227600d8017001e075c6ec8058910f221c44e421f9a26087a42ac25f10a93fc624f80688c1311e429d46078c1217fc30385f71fe101e603c807703453fd602882fe977715cc1718bbb07813fce193832d07f20c0a7f8ce6703b93f9e0838fe7004d3fbe1ed88909fdb06541294f2d9e5a27aa7f5c3e9132d3fa637686b89fcf03bc09b4fe58906121c29d46538202194a7f1c5731e893f860a68299042a0a1a7efc1bf0386094268ac4bd09d914de29c85369a17086c1434bb99a2a2ee46854fdd8bee18042d84fdb87a20f3408a82fe9fb30b1416083cc9faf070c1628561091d3f5610c825282f3053c0bc4fd38162068a749c3d31d260f327e8cd4908453f3e211819507a93f360a784390841328e65183171921095e08b82569f9708a41184fc997b6167c5ef4fc796022f6c18b8bbc9f173e2c0e9497b84be09644bd4c5998b23142749c1110769316662c8c34848b03fc12246bd8c423a4c35e4fc58ae60f027e1c61d08ad3f0630e84509f7f39ec1934bbb830e0e2a5adcbbb16b53ef658e8c35062e31427ddc11503b93ee625a8a229f6f0f744ee4fb5807a0b327d1cfa316e13ece06781189f6309fc0d14069805e01a27d7c2f10a75194e329812e9b97372c5d78ba106ae2e8a67ec5e50bc233f27d6c5d30cd53eae0ac815107693ea608b82548ea31d4433646af8d5e1cca7d3c02f006a2c1a7d2cb711b420c446b14c99861632626b9c3e7048d2dfe5bf8d51061635ca318c03d0c61269e4d386709f4735041858d6283a712ec0e94fa1831a0f4a7cfc18d08c9) (ReplayFast.packedGroup 6 0x1fb43ef83d7202631ec71287da8f0b188430a87ee8aaf0b0416283cf031a3f642fa82bf08ca0c943c283d717c643d43e787768193155c0644e5f8362397c0bb4e2587b61f9a696c3d90f8930de30f85468fdb0f5c80887ed0ef61f141ef8a9f0fcd1dee61b877b07c21f1261bcc370fce0f5c8094c3787c61dea3f6c3d70fb62f8c3f68d2d186e1dea3e7c7cb07d21f3a61bd0eb0fbd1fb63ed83530fda0f5c16082c5079e06541618fd90bfa108c21e47ed87ae30dc3ed478587ae43d43c283e707d61fb23c2c3d717c643d43c083e50f0934ce1eb90d298f731ec1eb90f505820b141e78fd917c61e140c685f521d611943f64c7b87ae2f8c63d83e90ef531ee63d87de9a5b0f5c7ec85f51d5a1f5263dc3d7186f3f642fa82c1058a3e7c1e747d98a621f625f1c2c1058a43da5e7c58304a11a666f3900c81930324109c26b04261a6472e4b51829a0a0a3abcbe30eae34cc1af8bbe8eaf0d5c1b28bce803b0afc1608ff920220b045a8801d046a2dac6268d5d094a00c40e4866d1bce18c4025900d0eae1f043e6878d0c3e14c43a08a4b0d260d943278ed2803b2dac8088b510f66007461b8c478c62313261bc2c103be31ec2678031188e38940e287c10f9a1e340d586750c3e14c42a3863b0e6a019c35d8259204d007600e848503ba07825a8c2bf19a61f0415f8c37057e2d441608d2d009640440178e25038a1f343c686750c76287412c825f0f661f3c76e8583152a3ccc3e54df58bfa17cc2d94c47857e0b0c61b8c4706b20d5c6fa8b8ea01b12ec8065101814e06b405b50ff8876028c1bf429f880e0a7c1ea50fd835a396a809c4eb20251db63b2888b0ed943ee1ab8d7aa1f314bc73150f7821a0f3a87ac5811fb143ce10a822ea1e310dc78550ef8b020fcc7ec4f0b829e3c2a876c229045d43ae1f483dd21d61f9c2c087daa1d70f5c1ee8fd90fb543a610a909aa1cf1ed444587da82930524078817aa1cb145c72d50e383623c9a0bcc1b102f11af6485891912ae0a3c35e50e186e60e5a86fc29b1d0517a614785e8a1bb13f427f860a9fa701e47e950db8a4a148c2474fb184923ec286ccd0506c62eda86bc1711cfd435606e8e06a1a7188c796504191f6218412c89189b5701f403f850e9877410424e8c3b092630e2048c0911b5542a68548bdaa1a316041e850cf836a11921d6c2c105ea04441e883ad091d43361b98f6c8db7246c70a400985b2002416b43898ae60f8c080852f01520e2436d83be84af163412b50cb882a3362345c68b1ebd43260948a1c9f0f01247c350c7899a38540ee50c58a1210641a750c38aa607d414350c188320d2285fc4150769373e0da8dce9d37160c75940b59d3602d285ec2591d01403e8078e14a177028c0be4f899f121cfa85cc3791d154266038835d01253d8684c8f609d971ae4367852f01523b2c05486b90d6e193c39780b720d2022428883829dd3112c77450619dc608a2742c47b0a4d0f2e1e583029153033c07d81331d0902ee4b188a8816b02d40c280ba8b53185c35a86b70e861cbc83085a89d6f02a475b4d0b8b92342a726ce4d1d1142de2c185b6a16b0f9c22b4a958a62187454a9062a15742ac5ef50b399b2222a858ce15081542be4a4825f10ad2ffe5ff8d1e8423032410850ad8932071a719ce33188942ae6a183651b4942a669f83651b41429e280834ea14b138c273848e9f673ecc0d14faf974a3ebc6674fe386fe3f8c1c250a399b208ba630c49718c13d761b28c52811b00d40e48f5d011942866cb8d7906be2f5a84fc88d138a0f8c4e6509d890211e4276509b8b06094a84cc6850cda3a1a3fdc1a703561fea84bc4f70a3d16e625185b892b3128c4ac903a874b03142a783a4a12b12ac7b64edd8932286c76e8a028ea31d440e44e31a0c638c48135093829e06cc21b817aa123028c1c2415789820bea0a9c15702a5423e0868e1aa117103c20482f12115423670a8cd91c0d422e8428398a11307dc540415982b2173c1434db58b020fdc6da50658bee17d4832415382a6009a843c393072a1804842c19b07a93af60ac8ebc8b97171c2e5848ea107128c2f1903aa103010c6f7507f9a2a13b42608398a0fb0f0c20a8edf090e0eba83dc59d13ad1bde01a86fe866b0cd437b842e8b5f16042d74ff5871e3fd237ec6fd20f319dc74343a18882110c2a783a0885f110421f85df085d0cd6222844109ea0cd237bc6d10ded08462ab8210a0ef13d419c45198bc2126c28c46bd835e1af283ac2ab0b06182a169c08505a541ce02b90729b7706d422f4c999b760772649c317193132366468c9306222cba839c4cd05fd41c62c483d29e97128c7a545598aba1564305506f8b0a182c2ae83d49c6f02ac71b4edb8c423b6a836c4a709d93b6e0d78edaa0d715fc2be848e9df70acc0c386b50cba04c270bc1ab04b23bec70b50698a5e1512797c1ab1e5d38d60d580a90c3e14bc71a50678ae60f8c2d4506585e236d40cd83989e5f3cbc05c4fc582020f8c7e24131834a04c232fc65f204d418e30e8246a0c317bc2a34ab78b020f4a36ec4a10dba154455b505f85323c8a82ec4a91bdd416e07c809f02fd3f8e280835099c713243054b4587060dfc4fbc4ab1bdd24965a28ce28e5b0f7c396490d8356410a2e2c1b30876171422f49038a6225da2e2c3ff0802028c21d81b308c6)))) (q (q (ReplayFast.packedGroup 6 0xafe1478950856b170c768420f8386070414d8b50828b0b8c36c86e7071617bc7b241278d1e15ea032c551061612ec2508031056e01240dc8237201a1a0433f867b0d9a18ec362869b08ea2c4c50e806505922b441078533066602a4093811d028a1b7a101c3c314fd07567fc820303aa0c1c5ab4203969a075618783151a5102562078eb880bb187c31b4025894e149a011c0631e5d007602e80250f8a007404a858f057e0b0401189250a9e07546658c2300623d2a0eac01d057e07520f3c1a70cbe1dfa0f2c4a1059507561858cce825b187c70b4025803a2cf2011c01d057e0b041628cdd19a20c2c59f401d8fca1f042ab861f003a06bc7e187050e5e00943ca80230a8d00963e0801d035e155c7e187050e5e187c011854705820b0c294839b033600942988fa10f0d008e2df81d509aa133c01180950b1e0afc1608dc718b208d40f2401d8aae007404a802508021f7a012c7c100461e0c30f855703ce133c3b9875d152a3cec01287810e6604b43bc402580461dcc3c18a270f82187c04a848b004a0b0416185470e521cd472286bb0eba1d0472c8951039e078c1468393072a17fc0cb819b05121efc876877483cf415c0ea412d8152025487781d50046155c245847d091212143678e8d025a1df20f2c1c700c209920eac02300ba1ddc3e08769012a17a420087cb035a155c74c81d50fa20a34147879d0f7a03d40a681b11e21075604a85e908021f2c2ab8769035a3a6414682c505861f44147879d0f7a03d475e843d1cd904b6200801c8047008c02ec2c1057e02542758326809b14c43cf40238aae046c00e812d05820b143c587631116017401187bd0ed21e343e38203034a029c22181010c5e192405c402380ba0b041628763046a008c096848903e60ad415f82c320ae077c0f28b27169e2d245a58b2f16322d540dc804d097607542a784fb094618ca0f2c2c103ca2d845928b2d03ce40320f2c0950b1e0b0416284a103ca15ac237854f16562d6458f804d03aa079e5218a3883cb1cdc39f8de70cee28bc58a900d1635032e22a8ec50e810186350866e80bb01743af80630f190176065876303ce018c011812d091207cc3b78531046a1db43ad876700ba018409382b5057e0b0416282e503ca077c62c87c10c3e071433686270b72151c8128311062e134c516839f1a5516e639a86bb1d3a0a3c3b842e583be0afc1608c931919079e06581cf023a049c16082c50ec6222c096878b0f7a1da43e3844303ce1f32101c1470f9243c420341e7814e155c298820b0d261c1c0c49063028e1f2c87887c881971e8409680950ec62f3c106811d024e048411a8023091207cc3c582b5057e0b143b3876d0eb61da43af806100ba07843e084cf0ede032c3b281e704060c2c1728c71181e31d40e2854f094633fa101c0950b1e0b041628c7918221dac63f40cb8886155c15a85b903ca080c3c280cb1e3215e41e086ef0d7619841368e9c8197110c04a858f056a0afc16086810cfe379c00687130cda05140e28663019630cc621839f094215aa3c2c531201a1a0461b800d0e6605140c445b9857e1e14806830b1bce30542dc8c948f0b02542c782c1058a325c60b8c9b0ed7153c7a54765857e0b043b247638ec61f023b2cc67061631a23b1c12d0f1609643d887b30eca1e243ea8455034e02542ab86491bba1c142bd87bb21de1edc22181010c5e051c87887b88d1f377c22a412d8f8209643da876b0ec61f043d28095042a2f3c0e78557025a1e143ef82470e02391471b8792825b1e4c04a8215179e073c87480fd034e155c71b868f0cba00743f783fd01c204b43d0c0630f891e7e0e7820a8ec71d8c3c787870f4202543eb819b0f7e073c3eb818f058602542ab847d09120afc16087db0d261c1c1c985f70f5a418c3d480eb1d5a0ff43cf85270f3a018c5b147db841614c43d647d785860b041ca478f842a0a6411747638f8209643ea8763014a0b0416180a701521e1c3ed878e8ec71f5405282c105861d7c3b187d70fb7205c1cd47d781561f5a3eac789014e1d923dfc58304a916fe26781e08b7b16fc2de84748bd3155c00e40958bd202543f382c3058a1f5463d87bf0fd23af430787dd088217043ed8e091c4a1f7a3edc2a70f251f666e98baa8bd31fa416282c3012a1efc75e87dd18f61f9c30787d90fca17042208793054e1f6a04ac7e9012a1f643f485e918f61f9c30790f10fba11042e182a30f261f943edc5311dd917a63f487e70c1e02543ef842d0fb21f7c2ab87c108a717a471384528fb3145c3f240958faa38943ef87d91e161fa43f385570fba10a43ed80948fb31f5421287e70fd2155c21c87db0fbe02563da80950f811e563ca87d90f1d0256147825b01291f6e3f387e90c1e170c15182c1058a222c3ed8c7b0fbe38262ab87930ed61f9483185311c11389615f82c321fd1dee222877a9bf7069c8134c7b8fce0b041628c7a9a5b18041ea4c7b8ae615d487347958a5e14d43ca4be39bf6280a3d9c7b300c61d923c5c2a3054e1e2a513c5310ee51fbe14b821504591fae0e78e368fb7110c22087ea8edb0b04162876c8ef714d45134703a0061c0a2abc3d70aae1dea3e7c62308c11dee3bd87cf07ae36ec3ef87db07b61f9c3ed83d907ae404c3e247ed8a5e410a3bdc77b0fb51f3e63d87cf0fb634b43f687de8f9f) (q (ReplayFast.packedGroup 6 0x289e28e8e3c943f160c2d8496592ca09744414a17839e06842dc824b0f5a123a507c1cf0342068c2bd860a93bf065c0c7817a935317f42f985b092db05ac0b081a292c7343c5a3830b1a0923367f285ee908b2334422825f11a925662dc848e924b11340ee48a981a2009a44ec1071c3521d612d8948806700cc33a486f8ae20f520a9c153083d00ce01986590c8a3bba431cf81038902ee4b1886f0175205e3df8255097e13b23fdc5e50bc636923f6c571079d1fa62c08fda84f709ec13f82008fcf16e411247e598a6313c2f28c2e8843172c21047df81060d3a3eec4a721991f6e12c825f12d91f5e8238b5a8fab0f9c76d47d1831e3b0a3e6ca8119b1140e739850307011f2e18e820288c317d423047c9894a3ed23e3c053009e068a3e2c31718c51f0624a8de08f7b3ea41d947bb803e03ea3dcc08103451ede1a6834b0a12107a3dac6cd03451ece2c083f70b6d1ec63d887b30252048c5f647b3962e049458447b197e62c823b1c49f038d064e0c987628dab064c36a47af83263f4a3d6c19321b91eae0c990e28f53064c7d847a783263eca3d2c193115114860c985208f27064c8304785832630123bec19320dd01e60c980788ab3064c2ac460b83263262301c19320e917e60c98ea68b73064c77145b383263c9a06dc19301b516be0c98ee4889b064c733444b832616e2067c193019d11260c9860a8347064c0d144478d4216ca209c1930ec60bfa1dbc62307e616ba047ce87006a023a0cfc3d913bd066625d86688327285c0cc83050326296c01785f9088e112c3018405080e163c2d88e6f0f0a2a4c16e87930946072433987130ad60edc2a7830b157d06660cc8add088e112421e8a5b06a618c4553819315221134209819f15e1104e0cc8add160a111c225811b0242101c1918412833f296c01784a3039219d431d8a1d1579064e30185f90b66067c0c9813f088e112c3be47a390f6226c14788748f4319bc3158a188f3f25141ed89408f3b00bc511479b89ca123a3ccc4eb080d1136225844d15060c7423b8a0e8f2f0c5463147958bc21b023c9ca1f156a0c2c562478d8d0a3d7a3c5c23720191e260178958842308dc10846998d3219b23c3c0351e951e16225844d0642055a3c1c4a3207915b60e386730ce21c4c390856d08e239423bec8fd15ad0f7e1ef89da882717e4223844b0c06104c2d888fd1cd228da0ccc19908921df414e89428efb06643be829d12951df60cc844708520a744a241998efa10940c9819921751e0685789108efb1df45ae477f9c9627123bec77d15960d54553877f0efa2b2c1ae8b0b14691df6544877c876f153c2a88aab076e29d23bfc77d15d60d6c565477d889211347238ac30efa2ac41b38a2a8efb0d841b18a3c8ef30b6416b800f08ee0bfa3bbc43b1e611d3e216874e8eeb02a47704773814605fa3b8c6010bee16ca3b7c84707d2239239bcbe31eb1044639b8111079d1db629890168ed719b481845138d6e1cbc30885311e8e144c2a347698a6213823acc42d1d29190630885171e8d175e2c085b28b2b029c3ac45138a2614c40d684e1014e187421f82a70d721ac4383864f1c8a418c17680b9016e396410585d700560c6403784b70cd61654320476781fa0a743d14765820e04e21a0c43901320d041bf476380aa36ca3b0c42d1cad1d7e0d88e7102ed1d7605780268eb7027404b85708eb306b47104737879a3ae42c282248b47128c7c485a28ddf184428b8f1680cf02e405b804b005601c40338a9d0125138621690e489bf010c7a6446789c2119c26f46d5898a338a1b5c36b0daa114200ec01d21b51b7e00e90a48b9700742e54153803a054a366c01d1de11a8600e906a8d370074760468f803a40da33fc01d10c519ee00e8ab28cc70074557465f803a227231bc01d1ffd18ce00e8fe68a6f007429b45ef803a310210bc01d042d17a600e8ece8b7300743ac457b803a3762083c01d020d15c600e8dda804f0074013448f803a123a2abc35f06ca31b227dc1c3037e39e211fc23f0701114e30a845289ab18446eb44d383560aca15fc615057d122e2988c36891306a485a448580ae431a23ec1af1c61087e246821e88eb188480243cb89920f2a1cfc3ff1b9d0d462528c60858706bc3fd427386de425212bc6211351087e2c3821e848702bc52e423f870a10e41a8420f84be0fa476d41838a62410a07ec39f0f36083c0c1839f0f22070c0df81c10c2a0b0c3b087a70f5606ac4a884430a621ae43588e4501fa050c23e828304a209cc3cc40fd8f221d8405382a7038606fc11f80fd0311083e1cf87ae83070e7c3d781c3073e06fc12b84750486083c0c1861505860ac4358847d9c8a070c0e0814305061e4415387610f2e1eac3cc8e590a62170c138866b0e8208ec6544243838606fc1618a7314c22a1c11b8796841f0e7c10787ae847f1e4415381c30ec21e5c3d580a70a620624105823f047232a2107c39f08ea0b0c30a81c3037e095c3c887610f2e1eac4a88531041e1ac41218f450f3111d63cd839f838608ba121c6b11c8a1ae415380a703561d041218188871706cc21d83338c46118a161c20f05850b960e181bf179d03f607e824e84e715c47a2424184e608fc1208df085c706bc72d42cb8356409a164c43b1b890b1600a847f1bdd0b0e3cd87af051e1e62160c1ab0fd9) (ReplayFast.packedGroup 6 0x18c4682429184d20a424ebce0120191f7e2fe86010c0a20121efc5010fbd067e0cf83de85c7266c4f589ef05c6275a5bfcc63171e0d8c62b47cd8f9a3dba596cbb5165a2dfc318901b1a7d27ee74b8e36933f10b4213899f04be27ea489c5e91bf921664a4885904be244a3d7c16b02c21eba64ccc990ebd33462e5842297d316842d28be887530cfc1d4848e999b252448b825b11f1332e4a4891504b623da65bc07d146932a66548cb68827064c0d18413015a009a660c193034601f40134cb7853a326a659c10700b132a607a8c989943162c7594c9b81ea1d7a64cc09d012e310e0838dfc8f7301f43dc48f3929223cc12d890e8b5f16bc621446988d2388c3b14c9589ea3a8a5a0c09f0132041a4bac97504b2266a183c30716823254669448980c606b470f8488934b33f468085e319f5229e45389a48ba30a042e8415982b210f243cc87912f1325e7d4840690ab243c42a8948992b0c2c66f4703885a1c0a649c9b7110a097c4c5434f80fe0d3a55ec19b1579323603f81a299033c8c54083489673252448b825f10bd2c6e6408b3906c22c6a640ccd719f60d546764b17806200f458b4c7f999e18c46124c7b813a025c34d4b3999aa0d6c6664a5183de401a4bcc22f14a208ca183c30712f22ce263cc0f1089531d6007830098e341440ab4b118bc22c42636ccf719e60d9c5d2426799d616746774123967a048c5fb406184ce01840e445d18a16174217dd07305f531a60c8819d027d319e26089aa98c311242fc853a8f3f1e7c4a44c59984e18c46694c478b16095217dcfa905f6393c2648254879709441e5824e98873b54247456f962a08a22b4c04320b911ae2b7846b0ad125764ae8bb0967703ec0688cb4860f0c541838b3a90bb0f641f3885c988314c47314c37962a089a555caab199d30ce29b839293fb409c159897b13f9308e484828f12a9305e0388c9c9823304418045cf8b9e07d40ac4be39e8224aa5aac94700ba2452590cb2116aa2f8a60acbad20362eaa3d6c7ad004925be07f896e956f0fdc55b40c99b1632846bd80c9196d30462bb86d4981f18943d64b5586c63f020b6c19516a9058e0b68163034530162e5841e97eb417c114450f8c02143a5d9d0b308112c5606a8b14819f033c07d4ba38c4642da3eccdd30fb22ecc1aa8ba297e73b7c24390be97db14141a74509986a3d745c645058a0a1422566cacd11090ec620a83b097cb36041ac8bde97c72ef41ae8d3097c3350c3188c54975b34fc5d68d7c9793097c4a44bb597e2315481a8c349767374c5d04b7f807a2dfa5d6c35917b52eae6378b9706b2320213fc27f0e371c6c11442178b06085a281c48108f2121c2814b85911a0f9c4e44b7f806a00e45c24b63838203747b781ed004d2d7e6a3863118ad2d766238d3a96b7121c7424b55831a05da5a7c30f21912d260c78e2a965f069c5974b43893e425a377c42b0ddd198e2c68662967f01047cb43cb80aa0f2a59bc41506da11e41a7801f08f60ed259ac767004d11360e7844c8ef70a9c3bd4b2f8a6242f2171c52f05c51ea615587a8842f3f7c10b4b2d98de322481a8bf4944f0d4c5134b2b9c92365a593cf6f03de3f5a592ca291a75094e1298fdf0af52c866bd8bd906b234f258fcc2518c6333a4c6cd6d08451a6e7ef869a92f30c3c665487199ee333c1b08cf290db097c12d8870906721b441948a7914e09644bc496984b225c2444c969111209644c64b1b86ae33a258ac0d903450f7e1ef89ea96170d7c6744b0793da261c1478996960b41246c946079ff6005c3034b038aa6342c7394aff8ae20f42578caf115fe0d5c5834af186ca0d645b34aeb810207ca0cfc3e5033d1c0e309870305d92b76216899c900b20142244ad781060d2a568c5e116e52b2e6188a291a0d2b1607880f9004d2b0e68f8bb706ca34124d3c9a7039111360d0844c957f0c4458e4abd832a021c2bd47a78d9a1e9a0a8c28902a21f9c1424ab58232068a449c893112a10a444d4ab39326407c4e44ab1864e1b547f94aaf9c662e32555cfef19e50b5616a89cc812b02542064aa7987e31341878b1c932b2ecc1af8dc8911f016436648798abe08ba434d07103b91f6e44787db10d221e23edc7db13292a762c58eba91db010c4fb43ad87d2251217bc2f7075a3cf2425c84b11d223b2549cb3519660c2c6574a91960634d45e440e582420392544c58d0c6d17262e485cd0dbd2a1e86a8e148a1f17f42874a8399ae2d0c1858ce094eb333c2cf8d4294e7132c2d8858303b9143e287858a8b9f173c7c94119802e0462530c33d072d1b6e36d8e06947b2f842cf8be49357064c18049a38efe2722088c1810221206e41287f904b2206a4b2c4ff0b92123a402cee90b12123a3f8c8090fe20964402496192ca26aa419c961147a268a3fac833085220e20d4c1a90fe91cde24a859f0e6d29766d2859f1b4102464dd809094b72ebc5d1835b17551d2e169874a81b7036c6a4495d975216745d647db8fb609744ae49bf9332225c12c89728b17162c2c3848e8a13142422446198c2e18644df4119803e046251ec25d10f928de59b8cbd062a3302515ca2b146e349c2d08d22946f167c2d28d249193232412c884c86132dfc5da8b5306122d7a517cb47145e347251ac133026a068a517c3111a1d28b67e48ba494573324662859d1981))) (q (q (ReplayFast.packedGroup 6 0xeb442d424d849e207412645ed9b8a3754447817c849b093c119824d03fe07e457b81b3060a1d9c5028b5b14de1af438e8979029a3c8c76a860b12ca00942488b1f0fb62abc0e38d2b08322eac337862b0bd91c760ff86bd16b6093c119824d1df2428c0fc8af701e203e40d98767157a1e8c660871d08ca381c2fa87c104a91c761178215046a0c141f887c10e3a0c844f587d91a5612842518c348fb31f644068bbd186a071c52f86750c8a3d8c0498071191d20365578c6f038e19b46f387dda01a34a23ecccdf18c62aba3e0c1df1f7d1e8e0fc81ff0d7a093c11980f9049a2bdc07884a7065a1c763b3822f07e21c722c6c58d163d1c760f08327049639ec72386368d7b093c5ad8a6f0466093477c80f101f206cc3b38f6d1a4e14046e690a7094e02b400b81a30d7a25e43d38dbf07e23cb235ec22f0492078234ccb8d189600dc6dc45ed8b3e1f022c6c4191e1a16342cf84dd0e2a1c746f38677038e304c8068c3e8b1b31546448d650d32071a171cabd0cf509360ff824d03f22d6c1278a6f0bda2bdc18282e30a4e3db460784ff1e4625e42c688fd08122c845ae42e383fe09346e281f90bda093c57b80f101f21d9c25382e319fa009c0f081d71c490b8e23c81ff049a37140fc824f0bda2bdc1828dcd05c62a046778d7b160e1e8c66f8add085a083c4f942e3845e2d6c57b830521462a1417189791766381c47e8d0716be33c458387a3133e337a171c215200e17f42ff839921160bc447e8cf1160a1f6a126c1ff03f22d6c1278a6f0bda0c143b3815f087a2a044bc824d16b628147b68c0f0b9616344c6424d96b610f4540897914de08bc3128af701e203e43b384a7049a34d405687c3084a144458f84191a56167c17144199a7e318c628424d849a092420c857a8bdb08cc127c767049e17b464c8af70ece326407981f903fe39f47008dd50fba19fa225c1cf0342112a2f6c1ff049e17b457b81b110a21af40be814f07be1f6440683d70e2121460ff824f16b617b407981b10ece1af466e817d0d9a332c0eb8e788d7b189407680f30362057c21e8af716b628143b3902b1a92348c253832d03c204cc0e781a10346182c3e380ad1c1a2ac22f6c7671931093e6b786bd03fe07e44a48b5b0a223fb471385ed0c2e06cc3c08a4b1e8e073c39a86bb10a237544d7824e90a3389c30b815f120a245412f895110ca0a3c42849059daa00940f047819c5625222f6c9490f0217b459c842d123a083c43246bd83fe05b45ad85110d7a06cc86f8d83044e093c6804703926e24441478904849f25244278fed1c4e093c30b81cf149638aa35ec1ff02fe109418285110d7a12ac381473b9aa622cc6ec89168d7b07fc0bf842503f214442938f6d09fe3c8c2f68c2517ee2e9465f8cf91916339461184a300de1cec35e808d0a6243f2381cb1f0bdb252459c8fed1c4e1e040d68e4d21fa167c2f685310e062302725c5f50fbd2ece20482f1176539266658d009c8f02b467e45a5a012402c2d085a51b4529d64b282888c1329d469f441984aa2af420c83450c121122718c10b19d7162c33d49eb99d627aa133c26719cd25660ef8fa8924b24940f084e5119a2562715c8b304be20fa713c91904be2182712c3271c473e440f04e2183f21f3270fc3fd21a524d642b88f5122222dc59789349adf1444680484b87260e542fb884a95ff2bfc82683d099fb052c0434539872e0e5429c8300998302b429b8396981f303c2934421951a053c2104b7b9ade2dea61ecc551aca2dcc76e8da298732da46258d5b1dba36323fac7f510690d4667e8351187a125461c4b7f815a0e62592c2a9044129865928c4c91d7009c0568a6091d3020466048c39186071a0c7c18f08c9213674988a49097063c23143db909623a41ed884c91d3212c47488ea96bf2dfc5af4cb39966009a704cf4321c21dca1d6c3ad1291212629888bc8f4f03e43d343db87b60fa44244e0187fe0cb26f0c1b308763c4a6edc1b302fa2f4c5754d079862318c6834b09806200ec58449b1936226e26eccc4112311df60e781a109063eec3be480d926a2034488847d12651d9604b809d0ec931e60e781a118f11d960d885e90ec9375e53f8e071f2110866b68a8d090610826e9c3c3076537260cb818f02ed1f0e03f87c286273fdc6e4831306322d326e4cd3f062a2dba6e3cd1d168e30bc76e8d0e8e1b14c4386475d92f6184c30e89fe815b02b43ae4db3809e0e6218bcda31a860c5c5b94d7b9a7a318c6274b7f96fe351a6a9cedb12a62ed445e4d378fbe0f4209ccd3502712d5648a8b550356203a69ac16902be068a3ddc0110f7534ae6a18c5517ca18c2693cef9150933ae6758aae9a4b021c2b84d23940a3db466842bd8946230c0e442b7856e0af469c4d01901e245445d894703562ed24f5c9eb185d33fe2af8f2291f3245c47c88bd10be2cbc4a94653901e245445d885b1282069415080a70ca533f61a884a30932354a677cc2f19d7318c6824ce99fd23f12671c94b0852250a670c943084e24ba4d8c4291361337e4e78993051e260a66ec1b1135d334e08683d1100b17d4402485390a2219414788529847308c48b455d9502336414282830aba3eaa5dac5311d0120162fe860110092e3e5c78cd8935f05fc5e98bfc833f067c4d74b8f9502246a17ac52305ea34dc2dc801c93d7) (ReplayFast.packedGroup 6 0x7c410049e79266035c74a8910935f24ac4948517123d1b5636a8300933f40fc61a47b795e21eda3e1d01d0f863eba047ccf7174a023c6124995a1663852484c96b139a096c4c948d19316259c12d89b6919306fc02b8026918b03f453a48939f523a6c202488f9c960f5243ec3131e9e075243ac1e114fe340a431c87511f5209e4ca8bb88c5b128431647f594fe07823f3c499092a124c63245a989ae16a232dc30d0632196c5ac47c183462c54040453d8a7a3eb20d4c2c30351184e1618613034a209a06fc19b01be02b2309c2c3035221f222bc61308ad1b2e32780b68cab1b2c32a47b796a62d2c1af8afc82233ae40884717834e06ac3fc41a9835a06a2388cb250fcd1a664f6842b13c110763db841c8cff003c00c82f28cf7253c1ee895480b307f402c424f849e32822c6c19b1fa914b622681dc885b0c741ca44239ede07647eb437783e62bac03e8ab4868b16944a4424f920a2a72126c0ed0895035e4a2892f085a252a043c80d079d0166043824d049e0ddc06b8058849f021c12682d106de035c0ff81f90ece0dec1278c6916921c4433f81b10345093612680d706f50c9624c8a7109b9045655e87be810f035c1bd8115103a07fc06b837b022a0934292852303f21d9c1a281e109ca223c3b3824d18d20c941a980871b760dfc312838d0ab2334c3cf8a60810f0c943888b4918d204f41b980870bd2015469a437b89d616d21a2c0d7056b077c19640d781ae07fc33d84eb1352299c7ee840307fa0fdc2c783d703f214443b3817f1baa371479182b5045e03c407c83b31d1e0d1418e827309562bdc0f0839919fa0dec0e787930c1a109c3fa8dc7187a178c4498b0708462672213cd5f16da313c76e8d9a868b07fc33d80d707ee0ad41fe84eb135208bc1d98e8f03fe07e479183051af60d1486c8419160d108e0d28edb137e096452590f911891066213842d13cd0ad60ff867b09d626a40fc8f2301ae05fc20183fd07ee163c1eb8305056a10641b78f2109be3aac068837d119110660ff867b09d60c141eb80d70b1e0fdc1fe8403135207e479182b506a605fc20c8a8d068910667528418856b05fc2888b5b15ee35b474786bd056910663e081e081af035c21c837706a623442758fdd07ee163c0ff81f9060a106470487c1068a2cb42a583ae8833234427580d708720ddc1fb8a8d06a607fc0fc8305068b2c7c431869905ea18c40378c9081af234427589a908060ff41fb858f07ae07fc0fc8511060a3c8c21e8a050c9a2d6c1a284231fa20ecc6b680130032035c11787172136077449a8b83182a2aba1a2c76709d62d6c502858f084a07fc288830504e610541a882b5046625e407c82350b06344c31b83450f820c0c2c642b586a2106458f8699038e19bc315846709ba14b45b2881110be06944aa89171212308c15a456d8bc215b213fc51d19010206040827e931b026474f45cd8b9a2942454c1c311510906151824092cb172c4c642f788f60bda492c1bf141d24160e18a168adb126c2b648d183fe19ea464c0c91a3519ee126867b05a20c8c1bb81e1022a14443b381b1103a1f640eb8e488a5714ac29686688cf7093408a85250a460fe428887670ebe32a407981330cf6077c6508e488cf707e42928e2503c20dec74f87c086fb338c4a2437b8a46311c10f81d900390b8e2c28e6a822b0df408a824d0cf6093c02cc36f05a20dec25587670a4607e417182331b8a37540788cfd004e156c18f81df00b1156e0f08f910655093e126867b06de0dec1be811506a6144473f824f10a2309c5d4855b19cd19ee12681150cf607fc0fc9053049a1494291822f06fa04541a983050c4a37543b38ceb16ba1f3469b88fc911f129c3cd467b822a0934288905306a60c1433d455b80e20bd2210c42108f635b2171c58b05c50df6126843b111e08bc119824d022a07e421c80f919b20df41bb837306a60c143b3832d09ca00742ad8b5d15fe23f2447c24d022a414c2888305049a0d4c08a83770cf7093c4288c588ca72594791411583fe07e408a8653049a14942918511087608bc11980d106a61d9c0d98ead05923be407c8dd50fb218342fa85f70cf6005c1798fe3063a01640e7888f184a2e94645806f05e9223e32b80bb149621064478841119d223e46488d085e70bcc5bf4863977a18c45c6480d832a066c69247df80de305a34ccc3518a231542cf869885eb00d443141158ca609343b385230a4a102433180a3045e189408a87df1baa0bd471083d485eb0c7419082f4822b10e48518373045e148c29284090cc6189440685230a4a102431287df03c21394190801d07aa421c2af819d022a2492406c37703be0bd23ecc6cd02f9194e126865305a20c8c18e837b06ee1d9c0f081cf03421f643b98f21003203340d982c90f691f661bb85250a461d9c20486250fbe1dcc79084df019a0f523d1c0d11019194e0ff87d901c209341eb85110f460fc43dd81b3059210ec77c8ead02fa3f8c30685f702860e6419081e1039e223c5478652911f25247f687811496389a428c94916723fb43c08e27035a3102406cdaf19fe08823ecc7a3049a07fc21d817e8143028402247a3849a1894182876708120bd40ef8fa9109e2c7a17ace25064e0aac17a8e148e3b04940948b0e87bf0f7c64690a68d7b33844a243ad97fa36bc08587aa849f)) (q (ReplayFast.packedGroup 6 0x250439689388dd7069476640b7835614bc05480b705951afe38e89f88d5333cc6cf84270b3e366a33cc0e303621ed231ac0390d510d565388d7f06aa3672302c4a90d910eee2a780c5077517ee153870c855712dc33c42a98552257c435825b10f50aa64ba8898834318d480640e38342073c07181e08323420423d8f5281c7295c302849f03220aac2fd80351d0e19d432c86450d7e3dcc1a982a9006a024c578800b151629040718a1085530d4c15485531ec629a22fdc5fb14611afe0c885690555181652b85fb03220aac5098a3115ce00bc13981c5158e19d432290991eb62b622fdc2ab0952064452a419d893e29b20c8c191055606743028843063e0c8c27583d315a631a447e41918bf60aac0c884650646210a309c36d0c25125e24b86be8557210c52b86eb1462284c5518749147219d436289fd094a1bac2678c630f2e2b0418282ab14de152c503858f16090aae56982ab11ee251c48a88bb20462cbc2988b55128a216c2008cca93fb299455147499546295c252803d039219d436289fd0dd61d245184a65894a00f4501c1c90cea1b143a449fd83fa2b9a2dbc5f90b6d27062cf8a0292df0fdc1954395815a0e5200fc3c3003d0ec620a82d2803f0ec400f907c8c5b04044b741e58c5a07920ccc2b9033100b64e08bf1005a2c72105c5310415184e59b86c90022004c5f9435b80fe02b41a642ef8cda19cc314871305de11bc3aa41cd8c2635f41ab8d3f06b631440e68d95167e0c1418e89fd02e2301a4fecb6f1ac2012c24f8a6519e907361ad8c5102e2301c01c83d7039a07ec68e41cd9b4607342f086730e261694235435b9afa0d6c6cd42138186154410940e38242038a39ed0931ded0e961d2873d0dc90e8e33987130cea00e42a783a3149d184e5768bda85ef121c17b42e585ca311a27dc50709790efe01883be875b13ec71842f381ea0eb200dc01b05e506a630980d9889e06a2040c0d901011e9e07a87a6848309c412045af9c5e27f2246c0fd0b5d0546154815085ef123417b42f3801e0bca3ecc0fd0fb11df67c8877c98c3130463849d793ae2c4a5d0cb890c622e8262cc2fb1d71311e2c18636961f0cbc755479b89d21e6a55fcc51157e30fa3b6cdc3091e0764112453b83561db227ec4fd0a7513261e883cf09920bfa4e0c02f00722c3a30cc619138218844c74c27899a07825bec1fd046509d613a86d28d5f2c043578bda96eb359c5ba83111b4d27d64fa82e7073617f48424aed86be35f254cc4a7140a13b2482ce15120a3ea2447c571111d29ee6a78b7d061635c2434cf9110d11e0e0b884628dd72a8c0448a5703fe07ec51c86730e26295c3758aed14f62b9c54c85e10f0526964d28cc91986177c66346798cf2199a5b6c94911fe096c48e476583b23282323c0370c8d0a1e3b38764827706c45b6828702760a6e0d887670536437c73b809d020d2db65b6828701ea374414d871096db06c414380f303da1e8e3b3868e8e2305343d18282850f0534154876708020fec5b68c2701da03cc51a80ad050e05cc0ac827f07663af421e42878ece309c076814d055228d407980ad01ea06c414d8bd308963a6c62387110bfe3f946d78286988f17cc0fb82888e230a6c38881f716a1309e0d8829b21be05340bd8b6d0802422421e4b6d83621d9c5b68c270b662d0486f4c2796da0a6c7a14b6d8806053415481b10ece04cc07680f3146a02b45b68171184e07043dc804f03de07e411f8c3d8ad20782613c76705363c8c2e489a896db06c478947c59b362db462787c51a79305e65f8d1d0b3e348260ac1190f711a3605385550d19303e02c8eb097ef0fc46784bb98dbe26a25d9c0891de52eae74386750c8a00d47bd4805900a0f325d4c2690aa512162428a7e970b00d415e84711d4528762518e528713280c50c84db1eb20e2450e4b8189521bb618f9080877f0c547c3406d8dda062403683be8f43126450d83110f411a2634486ab052502d605a82ca96c30f5c84688fc950b1eec73b485792222a1442b425598f6375412a4a27944e08025afc58318f637543df4b5990b6252412f891496a705044f24b4b815a152259ccdfd08112cb61c1855304012c963f3849f1b412c5601381d704512c165188a570f0e2bb257fc0a31ed1228e45088a2934f127c4d34afd85ae0b6423b8c7495ef22344d689cd10622ad44c945ed81fa17b2578c0351f0638723fec52f0ff918065148d46808b03e4022418f8c02063a2d4c5a905952bae0f181cf04092b762e48a1e826304041f081308b4f069c1f1857304be169a0c7c3f105e241940c78398956b069403183eb0c36097c77d8f2e828b02a45f381450c911ff605481a504be3ff405bce810d72193c3678f7f016d180617885f70c020fc43fe4ab1970a26b2557c50518c12a7627b81ea93cb00dc4f28ed891874054245486f8946230a2c0c58110dd2a3e6148a2919a91dae6f3876a950b096447a4a759a8234c41ad8d3c94e30d8487d47f59e9e1fd2533c43708b91b360178f34838303cc07681c1004e1b3465b4a5182e639fa3dec7bd0f9923a67c88db303b90f2646483c911d1283e507830d06322d8250bc35918e5283e6ba830f1701131675f8dad15590e36262838c8d5f0c445e3431b89ae25dc357831a81b70f1c06d45d18b72174422449f3928e252c28b892e93d7) (ReplayFast.packedGroup 6 0x14820bbc3e707b2224209cc5b312bd04ae02981d70f81036e61083651855032648a8907051e252a05ac0c9016a0ffc20081b101b6281c341812b02723ca43e8856f046104e62e2892f025603240d880b507fe100406d86830b8a42740128f731996407206dc0c901b610dc84981fb02f1036e06d812b836203243b3809d012e041c09b40db8b8a02d41fa83ff0192036c095875f053a248a095cd0302562bcc16c412b9a0600247db40db81b6066c0648dfc81b702d41ff81b107ea04ac06d8459086e064c4ba80c905361eaa095c0c91ce104262ff90c5072d036e0d884630be6032405a83ff07ea171409b87d11ce204247c68e191c9e1204241853901b6107c71d40c9816a0ffc2e281b101ea04cc82780c902be056c0a78177125d03262e280b507fe413c07980ed01ea0fd420081b10ece1f1c05680c9086e05cc0b8818705fa04e42f481c100fe3c8c09582871c7904e600b87b5069604e454c81e085fb02d4064817101da03cc3b387c7015a17141ff904f080203d421b834902720a1e54c8d03124504e671e892e82571c0c4b1891e819306c405a83f507fe032424088430ece171407680f30f8e04ac20080f5209e04cc231909d0be6340c20f891f027205de3a683df164104e612681e081931d9c2e280b507ea03b407987c70256100407a83ff209e06c41ad813908c617d44978b2102de07fc1268c7b03ee2ffc58d8daf16da1fec06441398b8a02d41ff80ed01e61f1c0d883f50906210c3b3835b08f6171405a83ff209e03d420081b108c6149c50385f51a06247c71e8b1b049a31ec479412b9ada1084243835a816b04f409c8177016a435c095413f83564162095c767016a027404b889c816b397c2e280b5036203cc6dd815f027e0a1c05a85c500b2080477c82d302550a1e05a85c500b2080477c82d3050e0b8c0f68e3d0e050b8e07981b10f450a1e0d880b50b8a36ec0af80f3027f1b2423b813f1f0a078209fc39f0c1504e60b98dba8257209c49740b59b7610dc09c810d016a04aa09cc5c50272413c17e81b105c604fa09cc2fd050e06c421b81390b8a386c730810910fa0b6416b8f73001211dc421865b1ad20c3c5bb42fd924605de07a8176850f0bf409e41779c36042473081b1053a0a1c0bb42fd85fa03d46e88a9f05590bf62e281b105fa057c82783d311320c4a1e9c5c505fa413c0ea42fd836210dc09c85c51cc20bf41718e1a85fb0b5c7b9800908ee210c5ba42e3821221f2156c8f319e1061e0c982fc82732a3475a878482570f4c87b82e3211d02d608687670362386c09c80ed01e6057c02880ad082613242418e6a814b239c09584cf11c6200c46783eb108e02d416884eb11a6018c71a88db0c3e096446385831a2622ec3c788cb057e1ae435b87070c9e1cbc6b986eb0a86151c47080a50a2e14a446c84291e9e0e62095c3eb108e02d446788bb04b2231c473878f11960a3c16880b507d6211c4678259118e160c2d885b50c460f5c80f88e0816b233c40183eb108e069416880b5055a1ad4359865d0e4e04ac31183dd11a604c446e83f3030e10a616883f30eed0f76095880307d6211c0d280b5055a1acc39382d107fa188c1c5818794ce239c46c88df0dde238a095c8e1030e04ac46e418787d6211c40188e10faa234c0d280b5055a1ae436782d107ee3a540c388db1b6a0bc40cd88e70eb210a446c901911bd061e212880305a213ac4738e650852238c46f8b0f1d2104ae1f58847016a0f7480f40b59176117c35c864f0d6a197440183eb108e069447185c111c228d42f288d300c602e405a8187011204ac07081b31e5117962e088e11c3e0b422e0c8e30c3e117c35b872f0d721c1c40183eb108e0694744842511ce0a3c79587610bca232c46f88d920d217ac46d445f87d6211c6fd88e28807100c1bd42d185a2211c1f5c791195222ea168c2d10b822362168c80311c6233c08d88e504be117c47081b31ffa0fac02c81ab0c2e1e4475680a308763b2c2fb838511b619fc16887d9053a22ea2e0c8e511c6233c12f88e707d6016428b8cf688bf1dbc23e43eb91a623944018a3107ae0fac1f2884711c206d4471861709ae233c0d5845f084a239c21d88d90a2e150c3958735086e1c9c35d88df056617042d085e6946328c44714a35919e232c14788e69463233c40188d311ca2ad42d4884704b622ec463810b1f41054e01383ab02a523de42d825911ed259e12c896692d325a444a4a13893e3a840e4470d8e1a2522096c915101e251c42d812d11ed16de5cb8365190d038e07185b68adf038c2b740cf81c6033a508c0e318291ee607187b8900b038c40249fd81c62aba36ac0e30da90f2607183c88383038c0e040db81c6036a2e8c0e30ba104e607181388f83038c3e043df81c60f7a1bbc0e306ed1e9e07187a682c7038c0b149ab81c634d23d7c0e30f5d25b6071896c8827038c209497581c630423d6c0e30f59257e0718c369133038c633486b81c62fb2282c0e30a09210e07189aa8f8f038c51a47b581c61f1a0c9c0e303251e9607187a48a43038c290479381c61e4a3c2c0e30f0901e607180788ab3038c2ac460b81c6182a3cbc0e31be517e607185f88b73038c2dc444981c611220d1c0e303451d26566889507c2276a396c31914f11c76071815b158a05940c941f381c61ee40f9470d928e))))) (q (q (q (ReplayFast.packedGroup 6 0x9c04183968603313c01a8bd8834712d424b40838106068a17cc2ff07ee0c0a168c887081a33c213ace3d0e9a43044fe421388223df20f7c571004e02b417c8d2d073505d61928c2e823f047c78040058252168411b82650d3e1a9434b863b000a3e1a0b5c3531ec505862cf8fb8824712c42598420823f1b1c31e83be820f27e435f812282071fdc4118259103103a67c8832681bf040c83140d38d7a33ca067cf9d18fd03162758ba2807700f45844039807600e47b3402180422b5c1a5904b1b56068a060c1ad12ae24a445f886108ae029c6ef86ea817f249c40888bd12aa254c42f80a71bda194437540b1901224644598a95122d02be2bb85f880ef186c30a89fe806706ac461402d839a36c2001c1fb000637e411980f108960782001c00300663b246fc804100123da423c8e3b005a059435486bd07fe07bc42587bb0162033a016c0331ed211e471d8ec9000607ec4ef842d125e250c49c8331128624bc215894a800705d40b880331c1e11e471d84911c223bfc7648df9001200b40fb843d07fa1cf405781c90cda19d433986850c521964389802d0006302c5fc8c031812153c3a9400381d2000c06280bf0182327c6c68c391a2e2da46c8807704260b442cc8591023e09bc3bd40af98aa2fc46298c2f1622312a03bcc9f1cba35da019c0331c1e11dc7088ec91bf200240698077033602bc06f896f1a9200643d78fdd0725037e0ba81f71502058421b816b02e21f447b58409201e182c0f040af833610dc0b882e70bfa0f544d48b3880ef010401980d300ee05d40fb8a8102c210dc0b88e0f08fe11e470884251bf2022400482c707ae0cbc862834d0c260e4405780df020e08cc111888b0812163c301860d1b8e1c0c1b58c22842736346ad84db16d1041e03b819b1225034e0198e0f08fe01044b680d300f6041c10940d3806605d40b88e1102d607dc54082331dfe257c4f980d2842700cc4b68041086e383c23f84791bf2002403d834d0ae20e647ee840881a7347c65c8ca5181236941098d7e806700cc745847f08f637e40048ec9008205bc0fb809704ea35b406983f9078a3c8411786370f9909d60a78e8f083a17f42f985ff1e4a19fc2f48ac504ea422a019c00903f637e48498233006509d62c7816381ae109a019c0d70d51002618e8eb102c600cc6c7831d0011058e18e83c315f900ce2f2831d00120b5c23b82d9001e0c041e18c4b063a3b240048f750ef20e1c16b847705b2003c18083c31b223e348278b8317aa09d46bb8ff502c62f542eb803284eb0cdc369867704ea1c2460645e5863a0b5c23b82d9001e0c041e180091b220c7400482d708ee0b6400783010786345c18e8009209e0b5c23b82d9001e0c041e18c03063a3b2400482d708ee0b6400783010786312c2f0801108f21244288863504d23baa019cc03189600cc6c845d79b160d9c5ea45c989522bfa2e2cd0b1daa1e6a2e0c5df1a3516de2e485208adf218428b8864806f1d9c23b84810ec900c601b8031007a2bea2b2cfa903b224122aecd9d0bc2367a29ece8b20a623f20a2c101034a018c0a2450b835a43e2264c059040112862ce80390e12288c339846f0e261b8a0bcc1790dbd112622485cb10d504260cd810888bf00bc58644599a3e30bc5db8bab1a210d561aa8a748257013c095444581a2112a1d6c663075a102a166c4a10599110e1ae836716cd0d0e1a183828883363c6298cf7181235040728b70887f0f5c82288a081bb03742fd406d81ba01b2217c0dd0a79090606e8240885303746f8442181ba3bb220fc0dd1bfd0fb606e8f4487bf037478143dd81ba19920c4c0dd03110f4e06e862e8757037433043a581ba17c21d0c0dd0e1d0d6e06e866a869322a4129433581e619e2085c10b0cf10c665a88be285df16c44d4858317ea0892011c259004507be05a8a4881bb0bbc1ad8a3315de037455281ef159e0e8437286771c1e12a452c8ae1143628520f7c2ef06b628cc06e8aa506f201042228441088610fc30986c905b211fc0f789d313c2276c1d58b4a83df037455282ef06b628cc1bc80410d9212a457082d915de111422181ef13a20fc41db907b15a907be708837900820b640c781ee81bb0bbc577834915d20d6c5198a5906320374567431988820e940b88a4481bb05c40ba8a451536178436e8a7d0ac2037470290cb139e0d5c56442ef95de0d245748adb05de2a941b0842f0df21b0c3e48a5885df2b6c1a48ae915de177c1ad8a33088a110c02083350d920b6452c84a915c20c6456a831d142a2aec50d804b05dd0cd61a98371066a2b2218cca150b3a110c21f831907da1bcc37887190e7215921adc34915de2ba41e98adb06b62962019c0330e11064618e819086b71bf41ad43d395de0d245748a5907a62a9401b849b14050f4e1ee8acf0c260f4c56443dd87421b9433b8e8714b10f4e222828714b10e8e2cf8b8486b70d9c217434983fe28cc0fe8a9b15de07fc1a4835b00b23ac452c86f70cea1b1433686e1094607f40fc8aa515ea0e842208a6b159e2b242ae8415219626141358a7c873f128c1d1435b83f201640ff8aef1d6228cc5358a5915b62a9403784a305f90d261a981f9146629ac52c8035141a1bda17ec3630c8d0a6e1f986230bad0a1e19b90790da507be21b83ae838301640f78200830f16dc63741798a16) (q (ReplayFast.packedGroup 6 0x42c05681cf038203d405a81b110222524493893b122e22f44bd902b0a6a38dc150894d1c8a1a442b986b1074a17644a8415981ea332a086c01503620564815810c82b30934156813305c600dc0ac819b1cf23acc181858700a20bca0acc0ed01e61d9c02b81591cf50b8e7c880d6855b00546e88e22849b070407a80b5080a067c6e882ac83830054182824d021b078453f810d0381093618280f5016a0934202819f1ba2332c678424d860a0b8c840847908ee413c07989f7002a07840d8824d066a182c0ae814b029a3baa19ac10d01da03d43b381d7132a17a470684391e0d0b8e00a8d02838303b4079876700ae41cc0acc0ad0669035e0f0801581ae06c4815815901ea374405a84eb099e1e7c6788fcb199a005454a81c0847f0cf41c0419b81da03cc3b380ad048619e20acc3d7099e03d405a834c81af03b407a80b508fe05640b880a30896066c1eb889303ee035c38884511a35066e0ac809705c5056607981b103361e8c22f8767033617a402780ed08ae11fc6e2842501e602b405a905d099e03d41eb889301620dac228813b1dfa1c4450381f91b5e08fc0ac419b88be11fc6e2842503621d9c07680f3015a02d40cd87b90402129c4668b4907ae0d0454c843d140a172c290434183be03cc82e84a708be066c0d887b908fe133c07a80b50ece0d042918ca10e221144224445f88ae03cc82e80f50362117c491447f83fa05bc0b9828d01e6417407a80b5070a1d344f3445f8f8e1e5c44c81d488af052c07981b10ece117c22b868e88bf053c0ae815f01ea02d41be8d1a88af053c0a680f507ae02d41be8451899e308c12b80b108a21c143978457051e255c79d88c088af242c79d88b088930df41b580b0812326ec0488cf0828b0f840a241b9892a2702071c57f01c506660dc819885ef161417b40778c3e01da01ec03d08bd006e00c801a85073c8c0a6855f050510be1af8baa868b16d41a2442b83862c521e4c1bf0791109e1a987c2883b14fc21743ff941e2dea1f5c0fd0ca50f162db88790a410e466a68a2918b90c0632084d50e52022477a42d79c8a1faa13ac04b1e6d036606c84eb04ea03642da9021125e00241fe83f7000626a421e864d1416010c0788e8b02e6020c23d8fd10a3a132213ac0d90b6a0ff41fb800900060f5c4d4892f060a163c16b847b0602271c7478d6d04e90c066278d9b06023ee46af42d781b216d41fe83d7125e3a2c13ac2d70465036606c8275209e0f5c16b8233125d0b5e1468ab284eb0b6400982d708f63dcc31185b10b06413c414892e81b33dcc2da40b98946127c6d2404d8fba31ba014c0a5008603cc13a89470722187406c83c50052203c053838f009a0c5c1f580b8878b205422780a7009a0f5c1e28d0887f3029c02640298052029c407402981e6251c1c8861d062e03640148825017201341f5c12910f5013654a9063099e01343804029800203cc4a383910c3a0c5c06c83530052203c147910101720fac094885a87d7418c62087010d163b5a1c8c00104ea0e2c4a2438f814e06ac30f895111861ac4267804d9c8a01340f043178a6219243278e450e66082c2a382f9839e16fa161c4eb09922bac0f04001808600fc000804504eb03cc5ac421b92322f2443041d980b22a620e0c8631231058e182887c823f0804264906c802b22cc45789488003003c000811f03c207742bf80150c4616c200ac00f002a00445628001023e07042c781e11f22058a0e0c00f03c20774241848108ee010c01f80110a4e10f402281731b5e173c775411f823e16b42d587ad09d6076408f85ab0b5a139c27184cf00020f5c2c78043007e00a400a80130022086c3a68e3d0a1209d4855815f089214dc29483910a961f1c15e81a902e607045619041084e02fa10dc001008600fc02280f310ad076608f84010b5616b40008043007e00441fc88571e4a1eb44358e3c838308bc100871b09f6086c29b4001823e00fc008800f0b0600040ef84e709d616b440b8fa91d362f3c0c6819b080e118c0b98f250f5a21ac100853909f61742000c583000216c206fc1f51bb5030628b8611149500060f081d9023e0f5c021803f001e18342f9862307f20ffc16180f30002016419384ad05f203043a68e3d02e619340b4838f07d61322060c933203e00fc00a8013001e0a343818dbd03821db2000c35107ae0c5c48f89331a063ef47e3901f040606dc000828d0e060adc06080df116d0c5e0e783d701ae107418b842b12a6255445e88110a2e292a215ce750856252c213c5e1084d10ae0608812884f3104052441d925622d44948769124d0b0e07982c287ff0ffc07981a887ff2444459891d12321da448b43eb8aa61ea486143c589d60cb208fc0150022003c1bd85b503be047c5628043001e03cc869885712663ea43bf83c4823f00fc02185b509ce138c0ef84cf002a0fe407990d301ae0fac0b9815f087a0ffc71c8b2b2156061c094811f0ade35021ffc51103f22d6c7b688c512ca1b6c82087f11c9a23e21fcc0150022003c56243eb8e9a3db459043c590fa2d721dfc90f1252230c45a439b92fe21cc12c895a872b188c50f436b9d2a20444a9803311790d361f5880f128a2a544a3434b805600d458e43378ece0e52198c3311bd22c72198c02f006a2c02018c03114be2c640158b8a81073f745bf4027815a) (ReplayFast.packedGroup 6 0x27e4cc8009136a20dc55a89ee8013002404cc897016a27a400a8947018e0a7404c805a8013251c00489ef09d60412004c1a7025e27a404f899913e20f8c4ee818f13aa04c407f80088263266430a8837034a0aca07fc29d0d62391407f897312b207ac05240ff8d62391435c86b50d3a20dc05482a1034a03fc1228189041a36f44c482710eea029204fc999025e27a44f883050012188c4f7825f013e2fdc4ee4009814a04bc4f48ead00b203144cc89f10c2a06cc41b81a5014e0a740d3813f0566022435c86b11df213243678e4513c60b4c0f18ee704122754294839308ca002471e412f9332113c08d81bb041e3b6c4f7812f1d8d031e0628999034e1d3c4f8409f9332097c30a883703561f843f184d30d6a1aec32e86e90e860cf4757804b018d026604c809f0ece310a097c4eb0559028607c80a0820b20dc2c7899913e206ac0d381050c2a2624159828f0d620a746628c1f215a1264337862b09b212cc25883ec820b1e3c4b98297034e20dc0d5876713e2185415986b11c8a1ad434e865d014a029c09d8897025e26d40f589d5026227742aa810482630bc455b875b058504be1828131025e0edc4ee41eb8aaa38da0ddc947034f266414e8767034e04344df41a7853a20dc05280a7034e26240d58767021a225c12f89f113de18540dd82bf0b86160c35c86b11a261c1c72283df042e051c4f18ef913d235cc16189b4834f0a740d341bb851a0a3c4c481a7834e005409d87ef1f35069e87989be825f27a43ea89b4818f185415090671f8a169c2b98495143212d42b187150c5618a433485bd0e6214cc1d0407385b612ac7ad80728117005426f4073a10205fa02ec4a9063e415202dc0150ebd003630f805d04b2016c35b8951020206ac15080a707ba09b4006405b814e187c6ee86910e5e1bac22a820b1e8e122c28a82aa801b0174097805b0dce192c006405b80ba187c374800d1bba193c35b8733034e2542006c2a10356029c080812f07a601cc722820b0db206ec12c86eb1da61154045812900b6090478c86810cfa378c0f58e5d08e63a4400689d7018e0ef2120c57909760f020a1c5170285069e15081ab014e040409783d300e6187c7a3864102871a2454e412f8c3e192435887291da625447a386410d123d7a02ec0a70c3e14c40d582cb1d023c7409f8f2f00ba1ad4358851500c61a74722820b096e0aac26e8f090e2a09043c640c5814a264c06288310356272c81386b70e5e14c430f8547106203144e58531132606ac81386b11c8a0be43a040c5818a0f9444640c59326069c06289c90c4202940978e450d620ac41598259125e0f644b5412f9326031408d83a5135a04bc0e78e371386050c1eb89a305aa0bc427580d90651050e4c980c513923b6c4c980c504b224bc0a1896a825f264c062811b025e25ac7d489a3125e050e3c78cdf156504be06289c904b238bc06289c91396273c2898830818b069c15083a5135a272c30f812f07ae03144b5825901fe0acc35a86b90d621a74722828b09d6188c3d98e65106227140828f09041a029429880a71cb2050c0c4428b9c8a1b3c07f83a5135a272c08d89cd213e0f8c2ba8245137a063c4e1852f06b616ec1458f8b15be20c2145c20d01562ab43f9814383c609040a1828b1305031609783d7034e046c1d289ad018a273484f825f1402063c7d486b113860b5c052412f874a26b40d383ff139a097c6788a0107e21ad44e2865d020204bc0708a0b125d0ffe1d289ad09d60ff45d18cf104b225aa1f2c3a5135a100c00a81b10d0624221d2c3a5060a0f9405a8af687cb0e9454f888d1062018c4e589930c3e1f4c4e7892f07ca385c4b5815913060afc35c864f08aa02921f2cd33074b0e9441843d98f1e337a1d2c9c9074a22344c983051562018c093c12701490e964e589c910620e944e684d707ca2a5405243a593920e941eb83d9002a06c479c89c4874b2acc09d8cde86d7016404d8382869b281c1238c328683005409e4217813a025c10b433d834e33a450043359d0e286c6d042a985521d9c6548cca860718741814317862e3b4a181c31722010bce7228bb304110b8e05a888c844725e411142ad87ee16d2126c8fd19e1091e260906c838312fc836419b81a200547904159853208547f08dbd15b9043600a8c988217235c78e899081eb0ffc5538fa50ada28ba079c4eb0ad1035e6d28d8118aa10bc5ef401581ae00541eb819b01ea407c48a40d781ae04ec07a80c8802b035c00a85b481db2464147890a81af035c085810d02b207040cd80f5122a0f5c07a80ed101e11f44a340ed816a25ec1eb81cf01da03cc07a876704b60934056880f014a091c49c424d82660f5c07980f5016a06c43b387c70cf216cc0a781d711de0df422941c1816a05644bd810d02660f5c06b81cf01da03cc07a876712aa24740e080ad1db619e40eb8b6c82b303d44a4410d821a00540d88e4306560932085c0f5016a06c408581591c861e7c678415982b2066e07a80b5128905661eb810b01ea3b6c48a410b81ae073c07a80ed01e602d43b381591ba2075c1eb810b015a066c4aa875d038324fc40a82471181066e06b81591ba202d40cd875d0ece03b407981d7021602b40e0424793f6091a0e0c0f5127203d440783d7039e091c3808e451c6e02920cdc76701da03cc0ac80d703ae))) (q (ReplayFast.packedGroup 6 0xc741fe8173011626a4747837d0d510416024805d010e077c6ca8b6b060a36642d28c4d143a19cc389820c81e71694069c4a9098613b2043c087002a034c1eb8a5111f9034e069908107ae06fc51084cd1d16414c1d48b611f21034e254804307ae034c14e80fa81a703c41a2408787ae03cc2da405d8092078425482dd010e08ac2e4805d190a33c45b58d99196a313450e82370cda379c80686ed1ab9017616e805d1702034c59e8b2916662d5c58e8b01046e00d48068a430dfd034e0698deb020a30946098c1d154e0012082c4a3039219d431d810518d62d3c63b41058946072433986a30e2619d431d810502522d3c3a38cb0820b128c7a48caa81a716846358b3d0276336c6128deb0dfe128c3368a6d0c523dc202ec4a919f22dcc6448cbb1bd608dc069858f00ba35940d08b4e81a704a43a386a50c7642041828f86810f0054082816f02e6010c04582dd051a07f40fa87671cfe06a407984a9099e01740ce89590fda021c402884f06860d1c069419d913e3fac46183da820b022c16e8043190a33c46c48d9916d6313450e866d0d2e084459d40c78cf62192055c1eb011501ee5b88ad1168d0126063835300f632440fb816b1c7a1d341d88d391a8230d45de8e870ce61c4c055804906a2350c3049032818f02ac667807b192207dc5de816b1a82012469f8c350746350a036cd4100da3412055c07b192207d4682816b1a8201b62f08d42809b0a0413e822e8093350c61a80490b1e01ec64881f503f207dc6828d41177a00c42f082bd08e2153c7518d3906a638f41d8874c809301242618c6f169a13046948483186a00bc0b58d411a8601ec64881f503ee2894682866d0ce617846f387130d56403411a8ccf00da031c12d82910445012661a8d43169a05ac6a0807b192207d46828e550ce61aac389866d1bce17840fb802f099e2a8402681df09d2333c637806d0092269c234846d1c7a3c642a9825b052101262d08de7094602ac298804905320c6c2a684f3033101b66a18d411a0a178461a84a312920af4819822f08e234e45098cd91c7a10543a64049809200bc251806d1e6e0af44c7846f149902ae024802f09461d440e981d108de12e42b385a104ba0c6c0ce406d8a6204143948e45040e3964523404d986a2d34017816b1a82350c03d81b7154213b40ef830518de01246678e410e8a3cdc50e81a51a76047433683210c52379c694804d09763d5c58981d304762ab4055869300da1b2a0b5c07b03f2324203dc07b1a8205ac0fe8d0482d701ec6a0816b03fe2ef20b5cc351a86128c03d803500de1bdc33686750ce619bc34286450e2618ac0de8bc11cba11b423884f902d634fc304856709b218442f185450e661b5c1b4809282d730d46a186f70cda1a140de8bc109de19d4322803500f635040b58024837b30d46a186f70cea191401a807b1a82333c1358cad00b206f42c7860920da05ac50241bd84d21bdc33986a30e2619d43228035051a3d8c1a98b5b044608d4131828f08d501ee5a681bd177a084c03d8c35005e127c0e486730d56350c2f08292837b30d4017807b093e0ba2093c2351052060203dc269037a2ef413b807b024e34e47b5891a824f30d46a18bfb024e333a03dcd43186a333c13b826909ee127c0db8aa101a201ec7878f6f045208ac15b854b1a0a09bc2f0876310de19b4338872103d2146203dc277037a2ef401f826909ee01ec5fe8097043d01ee6a18c350ec619c439086730e2600fc0e185110456341472881711a7a0d54841807b1a722a240f5428b8b4204a41324277837a2ef4656826b042707ec68241e98a560a620decd43051632b413b8bfb186a00d404484f7093e14445508ccf039207a433686730ce21b443898721037a34f40b98d0504de178428c8531053240cc1098d388533164c2cd859f083d0a2e61a8f611a0a09dc5fd8035093e07243388721037a05cc69e4213a19633646988e3d0425049e093868684ef30d4134870903c609dc68280350cea19647058d39053a246c65680c314ed09de0448511051a08020a1c06f02861a2a02dc05b10c109c66248c5f06be2e42122d01d04832aac25390cd1f5d08fe3e581e0841f12ac02c9080841b12643ce846f0ad507ae1d9822e817f254c42480be837715bc44641a78c3e029c18b40db81b62e220c4cbc71ac60d7c6ab415983121a4c105409b813608fa0a3c29d040104fe05384d3027e0bcc358413b861e336a098c7ff10760fa441e412f983e28a465e40ff8a5e03fa01cc03917dd049e5a6812117f5041629880ff8c2e151a063cb4d186a31bc656802f046e1dac026409f813e261c0048997106a1d9c4f682bf0d721adc367872f018e051c4f08105018a0cfc07f8fcd1d4a0cbc74889d281ff171c5dc40c7928a265c41a809f130e27b415f86b10d4e2c1c13b820d053a08ba04fc945013e031c41a899700120a644f68059025e1ac40938e45018a03fc0518200825f046c6fd878f12d1049e35b872f020b190405240ff83c6396405240c78012265c30f88351366029405389450f1e25c4011809f8276225204cc4e70b69002604c8999106e00244da8063013e27a41f38126813f251c4cc8009136a20dc03189f10c2a1d9c04f80c713ba0f8408080ff02b2262414781bb055d03fe00489b507c2266441b89f10c2a385c4b940c78536) (q (ReplayFast.packedGroup 6 0x2e1c384866d0dc236dc33a8659094619cc38983bb17aa133c0e583c30d5d072e38486730e26128c1d98b9d05760e9c7a441bf9b6e133c0df8bdf09422f5c5de831d1b6e072c33987130cea196433686e10932133c1dd823f17a904960928ba483a30c745e341c3814e0e84214869504721d020dfcba5178e2f6c5c6816117bd06f63968b57061a2dba0d1ca39038a42b401a8bc2834300dc127419f903e20ac12c87fe833b41cc12381e082eb1024126417391da05be02c81fd1eb60b6c0bf4167858e01c20aec19f080a33c2087cfa90766043c6a440cf884e033a0a9c2c71a062f843188c51184a30fc2cf81a2825701246298c2f18aa267c60c879482470a3474180c882170a746fa8f2281fb138c2da40f59bae0f3470383cf0b12065430540f3910a259c4c540e18b063cca06bc8a519e1033653981e0816704cc09a87b9025618ca003c00700e2017402c807b80f6022c2e08d2081273754868407b8116347a003c07100ba0124066800715f2314c6cb8d1f01c201ec0b88bdc80f72be46d284991c3a19bc315803515ca0c142ee85d50b3a288c0918466800f012402e8071019a03cc07084cf00f605c457c8425060a035c08d8007152e28ac5db8c2f1a4200ac7438ff10ba6176c51186750cde02cc25884b30dea18ac1ad84670e02395c1f74007899e124c2f08c5517be00bc19a86cd0cea19bc00386450c56133c2d284670a2e024a06bcaf901c2133c03d817101e60c1406b836d0c2603d42f08c5517be0cd4337862b0b6a169467c84670a2e370207aca2b176e30bc6908d170a9e1e1a06bc0d70bc22edc688842f185d01ee57c807a81c32be407080fd01ea0c7c68785e11ac903d607a8d1c81fb368418f8d6281c32be402180e11b2e36842548f8521720b7c5b883531afe2f740158cf7169e18e43218f7a81eb17846d140e185c20cac7c2804309520b7c85c8af901c103ce68c85e11b3103861a980d70bc21162066c04900ba01c406680e10bc20c8c0218da3092603cc74590b905be0d4c5ef8d8115e23152079c04900ba01c406680e10bc20c8c6d1831d1aca2be403d82cf18aa1e8428b80c481c30c7419183051a3a343c25a8d1d182e05d2066caf91a3e0c7457c8d6305722dc41918da115ca0c1406683530006314c6d287e7036e071c7d38fb90f4217542ee85630b2219b42958420819b2be40668d7f06da0312066caf906463684066849918a5033657c80e100060332070caf906f203365ee8af118a501c602e80490086420482789f709220d4c07a807101160de41b680cd17ba314c5788d7e819b178406b40718092017407a80870086413c1a9908108f612444fb82dd019a0de41b680e101e603f45c68c51188a13d40388e510e3e1c8c3688713067210447358c4b14c640ca07ec04900ba021c02180cd13ee413c1bc80f306a60db4070908109220b743b186710e42147c23884f510de35f42cf8ce481e7010c4fb904f06f20d4c1b680e1210211ec24882dd18a636840e3866d0c522dc407981911ada358c1dc8f5881e70b7467b8a5d01e5033607a80870086413c1a99081092227dc0ae838302ce03346d28c530dee19cc17a86ab00de0a4c5d48ca4819b021c0ae80f5209e0d4c840849105ba03f40668c5518a2042c13482930d561ab4391873f0a3e11c453185668217010c4fb815d165a413a066d04f008627dc840849102ce0e0c1a98e871d4619cc27b86ab019a329c5d48292819b3a1c33986ab0e2619d437d866d0c52413c1a984691d4613cc27884f708e211b4840847b05ba21bc0a980cd0746135c085882e82a70d4c16e83d7008606446b68e6b0772104420d8f0702a6011c0b78d9b1abe135c152416f85260a5421882a305323b6a0b3c35305ba2f7c5c68bdd0ec619c4390851f08e228b4437415d82ba021c16e804313ee36846ce904f1bee369407a908108f612440e3866d0ce618a438990831b1e06446b68d6307723d645b8415d810e413c1b88353210211ec248815d18aa0dc46228c4f1c061c7c39186290e26059c81d8c4a82cf0b7462881911ada30fc1dc8f59163905763b186710e422d0c28f84f503ee327207ac0870086413c1a99081092227dc16e8b471a4234746178d1f143619c439080f502ba346c0b38bb706e2380c68841679a3a347c1d18cbe82bb0d4c1bc836d176e325468840f5808627dc68f8d21209e0d4c2ef8d1b06f20db422c4087810e30f2079c86f0a9e2f54437803508e2153c5098d8e81c336945ef8d81192a3152066cda31b36420c6c6408b8ff61572043c08b0ad216d41a2804305b20d4c6f7847713ee03348518087045e034407e804300ae0bfc475833b0bfe3f32066c2d906a627dc6eb808781ea26da02ec04900ba0384043408b8b1e03ca043c08701163664678804313ee15a46f782d91b2e36542d285b5189a11dc1a98949045632d42a880cd17ae3a1c1d1866f0bbe18ac6c9836d16d635e40dc82871aba0e1c7bc40cd989a365c1bc8d930bbe21ba045c1fb002a420423b804313ee413c0b9815d02ce2d143da829d03363c843d280cd1fea077484d808a81c30124107804900ba041414e81df063a05bc00a808b8086066c045808701c23c843dd8a4902e6059c066819d0812118c2fa8253109e33dc67c8cf30bbe002444d899d0c5a079a0cec88b07aa17d42fe852c82df) (ReplayFast.packedGroup 6 0x354063801300b204f400c81dd10d2130c2da810a8027016400989f701aa016400c80c70302078408880e5060e248a072c0c701a204f40724111848e43447a740c780b2031c0888ba3027206d40fc81fd171e045209cc19502d609240b08b5b027207f40ff8dc8832b031c0b5816102222d6c0fe81f9032a03441138a8112461f5c7358dd6832b12ac716416b818e04440f04161818e04445d18161086a33647038dcf021505860b08111174636ec0858c59150e1b6c7038f05043a0ed20b0c11117461174867843519b20456703810a822303848368037048e0444085cb5901ad031e0ff802703f207f4291852503d20d1426781df102e3ea47598195031a22640858df5051206a400880bf06960454063885d1e820efa08accf1189a36645b58c851aba346405884a3205e12ec526885282171444168888710a1033e0d4851119e202ec4208c41106501fe28880a5013e31040044027821601640ff8a0516b607e40fe8c0f02d600440878351022a2df411780d103c203e400a840f080e26a47ee8f2312f210ac08b81d700d6009c4f282f51f79009e0a5803100220d8c1ac87c502d226ac013820f00fe033c6818d5717ca2eb40b08e32822b042c02c81fd03fe07e40878c0f021a103c4d48f231246032481c410f96b62814012811f036e13fc290410b8a22303c02c81ff16b607f41408df50b6a133c25381df1eda042c08681a9017e095c08a842505da146c382810f0e5e24d42a19041048104562888b2116be24d2085c2810b6a129c7b681df03fa07e45ad81ff16fa08bc07c81150216088a140c1ff181e01640fe81f9140a047c2d2851103c20c4c0e7828100110a1e4ae8be914790a064168619149623520d0c1a10aca103213ec2dd00e209e65148f768323342c2e68190827f0a9c05383aa807b105451f8a8d090e0f1c1a789aa807714c409f4039807600f401c40838ece020a0d0c767034109de3b38c0481671d9c05942758ece0d32139c767078909ae3b38cb283df1d9c0f740278ece009a131c767088d09863b385c4821b1d9c086425d8ece2b1212dc7670e3909563b3879a84a71d9c447424f8ece2012126c7670b0108fe3b3880c822b1d9c08a42398ece33aa056c767015908a63b387a6843f1d9c72542138ece2d02107c767082508363b38cd0840f1d9c3f642038ece143a0fac767157907a63b3858a83a71d9c3ad401d8ece00720e8c7670dbd072e3b385ca837f1d9c35041bd8ece18da0dbc7670bdd06663b3857a83231d9c24741858be6287a0bdca5b06ce2c2a0bcc4190d3105de00a8ab8829f0a740d9814f086e052478a817a82930a740be817b0292112c12a4127936226ca092c12500b214445258bbb10461fdc0c28183165e20648798821051e20ba092c0590c3e18444c8406180220d4c039804906a2294c03040e79a06303c005c3531a06300455f827300161f7c17a40e591ee2452069c7251ca102f61b280c4812b1d240bb8acc80eb06f480040618c62306a008cba500c2002c5c684a5058e00c40e4866f0c5619cc351801117b628b45e88265178e08d471140619602002c5c684a5058e00c45ef81c90ce61a8c38986750d8a004404a8f01178e2f5c190806104ca02f41018b97046e374c5ce406180162e3425282c700622f7c0e486750d8a3c045eb8011012a2f1c19080610cda379c2c7825b048e01d40058f0117ae00445c68095178e0b1c0728e1317aa0d4c71f801f0e9901865c6800b094a0b1c01881c90ce61a8c0088261046a01842c782a8812b0c2c13a401180222e945ef85a117ae28b40058b8d094a0b1c01881c90cda379c12e858f1602048403acb8700ea2f7c0058f19201a12bc5e3832120da281c5ee8f5317aa1e2451485170011004600880951601030e3a68385018902565c6800b094a2f5c5ef8a1d0ce61c4c04a8b9d017a374c5e3830b18c502f65ef8a4f17a902565ef8a1d0ce61c4c00584a51e9101d60ef8b9680232e940948b008017002c5eb8011170e04940088b8700162f5c5ef8b8d0e120e7c5ea86750cb2039c0618b9d0ac202f433986a3174a1684132823510520892008cbdf00ba2edc5d2800b17ae16840038bbd00e201645ee849b060a010c5c681c710de19c4238846f0e42394419283530c0a2f6a005cb8d17be2ef4251800b17aa004416e8323170e2e0c384866d0cea19cc37086590e260eea008cbdb17be072c5de81bf00222e1c25a81d100e1002e5ef8bbd00162f6c0e581bf170e06445e384b500232f7c5ed81cb145a0c92005cbbd17be0b74191905d170e003c3848f510cda19cc5e386290e2600441d983b900ea034c5cb800b1c5101d65de82dd06462f7c5c387090cda417400986730e2600442b08b010d46163c5d28121024e0992008cb01064641740078f51178e012c15c869700220b1416e8b83170e128c0db8b9d02de030c2a88f3f17ba189c3aa826917b2184c5e684f500ea06645cd8b9701a63fec2d6855902f1002e1828071170e2f7c5de84a302de002c5048b9c80170c140388b870e1219b43708bbd1b6e19d432c84a30ce61c4c1dd8bd503962f6c7ba835317ba15b45db905d001e3d4400980110df61b4466c841100162f341b68bd90bbe10ca005c4110ac22f741a9832f1efa41dc1c18b9b001610d420b82791eaa08a47fd811b0a4202520e5c30500e2)))) (q (q (ReplayFast.packedGroup 6 0x190445640618fb6213c14b80bb108214c432b80a70412082c0f181cf00de022403084d512c101be10081d903c1018604481a680670004100400b858e036c1b081711851001631880488003016400581f902e600040378033000a37d4030406f816a0072002c001000a07f4117823301a205cc00e8033094e01843b880eb0c460384071818b091a1e4a030c01d048e281c0e081d903aa0d4c21a884d16b900ce00085a50b6a05cc000800503fa078418981cf0012049446a400b800239fc00e400183fa016c0378061000207fc0fc800b01ce007477c8033081626544688b1e80df07f400581f900b60074311822f04663f7406885b905dd002e00e800b03fa016c11981f903fe0004037909d04660b74253810f06a631fc1d688d080df043c1a9827c8003016c0fe806f0002002400e823300e20b1c58f81e1039e29fc1fa83f3024a2112037c01d048e002e3118ead01bd00060fe807303fa01240ff81f900220d4402d8c271f1a08cc1178ca301a207845988a7f20e601bc00582fd00021f1405689aa8007028c001412b8256052e6318048806f00dc441413d8aae285c6414123824605ec67d4139972a2e641ab8b92826f335c6158a8318c504b675580ae824710940bd8a5b06ba33b208ac341035104461b28010805b07345ed802d06ba361a085ce3d018903b618a8b2a8077187c01d40e58a0e0dda06fc5ad01c9033e14b8190813b027402240c784be0cf2014c0f9005102be0bc89c681430c441c4409387ae14f2010c5010041021e0fb80de80ff10fc47e40378a2e21fa018c2a7047608f40ac400b83fe0784292852303f2198c7c8800a803b00c401b801d0b69009e11f83731ba90076058803703c200c401385250a4607e405f89a920be108c01381f900b202c40fe81ff00e6028401b81e1141603c403f80311352417c64d801d049a222c14f814b12f20634241860a80ff23244c69072806f00c401380b103fa07fc02c80730142326c00e85230a4a087c0fc81df017e3ea43de803700fe0dcc6ea829f071a09ca03fc027003a07e40ff81fd0162148c292821f00b201cc0508031141602fc0ef87bd006e03c47d48c9b047e0a7c260827309fa26340f7403781260f441b9823e806307f40ff80b100b2326c013840f11421494291801d0cc6033a00ec0b1006e009c02c81fd0a46149401881df04664204050881d080e025403f801d03a212fc31280cf015e268434d407f80b2207404a81a9006201fc503403180b207f4018806191da08ca018c05903c229fc0ff8031004e0d4c0a98048806f031c0fc81ff00b207f401b81e114fe0184013817306fd0186013836f1a06018201bc0270a46149401b80c709c602fc7eb81cb1d1d00de013805900b607e40fe8a810a4a148c0ff83530c4a03b408f8a071a2a08cc4bc80370342221c0438a6081db009c02c805b0a4a148c0fe81ff018e078453f840502ba08cc84087d711a2375411c40d58c02315a063c439004d02fe0fe822f0163016402dc05b000a02c40fe810d081d02c605880b500b607f4009885501aa031a058c05b000a0f5c67c8949016224ac4ab88150b522472058c05b03fa32fc2f18cf31eb6042c58f405b8222009c058801303c23f740ff833106a607f400283d70a22016c70481a900e21cec0a9802902ee1212058c111004e016c08880270a46074426781fd03f200141eb8511017e02c423a8283203e1c14397854301da255a088c6231d5a0444002862301ca0782088c6230996004c0ef8fdd072a23a206ac4a720fe09d484e852706ea0b2202dc015036204dc10981fd02d900ce05a8015036240a2009c1fd03fe004c0bf8013001224e4297842500b200141eb851116ca251422d81230065004e02c8013033601c40bb800f00b6248c7bb8f9d14520d4c000405b85f60bfc2418dae8027004c02d800507ea016406a870d1245016e02c80d500b5042e65182471f39016e00283d70816385402d40d5800a0164009829b08020352072c5ab0f590356491885b101e24e40a2894080b704b4491403392460024407893916462452009c03300b2016c1e58013000a0f5c0f0819d02ae0fec096405b80b2009c0b9804900260d4c13c403380b241cc0b9801303be340a009c00507ae1444004880b124e142c490400580b20d1402d8247002600cc013817303be0d4c0ea804918fe18c460e8c4d18aa2c740028c1280b703f406a810b068a129c0198df503f2077c0098bcf0a22121c13181fd0c1a0a14072805b1022201c4098801101220540d7828f0305016e0ff8111117e246447d80a70046016a088c345099e14442a187350d76044446088b1057e22ca088c511068a133c2a187330c9e029c37581110682214a088c511149614c41a284cf0a861ca451b838f11e22474480823b07d9042e0fc8013001207f418c880b121e0e3c45a40d5806600740134033868a133c02c81fd03f203546fa877101c2188c0a8810b0012243c45a880b17c600ca085c345094e016406a8f33037e140414d877118c20d14253805901aa3ccc2bf857d003a0754716816e81ab0354009834500b2077c0e08251048e07f40728307021a213a072c08702dd03561a28059002607f40fc84cf0a22002448788b510160c6429d40c792921e047f6868d0435004e0638013044a11ec241822103fa07e41f5401381a2) (q (ReplayFast.packedGroup 6 0x189420784e509d203ac10087cd011205c4051815b023209dc0578871151d03ae040811d1606033c03e81f10a9212f43c940e9802a03e401c81e1013611147c88dd51b8a01340d98ef917a61f643e08cd90446005c264848708f6094c205404d81a2007431284ad04020204065804d089a033a065c6070f25001600a8039043203a44ac840b022201640a781b3000a05c40fb815b00c7032c2314005860a00e4264806305a638f400240e981f200e40f0809b088a075c3ec81b3025d03960858039027203a40ef85ad0b56138c273827301d60a6c02881b30f0606cc07c80150bda057c21d80cf0f5a039410040eb807203a4275810b0272005408880eb03ee025c0e987cd04b60a7a075c01d007209cc2ff84e709c603441008081164e0474581806b041a0e0428d80eb01f503a6085813901f20054068803903c2026c2228dd501d23c7c07140e980720074256820101d2005c0ed811c81d33e445b180e8827303e410c82e50b06025c09c81df0b5a07443df850503e207d209cc0f9007207841ca812f803a0496256824b024903a6074829e824b09240de8239012e27aa08ec081019e1c6a08cc657106602ec0538302822f049400441138402154c0a081c70ce61a8c11a8827168e28a40978acb05163432088c7990811042e009803980720426115800c807307ec01c40ed849606f201cc1fd007201240848a2901da318a084ce39145100e60fe814b0072037c3a680c48073012406f80390282072433a86c5021204443e44109945238f47d1801f0881041e6818004820304f409c40ff812e097207dc2f5002103ae3a5820081cf080c68940e39fba188c1ca879281bf0d4c06eca290091036e0008d8e81ab06cc21d905b0fb1032e02585f50be6052482f82228127016c06584eb01960c8c02c84a90b92077c27282010026012c06880d5032e2d2403e8f21019e004c02580d100b21c6c2a98fa9012600446bc8d97085e313206ac04b0026032c19180590b92080427284a903be0c7c06a81f104aa3f5c1a081f1049e0214009804b0f76086408c8e8b13560daa06ac0d1008609ac59a865f01021c6c06780fa819715a4064ca0b001902e62c784eb03be08d44ac87bf01c20154089801d02c62a9c16380b900e2071c08386730d460994678813b1679015627581df12b21efc02a87f4818f145c06a85df072102de052800913da2a5441c40ad816608ba04dc171001a05a40af80ad099207843da825d00fa1ee404d83f1016d026e056800d03c205c4264815f02d21ed412e807d0f72031c0f680150136131c2048625022e1df44bc40c782be05a43da800d07ee02de11480b58492012a04dc16902e2003405684c902be07843da825d0f7201f4042801500b203e4078842d013610f405a81eb081208a40c282e6816b0f241e389f4815b00340af816903c21ed412e806b01f203c40b8800100e2004405a8201015a021419b83c90a7102d624e82c720e6340c51389e4816301245a9801081533acc64b408b88760b4c085407785522cf2028c3f307fa188c03b805500a206cc4d5833280ef3d3c4d486d480cf0b1c182807080c710ec1c2405f8a1a0e0a02dc29d0019012e117800c806308b4006402b84620032009c233001b245401880b510b600c400680131c3e2f2403b8949031e0e1c182880f128e25040d582b30d6a1d0c374865d07c604047579067018e36140f3804b00be134417586551c15004e01880b5101e06ac009802b12ae219449f861f12a2022c49b843b1d9500ae49c805b12921854009800d060a203c0d582a1015200241608eb712a2145c35c86b10d6e193c367872f17ce3aa456f80ff0056012c0338f7b096a18fc31482a50ae610742d3405b8062387c0064013802600c405a800d00c624f449f805b125a145c70f880f127a06ac42c8e810a6222e2031c031016a203c0d5806312ae219430f808b126e0e2c21d89491d963ff2045c03112ae003440787fd016e252412c83fd01c223fa031c01300b600c40068e1f101e002403180b70189018e01880b51792216a02dc0310876022a006c05b129200341c58030801b016c4a48009006202d4052880f001a00c202dc80f0062016c4dc8ab5016a219202dc0090c3e203c02d89510d6e1cbc49189030149016e2c7880f001206ac018805b17c602d46f08855135e2ed445a405b901e00c455a80b5051a203c004803100b606ac4298de105c60c0441f4031901e24544a281ad0012187405285311296144c27089510596031414680c9006210941be87730b9e00a40bb40319cae1c0472287070e1614c472d8aa90c3a2b8c2ca8e590e8200ac0a1826d04de04fc06e8031023a165c1328de50ccd008e62d86311a95003606f81a5014e14c40588915001a008c49580db123d008e37586512049003648a861f01be163c0538531135e018c3758023019619246ee81cf1c8a1adc14d8e5912a2078c146800d126223d438181b3028a2d7c3df8f23150a0424496400d8a2e00344a740df911a14c448a81ab016221940dd80db921a0a3418040738552372a037ccd91c2a1e142c683ae806314c405382a70062070a030c96110da25f201bc0bb108214c432b80a7054e213c4688de10fb601bc104806103c606940d5905f12c2220443380370b76183c2ba842080df14c405386931c8a193c39486eb12ee) (ReplayFast.packedGroup 6 0x3132008c0010a1100166178001806e000400280be8003000404980111c72000404980dc8003000400b83050032068c33a86c5002238e478d8048802f078400b801e8033078400d80050096007c00c82c7020a121200cc1e1000a006200fc023002238e408340118002004200bc00509090046002804b03f600bc0118141039219d4362801f005a005c00f8023002200940178141039219cc351800503be00d2012c023003e001401581e1056a121200fc023005a0d4c008802f000a0094015803903be012c0a081fb039219b471e874d203a1a5c00f8c63006500e601180250022318c0028cd7195e35446aa85510b4500ae011802d002200bc002803903be012c0a081fb039219b46f3802b203a42ac0c38d6315ca019465c4039803600340f08c79005e008c61d81c90cde18ac0168011007242a485581b91ac500e60118011026d0096011802d06a6004401780050072077c025814103f60724122866d0d2e009471e81870e9a007c65c821101b5009601780230036004401680390282072433686971bce001402581fb048a077c1a9802b004a2a4c63e835906c60c2c1088d5914f600f46b54039860a00140f08485061100de00281fb009500d666b8caf18e6352c6aa8237051500b60118011028200bc0e486750d8a00b2019ccaf18e608446a2402d80920b346d2402b99ae32bc697878b18e500965f58b99178a2e7c51d8baf00ca2f2a008c005009607ec0118025009202f4008402581be008e163801b000a0174025401b800a00aa00cc31d0909005e8558f01165500160068005002e01640b94017800a024c0f08a0b088a001404981e1003600645058b2501a2010c00b8b3d053a0804040802303da3bf459a8047004a046c03386cc804b024c0f08053009e16d467880a51356021c4d2813116f200ec7f5401b803200140498a0b0086005c0f0829d042a075c1258249069231e403580930b6a2c9459e81e1039e0294100802d03c6154c03e81150036046c0338069014e081472286b10b5e266c048828704ce0d7c17a401b99e22de47f589ab1e3a048c0474019800a005c59e802f038a19cc355809303c20a7400182011416034404d8dc51baa269400d80190f8206cc31280cb04d20a4c65f401b800a024c0f080430136000c06889a900363e440b383f7010631b405580d91d1e017a00dc005012626a42c789a5164a010c59e802f038a19cc38981e1042a075c12583490aa601ac755812321460bd45d89033174d005e002829d002e006c11980250126019c2ad88d0804b0014049829d002e006c119804303c208540eb824b04920d240128c79005b08040d987b8804b024c0f08c790086024c0f081d7069201ac05282c70402078c2a9881d004a23f403f8eb9000e0b8426289d8804b428407d401b802e001404981e1014a0a741eb80030402282c02180b3013637146ea80190176195c3e083f9036620ca00cc0050126000c59281c70cde18ac33a86450c7619b431481e10402010c059809b042a075c12583490aa61f6403581b3081e102418e888b00221aa407d839d006a02342219099031202840164017800a024c2da829d000a024c0f0800304023f7411989a9013637146ea801921e607b413d85b31f2209740d981db019e059c167801b04fe005a00cc0050126000c068820103c2154c00c802392f21c6c2418f8e8033001404980d101c6010c04d89a903c20b1c0eb824b069201c418e836b002f04b4354401581c6188c00c8a72800b003408580050046435c0858005002e008c0268025036603e400a80d100723be466c80370066088c2418a0705ee047c182805920a601ac04280730fb60bd45d04033836600e4019814d03da22a40c98206806f00dc27284e90992284408e4037940e2294111803719e101360d980d1013203f43b887cf0c46057c0678792804b06cc00a803903c216d42228f911df21f5c1948cd911a203d406b4023802e001408580f9002a029401c81a90046133c01281f7012e1f3412d820700c6002404f837b0a62025481640258216001400b8023003a005406880a500720804012862500c6013427284e901d5013645188a10099018e47e8175009b195c41983f90175009600e803904020204068809901fa1dc41bd811d164e2c0c03e8025072e1fa2012c01d002a284404a81690eae42440624023807207842da84450099005e002810b01f20054052803921e6086401180e1029e06cc0378e0700c6077c00b817108c231ea00bc1b3002e0164123909d0bda10ec012401794be071433a863b0402154c00b8f9920a6427c6e581011f0e1eda031c0150072078403181cf0626045a011c2190072042c8798005002a03e400e802700c6133c0ef895911fa005c0b88c7b0146056c78a80af001202dc0638da8802f0504100855302261d5c00b830504aa008c31884ef01a6353200bd09d1dd601ac00b82f51e9e2efc548863080c703e401c812503c1009e00e85b506f60b944ac80b900d6025c04a8b2b01610016085801501f200e4072800501d20224013817103ee07fc051815b0f9a01dc0178063060a1394274826104ee088c2438e3b0255018e0d98a0700c5009e01c8ef919b2022c02c81f9048e0704205810f004e0f52045c0391df206cc1008081011605f2044c10b01ca0014074801501a2029401c801d0222))) (q (q (ReplayFast.packedGroup 5 0x7400588a1002d007602080210017008c005800d812616d2005c0230132001c02080a500b6002c01289b9003a00ac2718013009601b40068027007e08040b8807a807f001c040806707360a3c4c540278082008c2c18d1300ba01140134025805e009401f400b8046002c2da404383c23e4403a403f80121fdc1c78876805716d4011c3d7003a02940208007004600244dc805b005600fc049806d001a22241fc8102807f001c00e802300b626e4064809b00f500ae02080070046016c203801d137201244ac8fa91c2a032422289a90402154c04d8eab024e15740024023803a0f5c02081a9014a001c01584cf0126016c01f80530a52008c7ce8fa31f9e00142f088a7033e095c81680a7091222aa011c0530026024c01180970099008e1c6801d0022008a01fc5ab03be02a201ac055006d00ae0f0802b00b6078400e80070092075c02e82010aa6004c01d904f0086026c5a2402b9f22011a010c007081d002e0498038800f017c064800700b6012c015803504aa01940fb803f000e13a427280590146025c0b8800b02b6059463d81991e2a090c01080e680cb001c02d80590126012c015803504aa080402485531c7a140c062402b800e13ac02d805901260aa4015405f83be001a020c05b021900ae1828033001b2c5c000c02f005600a400985e100021b0423881e4800f032402c81e100b6001c0068041013608047ee80c3013637141fb805f07fa0c741cc89a91d1e14341c180d9025a0192006c5b5000f0164003800c804f009c006406981aa0032005c0ff00190006000800a80cf033c0064065800209c2031c1470019018604e800c80bf07ac006405d842e0032029c2730019013612d800c809343cc0064045808a0032023c001157d010663c800c807b0554006403b80023ef201cc0011f2900de0008f76806b0864006403380023082018c001185100be0008c1e805b00045f8402b800230aa014c0011859007e0008b1c800f007c02d81e10036001c119809b18f2030c00081e1046631e404d8029063a00ac0eb87d90366102462a83b9163a314439b8c3e805700043f2806080470e0406240078036007c02d8023065a078c0f080a5058e08cc01480f10656156c17088c903da07c40158001189a001c262807f13b100ae0d980b503e5008e011832c804b00045a381291861008e000805b0992006c0f081cf014a007c02080a318f2025c3d880310ff2223407680bb0182018200fc00d0682078402d8a0b026604d407b80ef003e009403c8022804b03bc07b81350266078426487b900472324193401f81ee000c05684c880370004612401980020aa461240178002) (ReplayFast.packedGroup 3 0x10400ac0071925004600b81fb03fa004463f8041019204240078007002e42c4468400f801e16ac0ef805b001603240288623036600540b88332802b01840d985ed08761eb400880c4801f002c02d81e10c46012c4d480cd0996005401e800f009e05340d98924802f005c049800b000e006402d807503c2010c02b8a7f150e004c2258069209d006600b80038016001c001805b0026413c84088ed08f210ec6ed8062802f00e400b8041000e00ec0ef840b1f52006200bc00b002e007400940178036002c00b801d80a200da00bc28d000e002c14d8875014a0104004803510360e3c43d801f024200b2005c0070082)) (q (ReplayFast.packedGroup 2 0x263c14789811bc2413a001c003000302940038017001214c44dc80410002016c008800f005e33c401480090bc226dc4c5859d0e2e1502008c00121a6002a007c001002e002c0208007002a03840794001800e005c00589b9001e0324008801900662c5c01780290002178c018809b0876076200cc00f002e) (ReplayFast.packedGroup 0 0x1c0058017137200040498003001a016c00280130b4a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23404 : (runProg 6 (evenMask 217) (s23404,get4 s23404 0) p23404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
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
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h42 h68 h78 h82 h84 h86 h88 h92 h104 h106 h122 h126
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23404 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4799 u26 26) u72 72) u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z5927 u40 40) u104 104),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2287,Z7149,Z2287,Z2287⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z237 65),(R Z5010 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1491,Z6438,Z1491,Z1491⟩,⟨(R u113 Z2530 113),(R (R Z7370 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3505⟩,⟨⟨(R u15 Z519 15),(R (R Z5521 u26 26) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1815,(R (R (R Z6724 u40 40) u68 68) u104 104),Z1815,Z1815⟩,⟨(R u113 Z2732 113),(R (R Z7687 u92 92) u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3758⟩,⟨⟨(R u78 Z723 78),Z5670,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R Z1973 u104 104),(R (R Z6882 u68 68) u122 122),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z3050 127),(R (R (R Z7802 u40 40) u104 104) u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4108⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4839 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1282,Z6030,Z1282,Z1282⟩,⟨Z2345,(R (R Z7228 u82 82) u92 92),Z2345,Z2345⟩,(R u63 Z3274 63)⟩,⟨⟨(R u86 Z292 86),Z5045,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6541 u40 40) u104 104),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),(R (R Z7470 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3582⟩,⟨⟨Z579,(R Z5543 u26 26),Z579,Z579⟩,⟨Z1852,(R (R Z6759 u68 68) u82 82),Z1852,Z1852⟩,⟨(R Z2779 u22 22),(R (R (R Z7717 u40 40) u104 104) u122 122),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3813⟩,⟨⟨(R u79 Z754 79),(R (R Z5747 u96 96) u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2104 u42 42),(R Z6972 u92 92),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3087,(R (R Z7830 u40 40) u104 104),Z3087,Z3087⟩,(R Z4392 u26 26)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4953 u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1356,Z6138,Z1356,Z1356⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7262 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3373⟩,⟨⟨(R u1 Z411 1),(R (R (R Z5430 u26 26) u87 87) u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6590,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),(R Z7638 u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3635⟩,⟨⟨(R (R Z617 u68 68) u92 92),(R (R (R Z5566 u26 26) u42 42) u106 106),(R (R Z617 u68 68) u92 92),(R (R Z617 u68 68) u92 92)⟩,⟨Z1906,(R (R Z6824 u68 68) u92 92),Z1906,Z1906⟩,⟨(R Z2881 u24 24),(R (R Z7752 u40 40) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3854⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5784,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2214,Z6997,Z2214,Z2214⟩,(R u63 Z3127 63),(R (R (R Z4528 u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨Z156,(R (R Z4976 u26 26) u120 120),Z156,Z156⟩,⟨(R (R Z1415 u20 20) u26 26),Z6251,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2503,(R Z7290 u82 82),Z2503,Z2503⟩,Z3460⟩,⟨⟨Z459,(R (R (R Z5490 u42 42) u87 87) u106 106),Z459,Z459⟩,⟨Z1765,(R (R Z6643 u40 40) u104 104),Z1765,Z1765⟩,⟨(R Z2673 u20 20),(R Z7658 u92 92),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3697⟩,⟨⟨(R u78 Z706 78),(R Z5604 u96 96),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1941,(R (R Z6855 u68 68) u122 122),Z1941,Z1941⟩,⟨(R u113 Z2958 113),(R (R Z7779 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z3994 u26 26) u72 72)⟩,⟨⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92),(R (R Z5843 u42 42) u106 106),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92)⟩,⟨Z2251,Z7028,Z2251,Z2251⟩,Z3195,(R (R (R Z4661 u42 42) u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4815 u26 26) u72 72) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1153 u24 24),(R Z5978 u68 68),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2291 u106 106),(R (R Z7156 u40 40) u104 104),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u127 Z3261 127)⟩,⟨⟨Z247,Z5017,Z247,Z247⟩,⟨Z1497,(R Z6454 u92 92),Z1497,Z1497⟩,⟨(R u113 Z2535 113),(R (R (R Z7382 u40 40) u104 104) u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3522⟩,⟨⟨(R u79 Z543 79),(R Z5528 u26 26),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1821,(R (R Z6731 u68 68) u82 82),Z1821,Z1821⟩,⟨(R u113 Z2743 113),Z7693,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3763⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5690 u42 42) u106 106) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2001 u40 40),(R (R Z6905 u82 82) u92 92),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3061 127),(R (R Z7818 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4320 u87 87)⟩⟩,⟨⟨⟨Z35,(R (R Z4857 u72 72) u96 96),Z35,Z35⟩,⟨Z1287,Z6062,Z1287,Z1287⟩,⟨Z2351,(R (R Z7234 u82 82) u92 92),Z2351,Z2351⟩,Z3318⟩,⟨⟨(R u15 Z309 15),(R Z5054 u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6546,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),(R Z7567 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3601⟩,⟨⟨Z585,(R (R Z5548 u26 26) u120 120),Z585,Z585⟩,⟨(R Z1868 u68 68),(R (R (R Z6772 u40 40) u68 68) u104 104),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2806,(R (R Z7734 u40 40) u104 104),Z2806,Z2806⟩,Z3826⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5751 u96 96) u120 120) u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2121,(R Z6977 u92 92),Z2121,Z2121⟩,⟨Z3096,Z7844,Z3096,Z3096⟩,(R Z4408 u26 26)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4960 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1381,(R Z6182 u82 82),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7268 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3392⟩,⟨⟨(R u1 Z426 1),(R Z5441 u87 87),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1735,(R (R Z6603 u40 40) u104 104),Z1735,Z1735⟩,⟨(R u113 Z2634 113),(R (R Z7642 u92 92) u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3642⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R (R (R Z5570 u26 26) u42 42) u106 106),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1918,(R Z6839 u68 68),Z1918,Z1918⟩,⟨(R (R Z2885 u24 24) u40 40),Z7760,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3866⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R Z5798 u42 42) u106 106),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2224,Z7004,Z2224,Z2224⟩,(R u127 Z3163 127),Z4572⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4982,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1447,(R (R Z6322 u40 40) u104 104),Z1447,Z1447⟩,⟨(R u49 Z2510 49),Z7298,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3465⟩,⟨⟨(R (R (R Z484 u14 14) u26 26) u42 42),(R Z5495 u87 87),(R (R (R Z484 u14 14) u26 26) u42 42),(R (R (R Z484 u14 14) u26 26) u42 42)⟩,⟨Z1787,(R (R Z6647 u40 40) u104 104),Z1787,Z1787⟩,⟨(R u84 Z2689 84),(R Z7663 u92 92),(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3719⟩,⟨⟨(R u78 Z710 78),Z5613,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R Z1945 u40 40),(R (R (R Z6863 u40 40) u68 68) u104 104),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2988 u26 26) u42 42),Z7784,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,(R Z4012 u72 72)⟩,⟨⟨(R Z1046 u22 22),(R (R (R Z5847 u42 42) u106 106) u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2261,(R Z7035 u122 122),Z2261,Z2261⟩,Z3201,(R (R (R Z4672 u42 42) u106 106) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4822 u26 26) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1259 u26 26),(R Z5998 u68 68),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2295,(R Z7179 u82 82),Z2295,Z2295⟩,(R u63 Z3266 63)⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R (R Z5036 u42 42) u106 106),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R (R Z6468 u40 40) u92 92) u104 104),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2541,(R (R Z7446 u40 40) u104 104),Z2541,Z2541⟩,Z3540⟩,⟨⟨(R u79 Z551 79),(R (R Z5533 u26 26) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1828,(R Z6746 u68 68),Z1828,Z1828⟩,⟨Z2753,(R (R Z7705 u40 40) u104 104),Z2753,Z2753⟩,Z3769⟩,⟨⟨(R u79 Z745 79),(R (R Z5716 u96 96) u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2019,(R Z6913 u82 82),Z2019,Z2019⟩,⟨Z3073,(R (R (R Z7822 u40 40) u104 104) u122 122),Z3073,Z3073⟩,(R (R (R Z4342 u42 42) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4869 u42 42) u72 72) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R Z6074 u40 40) u104 104),(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R (R Z1338 u82 82) u92 92) u122 122)⟩,⟨(R Z2372 u14 14),(R Z7243 u82 82),(R Z2372 u14 14),(R Z2372 u14 14)⟩,Z3326⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z5419 u26 26) u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1630 u24 24),Z6564,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2595 49),(R (R Z7598 u40 40) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3614⟩,⟨⟨Z590,(R Z5553 u26 26),Z590,Z590⟩,⟨Z1873,(R (R (R Z6786 u40 40) u68 68) u104 104),Z1873,Z1873⟩,⟨(R u63 Z2815 63),(R (R Z7741 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3830⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R (R Z5769 u42 42) u106 106),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R Z2131 u106 106),(R (R Z6981 u92 92) u122 122),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3119 u92 92) u122 122),Z7849,(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩,Z4424⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4967 u26 26),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1389 u92 92),(R Z6198 u82 82),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2475 u40 40),(R (R (R Z7275 u40 40) u82 82) u104 104),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3399⟩,⟨⟨(R u65 Z440 65),(R (R Z5462 u87 87) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1751,(R (R Z6632 u40 40) u104 104),Z1751,Z1751⟩,⟨Z2652,(R Z7646 u92 92),Z2652,Z2652⟩,Z3661⟩,⟨⟨(R u79 Z656 79),(R (R Z5580 u26 26) u126 126),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1923,(R Z6843 u68 68),Z1923,Z1923⟩,⟨(R u49 Z2921 49),Z7766,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3880⟩,⟨⟨(R Z938 u20 20),(R (R Z5817 u42 42) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2238,Z7012,Z2238,Z2238⟩,(R Z3175 u126 126),(R Z4588 u126 126)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4990 u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1464,(R Z6346 u122 122),Z1464,Z1464⟩,⟨(R u49 Z2518 49),Z7356,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3491⟩,⟨⟨(R u78 Z491 78),(R (R Z5510 u26 26) u96 96),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1796,(R (R (R Z6652 u40 40) u104 104) u122 122),Z1796,Z1796⟩,⟨(R u49 Z2701 49),(R (R (R Z7668 u40 40) u92 92) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3726⟩,⟨⟨(R u78 Z715 78),(R (R Z5634 u42 42) u106 106),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1957,(R (R (R Z6867 u40 40) u68 68) u104 104),Z1957,Z1957⟩,⟨Z3018,Z7792,Z3018,Z3018⟩,(R (R Z4048 u72 72) u126 126)⟩,⟨⟨(R u86 Z1059 86),(R (R (R (R Z5851 u42 42) u106 106) u120 120) u126 126),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2273,(R (R (R Z7046 u40 40) u82 82) u104 104),Z2273,Z2273⟩,(R u63 Z3247 63),(R (R Z4737 u26 26) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4828 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1265,(R Z6018 u68 68),Z1265,Z1265⟩,⟨Z2329,(R Z7194 u82 82),Z2329,Z2329⟩,(R u63 Z3270 63)⟩,⟨⟨(R u78 Z282 78),(R (R Z5040 u42 42) u106 106),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u78 Z1532 78),(R (R Z6506 u40 40) u104 104),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u49 Z2545 49),Z7458,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3557⟩,⟨⟨Z562,(R (R (R Z5539 u26 26) u96 96) u120 120),Z562,Z562⟩,⟨Z1838,(R (R Z6754 u68 68) u82 82),Z1838,Z1838⟩,⟨(R Z2775 u22 22),(R (R Z7713 u40 40) u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3797⟩,⟨⟨(R u79 Z750 79),(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2028 u104 104),Z6930,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3082,(R (R (R Z7826 u40 40) u104 104) u122 122),Z3082,Z3082⟩,(R Z4374 u26 26)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z4888 u42 42) u72 72) u106 106) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1349,Z6090,Z1349,Z1349⟩,⟨(R u78 Z2383 78),(R Z7254 u82 82),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3353⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5423 u26 26) u87 87),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6574 u40 40) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2607 49),(R (R Z7616 u40 40) u104 104),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3618⟩,⟨⟨(R Z613 u68 68),(R (R (R Z5559 u26 26) u42 42) u106 106),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨Z1896,(R (R Z6819 u68 68) u92 92),Z1896,Z1896⟩,⟨(R u127 Z2849 127),(R (R Z7748 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3843⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5773 u42 42) u106 106) u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2189,Z6990,Z2189,Z2189⟩,(R (R Z3123 u92 92) u122 122),Z4452⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4971 u26 26),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1400,(R (R (R Z6207 u40 40) u82 82) u104 104),Z1400,Z1400⟩,⟨Z2492,(R Z7284 u82 82),Z2492,Z2492⟩,Z3418⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5474 u42 42) u87 87) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1760 u106 106),(R (R Z6638 u40 40) u104 104),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2669 u20 20),(R (R Z7651 u92 92) u122 122),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3680⟩,⟨⟨(R u79 Z660 79),(R Z5587 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1931,(R Z6850 u68 68),Z1931,Z1931⟩,⟨(R u113 Z2952 113),Z7774,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3886⟩,⟨⟨(R u84 Z952 84),(R (R (R Z5822 u42 42) u106 106) u126 126),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2247,(R (R Z7018 u40 40) u104 104),Z2247,Z2247⟩,Z3186,(R Z4640 u120 120)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5003 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1478,Z6418,Z1478,Z1478⟩,⟨(R u113 Z2526 113),Z7364,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3498⟩,⟨⟨(R u78 Z502 78),(R Z5517 u26 26),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1809,(R Z6713 u68 68),Z1809,Z1809⟩,⟨(R u49 Z2713 49),(R (R (R (R Z7672 u40 40) u92 92) u104 104) u122 122),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3746⟩,⟨⟨(R u78 Z719 78),(R Z5649 u126 126),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1968,(R Z6875 u68 68),Z1968,Z1968⟩,⟨(R u63 Z3035 63),(R (R Z7798 u40 40) u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z4092⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R Z5860 u120 120),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2277,(R (R Z7121 u40 40) u104 104),Z2277,Z2277⟩,(R u127 Z3251 127),(R (R (R Z4744 u42 42) u72 72) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1141,(R Z5954 u68 68),Z1141,Z1141⟩,⟨Z2288,(R (R Z7152 u40 40) u104 104),Z2288,Z2288⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z238 65),(R (R Z5011 u96 96) u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1494,Z6442,Z1494,Z1494⟩,⟨(R u113 Z2531 113),Z7375,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3506⟩,⟨⟨(R u15 Z524 15),(R Z5522 u26 26),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1817,(R Z6726 u68 68),Z1817,Z1817⟩,⟨(R u113 Z2733 113),Z7689,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3759⟩,⟨⟨(R u15 Z726 15),(R (R Z5673 u42 42) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1974 u104 104),(R Z6884 u82 82),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z3051 127),Z7810,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4112 u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4849 u72 72) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1283,(R Z6034 u82 82),Z1283,Z1283⟩,⟨Z2347,(R (R Z7229 u82 82) u92 92),Z2347,Z2347⟩,(R u127 Z3296 127)⟩,⟨⟨(R u86 (R u78 Z293 78) 86),(R Z5051 u120 120),(R u86 (R u78 Z293 78) 86),(R u86 (R u78 Z293 78) 86)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6542 u40 40) u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2550 49),(R (R Z7471 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3585⟩,⟨⟨Z580,(R (R (R Z5544 u26 26) u42 42) u106 106),Z580,Z580⟩,⟨Z1858,(R (R Z6761 u68 68) u82 82),Z1858,Z1858⟩,⟨(R u86 Z2789 86),Z7724,(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3814⟩,⟨⟨(R u79 Z757 79),(R Z5748 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2107 u42 42),(R Z6974 u92 92),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3089,(R (R (R Z7831 u40 40) u104 104) u122 122),Z3089,Z3089⟩,(R (R (R Z4394 u26 26) u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4955 u87 87) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1361,(R (R Z6142 u40 40) u104 104),Z1361,Z1361⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7264 u82 82) u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3375⟩,⟨⟨(R u1 Z414 1),(R (R Z5432 u87 87) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6598 u122 122),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),(R Z7639 u92 92),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3637⟩,⟨⟨Z618,(R (R (R Z5567 u26 26) u42 42) u106 106),Z618,Z618⟩,⟨Z1907,(R (R Z6827 u68 68) u92 92),Z1907,Z1907⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z7753 u40 40) u104 104) u122 122),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3860⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5789 u42 42) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2217,Z6998,Z2217,Z2217⟩,(R u63 Z3128 63),(R (R Z4561 u42 42) u106 106)⟩⟩,⟨⟨⟨Z159,(R Z4977 u26 26),Z159,Z159⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z6266 u40 40) u104 104),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R Z2504 u104 104),(R (R Z7291 u82 82) u122 122),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3462⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1770,(R (R Z6644 u40 40) u104 104),Z1770,Z1770⟩,⟨(R u84 Z2682 84),(R (R Z7659 u92 92) u122 122),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3704⟩,⟨⟨(R u78 Z707 78),(R (R Z5605 u96 96) u120 120),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨Z1942,(R (R (R Z6856 u40 40) u68 68) u104 104),Z1942,Z1942⟩,⟨Z2966,(R (R Z7780 u40 40) u104 104),Z2966,Z2966⟩,(R (R Z3996 u26 26) u72 72)⟩,⟨⟨Z1023,(R (R (R Z5844 u42 42) u106 106) u120 120),Z1023,Z1023⟩,⟨Z2252,Z7029,Z2252,Z2252⟩,Z3196,(R (R (R Z4663 u42 42) u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4816 u26 26) u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1154 u24 24),(R (R Z5982 u68 68) u92 92),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2292 u106 106),(R (R (R Z7157 u40 40) u104 104) u122 122),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u127 Z3263 127)⟩,⟨⟨Z260,Z5019,Z260,Z260⟩,⟨Z1499,(R Z6462 u92 92),Z1499,Z1499⟩,⟨(R u113 Z2537 113),(R (R (R Z7427 u40 40) u92 92) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3524⟩,⟨⟨(R u79 Z544 79),(R (R Z5529 u26 26) u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1822,(R (R Z6736 u68 68) u92 92),Z1822,Z1822⟩,⟨(R u113 Z2744 113),Z7695,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3764⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5710 u42 42) u96 96) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2002 u40 40),(R Z6907 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3062 127),(R (R Z7819 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4324 u87 87)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4858 u72 72) u96 96) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1320,Z6064,Z1320,Z1320⟩,⟨Z2356,(R (R Z7236 u82 82) u92 92),Z2356,Z2356⟩,Z3320⟩,⟨⟨(R u15 Z320 15),(R (R Z5055 u120 120) u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6548,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2573 113),(R (R (R Z7571 u40 40) u92 92) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3602⟩,⟨⟨Z586,(R (R Z5550 u26 26) u126 126),Z586,Z586⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z6773 u68 68),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u63 Z2808 63),Z7735,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3827⟩,⟨⟨(R u15 Z766 15),(R (R Z5752 u96 96) u126 126),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2122,(R Z6978 u92 92),Z2122,Z2122⟩,⟨Z3105,Z7846,Z3105,Z3105⟩,(R (R Z4410 u26 26) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4962 u87 87),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1382,(R (R Z6186 u82 82) u92 92),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3394⟩,⟨⟨Z429,(R (R (R Z5447 u42 42) u87 87) u106 106),Z429,Z429⟩,⟨(R Z1736 u42 42),(R (R Z6604 u40 40) u104 104),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2635 113),(R Z7643 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3644⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R (R (R (R Z5571 u26 26) u42 42) u106 106) u126 126),(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1919,(R Z6840 u68 68),Z1919,Z1919⟩,⟨Z2912,Z7761,Z2912,Z2912⟩,Z3868⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R (R Z5799 u42 42) u106 106) u120 120),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2235,Z7007,Z2235,Z2235⟩,(R u127 Z3164 127),Z4576⟩⟩,⟨⟨⟨Z194,(R (R Z4984 u42 42) u106 106),Z194,Z194⟩,⟨Z1452,(R (R Z6323 u40 40) u104 104),Z1452,Z1452⟩,⟨(R u49 Z2511 49),(R (R (R Z7336 u40 40) u92 92) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3467⟩,⟨⟨(R (R (R Z485 u14 14) u26 26) u42 42),(R Z5497 u87 87),(R (R (R Z485 u14 14) u26 26) u42 42),(R (R (R Z485 u14 14) u26 26) u42 42)⟩,⟨Z1788,(R (R Z6648 u40 40) u104 104),Z1788,Z1788⟩,⟨(R u84 Z2693 84),(R Z7664 u92 92),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3721⟩,⟨⟨(R u78 Z712 78),(R (R Z5618 u42 42) u106 106),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R Z1946 u40 40),(R (R (R Z6864 u40 40) u68 68) u104 104),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2989 u26 26) u42 42),Z7785,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,(R (R (R Z4024 u42 42) u72 72) u106 106)⟩,⟨⟨(R Z1048 u22 22),(R (R Z5848 u42 42) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2262,(R Z7036 u122 122),Z2262,Z2262⟩,(R u63 Z3234 63),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4823 u26 26) u72 72) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1260 u26 26),(R (R (R Z6002 u40 40) u68 68) u104 104),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2300,(R (R (R Z7181 u40 40) u82 82) u104 104),Z2300,Z2300⟩,(R u63 Z3267 63)⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R Z5037 u42 42) u106 106),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R (R (R Z1525 u14 14) u22 22) u26 26),(R Z6470 u92 92),(R (R (R Z1525 u14 14) u22 22) u26 26),(R (R (R Z1525 u14 14) u22 22) u26 26)⟩,⟨(R u49 Z2542 49),Z7450,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3542⟩,⟨⟨(R u79 Z555 79),(R (R Z5534 u26 26) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1832,(R (R Z6747 u68 68) u122 122),Z1832,Z1832⟩,⟨Z2764,Z7708,Z2764,Z2764⟩,Z3774⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5718 u42 42) u96 96) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2024 u104 104),Z6922,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3075,(R (R Z7823 u40 40) u104 104),Z3075,Z3075⟩,(R (R (R Z4344 u42 42) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4884 u42 42) u72 72) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R Z6075 u40 40) u104 104),(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R (R Z1340 u82 82) u92 92) u122 122)⟩,⟨(R (R Z2373 u14 14) u42 42),(R Z7248 u82 82),(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,Z3328⟩,⟨⟨Z364,(R (R (R Z5420 u26 26) u87 87) u96 96),Z364,Z364⟩,⟨(R Z1631 u24 24),(R Z6566 u122 122),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2596 49),Z7603,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3615⟩,⟨⟨Z595,(R Z5555 u26 26),Z595,Z595⟩,⟨Z1874,(R (R (R Z6811 u40 40) u68 68) u104 104),Z1874,Z1874⟩,⟨(R u63 Z2820 63),Z7743,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3831⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R (R Z5770 u42 42) u106 106),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R Z2133 u106 106),Z6982,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3120 u92 92) u122 122),(R Z7852 u122 122),(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩,Z4432⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4968 u26 26) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1390 u92 92),(R Z6202 u82 82),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2477,(R (R (R Z7276 u40 40) u82 82) u104 104),Z2477,Z2477⟩,Z3403⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5466 u42 42) u87 87) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1754,(R (R Z6634 u40 40) u104 104),Z1754,Z1754⟩,⟨Z2653,(R Z7647 u92 92),Z2653,Z2653⟩,Z3670⟩,⟨⟨(R u79 Z657 79),(R (R Z5581 u26 26) u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1924,(R Z6846 u68 68),Z1924,Z1924⟩,⟨(R u49 Z2927 49),(R Z7767 u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3881⟩,⟨⟨(R Z940 u20 20),(R (R Z5819 u42 42) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2240,Z7014,Z2240,Z2240⟩,Z3182,(R (R Z4594 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4992,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1465,Z6407,Z1465,Z1465⟩,⟨(R u49 Z2519 49),Z7360,(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3493⟩,⟨⟨(R u78 Z496 78),(R Z5511 u26 26),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1798,(R Z6670 u122 122),Z1798,Z1798⟩,⟨(R u49 Z2705 49),(R (R (R Z7669 u40 40) u92 92) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3729⟩,⟨⟨(R u78 Z716 78),(R (R (R Z5635 u42 42) u106 106) u120 120),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1958,(R (R (R (R Z6868 u40 40) u68 68) u104 104) u122 122),Z1958,Z1958⟩,⟨(R u63 Z3024 63),Z7794,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4064 u87 87)⟩,⟨⟨(R Z1075 u87 87),(R (R (R Z5852 u42 42) u106 106) u126 126),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2274,(R Z7048 u82 82),Z2274,Z2274⟩,(R u127 Z3248 127),(R Z4738 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4831 u42 42) u72 72) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1268,(R Z6022 u68 68),Z1268,Z1268⟩,⟨Z2338,(R (R (R Z7195 u40 40) u82 82) u104 104),Z2338,Z2338⟩,(R u63 Z3271 63)⟩,⟨⟨(R u86 Z283 86),(R (R (R Z5041 u42 42) u106 106) u126 126),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R (R Z6507 u40 40) u104 104),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u49 Z2546 49),(R Z7460 u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3559⟩,⟨⟨Z565,(R (R Z5540 u26 26) u96 96),Z565,Z565⟩,⟨(R Z1839 u40 40),(R (R Z6755 u68 68) u82 82),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z2776 u22 22),(R (R Z7714 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3799⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5736 u42 42) u96 96) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2029,(R (R Z6939 u40 40) u104 104),Z2029,Z2029⟩,⟨Z3084,(R (R Z7827 u40 40) u104 104),Z3084,Z3084⟩,(R (R Z4378 u26 26) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4900 u72 72) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1350,Z6093,Z1350,Z1350⟩,⟨(R u78 Z2389 78),(R Z7255 u82 82),(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3357⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R (R Z5424 u26 26) u42 42) u87 87) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6575 u40 40) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),(R (R (R Z7617 u40 40) u104 104) u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3619⟩,⟨⟨(R Z614 u92 92),(R Z5562 u26 26),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1899,(R (R Z6820 u68 68) u92 92),Z1899,Z1899⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z7749 u40 40) u104 104),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3847⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5775,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2191,Z6993,Z2191,Z2191⟩,Z3124,Z4456⟩⟩,⟨⟨⟨Z146,(R (R (R Z4972 u26 26) u42 42) u106 106),Z146,Z146⟩,⟨Z1401,(R (R (R Z6208 u40 40) u82 82) u104 104),Z1401,Z1401⟩,⟨Z2493,(R Z7285 u82 82),Z2493,Z2493⟩,Z3420⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5481 u42 42) u87 87) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1761,(R (R Z6639 u40 40) u104 104),Z1761,Z1761⟩,⟨(R Z2670 u20 20),(R (R (R Z7653 u40 40) u92 92) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3684⟩,⟨⟨(R u78 Z702 78),Z5588,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1932,(R Z6851 u68 68),Z1932,Z1932⟩,⟨(R u113 Z2953 113),(R (R Z7776 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z3894 u72 72)⟩,⟨⟨(R u84 Z953 84),(R (R Z5839 u42 42) u106 106),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2248,(R (R Z7019 u40 40) u104 104),Z2248,Z2248⟩,Z3188,(R (R Z4652 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z5005 u42 42) u96 96) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1479,(R (R Z6422 u40 40) u104 104),Z1479,Z1479⟩,⟨(R u113 Z2527 113),Z7365,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3500⟩,⟨⟨(R Z509 u106 106),(R (R Z5518 u26 26) u120 120),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1812,(R (R Z6714 u68 68) u82 82),Z1812,Z1812⟩,⟨(R u49 Z2719 49),(R Z7683 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3747⟩,⟨⟨(R u78 Z720 78),(R Z5650 u120 120),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1969,(R (R Z6877 u68 68) u122 122),Z1969,Z1969⟩,⟨(R u63 Z3037 63),(R (R Z7799 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4096 u42 42) u106 106)⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),(R Z5868 u126 126),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2278,(R (R Z7130 u40 40) u104 104),Z2278,Z2278⟩,(R u127 Z3252 127),(R Z4747 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4813 u26 26) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1150 u24 24),(R (R Z5962 u68 68) u82 82),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2289 u106 106),(R (R Z7153 u40 40) u104 104),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z239 65),(R (R Z5014 u42 42) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1495,(R Z6446 u122 122),Z1495,Z1495⟩,⟨(R u113 Z2532 113),(R (R Z7378 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3517⟩,⟨⟨(R u15 Z531 15),(R Z5523 u26 26),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1818,(R Z6728 u68 68),Z1818,Z1818⟩,⟨(R u113 Z2738 113),(R (R Z7690 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3761⟩,⟨⟨(R u15 Z728 15),(R (R Z5688 u42 42) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1976 u104 104),Z6891,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z3056 127),Z7813,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1285,Z6042,Z1285,Z1285⟩,⟨Z2348,(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),Z2348,Z2348⟩,(R (R (R Z3316 u96 96) u120 120) u126 126)⟩,⟨⟨Z300,Z5052,Z300,Z300⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6543 u40 40) u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2551 49),(R (R Z7472 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3586⟩,⟨⟨Z581,(R Z5545 u26 26),Z581,Z581⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R (R Z6763 u68 68) u82 82) u122 122),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u86 Z2798 86),(R Z7726 u122 122),(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3817⟩,⟨⟨(R u15 Z763 15),(R (R Z5749 u96 96) u126 126),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2108 u42 42),(R (R (R Z6975 u40 40) u92 92) u104 104),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3091,(R (R (R Z7832 u40 40) u104 104) u122 122),Z3091,Z3091⟩,(R (R (R Z4396 u26 26) u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4956 u87 87),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1364,(R (R Z6143 u40 40) u104 104),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3378⟩,⟨⟨(R u1 Z415 1),(R Z5435 u87 87),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6600 u122 122),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),(R Z7640 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3639⟩,⟨⟨(R u15 Z630 15),(R (R (R Z5568 u26 26) u42 42) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1912,(R (R (R Z6828 u68 68) u92 92) u122 122),Z1912,Z1912⟩,⟨(R (R Z2883 u24 24) u40 40),Z7757,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3861⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z5796 u42 42) u106 106),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2218,Z6999,Z2218,Z2218⟩,(R u63 Z3140 63),(R (R Z4564 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4978 u26 26) u126 126),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1418 u20 20) u26 26),Z6298,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R Z2505 u104 104),(R (R Z7292 u82 82) u122 122),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3463⟩,⟨⟨(R (R (R Z482 u14 14) u26 26) u42 42),(R (R (R Z5492 u42 42) u87 87) u106 106),(R (R (R Z482 u14 14) u26 26) u42 42),(R (R (R Z482 u14 14) u26 26) u42 42)⟩,⟨Z1773,(R (R Z6645 u40 40) u104 104),Z1773,Z1773⟩,⟨(R u84 Z2683 84),(R (R (R Z7660 u40 40) u92 92) u104 104),(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3706⟩,⟨⟨(R u78 Z708 78),(R (R Z5607 u96 96) u126 126),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1943,(R Z6860 u68 68),Z1943,Z1943⟩,⟨(R Z2986 u42 42),(R (R (R Z7781 u40 40) u104 104) u122 122),(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R Z4000 u72 72)⟩,⟨⟨Z1037,(R (R Z5845 u42 42) u106 106),Z1037,Z1037⟩,⟨Z2259,(R Z7030 u122 122),Z2259,Z2259⟩,Z3197,(R (R (R Z4664 u42 42) u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4817 u26 26) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1235,(R Z5990 u68 68),Z1235,Z1235⟩,⟨Z2293,Z7160,Z2293,Z2293⟩,Z3264⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z5022 u42 42) u106 106),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1500,(R (R (R Z6466 u40 40) u92 92) u104 104),Z1500,Z1500⟩,⟨(R u113 Z2538 113),Z7444,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3536⟩,⟨⟨(R u79 Z545 79),(R (R Z5531 u26 26) u126 126),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1826,(R Z6738 u68 68),Z1826,Z1826⟩,⟨(R u113 Z2745 113),(R Z7696 u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3765⟩,⟨⟨(R u79 Z743 79),(R Z5713 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2015,(R (R (R Z6910 u40 40) u82 82) u104 104),Z2015,Z2015⟩,⟨(R u127 Z3063 127),(R (R Z7820 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4332 u87 87)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4866 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1335 u82 82) u92 92),Z6066,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2362,(R (R (R Z7237 u82 82) u92 92) u122 122),Z2362,Z2362⟩,Z3324⟩,⟨⟨(R u79 Z341 79),(R Z5056 u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1627 u24 24),Z6558,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2593 u82 82) u122 122),(R (R Z7590 u40 40) u104 104),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,Z3604⟩,⟨⟨Z587,(R Z5551 u26 26),Z587,Z587⟩,⟨(R (R Z1870 u68 68) u104 104),(R (R Z6778 u68 68) u122 122),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u63 Z2811 63),Z7736,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3828⟩,⟨⟨(R u15 Z767 15),(R (R Z5754 u42 42) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2125,(R Z6979 u92 92),Z2125,Z2125⟩,⟨Z3114,(R Z7847 u122 122),Z3114,Z3114⟩,(R (R Z4412 u26 26) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4964 u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1383,(R Z6194 u82 82),Z1383,Z1383⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z7273 u40 40) u82 82) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3395⟩,⟨⟨(R u65 Z434 65),(R (R Z5454 u87 87) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1737 u42 42),Z6622,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2636 113),(R Z7644 u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3649⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z5573 u26 26),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1920,(R (R (R Z6841 u40 40) u68 68) u104 104),Z1920,Z1920⟩,⟨(R u49 Z2917 49),(R Z7762 u122 122),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3874⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z5800 u42 42) u106 106),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2236,(R (R Z7009 u40 40) u104 104),Z2236,Z2236⟩,(R u127 Z3165 127),(R Z4580 u120 120)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4987,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1455,(R (R Z6324 u40 40) u104 104),Z1455,Z1455⟩,⟨(R u49 Z2514 49),Z7354,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3488⟩,⟨⟨(R u78 Z486 78),(R Z5504 u87 87),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1789,(R (R (R Z6650 u40 40) u104 104) u122 122),Z1789,Z1789⟩,⟨(R Z2694 u120 120),(R Z7665 u92 92),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3722⟩,⟨⟨(R u78 Z713 78),Z5623,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1955,(R (R (R Z6865 u40 40) u68 68) u104 104),Z1955,Z1955⟩,⟨(R (R Z2990 u26 26) u42 42),Z7788,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,(R Z4028 u72 72)⟩,⟨⟨(R u86 Z1057 86),(R (R (R Z5849 u42 42) u106 106) u126 126),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2263 u42 42),(R (R Z7041 u82 82) u92 92),(R Z2263 u42 42),(R Z2263 u42 42)⟩,(R u63 Z3238 63),Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4825 u26 26) u72 72) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1262,(R (R (R Z6003 u40 40) u68 68) u104 104),Z1262,Z1262⟩,⟨Z2326,(R Z7192 u82 82),Z2326,Z2326⟩,(R u63 Z3268 63)⟩,⟨⟨(R (R Z273 u14 14) u22 22),(R (R Z5038 u42 42) u106 106),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R (R (R Z1526 u14 14) u22 22) u26 26),Z6494,(R (R (R Z1526 u14 14) u22 22) u26 26),(R (R (R Z1526 u14 14) u22 22) u26 26)⟩,⟨(R u49 Z2543 49),(R Z7452 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3543⟩,⟨⟨(R u79 Z556 79),(R (R (R (R Z5535 u26 26) u42 42) u96 96) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1833,(R (R Z6748 u68 68) u82 82),Z1833,Z1833⟩,⟨Z2765,Z7710,Z2765,Z2765⟩,Z3793⟩,⟨⟨(R u79 Z747 79),(R Z5723 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2025 u104 104),Z6924,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3079,(R (R Z7824 u40 40) u104 104),Z3079,Z3079⟩,(R (R Z4360 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4885 u42 42) u72 72) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1341,(R (R Z6076 u40 40) u104 104),Z1341,Z1341⟩,⟨Z2376,(R (R (R Z7250 u40 40) u82 82) u104 104),Z2376,Z2376⟩,Z3351⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5421 u26 26) u87 87),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1659,(R Z6568 u122 122),Z1659,Z1659⟩,⟨(R u49 Z2597 49),(R (R Z7613 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3616⟩,⟨⟨Z604,(R (R Z5556 u26 26) u120 120),Z604,Z604⟩,⟨Z1892,(R Z6816 u68 68),Z1892,Z1892⟩,⟨(R u63 Z2826 63),Z7744,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3832⟩,⟨⟨(R u79 Z791 79),(R (R (R Z5771 u42 42) u106 106) u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2134 u106 106),Z6984,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R (R Z3121 u92 92) u122 122),(R (R Z4444 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4969 u26 26),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1392 u92 92),(R Z6204 u82 82),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2478 u40 40),(R (R (R (R Z7277 u40 40) u82 82) u104 104) u122 122),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3413⟩,⟨⟨(R u65 Z446 65),(R Z5471 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1757,(R (R Z6635 u40 40) u104 104),Z1757,Z1757⟩,⟨Z2659,(R Z7648 u92 92),Z2659,Z2659⟩,Z3672⟩,⟨⟨(R u79 Z658 79),(R (R Z5583 u26 26) u126 126),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1929,(R (R Z6847 u68 68) u122 122),Z1929,Z1929⟩,⟨(R u49 Z2930 49),(R Z7768 u122 122),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3884⟩,⟨⟨(R Z941 u20 20),(R (R (R Z5820 u42 42) u106 106) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2241,(R (R Z7016 u40 40) u104 104),Z2241,Z2241⟩,Z3184,(R (R Z4596 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4995 u42 42) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1466,Z6412,Z1466,Z1466⟩,⟨(R u49 Z2524 49),(R Z7361 u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3495⟩,⟨⟨(R u78 Z497 78),(R Z5512 u26 26),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1799,(R Z6706 u122 122),Z1799,Z1799⟩,⟨(R u49 Z2706 49),(R (R (R Z7670 u40 40) u92 92) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3730⟩,⟨⟨(R u78 Z717 78),(R (R Z5636 u42 42) u106 106),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1960,(R Z6869 u68 68),Z1960,Z1960⟩,⟨(R u63 Z3025 63),(R Z7795 u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4068 u26 26)⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),(R Z5857 u120 120),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2275,(R (R Z7061 u40 40) u104 104),Z2275,Z2275⟩,(R u127 Z3249 127),(R (R Z4740 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4836 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1274,(R (R Z6026 u68 68) u122 122),Z1274,Z1274⟩,⟨Z2343,(R (R (R Z7220 u40 40) u82 82) u104 104),Z2343,Z2343⟩,(R u63 Z3272 63)⟩,⟨⟨(R u86 (R u78 Z290 78) 86),Z5043,(R u86 (R u78 Z290 78) 86),(R u86 (R u78 Z290 78) 86)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z6534,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u49 Z2547 49),(R (R Z7461 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3575⟩,⟨⟨Z573,(R (R (R Z5541 u26 26) u96 96) u126 126),Z573,Z573⟩,⟨Z1846,(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),Z1846,Z1846⟩,⟨(R Z2777 u22 22),(R (R Z7715 u40 40) u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3800⟩,⟨⟨(R u79 Z752 79),(R (R (R (R Z5737 u42 42) u96 96) u106 106) u126 126),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2083,(R (R Z6964 u40 40) u104 104),Z2083,Z2083⟩,⟨Z3085,(R (R Z7828 u40 40) u104 104),Z3085,Z3085⟩,(R Z4384 u26 26)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4903 u72 72) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1351,Z6096,Z1351,Z1351⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R Z7256 u82 82) u122 122),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,Z3359⟩,⟨⟨Z406,(R (R Z5427 u26 26) u87 87),Z406,Z406⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6576 u40 40) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),(R Z7633 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3620⟩,⟨⟨(R (R Z615 u68 68) u92 92),(R (R Z5563 u26 26) u120 120),(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨Z1901,(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),Z1901,Z1901⟩,⟨Z2860,(R (R Z7750 u40 40) u104 104),Z2860,Z2860⟩,Z3848⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5777,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2211,(R (R Z6994 u40 40) u104 104),Z2211,Z2211⟩,(R u63 Z3125 63),Z4476⟩⟩,⟨⟨⟨Z150,(R Z4973 u26 26),Z150,Z150⟩,⟨Z1404,(R Z6222 u82 82),Z1404,Z1404⟩,⟨(R Z2501 u104 104),(R (R Z7286 u82 82) u122 122),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3434⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5488 u42 42) u87 87) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1762 u106 106),(R (R Z6640 u40 40) u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2671 u20 20),(R Z7654 u92 92),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3686⟩,⟨⟨(R u78 Z703 78),(R Z5599 u96 96),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1933,(R Z6853 u68 68),Z1933,Z1933⟩,⟨(R u113 Z2955 113),(R (R Z7777 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z3976 u72 72)⟩,⟨⟨(R Z969 u87 87),(R (R (R Z5840 u42 42) u106 106) u120 120),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2249,(R (R Z7020 u40 40) u104 104),Z2249,Z2249⟩,Z3190,(R (R Z4656 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5008 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1482,(R (R Z6423 u40 40) u104 104),Z1482,Z1482⟩,⟨(R u113 Z2528 113),Z7368,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3501⟩,⟨⟨Z512,(R Z5519 u26 26),Z512,Z512⟩,⟨Z1813,(R Z6721 u68 68),Z1813,Z1813⟩,⟨(R u113 Z2727 113),(R (R Z7684 u92 92) u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3749⟩,⟨⟨(R u78 Z721 78),(R Z5652 u126 126),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1970,(R Z6879 u68 68),Z1970,Z1970⟩,⟨(R u127 Z3045 127),(R (R Z7800 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4098⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),(R Z5869 u120 120),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2285,(R (R Z7138 u40 40) u104 104),Z2285,Z2285⟩,(R u127 Z3253 127),(R Z4749 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4814 u26 26) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1151 u24 24),(R Z5970 u68 68),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2290 u106 106),(R (R Z7155 u40 40) u104 104),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u127 Z3260 127)⟩,⟨⟨Z244,Z5015,Z244,Z244⟩,⟨Z1496,(R Z6451 u92 92),Z1496,Z1496⟩,⟨(R u113 Z2534 113),(R (R Z7381 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3521⟩,⟨⟨(R u79 Z539 79),(R (R (R Z5525 u26 26) u42 42) u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1820,(R Z6729 u68 68),Z1820,Z1820⟩,⟨(R u113 Z2739 113),Z7692,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3762⟩,⟨⟨(R u15 Z735 15),(R (R Z5689 u42 42) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1977,(R (R Z6894 u40 40) u104 104),Z1977,Z1977⟩,⟨(R u127 Z3057 127),Z7815,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4316 u26 26) u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4855 u72 72) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1286,Z6050,Z1286,Z1286⟩,⟨Z2350,(R (R Z7233 u82 82) u92 92),Z2350,Z2350⟩,Z3317⟩,⟨⟨(R u15 Z308 15),(R Z5053 u126 126),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6544 u40 40) u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2568 113),(R (R (R Z7473 u40 40) u104 104) u122 122),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3589⟩,⟨⟨Z582,(R Z5547 u26 26),Z582,Z582⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z6769 u68 68),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R (R Z2800 u120 120) u126 126),(R Z7731 u122 122),(R (R Z2800 u120 120) u126 126),(R (R Z2800 u120 120) u126 126)⟩,Z3823⟩,⟨⟨(R u15 Z764 15),(R (R Z5750 u96 96) u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2109,(R Z6976 u92 92),Z2109,Z2109⟩,⟨Z3094,Z7834,Z3094,Z3094⟩,(R Z4398 u26 26)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4959 u42 42) u87 87) u106 106),Z88,Z88⟩,⟨Z1366,(R (R Z6144 u40 40) u104 104),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7267 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3380⟩,⟨⟨(R u1 Z424 1),(R (R (R Z5436 u42 42) u87 87) u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1712,(R (R Z6602 u40 40) u104 104),Z1712,Z1712⟩,⟨(R u113 Z2633 113),(R Z7641 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3641⟩,⟨⟨(R u15 Z634 15),(R (R (R (R Z5569 u26 26) u42 42) u106 106) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1917,(R (R (R Z6832 u40 40) u68 68) u104 104),Z1917,Z1917⟩,⟨(R (R Z2884 u24 24) u40 40),Z7759,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3864⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z5797 u42 42) u106 106),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2219,(R (R Z7002 u40 40) u104 104),Z2219,Z2219⟩,(R u127 Z3162 127),Z4568⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4980 u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1420 u20 20) u26 26),Z6318,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u49 Z2509 49),Z7297,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3464⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R (R (R Z5493 u42 42) u87 87) u106 106) u126 126),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1786,(R (R Z6646 u40 40) u104 104),Z1786,Z1786⟩,⟨(R u84 Z2688 84),(R Z7662 u92 92),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3716⟩,⟨⟨(R u78 Z709 78),(R (R Z5610 u42 42) u106 106),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1944,(R Z6861 u68 68),Z1944,Z1944⟩,⟨(R Z2987 u26 26),Z7782,(R Z2987 u26 26),(R Z2987 u26 26)⟩,(R Z4004 u72 72)⟩,⟨⟨Z1038,(R (R (R Z5846 u42 42) u106 106) u126 126),Z1038,Z1038⟩,⟨Z2260,Z7032,Z2260,Z2260⟩,Z3198,(R (R Z4668 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z4819 u26 26) u42 42) u72 72) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1257 u26 26),(R Z5994 u68 68),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2294 u106 106),(R Z7178 u82 82),(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z270 u22 22),Z5027,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1504,(R (R (R Z6467 u40 40) u92 92) u104 104),Z1504,Z1504⟩,⟨(R u113 Z2540 113),Z7445,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3539⟩,⟨⟨(R u79 Z550 79),(R (R Z5532 u26 26) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1827,(R (R (R Z6741 u40 40) u68 68) u104 104),Z1827,Z1827⟩,⟨Z2750,(R (R Z7698 u40 40) u104 104),Z2750,Z2750⟩,Z3767⟩,⟨⟨(R u79 Z744 79),(R Z5715 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2016,(R Z6912 u82 82),Z2016,Z2016⟩,⟨Z3071,(R (R Z7821 u40 40) u104 104),Z3071,Z3071⟩,(R Z4340 u87 87)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4867 u72 72) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u122 122),Z6070,(R (R (R Z1336 u82 82) u92 92) u122 122),(R (R (R Z1336 u82 82) u92 92) u122 122)⟩,⟨(R Z2369 u42 42),(R (R (R Z7241 u40 40) u82 82) u104 104),(R Z2369 u42 42),(R Z2369 u42 42)⟩,Z3325⟩,⟨⟨(R u79 Z344 79),(R (R Z5418 u26 26) u87 87),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1629,Z6562,Z1629,Z1629⟩,⟨Z2594,Z7595,Z2594,Z2594⟩,Z3613⟩,⟨⟨Z588,(R (R (R Z5552 u26 26) u42 42) u106 106),Z588,Z588⟩,⟨Z1871,(R Z6783 u68 68),Z1871,Z1871⟩,⟨(R u63 Z2814 63),Z7739,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3829⟩,⟨⟨(R u15 Z768 15),(R (R Z5768 u42 42) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2130 u106 106),(R Z6980 u92 92),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3118 u122 122),(R Z7848 u122 122),(R Z3118 u122 122),(R Z3118 u122 122)⟩,(R (R Z4418 u26 26) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4966 u26 26),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1388 u92 92),(R Z6196 u82 82),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2454,(R (R (R Z7274 u40 40) u82 82) u104 104),Z2454,Z2454⟩,Z3397⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1750,(R (R Z6631 u40 40) u104 104),Z1750,Z1750⟩,⟨Z2647,(R (R (R Z7645 u40 40) u92 92) u104 104),Z2647,Z2647⟩,Z3658⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R (R Z5576 u26 26) u126 126),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1922,(R Z6842 u68 68),Z1922,Z1922⟩,⟨(R u49 Z2920 49),Z7764,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3875⟩,⟨⟨Z917,(R (R (R Z5801 u42 42) u106 106) u126 126),Z917,Z917⟩,⟨Z2237,Z7011,Z2237,Z2237⟩,(R u127 Z3166 127),Z4584⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4988 u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1456,Z6342,Z1456,Z1456⟩,⟨(R u49 Z2515 49),(R (R Z7355 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3489⟩,⟨⟨Z488,(R Z5509 u26 26),Z488,Z488⟩,⟨Z1791,(R (R (R Z6651 u40 40) u104 104) u122 122),Z1791,Z1791⟩,⟨Z2700,(R (R Z7666 u92 92) u122 122),Z2700,Z2700⟩,Z3724⟩,⟨⟨(R u78 Z714 78),(R (R Z5632 u42 42) u106 106),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1956,(R (R (R Z6866 u40 40) u68 68) u104 104),Z1956,Z1956⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z7790 u122 122),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,(R (R Z4040 u72 72) u120 120)⟩,⟨⟨(R u86 Z1058 86),(R (R (R Z5850 u42 42) u106 106) u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2268 u42 42),(R Z7043 u82 82),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u63 Z3241 63),(R Z4720 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4827 u72 72) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1264,(R (R (R Z6004 u40 40) u68 68) u104 104),Z1264,Z1264⟩,⟨Z2327,(R Z7193 u82 82),Z2327,Z2327⟩,(R u63 Z3269 63)⟩,⟨⟨(R u86 (R u78 Z281 78) 86),(R (R (R Z5039 u42 42) u106 106) u120 120),(R u86 (R u78 Z281 78) 86),(R u86 (R u78 Z281 78) 86)⟩,⟨(R u86 Z1531 86),(R (R Z6505 u40 40) u104 104),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u49 Z2544 49),Z7455,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3553⟩,⟨⟨(R u79 Z557 79),(R (R Z5538 u26 26) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1834,(R (R (R Z6752 u68 68) u82 82) u92 92),Z1834,Z1834⟩,⟨Z2767,(R (R Z7712 u40 40) u104 104),Z2767,Z2767⟩,Z3794⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5734 u42 42) u96 96) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2027 u104 104),(R (R Z6925 u40 40) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3080,(R (R Z7825 u40 40) u104 104),Z3080,Z3080⟩,(R Z4370 u26 26)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1343,Z6084,Z1343,Z1343⟩,⟨(R u78 Z2378 78),(R Z7252 u82 82),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3352⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5422 u26 26) u87 87),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6570,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),(R (R Z7614 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3617⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R (R Z5558 u26 26) u126 126),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨Z1894,(R (R Z6818 u68 68) u92 92),Z1894,Z1894⟩,⟨(R u127 Z2846 127),Z7746,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3842⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5772 u42 42) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2135,(R (R Z6985 u40 40) u104 104),Z2135,Z2135⟩,(R Z3122 u92 92),Z4448⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4970 u26 26),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1393,(R (R (R Z6206 u40 40) u82 82) u104 104),Z1393,Z1393⟩,⟨(R Z2479 u40 40),(R Z7283 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3417⟩,⟨⟨(R u65 Z447 65),(R (R Z5472 u87 87) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1759 u106 106),(R (R Z6636 u40 40) u104 104),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2664,(R Z7650 u92 92),Z2664,Z2664⟩,Z3677⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5585 u26 26) u120 120) u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1930,(R (R (R Z6849 u40 40) u68 68) u104 104),Z1930,Z1930⟩,⟨(R u49 Z2932 49),(R (R Z7769 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3885⟩,⟨⟨(R u84 Z951 84),(R (R Z5821 u42 42) u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2242,(R (R Z7017 u40 40) u104 104),Z2242,Z2242⟩,Z3185,(R (R Z4624 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5002 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1470,Z6414,Z1470,Z1470⟩,⟨(R u113 Z2525 113),(R (R Z7363 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3496⟩,⟨⟨Z499,(R (R (R Z5514 u26 26) u42 42) u106 106),Z499,Z499⟩,⟨Z1800,(R Z6710 u122 122),Z1800,Z1800⟩,⟨(R u49 Z2707 49),(R (R (R Z7671 u40 40) u92 92) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3742⟩,⟨⟨(R u78 Z718 78),Z5648,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1967,(R Z6871 u68 68),Z1967,Z1967⟩,⟨(R u63 Z3031 63),(R (R Z7797 u40 40) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4084⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),Z5858,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2276,(R (R (R Z7111 u40 40) u92 92) u104 104),Z2276,Z2276⟩,(R u127 Z3250 127),(R Z4741 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4837 u72 72) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1277,(R (R Z6028 u68 68) u122 122),Z1277,Z1277⟩,⟨Z2344,(R (R Z7227 u82 82) u92 92),Z2344,Z2344⟩,(R u63 Z3273 63)⟩,⟨⟨(R u78 Z291 78),(R Z5044 u120 120),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1553,Z6540,Z1553,Z1553⟩,⟨(R u49 Z2548 49),(R (R Z7468 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3581⟩,⟨⟨Z576,(R Z5542 u26 26),Z576,Z576⟩,⟨Z1847,(R (R Z6758 u68 68) u82 82),Z1847,Z1847⟩,⟨(R Z2778 u22 22),(R (R Z7716 u40 40) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3810⟩,⟨⟨(R u79 Z753 79),(R (R Z5746 u96 96) u126 126),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2099,Z6969,Z2099,Z2099⟩,⟨Z3086,(R (R (R Z7829 u40 40) u104 104) u122 122),Z3086,Z3086⟩,(R Z4388 u26 26)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4952 u26 26) u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1355,Z6130,Z1355,Z1355⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3372⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5428 u26 26) u87 87) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6580,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2622 113),(R (R (R Z7636 u40 40) u92 92) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3633⟩,⟨⟨(R (R Z616 u68 68) u92 92),(R (R Z5565 u26 26) u126 126),(R (R Z616 u68 68) u92 92),(R (R Z616 u68 68) u92 92)⟩,⟨Z1905,(R (R Z6823 u68 68) u92 92),Z1905,Z1905⟩,⟨Z2870,(R (R Z7751 u40 40) u104 104),Z2870,Z2870⟩,Z3849⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5783 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2212,Z6996,Z2212,Z2212⟩,(R u63 Z3126 63),(R (R Z4488 u42 42) u106 106)⟩⟩,⟨⟨⟨Z152,(R Z4975 u26 26),Z152,Z152⟩,⟨Z1413,(R (R Z6230 u82 82) u122 122),Z1413,Z1413⟩,⟨(R Z2502 u104 104),(R Z7288 u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3437⟩,⟨⟨Z455,(R (R (R Z5489 u42 42) u87 87) u106 106),Z455,Z455⟩,⟨(R Z1763 u106 106),(R (R Z6642 u40 40) u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2672 u20 20),(R Z7655 u92 92),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3688⟩,⟨⟨(R u78 Z704 78),(R (R (R Z5601 u42 42) u96 96) u106 106),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1934,(R Z6854 u68 68),Z1934,Z1934⟩,⟨(R u113 Z2956 113),(R (R Z7778 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z3992 u72 72) u87 87)⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5841 u42 42) u106 106),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2250,(R (R (R Z7021 u40 40) u104 104) u122 122),Z2250,Z2250⟩,Z3194,(R (R Z4660 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5009 u96 96) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1490,Z6426,Z1490,Z1490⟩,⟨(R u113 Z2529 113),(R Z7369 u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3503⟩,⟨⟨(R u15 Z518 15),(R (R Z5520 u26 26) u126 126),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1814,(R Z6723 u68 68),Z1814,Z1814⟩,⟨(R u113 Z2731 113),(R Z7685 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3756⟩,⟨⟨(R u78 Z722 78),(R Z5653 u96 96),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R Z1972 u104 104),(R Z6881 u68 68),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z3049 127),(R (R Z7801 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4100⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R (R Z5872 u120 120) u126 126),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2286,(R (R Z7145 u40 40) u104 104),Z2286,Z2286⟩,(R u127 Z3254 127),(R (R Z4750 u72 72) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23404 ok23404)
