import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s25534 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 78070694699022) (lf 57349) (lf 57349)) (node (lf 33538393350157) (lf 7231970438291049119770) (lf 33538393350157) (lf 33538393350157)) (lf 14832853203) (lf 3506485)) (node (node (lf 10671497359) (lf 135802974240838) (lf 10671497359) (lf 10671497359)) (node (lf 1548443) (lf 9445624775231123537968) (lf 1548443) (lf 1548443)) (lf 126459139875010) (lf 126456924602470)) (node (node (lf 10805780631) (lf 8781370829800298774536) (lf 10805780631) (lf 10805780631)) (lf 1026937276964839618) (lf 8389566517) (lf 963857191340261406)) (node (node (lf 88521357615255) (lf 8781532961585907662860) (lf 88521357615255) (lf 88521357615255)) (lf 1071978770998018190) (lf 70927023611969) (lf 1116998268757737516))) (node (node (node (lf 1543626759) (lf 1071941381091909658) (lf 1543626759) (lf 1543626759)) (node (lf 3288703017) (lf 9445723842328297963546) (lf 3288703017) (lf 3288703017)) (lf 139103053766869) (lf 3211591)) (node (node (lf 792721505079378056) (lf 999920069864292403) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 11658900736126696718380) (lf 891816085681651772) (lf 11658900736126696718380) (lf 11658900736126696718380)) (lf 1108016365720846502) (lf 1135014319756378152)) (node (node (lf 10404368996933625331722) (lf 8781532959386884407304) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 44535120453701) (lf 1153058410315284664) (lf 1116998270368809024)) (node (node (lf 18144022470681) (lf 693632413309550606) (lf 18144022470681) (lf 18144022470681)) (lf 14832804051) (lf 141304224751841) (lf 9372063005305799114848))) (node (node (node (lf 9740205143286557491204) (lf 846773490995847216) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1515701) (lf 8117450185926272122912) (lf 1515701) (lf 1515701)) (lf 105785658228184424664121374) (lf 3490135)) (node (node (lf 12147990681) (lf 7305541231908302716936) (lf 12147990681) (lf 12147990681)) (node (lf 35738221944865) (lf 9445624786226239815748) (lf 35738221944865) (lf 35738221944865)) (lf 598057) (lf 1035937878545055816)) (node (node (lf 51129505521677) (lf 5903597691702104670220) (lf 51129505521677) (lf 51129505521677)) (lf 745551) (lf 16980598973) (lf 1144052853481914492)) (node (node (lf 123705863905425) (lf 9445525677347623534606) (lf 123705863905425) (lf 123705863905425)) (lf 14967038151) (lf 3358983) (lf 846751500763291656))) (node (node (node (lf 1155085) (lf 103359462211635) (lf 1155085) (lf 1155085)) (node (lf 135252279607446) (lf 7231970450385677025328) (lf 135252279607446) (lf 135252279607446)) (lf 70925010313249) (lf 3506547)) (node (node (lf 14429642899) (lf 9445372551661757775880) (lf 14429642899) (lf 14429642899)) (node (lf 1153027619828400288) (lf 8781650087062056714310) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 1056879) (lf 1135033563021803622)) (node (node (lf 121506840682637) (lf 8191075021639542636556) (lf 121506840682637) (lf 121506840682637)) (lf 5436465223) (lf 140204578824415) (lf 9150593952646429409308)) (node (node (lf 15503532199) (lf 8191345238716696985614) (lf 15503532199) (lf 15503532199)) (lf 16711950537) (lf 3260687) (lf 1112497969007476748)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1112511163281424398) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450127) (lf 882790194729222170) (lf 1450127) (lf 1450127)) (lf 16846151899) (lf 3522871)) (node (node (lf 88520417992845) (lf 1112511167039520838) (lf 88520417992845) (lf 88520417992845)) (node (lf 16778756250) (lf 1153018270220681264) (lf 16778756250) (lf 16778756250)) (lf 15369789637) (lf 1135014318682636312)) (node (node (lf 1319065) (lf 7305703361494888349704) (lf 1319065) (lf 1319065)) (lf 98530627489893313900199942) (lf 16712114405) (lf 1008898685172187176)) (node (node (lf 122606352326807) (lf 9445624755439914237964) (lf 122606352326807) (lf 122606352326807)) (lf 14698586323) (lf 8658067553) (lf 1144050653250650156))) (node (node (node (lf 10134560903) (lf 846764694902824992) (lf 10134560903) (lf 10134560903)) (node (lf 11879653521) (lf 7305703374689027883040) (lf 11879653521) (lf 11879653521)) (lf 8265136760400524181660) (lf 3195211)) (node (node (lf 5570256915) (lf 1071978764487606323) (lf 5570256915) (lf 5570256915)) (node (lf 12953559197) (lf 990895278289190972) (lf 12953559197) (lf 12953559197)) (lf 843877) (lf 900827139937992756)) (node (node (lf 14698127515) (lf 8781541966586139164680) (lf 14698127515) (lf 14698127515)) (lf 44535120453641) (lf 8523833451) (lf 1026930675867746376)) (node (node (lf 53328528777241) (lf 720654011073822734) (lf 53328528777241) (lf 53328528777241)) (lf 16443416773) (lf 1157564759124410560) (lf 135801497608240))) (node (node (node (lf 92918464454791) (lf 891809487940640816) (lf 92918464454791) (lf 92918464454791)) (node (lf 466995) (lf 891800692518862880) (lf 466995) (lf 466995)) (lf 9371954918371161129118) (lf 3277149)) (node (node (lf 116558702772370) (lf 8781280757807751200776) (lf 116558702772370) (lf 116558702772370)) (node (lf 106115557171377) (lf 1153029265336959044) (lf 106115557171377) (lf 106115557171377)) (lf 16913301708) (lf 1117009268907638868)) (node (node (lf 88521223397517) (lf 639588118269378572) (lf 88521223397517) (lf 88521223397517)) (lf 1794253) (lf 17249050845) (lf 711654505984540700)) (node (node (lf 8264866511433774596240) (lf 9445579720543152078862) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 15101255893) (lf 3211529) (lf 74772159815688))) (node (node (node (lf 1206988891270258698) (lf 1112510066856788028) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 4362543129) (lf 8191201142220318539824) (lf 4362543129) (lf 4362543129)) (lf 123710025212065) (lf 3219847)) (node (node (lf 7895918115861830975622) (lf 7305604282303086018568) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1630403) (lf 1071977664975962192) (lf 1630403) (lf 1630403)) (lf 8657952817) (lf 711654512695427100)) (node (node (lf 14832607389) (lf 7231916387398939181068) (lf 14832607389) (lf 14832607389)) (lf 6375989319) (lf 1153061708850118878) (lf 9298275991627431346204)) (node (node (lf 1384489) (lf 9445804900524521013262) (lf 1384489) (lf 1384489)) (lf 1117015867253227720) (lf 3490073) (lf 1112510063635562508)))) (node (node (node (node (lf 13020315782) (lf 720660606197432346) (lf 13020315782) (lf 13020315782)) (node (lf 16040468623) (lf 891797393983979546) (lf 16040468623) (lf 16040468623)) (lf 9224371956933029675162) (lf 3350935)) (node (node (lf 97317584773263) (lf 120952453726259) (lf 97317584773263) (lf 97317584773263)) (node (lf 68723839311925) (lf 8781650074967428808752) (lf 68723839311925) (lf 68723839311925)) (lf 16443547845) (lf 963877533244899358)) (node (node (lf 101715631349897) (lf 9445525674049088651272) (lf 101715631349897) (lf 101715631349897)) (lf 113812943986823) (lf 16980549813) (lf 98965710602284)) (node (node (lf 122606218076303) (lf 1152998479011381260) (lf 122606218076303) (lf 122606218076303)) (lf 8043744303020015894674) (lf 8658034753) (lf 9150593972437638709312))) (node (node (node (lf 11208351879) (lf 135800424103968) (lf 11208351879) (lf 11208351879)) (node (lf 434227) (lf 8781442900588476366880) (lf 434227) (lf 434227)) (lf 9298167940976408625308) (lf 3211601)) (node (node (lf 10403111059) (lf 1153052355081388083) (lf 10403111059) (lf 10403111059)) (node (lf 16980091037) (lf 8781641074365243818044) (lf 16980091037) (lf 16980091037)) (lf 843849) (lf 963877535526600768)) (node (node (lf 1286173) (lf 1071931485487497224) (lf 1286173) (lf 1286173)) (lf 4899512329) (lf 17114816731) (lf 1144024266179592264)) (node (node (lf 106113677910173) (lf 9445453619753585475598) (lf 106113677910173) (lf 106113677910173)) (lf 14832804037) (lf 1157563659344150720) (lf 135805658841139))) (node (node (node (lf 756688309946753158) (lf 990888681219186736) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 417815) (lf 999887084515360800) (lf 417815) (lf 417815)) (lf 53332690051153) (lf 3277151)) (node (node (lf 2080579607) (lf 6493893499862860808200) (lf 2080579607) (lf 2080579607)) (node (lf 141300197728417) (lf 9445732872617296904260) (lf 141300197728417) (lf 141300197728417)) (lf 16913301708) (lf 1144031966183538774)) (node (node (lf 12684861595) (lf 6493947545257412608012) (lf 12684861595) (lf 12684861595)) (lf 119860593524930) (lf 16980549821) (lf 7084306414808068325404)) (node (node (lf 15369412777) (lf 9445615749340171108366) (lf 15369412777) (lf 15369412777)) (lf 15101255881) (lf 3195149) (lf 999873890375589896))) (node (node (node (lf 13691388045) (lf 1112497972765573188) (lf 13691388045) (lf 13691388045)) (node (lf 12416622745) (lf 882802289357127728) (lf 12416622745) (lf 12416622745)) (lf 17248821469) (lf 3539325)) (node (node (lf 1261025489527685128) (lf 8781343808202534502408) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 55531042054213) (lf 1153052355081388112) (lf 55531042054213) (lf 55531042054213)) (lf 663601) (lf 900805697045331996)) (node (node (lf 34636831121435) (lf 8191147079233580695564) (lf 34636831121435) (lf 34636831121435)) (lf 6375989263) (lf 8658083965) (lf 9371954882630858309662)) (node (node (lf 11879653543) (lf 9445453626350655242266) (lf 11879653543) (lf 11879653543)) (lf 1117015867253129368) (lf 3277083) (lf 1153057303689166860)))) (node (node (node (node (lf 1105927) (lf 84667764465690) (lf 1105927) (lf 1105927)) (node (lf 16040386703) (lf 1071941381092147226) (lf 16040386703) (lf 16040386703)) (lf 68725987057693) (lf 3227973)) (node (node (lf 97317584773257) (lf 130849266335795) (lf 97317584773257) (lf 97317584773257)) (node (lf 33538661785629) (lf 882808886426894396) (lf 33538661785629) (lf 33538661785629)) (lf 131407143526599) (lf 900827139132686376)) (node (node (lf 1269787) (lf 9445579717244617195528) (lf 1269787) (lf 1269787)) (lf 7896134315035445444742) (lf 2089207) (lf 138548129792044)) (node (node (lf 999887088878043278) (lf 8781650055176219508748) (lf 999887088878043278) (lf 999887088878043278)) (lf 1531287651155091538) (lf 141304359002337) (lf 9372062987713613070400))) (node (node (node (lf 7305658333200028598407) (lf 1112511164489383968) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11363716799950966136882) (lf 846764696245076000) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 69825498701855) (lf 3391829)) (node (node (lf 12147957907) (lf 5903588682303826657288) (lf 12147957907) (lf 12147957907)) (node (lf 1135012671898681500) (lf 9445804925813288452156) (lf 1135012671898681500) (lf 1135012671898681500)) (lf 827465) (lf 1116999922857476160)) (node (node (lf 33537051025421) (lf 9445723832432693313544) (lf 33537051025421) (lf 33537051025421)) (lf 13490512009) (lf 70926889361469) (lf 1144037460319125600)) (node (node (lf 106113677893777) (lf 792711605111881742) (lf 106113677893777) (lf 106113677893777)) (lf 12618104419007622332438) (lf 3252619) (lf 693629112828510216))) (node (node (node (lf 900812294652559497) (lf 1112519961656279088) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 2023609) (lf 9445723845626832846880) (lf 2023609) (lf 2023609)) (lf 53332689952801) (lf 3285391)) (node (node (lf 10268893331) (lf 639585919246123016) (lf 10268893331) (lf 10268893331)) (node (lf 869298094524989600) (lf 1071965570347958342) (lf 869298094524989600) (lf 869298094524989600)) (lf 69826438324327) (lf 1035953271707844708)) (node (node (lf 10805813389) (lf 6493974566855176880140) (lf 10805813389) (lf 10805813389)) (lf 1810637) (lf 70927023726687) (lf 7379562406379015110684)) (node (node (lf 1867956) (lf 990869989521752078) (lf 1867956) (lf 1867956)) (lf 16711950549) (lf 3326221) (lf 1112467182681440268))) (node (node (node (lf 9961593097067773902854) (lf 1071964470836232243) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16711688377) (lf 891809488611885104) (lf 16711688377) (lf 16711688377)) (lf 1153045214564941984) (lf 107215269789760)) (node (node (lf 10805780631) (lf 7231844327605877866504) (lf 10805780631) (lf 10805780631)) (lf 11953940565910645915652) (lf 2056439) (lf 86871082631198)) (node (node (lf 34636831121423) (lf 846753701128798220) (lf 34636831121423) (lf 34636831121423)) (lf 13893165199) (lf 70927023808609) (lf 9150611973642008690728)) (node (node (lf 11879653513) (lf 792718202181648410) (lf 11879653513) (lf 11879653513)) (lf 6241869851) (lf 3277089) (lf 792711603165724686))))) (node (node (node (node (node (lf 155653) (lf 135799216144398) (lf 155653) (lf 155653)) (node (lf 164929965760524) (lf 846761397710192666) (lf 164929965760524) (lf 164929965760524)) (lf 16846135515) (lf 3522869)) (node (node (lf 13892722831) (lf 990900775847247923) (lf 13892722831) (lf 13892722831)) (node (lf 2056381) (lf 990888681219424304) (lf 2056381) (lf 2056381)) (lf 1876069) (lf 136352529252472)) (node (node (lf 10268893321) (lf 9445453616455050592264) (lf 10268893321) (lf 10268893321)) (lf 1630279) (lf 7852564565) (lf 1008893187614048286)) (node (node (lf 88521357615247) (lf 9445615748240659480588) (lf 88521357615247) (lf 88521357615247)) (lf 1513262256791076936) (lf 8658067577) (lf 1135012667535654956))) (node (node (node (lf 4764852231) (lf 1112519960179884058) (lf 4764852231) (lf 4764852231)) (node (lf 4362477613) (lf 8781650062872800903194) (lf 4362477613) (lf 4362477613)) (lf 139103322218653) (lf 3227975)) (node (node (lf 792721505079361672) (lf 1112511168515915868) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11658900736126696718364) (lf 8117459208518689669180) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 1108012517094375590) (lf 107215269134380)) (node (node (lf 10404368998033136959498) (lf 9445615746041636225032) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 4899528773) (lf 2056315) (lf 1135012668878323776)) (node (node (lf 53328528793629) (lf 6493974567954688507918) (lf 53328528793629) (lf 53328528793629)) (lf 14832804037) (lf 141304224751809) (lf 9372081032898448162936))) (node (node (node (lf 9740205152082650513412) (lf 846773494955343920) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1548469) (lf 8191237162221244547104) (lf 1548469) (lf 1548469)) (lf 9371954918371161194702) (lf 3539287)) (node (node (lf 14295670937) (lf 630578719991365640) (lf 14295670937) (lf 14295670937)) (node (lf 70922862567473) (lf 990899676335702084) (lf 70922862567473) (lf 70922862567473)) (lf 7449960547) (lf 1117002671837872200)) (node (node (lf 51131384602653) (lf 6493893502061884063756) (lf 51131384602653) (lf 51131384602653)) (lf 12175328519692063621130) (lf 139105067049149) (lf 702645107706527768)) (node (node (lf 123708011454617) (lf 7231970431693979353102) (lf 123708011454617) (lf 123708011454617)) (lf 14967038103) (lf 3383707) (lf 1112492471180820488))) (node (node (node (lf 24740957888517) (lf 103362079621180) (lf 24740957888517) (lf 24740957888517)) (node (lf 4362543157) (lf 7305757426680649449520) (lf 4362543157) (lf 4362543157)) (lf 70925010214945) (lf 3252619)) (node (node (lf 10671546503) (lf 5903651732698609958920) (lf 10671546503) (lf 10671546503)) (node (lf 565315) (lf 9445732873716808532038) (lf 565315) (lf 565315)) (lf 909393) (lf 1144040762276560998)) (node (node (lf 121508719763613) (lf 8781370831999322030092) (lf 121508719763613) (lf 121508719763613)) (lf 6376005711) (lf 9445881521099734106334) (lf 9298167905236374257692)) (node (node (lf 1368199) (lf 8781641049076476379150) (lf 1368199) (lf 1368199)) (lf 15101141145) (lf 3326223) (lf 76971183071244)))) (node (node (node (node (lf 1204359) (lf 1071934784022142990) (lf 1204359) (lf 1204359)) (node (lf 1958065) (lf 8117450182627737239578) (lf 1958065) (lf 1958065)) (lf 14967070875) (lf 3195197)) (node (node (lf 97316511015053) (lf 1071965570347876403) (lf 97316511015053) (lf 97316511015053)) (node (lf 1548349) (lf 8191345257408394657840) (lf 1548349) (lf 1548349)) (lf 16443547845) (lf 900827138327379996)) (node (node (lf 12416393353) (lf 792708306576998408) (lf 12416393353) (lf 12416393353)) (lf 98531217785703672605851654) (lf 16712114357) (lf 1116985076229275688)) (node (node (lf 122606352326799) (lf 990868890010124300) (lf 122606352326799) (lf 122606352326799)) (lf 14698602707) (lf 8658067521) (lf 1144052852273938476))) (node (node (node (lf 11208302727) (lf 1112492472791433248) (lf 11208302727) (lf 11208302727)) (node (lf 12953460881) (lf 792721500716531744) (lf 12953460881) (lf 12953460881)) (lf 9298167940976811344028) (lf 3260747)) (node (node (lf 1237139) (lf 1112519964743286878) (lf 1237139) (lf 1237139)) (node (lf 16980123837) (lf 999902477678149692) (lf 16980123837) (lf 16980123837)) (lf 8121016421) (lf 1135014320561684532)) (node (node (lf 10671579283) (lf 9445624753240890982408) (lf 10671579283) (lf 10671579283)) (lf 4899528713) (lf 17114833147) (lf 1035937875122503752)) (node (node (lf 10625756950164884652056) (lf 8117288046444081840142) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1745093) (lf 9482770506747171569856) (lf 135802974158899))) (node (node (node (lf 110510650499207) (lf 1112497971423395888) (lf 110510650499207) (lf 110510650499207)) (node (lf 466967) (lf 8781541979780278698016) (lf 466967) (lf 466967)) (lf 9371954918370892693662) (lf 3342685)) (node (node (lf 116560313385106) (lf 9445363544462503018504) (lf 116560313385106) (lf 116560313385106)) (node (lf 106115557171361) (lf 8781641078763290329156) (lf 106115557171361) (lf 106115557171361)) (lf 2064612) (lf 1135023667417153620)) (node (node (lf 103914654638235) (lf 8117206980551277395980) (lf 103914654638235) (lf 103914654638235)) (lf 1695939) (lf 17249050813) (lf 7895918118056491204636)) (node (node (lf 8265006124671624773784) (lf 882783597659455502) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 14430150857) (lf 3227913) (lf 74774777298952))) (node (node (node (lf 9887652997285959254020) (lf 999902477677985843) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3825541145) (lf 8781496952580097933360) (lf 3825541145) (lf 3825541145)) (lf 17248821471) (lf 3375485)) (node (node (lf 1253401) (lf 693629114774667272) (lf 1253401) (lf 1253401)) (node (lf 1728707) (lf 1153042459476590672) (lf 1728707) (lf 1728707)) (lf 7449747505) (lf 85771571003420)) (node (node (lf 8117414157133615939724) (lf 7305703363693911605260) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 7449731143) (lf 1148555360443678942) (lf 9372062967922403770396)) (node (node (lf 2751782921) (lf 6493974574551758274586) (lf 2751782921) (lf 2751782921)) (lf 1008923978503880856) (lf 3522841) (lf 1112511163147206668)))) (node (node (node (node (lf 872488965) (lf 792718200235491354) (lf 872488965) (lf 872488965)) (node (lf 1368207) (lf 8781541976481743814682) (lf 1368207) (lf 1368207)) (lf 1810525) (lf 3547567)) (node (node (lf 88520417976457) (lf 135804450734160) (lf 88520417976457) (lf 88520417976457)) (node (lf 35738221912093) (lf 9445732861622180626480) (lf 35738221912093) (lf 35738221912093)) (lf 1892455) (lf 1008913529518686238)) (node (node (lf 10805780617) (lf 846751502105542664) (lf 10805780617) (lf 10805780617)) (lf 127008023060679) (lf 16443416757) (lf 105562780467244)) (node (node (lf 122606218043535) (lf 8191345237617185357836) (lf 122606218043535) (lf 122606218043535)) (lf 1744981) (lf 70926620958785) (lf 9298167925027583557696))) (node (node (node (lf 13355835527) (lf 990879885126164512) (lf 13355835527) (lf 13355835527)) (node (lf 417827) (lf 9445525687243228184608) (lf 417827) (lf 417827)) (lf 1826911) (lf 3244369)) (node (node (lf 14161207443) (lf 1153057310265835630) (lf 14161207443) (lf 14161207443)) (node (lf 106115557138589) (lf 9445723861019995635772) (lf 106115557138589) (lf 106115557138589)) (lf 843817) (lf 1008913531800387648)) (node (node (lf 18143888236557) (lf 1152996279988125704) (lf 18143888236557) (lf 18143888236557)) (lf 5436416009) (lf 2089211) (lf 1135024763506229334)) (node (node (lf 123705863954589) (lf 6936768483318561112078) (lf 123705863954589) (lf 123705863954589)) (lf 16443482325) (lf 3162371) (lf 1112466082901360648))) (node (node (node (lf 900803498022609030) (lf 1112510066051481648) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 93696104730989123072213014) (lf 1071944679627030560) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 70925010329693) (lf 3318163)) (node (node (lf 5838675991) (lf 6936615357632695353352) (lf 5838675991) (lf 5838675991)) (node (lf 106115288670369) (lf 9445804930211334963268) (lf 106115288670369) (lf 106115288670369)) (lf 1957999) (lf 1117015865977405536)) (node (node (lf 14832345243) (lf 693631313797922828) (lf 14832345243) (lf 14832345243)) (lf 14832738501) (lf 139104664395965) (lf 8486258964412544385052)) (node (node (lf 1474728) (lf 891790796914212878) (lf 1474728) (lf 1474728)) (lf 16711950551) (lf 3244301) (lf 1071931485487259656))) (node (node (node (lf 13691486349) (lf 135802840023108) (lf 13691486349) (lf 13691486349)) (node (lf 16711622837) (lf 8117450194722365145136) (lf 16711622837) (lf 16711622837)) (lf 15101304993) (lf 3383707)) (node (node (lf 1261038684137005078) (lf 9445426594857286320136) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 11953940565910847266882) (lf 8781650099156684619868) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 8657707057) (lf 1008892088102420508)) (node (node (lf 52229017165851) (lf 8781442889593360089100) (lf 52229017165851) (lf 52229017165851)) (lf 7449731087) (lf 70927023841377) (lf 8412616109902717845544)) (node (node (lf 11342766217) (lf 6936768489915630878746) (lf 11342766217) (lf 11342766217)) (lf 1117015867118911640) (lf 3440927) (lf 693632411363393550)))) (node (node (node (node (lf 1006706695) (lf 135800021450778) (lf 1006706695) (lf 1006706695)) (node (lf 130853696225422) (lf 1153006175592775706) (lf 130853696225422) (lf 130853696225422)) (lf 12839366271999406669852) (lf 3260741)) (node (node (lf 720655664502898824) (lf 130849870561360) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 68723570810909) (lf 8191237177614407335996) (lf 68723570810909) (lf 68723570810909)) (lf 127008828350631) (lf 1026927928699289640)) (node (node (lf 10404098780955983101962) (lf 7305793433487435923464) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 8486430125394151096454) (lf 2023655) (lf 900818891184865332)) (node (node (lf 999887088878010510) (lf 9445732841830971326476) (lf 999887088878010510) (lf 999887088878010510)) (lf 14832804051) (lf 141304359002305) (lf 9372081002112122585152))) (node (node (node (lf 1122313) (lf 1071944679626792992) (lf 1122313) (lf 1122313)) (node (lf 1387172460931489842) (lf 8781496943784004911136) (lf 1387172460931489842) (lf 1387172460931489842)) (lf 69825364418591) (lf 3490133)) (node (node (lf 12147990675) (lf 6493884492663606050824) (lf 12147990675) (lf 12147990675)) (node (lf 4362592287) (lf 891820483728162884) (lf 4362592287) (lf 4362592287)) (lf 827433) (lf 1135014321366990912)) (node (node (lf 51129237069837) (lf 8781650052977196253192) (lf 51129237069837) (lf 51129237069837)) (lf 13490495625) (lf 14020102025499227619388) (lf 1117019161089736806)) (node (node (lf 123705863938193) (lf 8117360104038119899150) (lf 123705863938193) (lf 123705863938193)) (lf 12618104422856248573974) (lf 3326211) (lf 1112473779482869768))) (node (node (node (lf 106507) (lf 1153057306105086000) (lf 106507) (lf 106507)) (node (lf 1368215) (lf 8781650066171335786528) (lf 1368215) (lf 1368215)) (lf 70925010329633) (lf 3359091)) (node (node (lf 10671562903) (lf 8117206978352254140424) (lf 10671562903) (lf 10671562903)) (node (lf 1153027620096901296) (lf 1153030364848586822) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 17114718439) (lf 1117018065000661092)) (node (node (lf 12684894365) (lf 7231844329804901122060) (lf 12684894365) (lf 12684894365)) (lf 14832738445) (lf 141304358985967) (lf 9298059818845317169180)) (node (node (lf 15302295720) (lf 999877188910710798) (lf 15302295720) (lf 15302295720)) (lf 16711852233) (lf 3162383) (lf 1112477078286237708))) (node (node (node (lf 1216014781350232070) (lf 1112519962998456388) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 12416524441) (lf 8117459201921619902512) (lf 12416524441) (lf 12416524441)) (lf 6913040483) (lf 109964250185800)) (node (node (lf 10268893321) (lf 720650712538939400) (lf 10268893321) (lf 10268893321)) (lf 954875284611965122) (lf 2056419) (lf 810734804009386014)) (node (node (lf 52229017165839) (lf 9445579719443640451084) (lf 52229017165839) (lf 52229017165839)) (lf 16040845519) (lf 70927023808577) (lf 9150620980841263448104)) (node (node (lf 12416524425) (lf 8117360110635189665818) (lf 12416524425) (lf 12416524425)) (lf 8255168603) (lf 3326241) (lf 1112485874513608718))))) (node (node (node (node (node (lf 155655) (lf 990869989521514510) (lf 155655) (lf 155655)) (node (lf 1351112876781576204) (lf 8781496940485470027802) (lf 1351112876781576204) (lf 1351112876781576204)) (lf 14832853147) (lf 3359031)) (node (node (lf 927828394321764486) (lf 1112510067527876678) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16845873307) (lf 999895880608383024) (lf 16845873307) (lf 16845873307)) (lf 15369789637) (lf 139651064135806)) (node (node (lf 10805780617) (lf 6936768480020026228744) (lf 10805780617) (lf 10805780617)) (lf 56630687899719) (lf 7852433461) (lf 1134993977180651550)) (node (node (lf 122606352326811) (lf 891789697402585100) (lf 122606352326811) (lf 122606352326811)) (lf 5839167571) (lf 70926889590881) (lf 1144019866924613676))) (node (node (node (lf 79187223900077411688054791) (lf 1153006175592538138) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1369129474381414440) (lf 6936768493214165762080) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 139103053717661) (lf 3342663)) (node (node (lf 1204243) (lf 1071977664975962163) (lf 1204243) (lf 1204243)) (node (lf 11658900734476825231388) (lf 8191246184813662093372) (lf 11658900734476825231388) (lf 11658900734476825231388)) (lf 1108016365720617126) (lf 109964249595948)) (node (node (lf 10671595675) (lf 891787498379329544) (lf 10671595675) (lf 10671595675)) (lf 40136939708425) (lf 8523849851) (lf 1144019868133081152)) (node (node (lf 35736342749209) (lf 6936696425724523053070) (lf 35736342749209) (lf 35736342749209)) (lf 16443482325) (lf 141304224555201) (lf 135798813253640))) (node (node (node (lf 9740205152083657170950) (lf 1112492473865175088) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16443220149) (lf 8781532972581023940640) (lf 16443220149) (lf 16443220149)) (lf 8265145767599913156766) (lf 3178845)) (node (node (lf 14295670941) (lf 8117197971152999383048) (lf 14295670941) (lf 14295670941)) (node (lf 70922862567457) (lf 999906875724660804) (lf 70922862567457) (lf 70922862567457)) (lf 8255299691) (lf 1135017070347386952)) (node (node (lf 51131384569869) (lf 7231763265011608305676) (lf 51131384569869) (lf 51131384569869)) (lf 1695949) (lf 17249050869) (lf 1008889885857513496)) (node (node (lf 123708011454609) (lf 846754800640425998) (lf 123708011454609) (lf 123708011454609)) (lf 14430036119) (lf 3424519) (lf 1112496869227397128))) (node (node (node (lf 1206980094170578948) (lf 135802303152188) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 3825639465) (lf 846773492338098224) (lf 3825639465) (lf 3825639465)) (lf 15101321437) (lf 3449251)) (node (node (lf 14429708439) (lf 6936669400828223897608) (lf 14429708439) (lf 14429708439)) (node (lf 581699) (lf 9445804931310846591046) (lf 581699) (lf 581699)) (lf 909361) (lf 1135043458626453624)) (node (node (lf 12684861581) (lf 9445453618654073847820) (lf 12684861581) (lf 12684861581)) (lf 7449747535) (lf 1153061709118619886) (lf 9371954881531346681884)) (node (node (lf 1892519) (lf 9445723835731228196878) (lf 1892519) (lf 1892519)) (lf 16711950489) (lf 3375385) (lf 76973800554508)))) (node (node (node (node (lf 1597575) (lf 1152999578522771470) (lf 1597575) (lf 1597575)) (node (lf 11879637135) (lf 8781532969282489057306) (lf 11879637135) (lf 11879637135)) (lf 14698569883) (lf 3277117)) (node (node (lf 88520417992841) (lf 1112519963132674118) (lf 88520417992841) (lf 88520417992841)) (node (lf 35738221977645) (lf 8781641067768174051376) (lf 35738221977645) (lf 35738221977645)) (lf 2007269) (lf 1035935127148740636)) (node (node (lf 1253513) (lf 8117360100739585015816) (lf 1253513) (lf 1253513)) (lf 118211393167559) (lf 16980549861) (lf 1134999474738790440)) (node (node (lf 87421577519247) (lf 999876089399083020) (lf 87421577519247) (lf 87421577519247)) (lf 14430134419) (lf 70926889394241) (lf 9298023803242437673012))) (node (node (node (lf 13355786375) (lf 891800691847618592) (lf 13355786375) (lf 13355786375)) (node (lf 106114751733905) (lf 8117360113933724549152) (lf 106114751733905) (lf 106114751733905)) (lf 9298167940976811278492) (lf 3342667)) (node (node (lf 1269907) (lf 1153043558988234803) (lf 1269907) (lf 1269907)) (node (lf 12685058205) (lf 1071960072789819452) (lf 12685058205) (lf 12685058205)) (lf 6913040425) (lf 900827140743299136)) (node (node (lf 14698143899) (lf 990866690986868744) (lf 14698143899) (lf 14698143899)) (lf 5436416069) (lf 16980599003) (lf 1117002668415320136)) (node (node (lf 10625756967207516225564) (lf 8191075022739054264334) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 2007253) (lf 1157564759124213952) (lf 16576544819))) (node (node (node (lf 110511187435657) (lf 96762392371248) (lf 110511187435657) (lf 110511187435657)) (node (lf 516147) (lf 9445624766435030515744) (lf 516147) (lf 516147)) (lf 9371950412022486253726) (lf 3162463)) (node (node (lf 116560313417874) (lf 5682236760618164142088) (lf 116560313417874) (lf 116560313417874)) (node (lf 106115557105825) (lf 9445723865418042146884) (lf 106115557105825) (lf 106115557105825)) (lf 1867980) (lf 1008923977362178134)) (node (node (lf 121506840682651) (lf 8781289767206029213708) (lf 121506840682651) (lf 121506840682651)) (lf 1794255) (lf 141304224522429) (lf 8264852999531353325596)) (node (node (lf 8265006124671624741008) (lf 8117450176030667472910) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 16711868629) (lf 3326217) (lf 135798813491208))) (node (node (node (lf 10470162573) (lf 1071960072789655603) (lf 10470162573) (lf 10470162573)) (node (lf 12953526453) (lf 9445579739234849751088) (lf 12953526453) (lf 12953526453)) (lf 15101321377) (lf 3416479)) (node (node (lf 18143619768329) (lf 8117261021547782684680) (lf 18143619768329) (lf 18143619768329)) (node (lf 1859779) (lf 1071978764487606352) (lf 1859779) (lf 1859779)) (lf 1056849) (lf 810733704497758236)) (node (node (lf 1302559) (lf 792710505600253964) (lf 1302559) (lf 1302559)) (lf 5302181903) (lf 2105473) (lf 9372080982320913285148)) (node (node (lf 3288670217) (lf 720660608143589402) (lf 3288670217) (lf 3288670217)) (lf 1117015867253227672) (lf 3162395) (lf 1071933684510515212)))) (node (node (node (node (lf 4630585349) (lf 846761396367941658) (lf 4630585349) (lf 4630585349)) (node (lf 1958055) (lf 990876586591518746) (lf 1958055) (lf 1958055)) (lf 68725987057749) (lf 3178821)) (node (node (lf 97316510998665) (lf 122052099571763) (lf 97316510998665) (lf 97316510998665)) (node (lf 68723839311917) (lf 9445804919216218685488) (lf 68723839311917) (lf 68723839311917)) (lf 6913024071) (lf 1144021518340046878)) (node (node (lf 12416458905) (lf 8117414143935113560072) (lf 12416458905) (lf 12416458905)) (lf 127008023044231) (lf 974935) (lf 109960827043884)) (node (node (lf 720663361889681550) (lf 8781641047976964751372) (lf 720663361889681550) (lf 720663361889681550)) (lf 51132995625029) (lf 8657838145) (lf 9371954901322555981888))) (node (node (node (lf 13355901063) (lf 1112510064977739808) (lf 13355901063) (lf 13355901063)) (node (lf 417811) (lf 7231970441589584003104) (lf 417811) (lf 417811)) (lf 69825498701911) (lf 3260753)) (node (node (lf 14161240211) (lf 5239505895649074839560) (lf 14161240211) (lf 14161240211)) (node (lf 139101174472885) (lf 8781650081564498575420) (lf 139101174472885) (lf 139101174472885)) (lf 8121016361) (lf 1026927930309902400)) (node (node (lf 33537319477275) (lf 8191345235418162102280) (lf 33537319477275) (lf 33537319477275)) (lf 13490512069) (lf 2056411) (lf 1026943870007279712)) (node (node (lf 106113677910161) (lf 7231916388498450808846) (lf 106113677910161) (lf 106113677910161)) (lf 1761367) (lf 3195139) (lf 639585917299965960))) (node (node (node (lf 900812294115631238) (lf 999895880608145456) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1515687) (lf 1153009474127659040) (lf 1515687) (lf 1515687)) (lf 53332690051105) (lf 3342687)) (node (node (lf 5838725143) (lf 7231763262812585050120) (lf 5838725143) (lf 5838725143)) (node (lf 141300197695649) (lf 990900775847329862) (lf 141300197695649) (lf 141300197695649)) (lf 8523735147) (lf 1135030264486920288)) (node (node (lf 121506572230797) (lf 8191048000041778364428) (lf 121506572230797) (lf 121506572230797)) (lf 1679557) (lf 16980353213) (lf 9150341751067296202780)) (node (node (lf 1867944) (lf 8781541969884674048014) (lf 1867944) (lf 1867944)) (lf 16711868617) (lf 3260685) (lf 1071931486091722760))) (node (node (node (lf 1171471) (lf 1112510067393658948) (lf 1171471) (lf 1171471)) (node (lf 12953526441) (lf 8781532981377116962864) (lf 12953526441) (lf 12953526441)) (lf 141302345474209) (lf 107213659177000)) (node (node (lf 1261038683667218440) (lf 6493974564656153624584) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 11953868501719538221060) (lf 9445732885811436437596) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 958515) (lf 1134992877669023772)) (node (node (lf 18144022421519) (lf 9445525676248111906828) (lf 18144022421519) (lf 18144022421519)) (lf 14966972615) (lf 70927023841345) (lf 8486403086197690269736)) (node (node (lf 97318121824393) (lf 7231916395095520575514) (lf 97318121824393) (lf 97318121824393)) (lf 1794139) (lf 3178785) (lf 720654009127665678)))) (node (node (node (node (lf 2617319431) (lf 990876586591281178) (lf 2617319431) (lf 2617319431)) (node (lf 1450033) (lf 8191345245313766752282) (lf 1450033) (lf 1450033)) (lf 12839492374438441861148) (lf 3342661)) (node (node (lf 792713258540826760) (lf 135805658841168) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 68723570745373) (lf 8781532987974186729532) (lf 68723570745373) (lf 68723570745373)) (lf 131407143297191) (lf 1035935127954047016)) (node (node (lf 85232590831888008332066826) (lf 882780299124572168) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 8486466157489704943750) (lf 2023639) (lf 900825488254632000)) (node (node (lf 999886538786652302) (lf 9445804899425009385484) (lf 999886538786652302) (lf 999886538786652302)) (lf 14295916741) (lf 141304358969569) (lf 9150611991234194735176))) (node (node (node (lf 40134926082057) (lf 1112519960582537248) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685090997) (lf 9445579730438756728864) (lf 12685090997) (lf 12685090997)) (lf 105785658228184424664186958) (lf 3359063)) (node (node (lf 14295474323) (lf 6936606350433440595976) (lf 14295474323) (lf 14295474323)) (node (lf 1581121) (lf 8117459212916736180292) (lf 1581121) (lf 1581121)) (lf 991305) (lf 1144021520621748288)) (node (node (lf 51131384569883) (lf 9445732839631948070920) (lf 51131384569883) (lf 51131384569883)) (lf 110514207752328) (lf 17249050875) (lf 1135043455203901560)) (node (node (lf 123708011454621) (lf 8191147080333092323342) (lf 123708011454621) (lf 123708011454621)) (lf 14967038163) (lf 3514795) (lf 720650710592782344))) (node (node (node (lf 122891) (lf 891816085010481203) (lf 122891) (lf 122891)) (node (lf 2023591) (lf 9445732852826087604256) (lf 2023591) (lf 2023591)) (lf 70925010313297) (lf 3391859)) (node (node (lf 10268893319) (lf 8190993954647226564616) (lf 10268893319) (lf 10268893319)) (node (lf 1153027620096901280) (lf 8781641079862801956934) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 17114718415) (lf 1135032463510175844)) (node (node (lf 14832378013) (lf 720652911562194956) (lf 14832378013) (lf 14832378013)) (lf 1679501) (lf 141304358985951) (lf 8265105201110486532124)) (node (node (lf 1384615) (lf 1071934784022380558) (lf 1384615) (lf 1384615)) (lf 14295834777) (lf 3211535) (lf 1112485874379390988))) (node (node (node (lf 1216014782356905994) (lf 1153057307447263300) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 16711622825) (lf 8191246178216592326704) (lf 16711622825) (lf 16711622825)) (lf 7181475939) (lf 123158389719136)) (node (node (lf 1253527) (lf 8117288043145546956808) (lf 1253527) (lf 1253527)) (lf 1026932878649893058) (lf 1126035163149254866) (lf 900806796556959774)) (node (node (lf 52228882915343) (lf 882782498147827724) (lf 52228882915343) (lf 52228882915343)) (lf 14966972559) (lf 8658083937) (lf 864790088797028396)) (node (node (lf 101716705222793) (lf 8781442897289941483546) (lf 101716705222793) (lf 101716705222793)) (lf 6376087579) (lf 3440941) (lf 846754799298174990))))) (node (node (node (node (node (lf 548883) (lf 999877188910473230) (lf 548883) (lf 548883)) (node (lf 1450151) (lf 9445579727140221845530) (lf 1450151) (lf 1450151)) (lf 14967070931) (lf 3506487)) (node (node (lf 79724190736521) (lf 999907975236206643) (lf 79724190736521) (lf 79724190736521)) (node (lf 2056347) (lf 1071953475720052784) (lf 2056347) (lf 2056347)) (lf 1876195) (lf 878307490654584856)) (node (node (lf 12416458905) (lf 7231916385199915925512) (lf 12416458905) (lf 12416458905)) (lf 98531217821735768226848834) (lf 16980582645) (lf 900812294115098664)) (node (node (lf 88521357582479) (lf 8781541968785162420236) (lf 88521357582479) (lf 88521357582479)) (lf 14430150867) (lf 70926889590849) (lf 1135043453861691436))) (node (node (node (lf 9597689991) (lf 792721498770374688) (lf 9597689991) (lf 9597689991)) (node (lf 12953460905) (lf 7231916398394055458848) (lf 12953460905) (lf 12953460905)) (lf 9298167940976811344076) (lf 3162443)) (node (node (lf 1812127763) (lf 1153057309057876060) (lf 1812127763) (lf 1812127763)) (node (lf 12953559221) (lf 9445624781828193304636) (lf 12953559221) (lf 12953559221)) (lf 9076870067985174806694) (lf 878307492533633076)) (node (node (lf 10537361555) (lf 8117459179931387346952) (lf 10537361555) (lf 10537361555)) (lf 5436416071) (lf 8389615723) (lf 1008916277358231624)) (node (node (lf 53328528793625) (lf 7231844330904412749838) (lf 53328528793625) (lf 53328528793625)) (lf 1810645) (lf 1157564759124410592) (lf 135799215906830))) (node (node (node (lf 9740205152083657170948) (lf 1112496871911751728) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 2007221) (lf 9445615759235775758368) (lf 2007221) (lf 2007221)) (lf 9371954918371161194654) (lf 3195229)) (node (node (lf 98966516727954) (lf 8190984947447971807240) (lf 98966516727954) (lf 98966516727954)) (node (lf 70922862469153) (lf 1071964470836330564) (lf 70922862469153) (lf 70922862469153)) (lf 16980418765) (lf 1144024269602144328)) (node (node (lf 10805813403) (lf 7305550241306580729868) (lf 10805813403) (lf 10805813403)) (lf 1679555) (lf 141304224719069) (lf 1134990677302935576)) (node (node (lf 7084274890716363292816) (lf 8781496933888400261134) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9076798001593970114710) (lf 3178761) (lf 891787497708085256))) (node (node (node (lf 1206988890263601156) (lf 990895278289027123) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3825639449) (lf 8117414165925346115632) (lf 3825639449) (lf 3825639449)) (lf 141302345490653) (lf 3187075)) (node (node (lf 14429642887) (lf 7231817306008113594376) (lf 14429642887) (lf 14429642887)) (node (lf 1614019) (lf 999920069864292432) (lf 1614019) (lf 1614019)) (lf 8657952849) (lf 1144050657881211000)) (node (node (lf 14832345229) (lf 6936768482219049484300) (lf 14832345229) (lf 14832345229)) (lf 5436465167) (lf 1153061709118619870) (lf 9150620974244193681436)) (node (node (lf 15503515783) (lf 8781650056275731136526) (lf 15503515783) (lf 15503515783)) (lf 16711753881) (lf 3408153) (lf 135799081926668)))) (node (node (node (node (lf 1597587) (lf 1153057303823384590) (lf 1597587) (lf 1597587)) (node (lf 16040468647) (lf 9445615755937240875034) (lf 16040468647) (lf 16040468647)) (lf 16846119067) (lf 3309885)) (node (node (lf 97316511015049) (lf 1153057307581481030) (lf 97316511015049) (lf 97316511015049)) (node (lf 35738221977629) (lf 9445723854422925869104) (lf 35738221977629) (lf 35738221977629)) (lf 1876165) (lf 1144021518205829148)) (node (node (lf 1515673) (lf 8781442887394336833544) (lf 1515673) (lf 1515673)) (lf 127007486189767) (lf 16980549845) (lf 1144006673993547816)) (node (node (lf 122606218076311) (lf 1071933684510752780) (lf 122606218076311) (lf 122606218076311)) (lf 14698569875) (lf 8658034785) (lf 9298059838636526469184))) (node (node (node (lf 10134610055) (lf 87966299349024) (lf 10134610055) (lf 10134610055)) (node (lf 105564995911824) (lf 8191147090228696973344) (lf 105564995911824) (lf 105564995911824)) (lf 9298154428528259072156) (lf 3178833)) (node (node (lf 1728659) (lf 1153057309192093790) (lf 1728659) (lf 1728659)) (node (lf 16980091061) (lf 1153024867290447932) (lf 16980091061) (lf 16980091061)) (lf 991335) (lf 954870336271843392)) (node (node (lf 981871590655615122) (lf 999873890375827464) (lf 981871590655615122) (lf 981871590655615122)) (lf 44535120437257) (lf 2072827) (lf 1135017066924834888)) (node (node (lf 10625756967207516209176) (lf 8781370833098833657870) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 134705007206597) (lf 1157564758855778496) (lf 135804450734131))) (node (node (node (lf 110512261177481) (lf 135801497845808) (lf 110512261177481) (lf 110512261177481)) (node (lf 417831) (lf 990879885126402080) (lf 417831) (lf 417831)) (lf 1843297) (lf 3211615)) (node (node (lf 116560313417880) (lf 5903597689503081414664) (lf 116560313417880) (lf 116560313417880)) (node (lf 141300197728433) (lf 8781650085962545086532) (lf 141300197728433) (lf 141300197728433)) (lf 2064588) (lf 1135024766928781398)) (node (node (lf 10537361549) (lf 9445372553860781031436) (lf 10537361549) (lf 10537361549)) (lf 1794243) (lf 16980549853) (lf 9371657643955939688476)) (node (node (lf 8265006124671490523280) (lf 8781532962685419290638) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 14430150809) (lf 3178765) (lf 990866690986631176))) (node (node (node (lf 112160656195725) (lf 1153057306910392380) (lf 112160656195725) (lf 112160656195725)) (node (lf 12416622761) (lf 7305793455477668479024) (lf 12416622761) (lf 12416622761)) (lf 141302345490593) (lf 3441021)) (node (node (lf 31338296188937) (lf 8191047997842755108872) (lf 31338296188937) (lf 31338296188937)) (node (lf 1613893) (lf 1153043558988234832) (lf 1613893) (lf 1613893)) (lf 1056817) (lf 864776900026302492)) (node (node (lf 18144022454287) (lf 8117360102938608271372) (lf 18144022454287) (lf 18144022454287)) (lf 7449862223) (lf 70927023841401) (lf 1008893184392396830)) (node (node (lf 3825541129) (lf 8781370839695903424538) (lf 3825541129) (lf 3825541129)) (lf 1117010369560772760) (lf 3195163) (lf 1112519959240359948)))) (node (node (node (node (lf 4630618117) (lf 891797393312735258) (lf 4630618117) (lf 4630618117)) (node (lf 1958031) (lf 999883785980477466) (lf 1958031) (lf 1958031)) (lf 53332555767837) (lf 3195205)) (node (node (lf 97317584773261) (lf 135804584968272) (lf 97317584773261) (lf 97317584773261)) (node (lf 68723839311901) (lf 7305793462074738245692) (lf 68723839311901) (lf 68723839311901)) (lf 7449927751) (lf 878307491728326696)) (node (node (lf 12416393353) (lf 8781496930589865377800) (lf 12416393353) (lf 12416393353)) (lf 8486466157489772093634) (lf 2040055) (lf 123154966773804)) (node (node (lf 999887088878043286) (lf 9445723834631716569100) (lf 999887088878043286) (lf 999887088878043286)) (lf 64327672045637) (lf 141304359002361) (lf 9298276011418640646208))) (node (node (node (lf 13356032135) (lf 999887084515123232) (lf 13356032135) (lf 13356032135)) (node (lf 1482805) (lf 7305757417884556427296) (lf 1482805) (lf 1482805)) (lf 53332690001951) (lf 3342673)) (node (node (lf 10537345171) (lf 5682227753418909384712) (lf 10537345171) (lf 10537345171)) (node (lf 139101174472861) (lf 9445732868219250393148) (lf 139101174472861) (lf 139101174472861)) (lf 991333) (lf 1035935129564659776)) (node (node (lf 51129505521691) (lf 8781641045777941495816) (lf 51129505521691) (lf 51129505521691)) (lf 110514274869385) (lf 2072701) (lf 1117015862554853472)) (node (node (lf 123708011454623) (lf 7305703364793423233038) (lf 123708011454623) (lf 123708011454623)) (lf 12618104422856248672278) (lf 3227907) (lf 1112467182413004808))) (node (node (node (lf 900812294652502150) (lf 1071953475719815216) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1515671) (lf 8781641058972081029152) (lf 1515671) (lf 1515671)) (lf 70925010329681) (lf 3514795)) (node (node (lf 5838659591) (lf 7305550239107557474312) (lf 5838659591) (lf 5838659591)) (node (lf 141300197630113) (lf 999907975236288582) (lf 141300197630113) (lf 141300197630113)) (lf 8523735143) (lf 1144037463741677664)) (node (node (lf 121508719730843) (lf 9445426597056309575692) (lf 121508719730843) (lf 121508719730843)) (lf 13758931085) (lf 9445872513900345000124) (lf 900805692213264412)) (node (node (lf 15302295720) (lf 9445624756539425865742) (lf 15302295720) (lf 15302295720)) (lf 15101239497) (lf 3293453) (lf 1153057303420731400))) (node (node (node (lf 1215988393071165446) (lf 1112511166905303108) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 12953526425) (lf 9445615768031868780592) (lf 12953526425) (lf 12953526425)) (lf 17248821409) (lf 13087408172)) (node (node (lf 1261038684137005064) (lf 6936696422425988169736) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 11953940559313576148996) (lf 9445804944504986124382) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 111830139851395718072385586) (lf 1144000076923781148)) (node (node (lf 52229017165847) (lf 7305757406889440149516) (lf 52229017165847) (lf 52229017165847)) (lf 16040714439) (lf 8658083961) (lf 9150485872852442087464)) (node (node (lf 12416589993) (lf 7305703371390492999706) (lf 12416589993) (lf 12416589993)) (lf 6376104027) (lf 3211553) (lf 1112477078420455438)))) (node (node (node (node (lf 4764803079) (lf 999883785980239898) (lf 4764803079) (lf 4764803079)) (node (lf 35737416605737) (lf 8781641055673546145818) (lf 35737416605737) (lf 35737416605737)) (lf 12839492374438441811996) (lf 3162439)) (node (node (lf 792721505079378060) (lf 140754065293392) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 11658630518499183001628) (lf 9445615774628938547260) (lf 11658630518499183001628) (lf 11658630518499183001628)) (lf 1108016365720846534) (lf 1116999921246863400)) (node (node (lf 10404368998033204142090) (lf 8117450172732132589576) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 1646665) (lf 17249018041) (lf 1008911879311720512)) (node (node (lf 1318945) (lf 7231817309306648477710) (lf 1318945) (lf 1318945)) (lf 1745107) (lf 141304358969537) (lf 9150620998433449492552))) (node (node (node (lf 9740061028098481635332) (lf 1153057305031344160) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12685090997) (lf 882793493264105504) (lf 12685090997) (lf 12685090997)) (lf 105784551419033653416149022) (lf 3408215)) (node (node (lf 14295670931) (lf 7231754255613330292744) (lf 14295670931) (lf 14295670931)) (node (lf 35738356162593) (lf 8781541999571487998020) (lf 35738356162593) (lf 35738356162593)) (lf 991273) (lf 1008916280780783688)) (node (node (lf 33537319477261) (lf 9445804897225986129928) (lf 33537319477261) (lf 33537319477261)) (lf 647235) (lf 16980599005) (lf 1144050654458658936)) (node (node (lf 106113677861009) (lf 8781442890692871716878) (lf 106113677861009) (lf 106113677861009)) (lf 14430134471) (lf 3547567) (lf 792708304630841352))) (node (node (node (lf 221195) (lf 1112497972228702268) (lf 221195) (lf 221195)) (node (lf 2023575) (lf 9445804910420125663264) (lf 2023575) (lf 2023575)) (lf 53332555735073) (lf 3424627)) (node (node (lf 10671546515) (lf 8781289765007005958152) (lf 10671546515) (lf 10671546515)) (node (lf 1153027620096835744) (lf 9445723866517553774662) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 139654017630414) (lf 1117019164512288870)) (node (node (lf 103914654638221) (lf 8117288045344570212364) (lf 103914654638221) (lf 103914654638221)) (lf 1695823) (lf 141304358887647) (lf 9371909845535072895004)) (node (node (lf 11342766215) (lf 1152999578523009038) (lf 11342766215) (lf 11342766215)) (lf 16711852185) (lf 3244303) (lf 1112492471449255948))) (node (node (node (lf 9731956871) (lf 108857020432435) (lf 9731956871) (lf 9731956871)) (node (lf 16711622809) (lf 8781541988576371720240) (lf 16711622809) (lf 16711622809)) (lf 15504023779) (lf 125357412974692)) (node (node (lf 88520954929289) (lf 8191075019440519381000) (lf 88520954929289) (lf 88520954929289)) (lf 1026937276696404162) (lf 8389566549) (lf 954849992085504030)) (node (node (lf 86441664369572064459407374) (lf 8117450174931155845132) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 16040714383) (lf 8658083905) (lf 1135006070465789996)) (node (node (lf 828759099802173576) (lf 9445525683944693301274) (lf 828759099802173576) (lf 828759099802173576)) (lf 14967087323) (lf 3309873) (lf 891790796242968590))))))
set_option maxRecDepth 524288 in
private def p25534 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2dca329c37516590bd617182f485f30b8c17c42f385c60bca17bc2e305ed0ede28a83b68c9b145458043b98a2a0ee2091c05f0245046e02f811a8243017c090411f80be047a183c2e5060d0c2e172830a823b017c08e407d80ba01f211dc231047501de02e807680f3017403c430985ca0c22032c05b00c901a602d806880d7016c0354641828e2f8a308c6111795184e0168ba08c230d8457045eb8c2617aa303c6650c0d16d633285b48b7718442dd45e38c22178a2e2c6690b89002633480088c77195c320462b8cae18ea314c66d0cb9009633980248c1f194c30745b78cc616da311c6630c45170633385c08b67199c2d946278cce193227bc66109ed181e32f84f6868718ac1a145c58c520d0a2e0c6270685094e3038252804b170401245b58b8a0092004c5b5001116ee2dd80088b6f16dc00445b38b660022586c36d00ba2c325c3c2e7170d2d8628d8b60968314645a04b238a362c8a18ec2e906390c5e17483168ad714642b545658a3215921c8c2eb07210bee17382fa8ad314642b444a38a36128a253c51b094d127e28d849e95f3146c57c44a18a361282252c51b09490c66174831889030bb4240430185ce0c021e3c51d078d0ebe17383ae8cb30e4c21446518cb21942611c02d020a308619c8052983f09840838c1d8482031a60dc6170b910ebe1a983af09220c0260cc37706a12fc62018bf0982f07a460ac48303a92db6174833516d9304e0828c1183f20142607c33115312ce61a98b38981b0dd45ac4c0b812204145f081fd03ea2e2411381c6981302442398b3f02120b4c0e4820d1711301e1a2834d08512f5e1a98bd6980b044c0e743a386a60b9c1d1833b05f52fee0828bfa98070b4c5fe4c0180ba17242ee804100f203ac0b681c897fb00a45fe4bff83f207525fcc09917f12cce0498b3297fb00ac1304bfb8192002c0284bf9822607e402c45cd8c2217325fbc2e716d92fd600f8b9a97e709b413b80c697e3100427e4bcb97960da41b58aec97b32fc409f8bd897e3257409c89ec8c13094c30986088bdf19a42f74bef842609825f6c1ed00892fae2e485d18cd217425f4c5d10cd217245f24be785d60d4217ec2e705f92f960098bda8c931acc35e85790d71186e32486590c3525565f28993027a25525f2c139028a28725f1c183175d14c62988566973f004c5cf4be1804e01425dac46907fe2ed25efc46517692f760fd810b00a12f6e0f68b128cbb197427b4bd9826a254a5ebc2e707620c025d5c6470c610bfe0c88baa808f0b9c17f4045808e000402245ed8bda199c30a4bd586b62f4e0b3807297030ffc5c04bd1810e2c9a2fdc6110bf52f3e16081ac979b0e9c2134bcb95c22b641b78ad695c30d941b18ae0979310241a84bc782ba10a2599c35b16652f1607580c896770d4c59d4bc38a1e13f25e0c351177f0bb427e460b8cd2182a5dec45308392eee12080ca8c1b196430645d98c2217625dcc13100e52ede1d380ce8bf319642fc46478cd2191a5dac3a708512ece12081d29763009c0438084975f02b459e4bad804e02340424bab815a2ea6205812e974f0d6c0448b32974b004c0334ba38a3a14642214ba1868e0d1419c8b2c973f01942e785d10cce19a42f685c9023a00140214b9d82c6073a5cdc013008517c632c85f0973300b419b831a972f04241d580c8972b04241d58b93815a03225c8c1090756056c06445ff8ca617fa5c7c0ad030604ba5b4c01716d12e361ae807296db0d4c5b64b8b86b20d425c4c18704c1112e1ab8072888f112c1a68446969714645a545678a32159a5c3c33b05fd2e1613e81fe8bb7176c33385c69707256409d8a2c970311a4216462d8c5a0d0a5bfc6170c612df600b806707062dee2ec86110c6d2de62e980430b97198c2e54b77828227ea5bac2570329148628b827d0a412dce1fe817d02392dc65b3806696df177430bc6690c2d2db61d182fa96d72c142e74b6980ca0bd45b3c5d90c2218725b2c6230cc6177a5b1c10d00a5238e09d88e296c307842514b5f821203225aec5170a412d6e08980529693145c5a44b59878211125abc39b09f9180e28b827d169116fe2df8602847308c411c45638a3214ac2b146398cda18e25a6c51b16992d56286855696a7174433485f696a3145c2848b4d04aa14825a7c5170a1609cc290465b8bca03ca2e1c5c30cb613da31ec63d0bc92d3623f84a2969714cc2b346058b8618141294b498a0e14825a3c52b09f917a608980568b7b16f42f44b458a3214cc27e4b43821a015a31ec6730c792d062958564967f11cc084815d039d2cf6202812e9677057459cc3b108512cde0c28b35815a04ba599c16100dd2cc613d81fe965f05640374b2d87820c62595c35d00e118663318618965309d416d43bb8a2a0eea593c35b02ce01ba18dc2e906352c961ab80709647079423f84a09643021402a805301ca09ec57f4b1386562c4a2dcc0670ba616e430c82f6963f175458ec6590c912c6e08280c69633101c27e4b17848e155a58ac40b06a1019e02d80669627007c021407b80ba01ea588c3b709ee18fc336865c8c3f199c30f4b0f83f20152586c02300f52c2e2e78b098cce176a583c0ff04c12c1633385ec960717bc33485dc96030e141db40b7816e004257fc51b03c2098257ec53305112bee28c84db03ca129a57cc1e10941) (q (ReplayFast.packedGroup 6 0xc3c678c3911949336e1af8350998b173c5848424998304c419a8a99002e01942e78b09084a122e00d833912251096174835919823312200c979084a122c2004ca5890213f2200ca99002e2a8418f812714720cf465285cf0c2a019417a8133072604342004ca580460db40938a391612336c03c800f02da05bc652448b884a2a8418f802306da0d6443283b117ae309c242848b0bbe2fc4311842f061214fc1da8cc709f91096550802306da25e418f8127147204c42128a99002e01942e78b090c3e01e4660830902da05ec1da8aab19b611941a5844499b70d6466d4cef80320042676c01b008133ae66c8064984f049c51c8cc100f205b40b78c2699b7008c1b6812714722c2430f8079061605bc0bd849714062aac58a8aac997b077410d442181122cba093c127171a1082605c37519ce2aaa5d0ccd7161910865d081131742302c04680270842014a605cba1022625e44e28c0b1532005c2108ba1024e32f45548cdb15420ba40168c2d140604ec03285cf1612339c674c6531555339e1b8817d00f9336e1918b0d19b61772289c0c70a260322605cc9308432e840898c0b17421084046812710ca2f8404681fb03e62e240e381c908ee0b6a672c18b06fa2eb2671c37f04322e245d64ce188ea10b2605cba10842049c4328c0a999f0dac24b830688430c7c5d08979024e27146678a9908422aa40828cdb0bba337e586833915413376056866499b7005c2e8861700ca0bd409d8393080110865d08339084133665b382f699af177466ac5d100cd32b61ac84cc884327144bc8ccf15320c7c5d08aa1022611cc011836d06b2005c093886519562c3465685df069a0d3c311830908420ed426883ed0a92033c1398b4899a715242674cd185a62ff46084ccf86762e8263cc40517152e865d0820918f133361088aac99970b9c1aa8350990f0bdc639c48309992e864e2897918e6321c550891319262a641988ba0990f244c1b6801b19262a64586832b002617742ef86170b96188c64382f699270d546494ca386e2328a664c3bf198f02bc1c84cc5998630645564cc386e601ea65fcc9b0b8d32de1b6849716cb0c2c5b28b0c9953100c202828898e732a418f8979196e2a645d089c5041229945d08c7313892fae08a81ce9743244c0098cbd1552042466182e31226004c09384cd06922fac06483930cba0bd409d861514062c24619816d030a32fc5d04beb9226006c05681d5140607a409d8b9b17d63092661c2e9024e219424182f70c3a1764032813b140602b40088037006a307a660c3ff00f632fe1b88aaa997b11cc1ac812710ca32ac2664cbb808632e60f481d499570d642468487195532de19a8ca8996b0d54242848b19672fc41a84cb1881a13f2210c4d108422e2a657c35909922f9e2a7853f17e22f9c27e4183830630ca656c359085a10a42a7853f07260e6c17a84fd0c2a187c2408493061532ae5f8842d085214fc5ab4ca7994e2f92654cc650679329e5f58ba4994b2cf45014ca382fa01e2650c48f17ad327e1ae8c4c991f0bf417d8c8f06a132762e78c9b96122c3264ccae100a1325e1ac8549099132561aa83371927123c17e4c918bba17440344c8f881212140944c8d88ee16c2645c5cf00d532262478300990f2fd4256830a990b16c42d7852b0ad5320e299856a98530dac61445e78c52179a640c47f094131fe2cb855698fb0d142664c7b810a00bc130412782b2049a618c37316590d0e2f88342873b07b4198804318360bd2093c127138a0e746188c7994ca31ce10b84e5155930c60468c30873b244c4bc80c51532005c09389c502620e7453280650b9e2c140ae8aa918e62a841748033028e280c0088c7787f231d6052812098e704c400b8be997d201921d4c37d08910e760938209138903161aa80c482530e741d484fc824f25e46328a99002e04c409480650b9e2c245828b0d154219940ae80a5024e2aa45018c6187f204825b4c09903f208bc1078b0716d104a60988913184a006c2e78b0918c22c3403b835f06e22a840b68aab08da0f04222844702522bf2638c3f708352c1e0888b0698df17640324c6d863e2d6a635c61f0c2931a61e280e898cf07cc10d4c6586aa318e24784cc98c3244c3368c24818b123c18080c503b1317e1aa8c4b8756312a62ec6210ba2019262dc50f0aad10961aa848f09a210941804c59866e00b40294c578abe110a62ac5350511314e13080e381be038c0084c51961201e2627c5dd00f531360498b2e962b0dec58a4c4b86760bea624cb0300f1311e0b0835b00e5311660d82f698870c9417a4c418226016261fc097164930f65fe805098770d5c0374c3982b201b261bc4b9186b12ec0214c33828e2cd2618c027182518b61fb862c985f0fe408f4c2d815a0042615c3d7039d2d7e1c98b5e8923051c5c944898912124427e40ff81fe2b82614c4970615309e59a8a02984b244c602c01300c92f8e0828050979702646024ba192262dce00d807896d3300c0284b5981f2041c1304b3b86ee0c62596c01b00f510065c98a02875f0ec41a98b3b075e0c042008403091213f2590c17d0cae2c06002807895c307d40fe82608ce70de401980848cdb006c334c5cf0ccf2c2403d466186ea1982332c02d0cc70ba4008466187fe2d6232fc0271641197602d8b688b73005c2dc465780be) (ReplayFast.packedGroup 6 0x14ce29985649a2b103c20684889a27171c688c61f185133de3788cf30bc6192a674c16f16e5336619a82fa97830d5c4bcc09500e11a2e19b8bf6890b119421342fd815a054c66d412985ce0d5417e82fb090a1a2c094464d822e33da186c53f178105c60b8864d19ba280c4bc812719b228e418689c502e2193409982e9004e00440528c931532005c67480649a1f0ffc5c54d0d86de170266cccd90c9933a62e78b0519be33a266cc33902e131c666c806a8c9b31c40568aa10c9a2a640b88979024e28e468681310282336c5544d0d815a0c8c18689c502e225e400b82e5004e2194032865d0ba60e4c30c82f709060434065824700220bac176834709fa14bc2684c7192f2193454c8aa105ca05c40938a39140604cc191865d1a1a0e4c0868c709a1b193454c8979002e049c51c8a03026601942e9861905ee120c6568aa8860f12a41834c71861a2714093841310ca05ac06480cf015609045f7421984320982047c10d004e023c608466b87fe1194214464d82e20c344e2802705ce30b4326866b024e05ac1d58171061a2714013810d181f011c02b81d1019d1bc622a8c708d17103c1a8466b867605c2326c3a302e118fe1bc8b8a8a1717242e88c04831b19ac29d417192260c344e2850b153205c40198aa1064a06320b8c50b1532244c1988171015a06343318aa0831b06342858a99024e28e448989790026050403285d30b962fd40f486191829142e4bc89130026049c51c818d028201942e985cb061a2714285800b003200cc550832b008203ac1d5864c8a1705c41738c2c82e325e44898013024e28e40c6814100ca174c30c85cb0a160c344e28c93153205c40198aa1064a2fd4314cc1705ed05c62858c931532244c198850b19262a640c68413024e05ac50189791226004c51c814100ca175458e85f90ba618642e585cf0c3e2c1417a86f10d160e4c05186291556194c550801f17ea01040f581ef01da05c2314c127147211540b98cdf035602945e2418d831a244c2858aa917ee303a0c6c9130a160634550830d138a00cc1748979024e28e431f8aa917ee2a640c686291541337e0b98ccd87fa04720c6c32b15522fdc54c8aa9061a27144bc8865199a280c2028cdf02620e9c0568b35019203340c6810f048e0984018801105d60bb41a384fd0a5e10ba66fc01f05ca004c32e80650726174c2e5804101d633ea666c9791552049c51c8133002601942e98619184b0bdc31cc4831959142e18689c5199a2a8417480330a1618e25ddc10f1775142e489831f0a1625e400981271472050403285cf0ba6172c6128a990c320bdc2418ccd1542337c002830d138a2c141fc811d02da19cc0518d038452075266fc979002632ea666c50b12263094652c303067930964bc8013024e28e40a080650baa2c742e985cb0b9e187c582831f066a2a8400f8bf517ca010413581eb14ca03ac07683ab02e202b4326c0cb04822194173830d138a0044017803104c11826244830082e303ac4bc812714720504209830d138a21844318a0302d60fe406480a5023a05c40b981a70c12106c321864d199e3332285c31f024e28e44bc8913061a27142858aa105d200cc19a8a990c5218fe0998639985a280a314c979061a27145548013024e28e403285cf0ba62c142e5861905ee120c65d80050c520fd41ff84051556280c0b9811c8c532aa41bc82e91715148e1cc862b09ed142e1818aa919420cf223dc385076e0e6431c863e861b25e4612830d002e317c54c430d92f20c3455481271472050403285cf1612309466f847b15420ba4681447b92f20c345548c2519be049c51c814100ca173c584886110c621941b68023080201e46798a0302ea2aac205810d015a324c54c832305ca01942e986190b9e187c184830b0cba0bdc1da83850c9a124c23d8393072e120c31f83ef0722032c314850b0a46329266fc1271472050403285cf1612337a612c127147225e4489801b061a2aa40a08c250b9e2c246798aab0ba618642e588651a1a343c55082e90ca6002c01b803519262a641718261021e0cc432e83931775343e4bc830d1552049c51c8141193a3092686c01b00260c7c02181e9161a2a8419a8a99182b305417b4d0b87f205bc08f4d09821a33e2681c02d1a05341e3048643077134161fc816f184f312408e448b97fa015a212c10f01fa0982186c12700ea0d64186813112f228e40998a03080a02b459e83a7085211940cd80fd01910c364bc848b1532309c1868017024e28e403285cf16122a8417484250032340e3298aab1a030dc40bd807c98330ba460c4cff8bf2178267ec10d172533ee0a98b9299f3014c02b81f9013d33de07d826099eb00dc1304cf386e205ec03c4c27824e28e44bc848b1532005c2008a031982309c192891319e302b466dc3a7198b04340644c2786da008c61381271472005c2008a03080a0d6443282f705ea120c1c9842f0852153c29f8cc50bbe188c184830b076a124c0568cf0998b049c51c807902f611945554c278c2a2c246134cc1802e04c464e806496170bb465743bd877a0e42245c30d19251006011836d02de04cc187c07916160192186c9790802122c19a8a99002e33041748359063e049c51c8865198a01940998a03080a02b459a816d19b601e42ee861705ea0bdc1c98483085e153c29f8b8b061a))) (q (ReplayFast.packedGroup 6 0x359e30f8b090046359c03c83b51b01373600f830a8cb304c432c4dcb82822fa26e4c14118df1074637864a9b8f062c3394dc585d20cd43294dc396d601926e0c54b09952a666bb806884970ffc07bc359153103c607b824b01e133d601a8cf49b7f0d5c17d4d3b82aa34ea6dec25b03fd36ee59085ce9b730ffc1ba84429b6f006c334c3670cd136d609c8b2095532aa40204db3803e0c940204399870a0e6231ac635070536c61b385d10c620cb41c14daf8266355a6d6c03306f20c6213bc27705b936ae19783829b530db46b34da786ce0e0a3bdc17d16e51dde0b480ce8eeb1dec3bb84af0ee9369600d8d27008511ee21b847a9b47044c04e40dd802a31146cf40d981ba03640084da185ee2dfc1c14d9f865e00540204d9d802e019a6cdc36700f5366610a826096432c1458483711641365e19682f69b2b120c6c9c32d19d5364628e851707d933ae00b8cea8f3f126418e477386ce01f2338c6710ee6247419189248ee70cc41958aba8ce30cb41938333123512e625c87728b7f16fc338477b897e12cc3cf44c1896212f4260877a9b1f0ce418d4b71802e2dc417a4d8d8a36146426f4d8b8036010a6c4c0ab018d0e7600a839c8b730b8c2dc479d874e10aa32bcb030cad1de605b80c8897312f426084b90ef11dce3b984bb097e1e723b9c777096e1dca073c0e701c200426c3c3c706260fca6c2c01b1b0731442e74d8182da11126bfc0330ca535f613580f29af7056c16881ca9af32c0408e4d77963e106a6bac3f706c617125e5c2d7179535ce1e683189ae30d9c5b9443180460c2a215c42b069210c26b7c141035617dc2fa8d5d8ba22c246ae80649adb005c6974d6b80a601540ee864c9ad315642204d6780460c226b2c47705a2073a6b1c35d00dd35861908aaa9abf042c11f80c69933026464c4d5d800201e26adc01f0611356609d8d57802e01926aac35d12f1354e5a781d289430794250452d8a5a0d426a8c3351925353e19083829a9b0d6c0b084289a9706f415982dc84730a4411c45678a56159a5dec3f7177935261ff837b06a1351e0b3844a9a8b318c19e4a39828228e45554a9988e22a626a1c02300f1350629b84ce96172c2c1a84d3f8b962712076c01f002a0b8c2e486210c620104184838301da11640d480650cba174c23d86190a060bda69ec0910316073269dc405085134e62058d37829e2cd269acd3316f62aaa699c0131a5f05040324aa995520e0a62bc37b18ad349e62885c6966f051c59b4d1f8b6e174a68cc37d03160212683c2d7039d335616b822e97bb31443174bb988be05bc1b38aad070518de2f1863696df025c5974aad8c5e2c245b94aab88be0e0a554c5cd0c6d05c60b8830a92270d844894a998a92109a431c361002633544314a658c4618ca51ccb7b00c9218e00f85c90c42218a501c37d0889244e00f806510cb173c2e9861f0b96218e18584b317e90ea61fc85c4857f062c1d44171895a2c4a093c357189501160b8835d02e22ee402240ef802a0db41928b7316de0bda05bc0ab04c101160228b8d02e101de08780c8808b01dc0b88865008a197c489404597ba2a64198817102ce2aa45ee8a99002a02dc55581271472347c1ca807710ca085c556836f041229940a78a0307f20c0c0b9845510c2218c0f68d190b9217dc3278045008606b421f80ed01de007415f8d069a3305c40b38aa9029e280c0938a39016e2aac0b983f91a4d2f760b8835719b221960b8807706ba21944898aa1810e01c2432c17110ca2a840a78bdc984314dc2684bdd82e20d7468c84d1176314bc1444865818a2a6205bc86500ee30840b8837d1762064c043802700e20d1c05b8bdd04c102de01381dd016e2f82610c07702e2053c61082e91a5d34c600880bb03b134be1ae837d17920a22610cc21154134660b8835d064a007c00a807709060bdc30e8d191a5317340214c2182e20d746108a9912260c9400f8015029e01dc038817106ba0df410b8aad01022bf41b58289081214bc22684d1076a120c1848d2598d60bda691c47f09f930860b8835705ce01dc1be88651a45302e204840709112f4e011836d00f12f160868c2080ef05c41ae807697830f1418c49c5802a0bd40208393178901de03b8171138a2f040938a3902de349455583fd1a52049c51c816f1a4a2aac5e98aa908aa0ff41b88cf3003200140118cdf154217bc3278339087e0ed4605831897a72f4c0b84d259a3a2a841b680231a4a2aa41fc8127147205bc694807896af0ecc5ab407782e201dc5e0ca03029e01ca03bc9c517822a644898331024e28e40b7801b002a01dc2ee8d2d8c2e321a695cb4f07d934a62ee8d278bde047a692c17117bf0ffc0b38bde97832f0455589c51a4a312c4894d2582e234946938a029a4b049c51c8cd915420dc40bd8b730bbe188c2e585dd0bde195c001801b06562c4c61481ed155a082c5324bc19896049c4e28bc102e20284037814f1a492f060b88bc11a4f053c2254bc182e22f04692ca031a4a33661d58cd89a4b244c00d8127147205bc173886515420cac1b68b730bbe188c6148aad06f6348e1a88409080e0eac3044d21887e0ed418c465f810e0ce432f4d1f9a360bd232fc379005a0c6c32f83189a3b00b417483390ca5346e30d86f09a3305c40f68a65011601c22ddc5bb0c3a0bda68bc39305e9) (q (ReplayFast.packedGroup 6 0x21b441d8b07815a2a7e1218b1a8c2713c442b8aaf0fda08c430985d100ce2e9403480170fa621e465088a51c0e051441d886d0132090c38846138c622abc3f68b070b9e2cdc55787ed00ba08d4119835506b221e445282e3002e2a7c2d9888b00361f4c30988a9175f0cb46044b378ba618642668483091e21e400b8d9696170d647054b07955e1fb40338ba5002e1f4c62f88788cb3360432c8d56956f0b8c32e4ab382ba10aa557cb8d155e215c098815902ca053c0b3883b10da208445282c11a1605bc58285f5035a117c44c4aaf91322acc0008aaf089601b443c8095002a1f4a557c367155d2ace559801b1aaa1f4a559c36715661f4c04a8aaf00d92ace1b3805d046a08cc5578073089601b41ad8879012e2294171832f107616cc3178aaa955f08d4098815902ce053c41d88a51a0a2082553c153175d2a7e01182e500ba08d41198e1294db08c409f82c1053d0cfe02e823504662c242d9833f00f128f600f8d9e93930d841948dcc890b0ffc2424157880a055c21740ff9392014c07f8054939300ac0148b0715c201624bdc2ab0562071a48cc1850816052c09740dd81ba2aba437c023196d03764378a6d01ba0cb454f40dd947a2cdc4bd8e4713920d9c536831f01ba24641d18ab308be2c2c553802d1a3a2adc0bd8d6f01d633e2585c32714d92ae6013808d16b529b65368a3d10df037448c886f1c5a138c5b48ab894db29b4559845f18022c2c3184c0194da2acc71d8aaa96172cdc4bd81410ba2191c6b68a9f06aa322424783931842107a536c4f114da38d410889c906ce3004585838298030d6459b897b0c6230046328a9e9803185c00b8c8696172cdc4bd8e27156e0ffc1ac80dd1232113c1d18a9f16160e9c2418ddb08512c2e7138ab706f60ffc1ac886f16152cde55780dd123213c459b4b9389e201125c7c02716c52cde6aa8a6c8a470dd41a840dd81ba25ec2918e3681bb319454f833101ba2aba503c01b180103766328a9f002a0374318861705ee120c2e880650262373c3178b090a4628f40848b37172611cc2368ab3156e35647148a0713922e3c1a484d097270e4c098842b156635645c98a06966f319454f80dd0c62185c6e78393002a174403281310a4628f408480cf0a2238c42398b369c6314bc2ab4b3798ca2a7c06e86310c2e373c1c980150ba201940988359085210145d840b98172004206ece4901b918e65848b2c81bb319454f80dd166e281c7188639156538c600a8d590ba6172c61b4b3781ba148c51e8147166e272417f8641156e2acc604c36308a20e0a59bc523147a120c1b383831bc62cdc55b8451195a2aca06ecc65153e005417b861d0b9a010c2ec80670c2a33ac0988523147a21bc06e8ab706c60e0c2288221156629b46048e4b139103766328a9f002a0bdc30e85d90a4628f406e8e31156503766328a9f01ba005417b861d0b9a010c0758ceb026218542918a3d08d2392c4e4818b039202440f68a6c9c972c246b8c3671659148e6328a9f002a148c4bd8045065e392c17b8ceb0c2a1864098814102662c243198ab3140e389c2028b35156e05b40c88d711391392e291897b18ca2a7c7258483002a30dc2e485d1099a34cc1ac8ab29c970114724c01b1392391e27182171571389e1b18e269c87006c6794e3d87ee10725dfc2eb177d14a62568dcc8a472abc71e8bd5156511f6220847d070a14a42914e3d88be38f40988b8c9c7b319454f832f002a38f431886470c2e0bdc2418e429c8b02b44e24e4386ba2e340a78a0707f23906610841c9c7f107429b835d09a138f61c18e3b86ce0d944e48ab909e208445364e39829e0bfa71bce2b147937160198dc49c6b138c55c43c987920c5a719c4970e5538c6715897b180a04ec5038e2f88162cda716c4f114d918d620d8363163a18d2644c35519110bee19b82fa955b0d9c5568aaa9c5705645c64d3b86b634ea096c12d18a938a61b88b2c9c4f11641c14ce382f60dc422a83f719c538961e083ea9c470d9c5554e2186e201e2694cd290c3934361fb8d0c9c3f0c9c6144e1d865630a270dc2e9006e004270cc0971655385e1b38d859b0a301270ac53f1bc9384e68f80669bd30fe46f48b6b00d138461c982f88a17004c00d850b0085383e2418cea9c1b01ac152860d8c1a1752705c555099d3826284852099c737d421f46558bc61952088c08d19c604440fd8be09c0f05040344e0582de04cc03e85dd0ba217bc03280030235380e11e81fb03a5363e0168d8e9c030c741e5831a8aa7154c27e4dff83d237ba037c14f00dd1dee1b8877a9bfb07740ff4bdf86b62f7a6dcc3c11b71310604c8c409bf7008c6144bab975610726bfc10d17c105d61748d7e804300840ba80789a4f349c0204df984fe2d226fbc47f093d37d632a85e300f1344e00f832b1a262c4a5cec2cd173937ce0af806c9be302c40c0812e9bdf090c0e94ded82b60b4415c4deb83e6074a6f4c13b0239379e0fc8099045d3796246848709f906ce0dd81b30ce503b61b080ec9bc70d242664de182f636920bcc17916e5377e00a8ddd8c6218bc31986170c3e172c0b882f69bb704c46754d6786da359a6ecc48d090e2fc26ebcae1043537561ac8d490a620d426e9c3f9026e04726e8c13f00d5373e00a832f05e9360600b82f49a430fdc3138b0908aa33cc0bd80191a41) (ReplayFast.packedGroup 6 0x183c2d9868b003220b4435814d03b207546f8826f03e636646eb4899910e1f440048653002e0b8c02e823504662074428820100ce173c2d980230036220c66e87ce910f082c031888706e6005c171885700361ef627187c88b6f194c00b82e300ba08d411987cf003616dc2ef87bc91170c8c61448878012005c41b81f905c6082c0ea806306e6215c00c886b19ba138c40c487996fe0bda435c8170f560a1c6f282eb016a004242bc05d046a08cc42b48618cca02d40ea82871bc9217660c80628fa3194c4338009102a10141ac87d1106f005c40fc2e300ba08d411980230b6e177c58647d190ba306403184e300891f0606d819a801308d43e08139001221ac0be83fd024617c42f08ce68013194c3e0813910ce0d640988bb500111f06004865305c6017411a854d1aae006c2e78b05164204841fa87c10fa222841ac88951832018c41b881f08ea139c45648378ca60e9c450481f9aae173c5908653114208d4582812107ea2f1a3e8c65308f634743e747c1846a355c2e78b0502420fd408d816d1642175c307805d05c6153400d80230012194c118885d11061f1c443835908d204140ae81cb085a0af429b82a289eb11a457e8448801308d427a800902de355c5b5811a8013002441744f5826604e441440098012194c11a8d570b9e2c14590811b02de20cc41b882d08f70dd41748d0e801308cc00b805d05c608d401180090c4216dc2ef85b30c5e18541b6865304a213d41908d4305ea369c23d83088f7b30c410580628cc7173c31384408ca7198c32984e300c51a2e1008a6c8ca7005c34587d30cc61ef43e887c1102e0ba40168653021a207c1968c090c62174430b8d5705ea04c40a28393019e090c40a47c18cc61f443de868b00ba1f04430832d10f2355c2e886311c463024416883705d2194a43cc0ad026205140a08829105a357c5a1837706320c6c1e28afe90c30b8c00c802d0a9a050441647d186ce005c171805d046a08cc01183210b66153430a862f05ea105c1c147c18f7a198c34580170fda38bc1c987c100322d6c04c832d05ea18643198c0909e221523e0c01705c6017411a82330b66185419682f48f7b198c3e887d30f7a1f043dc47d186ce005c171805d046a08cc00d85b30a9a185431788608f7b198c1b3801705c6017411a82330fa216cc2a686150c5e05043de88619b9e105c6d547d18cc60d9c34580190046006c3e387bd05d20ddc6b686530b9e34843e847c18cc60b8c02e8e2f0f8205142a68d57003617443e88631175d1f06331868b002e1f040a380ad10c11f0671782e300ba08d411985b3050218bc3e0886b065e3022430c0190046006c3e387a506ee0c6418d83c5093a307a331c7d3002e0b8c02e8235046620640568663026205140a08861105e246444a8371153e1f2400d88578b6e177c03d46638fa6206405682e300ba153400c80230cc621fa3e9c13b1ab22dac3d8468b8d16215c0a08145027604c418f801705c6017411a823310f2222c6c08393082e369c3188009004633f43e9488b863e017411a82330c2a18642d98633004630243e980ad067221744168919110d21e634588570282051409d8131105e2064583886090af05040a2813b02620c7c00b82e300ba08d411988570b66171c30a862f1b02105c6d388191c8a1f2242bc31f00361f243de87b90f8238bc3e88109181218c430b8d81072620ee12180ce8d170c7c171805d0d1615346ab801b0b9e17443e48b050c620d9c6048aab0f621f443de8e2f0f711a2e345831f107635b42e886311c460ce443f483b863e0b8c32e8d570726173c58287b10fa61fb419c882c8fdb041424847d38672205a3d8c23518c11a2e171805d0046153611a8233002e347c6ab406380c622621d7c47f15f10cfe1b8817d1891018e4e288a509e2215c55787ed06ce018c2e786150c5e0cfc41083af107604cc6ab8c0510f230043e943af867e20843d8815d08e615341d788788a9b355c09c886d065a36041c9855508550cfe0a98405067e20ec23983a706b210a219fc40502a60cfc227846311620e9c59c842b10f215346ab813f10d90cfe1c1831f17ee21e46ab8dab1ade1f4a031c9c5114a0d9c5848b9d10f22fdc031882102a6101459a816d1a860cd44454063938a22945ce887907620d4c5848367155e1fb403187d30036004c674833f107605f40ae88a907fe184e234842880c72e7443c89c5114a184c55787ed00ba08d4119868b1636222c03182e5004616ca5cecb05138a22942788857155e1fb402e823504660b8c00b85b300361f4c65b81311ade20840998139107621b404c8105059a2e740e3846902da22a46cfc3fd024535be0988cf0993304146f88c98996f2abc3f6801700ba08d411982e30b66006c3e989c5114a2c6c17e882096372c144e288a509e2215c11a8b21023622a40b6816f107602640ae810508d207224e2caaf0fda32dc43c801705c613c442b805d046a08cc6b780090b6617242e786151aae35640988821163602b43e9832f138935be00c80230036222c3e981f919f30ce45a14cb7996e1774278885706ce300459687d2996f13c442b8aaf0fda1ec402e82350466174460087d30036004c6028d33001204c409d814510760b94410886d111602b4610c2431c362d640634c0183f22cde24781d4963704ec0a281411042)))) (q (q (ReplayFast.packedGroup 6 0x1f1e1bc87c690430cb41918880900f0cb4403481f87f204dc20d40db81b602c459e481d858e116c0d64819821a02b40a880c8902b08f40e9443f82e60ff421f4813815a054406342a180be0a82408c12b032d203619183311249201e1918984900b04fc0d64801858a06b23ffc1f70482076a3fec01919751fe609f8145149d1fd658f806a8fe7090c0ad87f28cf70ba419e867a8fe70b3415c47d38692133a3e3c51b0a3a00cc18e47bd8f7a04e40a28a1e8f7b281409d8ab08f7328ec0a28a568f6b01ac5b382f48f5b0d941b089288f4f04145f0468b9202139c4814193805e064c1e180ab01fa03a233bc45108ba297232ec51b0639183e1ac8cb28c1b050437845f386b213222a6c345099d14a61b084f5803e377a161c8791c4d0a961b182a187fa170214fc5d30b96173c30f83690a522fd2128c3f907ee285a124c3fd02e6047a119c41d083e0d0417883828463037c06d80c6835711642318af480c7120c657402588ee072a004c063001200943fc82330ffa08040d5801700ce175c3078249100a0d641288231099d094612488050ff2080400b880100ce174431885d30c3201840a684051c5e0944403809d0f6a0d8c33b8dcf1b560d441c9844f180d09460a68cf084931fe4400820100c205143e987f3028e38bc3758807013a0fdc22887ed07262a620d5c063001200943fc87f5035608cc3fe41ab802e06aa119c0250f71046e035860d053d0386056815104860332012c063002e092424180250466046c42687ad008a0804033848d090e175c2e982a10c1e1864070889105f20bdc3208bf107260c8c118842f084e06cc43f411b84660094124848300c6094424188410236214419687c6846700941248233091a121c15080e11c162242150c7ad0fa620640c1824d881e32c2119cb0b046613ac1408217114a1f4c41042339616018c140824c804b09240318017004a17cc241806304660946196801705ee18742ec806709d6080410b886c8467120c4208827027e364a012cb0b0492018c15282330a9a08cc2418009002e00941508250854b09241408811103e365444887d310310a862e986191b2d093e1c98cc48463080411885370a920a9415081390586209211ac1d90b76134208dc235002e21041278813027201942e78b05023604840b683f507fa21541be84f4849f0464202824e8be7213402281ab105d16d60c88aa68b670d3c008454d909a01144178d6d0c1a1a2a128c01700ce01946b6829d1051093640987d310a1092603180091bc6132c29b817f195a09241198025109a0934022424984921f4c127824d03062052126c231002e0932127c183102500961188017046600944138829049b08040a28e0c849308c400b886710a2080403385d70c1e0a9409c8183103908ce00b886710a220cc0d5c2010d161834033417f89960a042dd81d8804b35b40a0845f004a17541978d35163a0d0420e40258fa60944124824f049a0b8c02d8d6d0282117c2ea85d10a9a17e458e8631083a1e941fb85b5004a17cc2f2817f01ea06aa031c20900122004004820910ba1ff43de87b50f4e08d4119801705c6016c197806309060bdc6758615026204fc0a281390b661fd440287f3003e10140568df10ffe386c60f4063801208240318cad1009018e00482090f7a1ed442e87fd0996082c0318365101a1fd419782e30fa605143f9865d015a051c5af480d8a6e0cbc0048231002e34d409f880500ca15242eb880d0c1e20da42ec2090f73002458587b890af2e2463d40e58a3a03941304849824a0ae241bc2c5054520b613682dc902320443e98832903f0504099881c8f9f0d642aa816317011ef600482091002082400487bd0f9e1ff41ac832d103e138c031481f80121e9c2668b6909061fd409f8cea8f9f2c2c3dec7cf0f7a002410487fd100205141968e0f17fd1f1e0a28cea8f7b00243e782090f7a120c3e34817828233aa3dec7d30fe6005c3de880108160cb4403880b85ee2dfc60447cf80121f3a3e8c53709951f3e10488048f8f07e43dfc24303b51ef63e988010f4e1fcc0a880ad065a357c675814117fa32643fa47b9900a1f4c14087f281ff026407f47af826e34123d5c13b1bd11ea61b88de08f4b0d846b0479f8026244a3bac1371a1519960098dd0898313043ba432b8656218a329c26d1a9517b604b8df288630db421845bb855e2ec21dec4070779018e031880a8b6f17b417b40e186b22242004c0090ca6005c07085b70cca0d642aa84d1103e1f1c24182e300ba08d4119848d090e16ec1ac87a50f922fc4271885c8ccb0b8c02e8235046621443d587ce8b6f03840048b0b0b6d16ee00d83310b7503860048b0b01c1091619182f681c3002432987af106e220c01686651c06038403184e31121038614183771b320384059879f1bca13f412281d882472c0c09147418e7e1c942c3874080131ea441b889906b2221c3e88009002e0b8c02e823504661f1c17487bf0402019c2e785b300361ee42028c190f7a018a3dfc8130f7e101400d8b8b06be215a3e3c2e300ba08d411987c710921eae00d833103da16cc2e380428f532264443800900ea1eac3d48cdd09e220623d4c66506b2204c3d4840510c202c460c81f31bad1eae41b8899110e1f44004801705c6017403a82350466205c3d58849080a080403385d70b9e) (q (ReplayFast.packedGroup 6 0xa5e0a78b8c851f0a3c14b829d05321e3214bc28f0f060a6c3be428f85260a5c147877e9cc309bc1304e5f89c629aa72ece270c6e33ca718c3531c612fae23b8bea887f0d6421f467788be19da6a6c4691a992e4e2438b92872310341c84833805220ca3d3c08d0f4d30860ad8c20996b0b9c65a4b9f80be2e7a6efc3311bbd03b62a980ec9cb7173c6ab4e5996a6355a72bce250ba218c41998c089a170cd408483ab1a15303e064800b181d1e7e194879e9cab04241d584909a9b0ffc6a64e539a3a29a2728c40b02da04ba5eec16d1a6d2d961b3801b17ba36aa249c0230abe0dec26f849316c92fae16a8bea940338bc5004aaf85ae2aba727c5cf0ba6187c30c843109520bda726c1f919f1392e1968044964b021c5924e49810e2caa71ac6311c6a18ba723c2f70c361072722c4e7192e03725c9c499090106a624185d10c62175458e845f028206a255ac5490fa610fa062c0c5171929a60228a6909c62ad2534cb93041629a2554c36106522aa2298c53109bd2fb61b9807c972b008c2ef862311152a6e1988bec89eb0c9427a4a379c5e1fb41c98b951536337451b8e3d9c7a2a9664d8614946f2a947178a369c7b0c846c04e3b8676014a67bc1e504c11e8e2c887a28f2f15dc2bf85710f2d1e8e2c587a299c3089c594462789f60a22281c45b0ab215a439c41cf8596073a214c40502a610a223ec60d028233dc32580010bb234ba21fc54919c10a86281862f0c4e0ff421f82a102e611f271bc7d30859323e1738c8e8a47102c17485229c6b17bc5848b009c5b005c171805b07f238b2718c3b10c2538b62e085cf1c15348e203840906f6157c26784cd09be15146914e298a96133a712c13b18093886009806a8f4305bc5e9404787560cec1f780471c1201623c8ce211c4a1e442bf87a09c4b15f42ca87989c4316442c785770f2938762b787229ae70f6c6b94e1383aa09bc4288bfd016138361ac8cd29c1704ec0324e07827208040354dfb86520d8469a4df3803638826f4c03306f20c6a5dbc15d02122eda6f0c15f171910861ae84209bb70d646a44b2f86ae2cba351c2c10d4535763188d5d0c5d36fe1d58dbe9baf0d5c66c4dd386b230625b1c02d16c537461218def075e0762577caeb08aa2bba1c8c3bf0721370e30b8d249b43120c6d04c6b86fa31aa5ebc35505ce05a42aa83b117ae32d46cbc34d085d2fd66ff8bf49b2b0054192801f008203ac4414c6b87fe11945d1830d87fe0d641d38879090a153c186434387fa0d0c1244a0398d635ba1c8c0b507210646205819114050ef605a83bc9b270c7c5554d6f803e387261dc0271add0a960a78c3a800f0ff40b9813300b60dbc4e28065000e173c31382a509aa11026b7c33b16c535a61a28cd292c3117c22889609ac305a466d4c1d802e185c690466b86b219aa2a9cc1d0f4903de1d380f68a87150c2a941ab88be06aa6afc4f904c1353e1d080af0191238e4718141026623b25e3c359178d352e2ee85df0c2e172c61b82f68f3b056c2aa879c99f300b467c4d2585ee120c0bf4caf9a4a37ea1cdccaf05ed0e461cd83909a8713b406e4d3d83ee07c41304b0182de2c046e94d2783f237ba690c2f71a3f120c2654d1986c2353a689c01103c609823e8c35909961f4c3e8842c9a2304ec59044438b2e110a309c3ff02ba184a3fac017028a1fd45dec5391779342e2368e249a0b0d840b84cf186ca279a668c10519a12d7e04c8b5e883f14e420f47d18262383a119c0ad028e031a07dc0fb187906a63e8823283430d9c00b81a11b56068e0d181a916d117ce2aa85f291c7238c47e4cbb8b76033a65bc37307fa05f46b44cb182f62f4a657cd110c29083e10782609933054459a4c7b86fa06440424c299c4630765bd8d6c980304fc0a0891497f7082c5f0c4e312012f3e30f85ce976b082c52541a186ce18c431786330ba22c242e58c0516e606846764bb3881611ac606480d865a20325d7c331064624aa5cec33112652e060a2813914292d9e0a38b6680630244236818b0c863464018837d16b2215c1698d3c830b06146064b7f83ee07c405b4b6b82ba1e725b4c01b1a4d2d9e0568c1e96bf05745fd4b5b815a229259ec24119e92ce66358430963f0e4c2484b1b82b6073a588c5170a3216ba388c2910e2119662e886170cb12c1e09981731039204e1218812960711a45594af588aa38f2557c4770b59052e168814b03951e76239879c953f02ac1e348a582120e9c4524a99864a2fd2536c1ed1a2527160998dc3138928ee176801087f713141fd85c0940b079425249c58266337a48cc10d1105244e08683a707e522c61368260860f0ed41834247875a091c06548ad8482033a454c3651275190e28e8519088d17ae3188c0881e7190c2f580f2914b0574064483b8212056c41d4171803e05c2450c529181105c600a81709133166c5a048918a2e0fc20c3c18710a1221e1cb8395162121e61cf887891070e9c413487f893a0c7243cc0af077921b6275890090d7114447f486780660f0418e45e784d6179c07a486389060bca085c10b183902c6058801090c3117c545485d8006374a42ac0fb015603223bbc10b047e1dda428c1fb03e60982426c011106f02ac5f7483381f602ac074481181be2042412c173104920be1c982f2905307ec5d9482784861dda412c135179d) (ReplayFast.packedGroup 6 0xd9c09280471526117c71186310c5e17bc5848b0113fe102c69b816d16ca2f4c14d8910861b04940ac824f971a04960238a9312ea2a241868a8f049e04943098a80824b25d41868a8f049e011c5498a89024a29dc3be855306c228cc71789ff0de227046728911180a05c667585cf0ba6187c2e581708de3005c7278e0a8c2734744888c050c2636dc4e046139a5a2a22186c359061a1bc4540430d951225d40238a93074e184c519812514ee005c18689c1080227fc553842902da113c379cbd30c6e3462186c0471526216c1be830c8de30ba40238a9306ea343a17dc3a70c25093e0238a93028228cc09d8e2f13fd04966508a8f12ea04941278a32855f004c62e8430849f0d545448047152638bc4ff813b189624443cf8d0b1501059e1bd8cca824b0d54625835512ea3284547891119b22a246fd8a80808f011c5408167151e2a2422882af1382093c17d89ff02fa04944888b65167d049612781251466011c540809318450bee05681251466093c0ac82af1382059c5478a8908a20d8c0238a8105f60d2462689110036336453b8dab065e18c431983698c2e34fa17dc24f024a28cc15789c102ce2a3c5448451008e2a04619816d05f631344888b6519b229da17dc125146630cc0b6824f055e27040b38a8f151211440238a8106ae29dc5b28cdd1221093e4ba81251466059c547824f027627fc056885b008e2a040a28c2101b9093e15789c1008e2a0412786310c5e1744590836913fd093e1278a89024a28cc0b38a8f08a20d8c1fb804715020bec4ff80ad06d2175458e841b07261fb44888dab172e29da1b4c2e9180a24440168c2c85f70abc4e08a8902ce2a3c22883f7008e2a0459085cf0c8a355c712841b14ee24441c982fa849f0abc4e08a89024a28cc1b18167151e051c4ff817d164235742e78c091aae0c7c6498a76824b0abc4e08167151e2a242288433033e05ec23c836913fe093c4ba809f02821c0c09286f2849f059c5478a8908a20abc4e08433033e11e41b489ff049e050c3bf424f82ce2a3c5448451055e2704219819f08f20da44ff814f015a1bcc0508c61049e1bc2630c2af138205ec54483630c8a311e584807c86d305ec0cf8433023204dc59081990bea1914381874d035a2bd404f81650ede0a5406e42af808e2a04157897506d22cfe6eb8a7686d30abc4ba8a89008e2a040b38a8f0cbe24442108a3308a20d8c6d586310bde0da414b89fe855f0abc4888a8906c6059c54780471502311c5198b3f0baa174458e86310c1a2aac1c9832d14ee0bee1aa82fa988f0abc4888a8902ce2a3c0238a81020a023455c8c59063e399c53b4b3f9ada325453b42af855e29dc0238d5115010abe0098a8902ce2a3c2288363065e36ac69a86311466174430b81091c4a30146e782f713fe04c40a283930906060c06e80cf06920abc2684369826e09220b3ca8902ce28cc0238a8106d2244408283a719f20ce45b584730c060fca1b4c36912ea059c5198013167e270432089ff188e18c42e88ce300c9311e0238a81167e27041bc833306c6059c51982e90706138c2278a95074e2edc0848b4f07da0fcc1898dd509bd2cfe1b4803b02ce28cc03a809d167d0da60b38c471465059e0b38a8880db04cc036416782ce0c7c5fb832d14ed059e0238a8106d231844ff8e270c6217446d7897506b6059c71386310ba236bc039897498c311640238a8118c20bf44884c61954e2db453b816d080a2a241748b650c7e27021b4cb6d14ed001e22c8017000d01b659085cf1b5d011e5448c6100da18c431085dd008e25d41b4885b151232944888cb9146632c44e08087004e2c9c6b58d93151d32e60238c9f12e93296023897506d20ca46ad8e27070628cc21b84211be62702036c04712ea0da430b8e63063e358c53b8ca5146605642108a89138201b40498911002a373c08482f70726120c24889ff02fa32e46d24ca59cc60c7c652804712ea2a2472489c100463972652cd63194a398a6b1ce63063e011c4ba835706762a24488801f1cda28cc72e8e6b1ac62702736c15900e539ae731833b033e39a610b80a09cc7011c4ba8e631ccb36fc53b4e639cc6185c7328e631382008c023897515120c8472e8c39146539964e08a890046011c4ba830308660c8472e8a3302b2042404989111b9e0e4c24880c913fe02bc055817d078e2d9422783ea9cc7011c4ba8369084228cc73180871512244422c8329003e0e0c6df8ddf14ed398e02389751ac7108451985ef1ac604c40a7824913fd34ae5a783f2808f2a240308303086634b402381091cc629dc1908e651222399c5478bb7074e057423988551a9e0f1c6954e67802e302431885d10c2e356417a8b1f13fd39967318a770642018469680470076027459f88a1151d2cfe5db8b6b167e0ad413682da9cc734b44e08061008e04241d5849113fe05f45e985dd0ba2317c4888e25180a2a3c671c13916d6155406e40479382008c519809f1cba0c841948a7712220e8c0868047151e0ed46714d2d842e31820c2c46d08160612630c4e315292c4e17483508f1b393c032477d865e1df4488477f850203723bec3210537347454042999c1604ec6dd400586ba005419880051a5a1722002cb8d02620a5c4ff801506622c4c0218a81003200141748167151e0a6417b84831a610a6630a8b0518c1))) (q (q (ReplayFast.packedGroup 6 0x36ac7118905063e2d8a150c0630c6218bc2e885ef161235b4580896713e602b403783491a6e05b4677807880c70a845708a63005a0ba451b8967008a021c4d98093144a018c533884114c20cb414d877c95c30a8451b8967008a021c4d98093144a018c533884114c20c843d28023053618bc72e89f3161229a40a780ad1ca22f4a547c17b06ce177403e4a37808a0a8451b8a63108229840318a67151e26cc68e8a6908a236c44208a6100c6299c51b8a630542356466e89f2951f2104530806314ce0a840468a251ada17443188a77065a2aaa51bc84114c20a840318a67146e26cc0468a250aa6011251bc0451082298400b83211c9e2104530806314ce0c8403a8061013e154c00b82a11ab2355c4f98131146e1fb44888d169087008c70f484186aa312c150477d985a27ca24cc79f14c50a861508045013a085c72f416786aa059a150c04500c6299c24c8a61120a0cbc00a82a114d2302431fc6310c2e0bdc24185b586ba1332150c49914c203cc5318e2b054112662da8dbe82cf13b406e81670abe101c2048c0b09be0c042648499178516d618f890500c6299c0448a61002a011419e8e2b144a0a8422f8a6906ba0fdc60482c30c62120c5c6864702623902150c2e9008a02841ae884509c629ac27681fd1a460372044c357066a3512031c06312ce02246a38a608113018c4b38bdf00c6259c0448087136616d40224089808a018c4b38905065e00541508a25011226cc00d84730c7e353469d8a6913e6352c3bd463f85422894482806312ce02244d9801b008a0e4c6e786150a532c246cd42a181e6298c482804500c6259c0cf80a106f20ba400a832f05c60d6c209884310821df45348e27058618c430b8dcf054227cc202835080c714a41d180628a5324140308045014602742948a6101e62a3c197865f14c5018e53080450c7e298c19080628c7f2984022806115c2289404f832d0c7d2b8668e8a69011a244c4d94a958a52299a32fc2e9108a057432f8a69152a2aa406e845709ce0e0c5358631183a153c5c98bf0955315245b54a9586b207f4549c43f14d6139c06e465f86b20de432f4a8f86ca0d841b18a6b14c629a41748dda80c714a4530806100c6298c5478a250c7e027a547c52914c202344d9835912260bec53440638a522984031808d13660edc2dac91314d10ede5308e2f08d20eda294c3a30a522db4531452997ee0d4c1818d4480c728944228a61064216d44f981330a5233ac1a582ed00c516d6030809f0b6a018404f8a25014629a4544c3a314c2389c31885d117a2259c6d78a8185fa27ca4bac3a314c2244c4ba8023144a397453484e30efe29aa489c367065a244c512817b1c4e311c31749139502298c239833916d633e448985490c052a0619680231cba28942398b3312ce0bf41db4a7786c20d8c4bace5314c50ede0228321008a27cc4ba8393156e04ec1db4975820a27cc00b8a7714ce382c2e886f10c6225d44d94a7782ba32ec55949ff8bc6390a150c36308b20a8471348a1802e335c679463f808a0ba41bc8529026627fa294cd5719d6174424186311c8a389c45041a18a52298c030819f0076011405181a114ce050469a8c2919d60d041b189b314d200cc3398c7b02da12ec5cf89f2834301142948a6305d229dc6028daf034227cc4d984050c7d29de2e886311c4e138c450ca691bb629aa294c03b01e50a7e14f8cea876f0e9c53342ff82e61bf2079c2ff01e62412135c483192d03ce19280f3002a09ac2e48617184909ae00f8325002a010c022836104d60bdc30a861f076d09ae00f8325002a30d20b8c45701b903ce022832514ce03cc4b388a1064a0d845348e2f13e6389409d817081e701141b0801514ce067c192801f0a5229a4079826b0b92188402183b789663732135c5ef0c2e0bd41c9841702b238bc08480c918ee27ca079c361002a0c9400f8d19155218c431786330c2e187c2e582f51ab6010c1ca80d304d603cc1db452986c20c9400f8ddf18110bfe0228361120a0c9400a801f144a0bfc5338ddd0f490bfe4828a25008a00541928bd512ce03b42e880651b5e04c40d089f313660bfc53485291c4d28ce26684cf091a121c5d8852f177e13f4206835093ff31e44f949c182f62fb24bacab919ca0c7c6048a6892230d9c30a86191612187c319885b97a636a421b83828eff0d8419384931a85079e0f3801084970d641ff8549049610b41c98131156d1df61ae83750cbf0ffc589461386ea0cd4647430d802e051463841fd86fe0d420fac475031315242154125822631040fe81f5024a0624072889115c1049608980990c8607346018052808f05945c64005800a0c7c0928047061a2a4a225c005063e04940238a9315120c363be8e64800b2a24092800514ee0c346a38a8e861b001453b8125008e2a4c42d844b02b228cc1868aab06ca2a540b38c0b1bc50c36092814f13fe0564519845f07f204c40028a770c62191c20d839319110a6e1b38e351c450016092829b13821084519830d151e117c0238a931c7227fc09b83f9000a2a043d286310c8e107429b824f86ba133a002c125008e2a4c14d89c1061a0df432f891110f2093c092816506ba011c549885b000a07a458984091bca134458b81da861b04940238bdf15250a6e092804715260a6c5ef8a8e85370a6c1868a328537) (ReplayFast.packedGroup 6 0x2efa43bc347099d21a62a08551177d21165c6814f056121061b08329155520e61148dee906b133c26685370906391a416cb93199213f2415c6471013350420e4043802a007c02184b31391049619d846d024918d622883f70c691fae0008e0a8fd3066c5534369815a053c1b447df865e187c68247db86ba0d42091c17d0ef60ff409144678642185430c8d670c66113c68c43a181ce20ca137c20104de123c23384f1090620c4022828105060ee46f287df13521f6c52483a11aae33ac2e78331164223ec68e8a50874304ec52780af07411f6e1918b0d0fb617723efc48d10620a0c5df8de5042e2c8c52987df14921d3447d80271c0621323efc37900660efc18e446789e228fa1d0c16904860e84066426f840205fc10e882b08ce197c0ea81d904de07741308c5301ce20cc6fe4467905608745d88467146a13341a38349008a07540ec81e904de0774709826118a623dc05680d901ce2cd4074832f026200bc28589a488cf0b9c59b81d904de077470981fe8497119c12547db802e370a3d3cbb1099d1e6e141817f1bde090c2418de503ba33ac0578b310262031a11ac355091e08d23bfc015188a362a1dcc3b913d91df601b849d06350ee61dc84f113d5176e00d8d8b0bb6330a3b6c02d06722c3a31ec32f002a352a1dcc3b913d90e6e241801707350ee610584e313dd0e16247817e856709e45ae42398a0208e207ac2b31059034e0698385077218f407a42b185622ec23b5c563099d1d9e2aa8e368ecb0324065824302d51d8e29b8c6e8ec30c946e6475f82f61ba23aec13302de1ba23aac3db07ae16c23a9c7970f461e6a3a7c66d17491d360098a6c8e9711742308a3e8af328bc2bc8a2c8e1f15bc387473b84560b82394c023111507ce0f981d48073090c01c465f868e13422d2c355060116162c285730ed515e622a8451145512661a28d9688d323b4462813912290ede0298145027a25421abc3450692112219bc95514d10a962bc876c85431d843b1856f0ec909de01b837710fd077e5ec80448343145c28c85a6825b04b425f84af0ea504b63aa84b30ecd030e259873a8183120c25b869f09761b6a01cc27102120b6401c82071abd00e6138810905b2030401c8209033500e60848277018611ac01c40c384e2042416c8207116100e6084827105b2030409685190a2e0974061828904ee08242d3819b098e2e8c291834b0172043401c40c385b2089c0ea40c1818209c4084820705b10306138810905b209dc06188b11abe0a240608aa7166a0d242058209034216943e941a180e6077c28c851d01e632240d041df83be1f6c3f481430fbd077e0ef8869027e20d20efc141028a20aa0d0c8390fd6228c404889710ee059e1968c2881e703cc0b3875d08761d920b3c439086e1d7a079c74d0e9610d43a7406f8e5a12dc394406383be0042029c06300a628940798a61165e03cc5308a9512ce03cc530816714d201bc4828053144a04241d58491008a395c4f940f380a628940798e2b12cd03ce037816714d203cc533804508a224141978363002a014c5128dab021218c42e886171c16360458f89f282e300541b8866d00c903ce079896700c62c9a079c06f120a059c5348053144a01140798363065e298c0b8865f136505c603780f314c601140298a2506b205c44f98405029a3064549417180de2414022816714d2014c512817d16ca2aa40b84167808a01bc482816714c2014c5128e2f13e6018c0798a631b8e26cc0d08a671b6e356461c89668343018c0298a2500de059c53080f314c6371c4d98367120a0cbc00a8e2f08d22c9c0ae8967140e185c6c0839317622c0a0b3c04500de24140298a251c5e27cc7188a6700c62cbc4b3813b1a161262044cd670b8d01be0298a25011233944d98167008a018c0898e3b00560cec68e8a630efe01ba0b3c04502ce259c5308053144a022467289b31a3a298c1908e2f076e27cc3788a668113014c51281a101121e9c4d94089834229a40298a2500c6044c02c8339008a022453141a1808a07cc0fd8a6900a6289442281a11366009c5c48bad069621320d0c053144a018c0448c2314c502260448c5f14c102260298a2502ce259c0898327122236041c9891314ce302431884910ba235644f9406f94d6298c03184a5064e38ca029c06300a6299c044806f14c6068453080f30542018c1528b8f13650a960d08a61002e01bc53180f300a6299c2008a8085430684530806f14c603cc022831f00a6299c0cf897513662a246358a68834301bc0298a6706a60e8c6a2805317ee299a037c05314ce01bc5b68a6080df0684482833900dd0686031805314ce011419781a101132c9c4b3406f80c62d8a029c04500a62984196806f120a059c4b38d6d0ba218c4044416780c62caa044ca77155501be0298a61065a018c0d08b2b12cd014e02983571896014c0448dbe80a7259c0a080531366211403789050f3e0ccc5318d3506f20d8c72f816714d101be02989b300c630ea029c06300de2984029831f1c460a6c31889f30ba20a944b38d331a5e241400083370541014e0378a6106ce018c029890506660a6c69a89f3054a259a029c06f14c2018c086805318b20064150ca6306ce0c9c71186670c5d01be1b380630efa298c2a983210f4a259c14d82a113e60d1c037477d86ce117c03182e90542)) (q (ReplayFast.packedGroup 6 0x59e04b82e9048a29340d3898902ce144c44788b082cf0ba40d3824513120b9c5608097149a0d2c1a382ed111e21dc5f38adf011e275c0b38ada848b069c1a3834b04e209143f88a32848b0b9c20d8271050a144c04789d1004609141b084ad159a117c2a183830a5218ba2a1c3270489144e3028542895b0b9c17e841b141e21f4142827101ba04fc4e8862908021e840b7844b000617742f78bff199a28dc568441b850a09c406e813f048a0d1c19086a4850b09c406e81a7012e2594142813913e2051417e8a58850b069c04b8965048a12b41738a47068e1a92138c097001e09c41428d6114b10a1612281a7012e09c44b284ad05ce291c41f8347050a0ee409d86a484e3091404b81a705ce003c28989830fe21aa44cb845f0f4a18c408682850c8e255c13883f908360e4c3b246a9801e3582289c00f1ac20914289855306420d1c4538285144204cc352cc7319d5144e122836105ce003c43e8157050a283c6b08acd07f2144c00080030f5e27440478a928a27117c1a38d4118dd09160d3809705ce264452a8ac9113e005c289844b10fe36742e986190a8621a432f84830489150e22580970a860372351cc9d1b39144e0d3899105ce2b2404b8a55002e023c4ef84011436227c5818285801e04340a882850a262efa2a1c2df0d45055e17381a7130621f404b8a47068e050409986a5159a283c5df85430766055a352c2e7034e260c04b8a4702660a14507469f8046228234dc4af09661a7a253c1e1094d19ee1968ac08c5303740d38097043a0b0416f809f0cf1069e0d3889f068e0d2c0238a3288cf1a6c25f86da834f025c17382e909e2112c5958b8d1aaa022c0d38ac1148e248c4e8832917aa053c5668bb9141d069e278844b1656022c6aa82e90c52069c4eb88e1002a19ec30c86330f4a2f544f241a789e2112c6aa8b2b011618a41748baf06ce119c49580150cf6185430e8619161217343198b7319da069c6d5446786ce13c42258d551656022c3148b8d08ce19ec00a8bd5029e24e44798e350f49119e1748baf004639741a7834b0c2a187430c846716121734319893d17a634640d38a3c8cf713c42258d5505d22ebc1a38c868c530ba45d78097068e240c3fb8015190e025c1748a4d069e0d2c488846714b912b604b82e705d229341908a4682bf0d2c570409785d219ec54784ad02be025a2ddc6290895057e5d7809313220c844c440978cf60b9c174809701260cf433d8b8d0d4a05240af81b901ba1ab414a828d0d8a16ec3544097812e112c256862989e2264204bc4ad151e19ec1a382e9012e02640488991175e232c4a78b0f002a321a256ca8f0cf60ba400b8a95151202645d784ad06ce18a4495801b1a962cb2314c2e90cf62a2404c8a95151e2ebc00b8b1f193618543144b1f85ce0ba433d8a8901322a3c5d7833d04521a62256c2e705d219ec5448099152a2a3c5d7833d002e2b6c49984ad096b32fc6c544ad802e07a40e981d5169e120c36182f7096a2ce2157c50b055e12b46754a89952a2a3c58f8cc1152a2c7c5478a89193a355a544ca891666011444f8b2f001e22942898aeb177e04ec1428a1a96672a240078145114a2baa544cb2f163e2a54547800f0f1a2a2471e478d8642005c3c64b2f80c22a5403a8da30cf52c7e1748b1395262b6a54ac67b152a277c04882171502112a54ac67b1526024410584e313d12a4e278844a951f2a4c1738a8f08952a4e1738ac909c619fe1058ad28cf70b9c33f8ac9152a19ec549844b001a304a458c34711612c3e1748989069e0d2c488846713352c0e44f834716030d2c5194a9585ce0ba454a8baf15820ca44914ae19b1a22ca54ac00d18d92a4e173867f151f13c4564467f85da00341748a8f17c62d8434084a9095e19fc7048682951f0b9c1748baf0cf521fe44f821d05d618143c4887e95130e4c09880c89503139457845db83da176a2a1c2ed05ce0bac43e854294ef005c1008d8300cd29ae1be8bc894cf10146e94a639c12354a530c0af0f1128ee4158630946f0e9c1ac88791c2a121205ac0b51bc900162768004946b1e045a684de9363146c4d84a258666010a503c323195d280e50182f693e7101c6f249ef881237924d9c9b30e0d27b64c189230f3e2b024f5c72b09661c1a4d9c4bf0e5926c628b84c08c0b0374100844a84e3265c4ab813712c902c613981d280b307ec02c827103a500a601480b08577034415d8604934b13c4029463b8b460aca1ddccf50639094e28a82530c760eea01cc0f9007125d628d8cf68f03079426f44a39476128a03ec3f706ce017422f8a8f1aea135403e86558caa110220fc461083d161e3c085869123147444848f186b20dfc6c68bbf17e207f23c5c78b11d5238e201852d085d1e2e3c583b911c604fc58588e490af0d64267479b89c623c23c5c85711da051447287bb070a239c3c587f3065a1e6a3c5c54b0f15259e0c581ca92ab120c6e049138a96090c6f6485796d615243c5c4ed11e51e261418de4839f215c5ac81ce862f147428d83168f0f3074318478584ae066a1f8c27b04fa0fc23c1c4c706a11e063c287830ade1e023c2c57b0aea1e1a2c3c78b0f0a161c3c4490585b209b413a81d6916321a426747f78fee26c427689a88fef0d1c3fb8545099d228e1a384cc90ff21a432f416582ca01ca2a2c53d0a8a) (ReplayFast.packedGroup 6 0x72c04b82a907b1069e04b82ab036a0f4a027c0f5007a0aac1a7834b034e14f42a5804f02ae06d422485450a3a146c6c682f1066e22ac34784d70d19069e155834f001e04bc29781b5009e055a07ac00f01ea00341f183d7019103d607a85a1038a0d1c26681d105d503d60e28423055606ec006803d069e0d2c04b847907c20f4422680f5034d071600683e3001e0f5c06540c185ce0ba419e404f8a2e141c5df403d801a0aac02786b7038a0302006c347099e00f4283827f04c60034290805704f109fe01e834704fe141c284427f807a09fc5ae8263807a145c2c942398a0208e42df853a807b098c01e83df097a12c436f43d989260f94373415782ae16bc04b42f185e21b5c1ec869485e30bc434984350d210bc621c843b0d9909e636c803c84c7098c32f8263007a10dc25e82f084c721dc0e2c50d04c500f601e86bf038a1ab42ca809704f216b41fdcb110a8909e643b81c50d5a00f435f8595012e165c1fd8262838b00f435f8877038a21dc363803d0d7e15f404b85a30a5215f404b85a304f10bb611582aa838b166c13180970a0e163c361403d807a071413cc6c305da0ba42578b610d81071601e827d038a1b142d08b48838b14dc43b403d8d32144c36181c50d8a00f42ce83df09661b020e2c5130d860aac2d080970d6e1b1c2bf86ad038a09e439d42f18d921b0c17886da87f70bb4174850d07f60baa155c599012e1624155800f0c0219e42c885430d05180643b851104c6166404b82ab0cf215fc34245998c0212bc2cc46018b1221dc2d086828b33162443b859907be1a02295c52b0a0e31fa2c4c2ab0b12025c58885938a8a21da0abc1570d66163c35c45898b1219f21e9c3d30b261aca2c4c2ab0b2a19e2287c00f17e5127e12c82d8892715f42bb86d2886f143c13142eb85da0bac24980c10a360f7c2868b4687cb15dc2c786d687bf0bb41748437093d0aae43b83df0a56146415581e905da0bac27e850d0a0e03021efc3df012e21dc342857705521a0a1efc2ab10ee168c25f8682855721dc33a82ab11320f7c34286810b12168c1f2458990ee025c2bb86030d050aae33a8437044e09d443b859b055512de53c8497150d129e19283211215128e30f8dcc89271a6c34e84bf0dbd10de006834b001e0ba43c084a309bd0fee5b084b7095212bc36d43e5895e1a0a1efc2ed05d2129a12bc2571b790f6621b86d081db0c9407643d3889e1af21ccc0151b650d0e2bf87a285c3005c17b40f5836203d216dc4650cc10aa6283863a84cf0ddc3be403d8a6e00f2132c3331a9507061b68492837b017c1a141a98646393a0b3c09919a104a619d812882bf0d6455a40d386de0fea01ec0970b06034c01e815f04561a0a0afc0d3007a025c133815f03520b8417482ed15f61b7c13a869a82bf160c37340d3807a09e40d482dd0a2e22c201ec15f012e07040b3815f037a1a9c01e83e10d5900f60af83d30d620f64357828505e21ad470486a90d2e0f941328687007a034a153c17d0771070e1cc862b0c0106f65a781668353057c0de8097035207062c486b28353057c0de8653037a057c0d483d9038219220dec1a9054e06f41ec800f03860322153c689035209e416d82a9054e0f7a344c09704ce1a2410585328d13162436b4653837619e20d4c1a90b06025a182c26d054e0b6a0d4c09702be1ae432981a884cf025c13383048ca707143414649801e0322182c5770ae21b92133c0970c921aec1ec86cb0ca61b54355828505d20f4c1f083e50d9e1b1434482f104ce1b747048b510d420c14370465387b2194a36ac571012d0c1601e830501a51b2e2b886ca8d7715c42be86d48ca7003c1f28653019119260af80970ae21aea0afc15f0dc60ba43248e0916a21a8425986e08c931b8c14280970dba19241f086c505e20f6436546e38b16025a36cc2e705d219c235ec5930afa1af235bc50704c519262c585950da916062c086488383070433c416782ce025a2c9c5950afe1b5a0abc59502ad16062c086d70af61b4a2c0c5930b021b9a0afc15f012d119e11582da87bf025c00780c7019a070c1ef81a88183030423346a98d76025c174816716a2162435b86b3060a0f4c35842ab85560b6a352c52f162d18a612a82da8a870f941ec80ca896f1b7c25b86d884c714642958bbe8473098c11c44ad809a032a027c2e705d2013c19e4285868e025c2568543050a2c022a1c2e709c221ea284c509099114a63618513897e1a62256c2e9050a0d2c6c68877114628d41a382ed06962f9c2958b54850b025c173834b11620a1420dcd8d10f50a1617382e910e2146428b851b092e1b7c371856f0af61b8415586b684e31d2c5618463148106a60d486d30b061b520d4c5890b1e1b920d3c1a70afe164437341a78d7a15dc35c416782be1aec2c186b882bf16442c586e482af1644369409785ce069c0af898302ce025c52382e902ae037409f81a882af0b9c0af8167034e0ba40ab81a993da2b220afc167034e057c46580150fe20ba45d781a9068e0bac1a584cd099e120c6f2852b146a280c4ce415f85d2059c5d7801703520d1c266848305ee185430f815f1ade138c499415f868e0d2c0af88b1146509160bd830e83530ba40b382e715822ebc0d38989002e025c526888f068e0bb41a5887710d22f9c06e8adf027e34bc67581a915b5))))) (q (q (q (ReplayFast.packedGroup 6 0x18bc30f86310c2e17bc32384f508be0b941fc87b1103e0bc42d0841d0a4e120c17b80010006138c007830919be04743ea849501a90996098835d165602840fe83f5101103be023835d0606008c7158029052e3974271855f01de24dc50f801504ca1e82077c4cf099a120c28682ed126a28740b780ee85db070417685568abf008c2718e5d06ba0bbc1b08aab053613d430088e511de157c1bd81c105d623cc1fa83fa8c7720bc24846379be22d9a315c3210652247a307c0e71065035606a88868c03008c3008921141a0ca45568e5d02da34e4567460187c61e922dfc3e31555168e00a82c28b43191c5c6813107f238fa2cec34f165516661e1820e84bf10141a3419584be0654321459588c6116457b4593852e23322c4c2111296326c72e862f132634640e08463132d15ee1bd84bd0af5160601382e8883f050c20f43a987522bca2bdc37b1b1a2c64175455f828604dc472443781422caa1d4c16d02de34e450f42f180be0ea20ddc93709d62432014c1bb041600a417842ed86f610e20ddc2ed005306ec62f802880e315042674029886e06ec03884f118be23d2006c00d005115160068a6a8a8700343c1452d801a238a294c00d1965038e00680e28a3700346294513801a344a073c00d01cd143e00687da80c7003403140d9801a036205cc00d017107f600681fc8a1300344264503801a183a25ec00d0a5912ce0068d48894f00346984439801a2f221a8c00d16290d1e0068b8a85d700341a84011801a0042138c13b077106ee03882eb11f206ec1a3808f134e138c5228b0b064e0d8413883e3070509c6520827108a2129a218c555093d0db633b8a5885d70bac0dd83471a4e005c1908071086208444678aa51a4906ee0388439068e0bac1b68327161606ea24fcc1d0c62346422787d08377127c278810d09da204c22581bb0a96347c675436d89e223d2175c347161610e425982eb12b50d1e1a3836d093f13c45134069993a01a21a3c071093e0d1c10584bc8a03188430b82e0897b003421b808f0a0212f427184ed14be15246b487d3171514063c684e3135d12f627187b8886301c45f04347897a0d1c28084f100a6085c21889a28a0313c40298a2d028a1e3410b89a289af13c451844bd802e0c8447a84eb055624047278217119d127e21c84b305d63834276896485d701c421c88b912be023c4a084e312c6127c17583e31a3112ce21c84f112b112c6006802710522132218c78d027210c2256c00d1bb5129e52181c1148d127e19081c112ca326c22e862f1a31124e4288c3c8893195c65144399656021e0438095086f01c45fd44358a92112a218c2fd07710f8e64d862e810f2f540238297010d049e31b8c08810f021c050812707c5106e590862e87c70f8c1dc808709e228a44d18a2d00a6289c1fc813d064200f451783fb0833070422543fb8a7211745d58da687cf20ac2ee403d82fa00f21f2c215074313e41444215801a20a410a8d9918a60e821f1c0870142021c5c683e1801a20a4144821b09f2096c6f580bb1a250f666248c2e810f082410b8b2b00e2021c43688f4869f00342da808300fe1f6c008853506570e3c6f242eb92c2257a167c37b07fe11946b3407198ca0cac1b6807106560bac271834f06520b3c1ac83d887bf113c17342cf803e0ca416783df07c212cc2548b9b18360b821f0c01f0652272431086250c2e173461b82e087bf0d84194895f09da13d44b28dab12c208440e08940859f0d841948a5712c61e7c27684f50276302409887b914be0ee452d82cf0a96090c056884917510f762af8a3480e30cac03884e309da082c7068a5e80e30d7419582eb065201c45c6808b0262138c27683dd1482269c5228a470382290c1fb8c0908a228ea1eec2eb065200541ecc4cd09060bdc1e9c6150c3a187c2e68a2486db138c1058a4486570cac1a5c4f109da3834225432b98ca0bac1a5832b0076028c1b0832909e22564513833d0f3e13d427681450706112c02984190a961cba195c95f145a09bc195434f802600544ad434b868e00ec7348b2a868f13c419bc4e314610bae17582ec85e3138c52542ed89e228a2175c4e317690ba60068c2c83c307845a642e78a921f4215dc17d06e204ec18742ab84de3672142c01505f109fe2b6847884f315d42bd873c84db129c53c832f121109a6219850284c7008c1b687af00061002122c00d0a66376c5a541e7801a079a11cc4c1164612e20e2c2690576196a0dfc4b9169a13020ddc1bb02662dda0ddcb830771069e19384b3086103061488238801b003443b409787ce032a006c00d050a151406084e3012d055e0098b791c4103d606683dd018d030600682e70696106a04bc00d05ce21ca049c141048901f62718aca809b05ec03e403d88a21bca007c3611a322994185400d90ee0aac173800f05d2003401e80f5009a024c04b858107b60cf45a784ac8127013407a83fa809b013415b82ab03720bb416f849f0a89013e16c826d03a5013607a803d055601340ab822b01ea00f402681570126152c027850f05b1024e07a803d001a003c04b83d907b60f9c064404d801a0aac173800f05d20cf41ed804d0191013e17382e9001a0aac02780930679013e02780c1001e336a060c0c10019013e07a803d001a0aac0278097034e06fc1f38580834f03d401e804f034e) (q (ReplayFast.packedGroup 6 0xc0c0078105180200a40dd81450276234c3e188e503060d34183c3491465041e0078105020e1e7c0ddc8db042e06ea083c00f1aae17443188d19089e0d8419085cf0c3e33ac55b8393020a0c0c2a9802902120c0c19e830707d503b60768675069e04140078303028204ec01481070d130ca4007836112262fd42e58633070611743408a0e820f1f1447380ad102603e408385128ceb03b4082800f0642005c3428d250c3a17345fa86748d0b003c00b8321020a0c0c2a9813b0052349430e85cd17ea1e2c340c109102519261908649001d010e20b804289eb0d8427a8d188cfb2dc420b8b7c81db041400780ed0cfa1e7c48f467d820a003c33e879f120e244c27989228cfb04140078303005237ec33cc4f1120d03b6082800f06060c8455b8d5719d60e4c2e884830c623464076883b005119de3cf800e8ceb13c448644638642003c6ab85cf0ba6172c3ef8cea81db154c07684631b8224e2330c0b30021196e5fe82e88caf090c0ad80c68c030cec1d58c0e8b13139c2254435828a014a193c381068d04560078321093e13ac2738434820b138c0828c5f03f2003c1818327041616242c98029027e04546938a9c822b003c1908115093e15246a14589864e082c00783030b122b2c43d81410d0600a22c4c131011e003c18183211a4e1ef42c480291c5e1fb41c98d8108e213b430b89e90cae2bda193c08f001e082c19383590c021e342768cd315a5180600789cf0642127c276854913d10c9e105800f0c021e3456583e3064d1806047800f0606273c4f1855309da00a44f482d71bcd0c9e43d8303064e1a0c71180288b270e9c5af410598be04122c4c141027e2ac220cc139141904760a2813b140229a2082c11d08320412255c35906a212aa20cc321001e127c2a4800589e20012082c105023b13c453a884704290416181811d00521624007878d064210642788a8d0de205144fe8053020a204a20cc4f10832214c10a4419800a003c3c681451226014a08ec00f023a13c4300411d8b12106408e834e8833003c01183211cba154c27884ed08322a2a2c4c5890b2613c44df459389e221642584589842e13c43fd821487a7041433a408790f612c2007c4e307a6003c0438684801f162401183d30826003c043832709da383472e86608b130f4c1ac8087099a133c706848d090e14fc47884ed129d12ae1ac8405154e07f421843d387a6021c255867887a7021c255868d09560f4c011800f064e021c632858912fd12ae1e9800f023b0c9c08e43d3801e021c1b0859307a6252c42084f518ca25121e9c08707a619e404384f1042225ba1e9c593001e0d8442084e309ea0f4c043867687a70c0c043800f033e0c9c2c9803b08be0d8442084f50c5e187c6e68211014612ac1e984f112d112ae393833d1912123c1ed873509561cda31dc8110021164e0438593042e19f445a4593810e1a04271865a87a7324c1eb8c8881130cec5fc400f801e082c044400f89e20014706800e838311cc5b58bb7074e15242a7824116ba0fb201ec4a701a9003e0438c65001e0f4c3468087065202241b084f112d213d42768c090b25003e1e9802301120c0c01480870d120c9c278896f117625a408984ed089607044b8891108a200f40078951095218ea344c08709e2317c45d43d3810e0f4c344468d89e225ba344c4f1128519f63ec82148ceb090c0ad80cf0726218c0bf43d3842e02261818029010e19d4271894d0d12021c19380230fde0d843408c6513021a0c46484f50cfa005468c8999089e0f4c17b8483186e378c63e80888d0702640fc8be31806379a0f9c1f3043519d633a830300521a0c344c0870d0f138c342c4ed1c1a2672341c0870cfa138c4cc80310d03021c32f467d8652021c1b084e3132a302427a867798ca260233ac6770ce919e627189948cef021c047865e8ceb021c27188c88cc3266c25689968cbf138c27889728cb72324047894c8caf0d842ee86210c62216a329c917011e271a021c0431b01192624182e100871854021861c8c6b051431a464788ee341a238c4771795062623881888c032a342a98a748b7f157429e8aae8863038c0cd429185221c6a08ac3210861040608a810117dd16865bd8c088b2710644b8455f802200ac10d452789c624da286c4e3121d073e23981ce88932c2c3d3441b883630221f2caa5190d010e30f85cd0085056601184488117353c54f408797aa0c9c0ac808b010e0f9224ac4e30416278a1f2c0c50412138c10589ce869f13c45394159810e022c06281588107315404182ea82b313c44da88470b39053e59583a1069d021e1f2808b06060d740ac8b8d16562dbc0a7808718c6282c3d085df0c46210c1058aca82b305641ae8c4b07c105661f28075011621d44378acb171a2cac0ac821501410f961b08303171a2cac0ac85bf010d0f8603a83dd971a056421b408b81160bb65c6814f1c92011c6aa83e507c104761b085be81df138c105893681ab22b43bc408b86c20c0c1ae80ef1c5600a406a811d1656022c46d84f509c613b471389e313ca2784266826586f60f7208ec43709e2138c10b8a8c81ab0c0c715802901de0d741b0845f155618c427a80d5171a2cac098808b0b260fe441540d5860638ac0148361155618c432384f508be2e34098814f04ca2cac05080d50f760d3a06ac3611556) (ReplayFast.packedGroup 6 0x42e056810b0392060424942ab900e25f2153cbfd0cc101a61058068853f116c400408b82b22c840018c8a80d3022c5ea806883fb0d743d341c19762132a045c3e500d2022c00781c112ba26343f3830306b23284255897d100e0a7c2aa85f302d2121c2468bf103fa10b4217809f07ae0aaa14fc08b001e26340e084ab12a60ff44ae817312da077c08f85f1160a17842fa87a1103a25242018990848b04f44a941c180d20c040458326834f05ec153408b848a0f940d380690606044c0ae88a5011607020d3c24500d20a7c00783a3034d0aae0cc86fd02e605ec4d0429f802e0a7c0078217055609bc5d089a885570aac10b824500d20a7c0078919008a080409f869f064633ac2418c9709de277a155c217001e01a414f834b055629444d485cf06460b3a1a5c21700d20a7c007801706b2105c02282011b3a173c584834b06a22e844ed434b801e01a4256834b13b5105e1408017095a276c2008a1688070d640fe8403192e121c24688f087cb12b4034429f801e0f94122c00f048a242c20b8a2b083229c4192806906b212cc54284ab13f236bc099829e88333284034441780d20c0618182c788e60d640ae810905fe0e9c6c8833d180e32d4180424580d2003c1638245082e003c1ac84b3125e23ec25588eb00da085c46c441799422472122c00f00d20b1c6508303123a0cf4406806108e6085c04e87270e2a3834122820112661cc402285730aaa1cba17fc47316d62edc08483a70a9234aa163c069082e018416380a300d2003c181835918ca12ac51f8671067a28240f687070966095c0cb82ff1589105e192800f17ca329c2e48201183a155402242c780d2003c3ce80450402329a157c2c708c206b2034c00f055e01a41058a8287a7382c69783b8855f3194157436182fa0f621a5c023001e33cc3d08a16855f082c1e9807500d2003c5388323082e242c00a83dd06960abc0a283610089105e007806907cb213c10a43d38416003c034821713710d865fa85cd0c3a3492034cc6500d104766f0843680d3047410e83b10696003c0348ac3002e0c8c5868ba10bba080430b8d25008901a608e821d07620d2c0078361008a08040a2806886c3047410e83b10696003c1408b0d0bba177c2e886170b962f941f2836107a50f964758d5912390f4e0d38d6d07a60aaa1f1c1490f4d0ec61ae8845099d0d8619181a790e6085208ec11d063e324c08e800f06460ec208ecc65034e003c10b88031396085446c8ca706c204721d8c21713950d86241820102fe01121a9c0af015a10421a7c2e902d50d2e632800f12da0c0c4be8807064e230c0f6801509690c9e00787e70429069e63281a7042e003c19341a7834e085c7158437001e200c10a41a7842e069a194cd1505d5030e25f80c2864f0c0c4a48d5506ba38645c689d91396236433884cd099e26a414b8131002a1234243857b1342276c1fc845510690c860fe854513e5069e00789488347005469482f6823b00546228bda822b057408483530762353c2398d91180e14b430440ef815e0042076c78b027611a2021c13b0f15003e63280ed0086003c00f832906c22192021c043022a003c076801306520d841818c0502620f8c1c181a30052057c08e80ef09c613b433f411d8696010a08ac00f01da007c194836110ca03b40078c05023a04540778043001e0c0c0d380290642270c09c899f080a38bc1058326864303bc021800f0422190427184191539069e09f820913850476076800f180a03bc0218303022a13c44da8053027e04e4014864113e90456076800f180a04c4194804306c204542e586330706113c1ac8766822b03b4007832917e903be0768329001e03bc30b82e1090632b402140ef8b92188451240ed81de03b408281078416105a077c1050cf203b6076804306b2003c190801707c903b602180ed01de0414271820911bd03be190800f093e153c2a4853f06b20414266848711e213b447040ed8086041407684f1022a243a076c10509e2085c4684043808603b4077810700fa082c07680ef00860d3c083c329001e0d840838a990efe171c25484a2820f003c0d384bb0a01010e083800f01da03bc33b804306060ca41b08d350052047460481838c7218ba083c00f01de19dc09d804306060ca41b08d350d1200a2077c0ed020a041c48f862b01de003c00b8105121a2e8458682010bba370c48a410781da04140838183082f138c4904183820a041c278820b120d041e007878d19360c8400786150c5e360420b8d1881db041c0c180ed1399060e00781830652041c1b083031a6a00a433b8145027603b44e18681133d03b610480ec8377082c4904183820e03b4082820911a9041e076810704121252083c107008713d400784630642010a083c0ed020e060c0078145020a1a144694183801e0c840768107020a0c0c2a980290122084419e820d094a1cac24b800f028a1a143294107801e355c19085d10c62346422e844f181233ac24183030aa600a40828de309c6041c3db88e111be23743ff859918ad041e1088031127503b608380ed14e627342758217159503b600780ed030605144d241838cee041c0828678820f06ec08380ed001e0c0c33a864909e2014c4dd813f027200a44fd8de3030519d6190800f06c2051433e84f500a6088420b8a99183636020ddc10701da))) (q (ReplayFast.packedGroup 6 0x85c0a442b5806a082c12b84cb18ca0cf410784cf04220d7415a859f0b9a0b4405189b2856b319401a833d041e082c267835d0996120c03482b501461c7438a822314f229bc53e89090b4628a215ac91304ad0a4626d84c0851f136c4f5809d00fe198410c428d84e609f6057827b97fa004213cc64d0a3e122a13bc96b086a29ea12bc20b006a01a458984ef04ad099e18281d284af001453c40e7871a039a10fc67b15b508461a28a3481831cbc38d87310e3a14942ba80c0841f0c7c649867083b715bc39741ab8fc221c44408885025e22220a4c09d0e5e1c741488148832f01144bb8aa314d22a5c00b8e4b1015039e07383c6829301144bb8aa314d22a5c097c017101500d60978cad006904be097848d006a299c5c983a117e2374c01a412f961600d2072c02d067217a2038c223089500d60388035005a0ddc24a833904ce039201ac0351c0601c601a817f006a0ddc6c6807110f21e2208ec11d0b16164439e411d8e42160c39140d9880e27ba065c56106d9025e1e283ba80e3025c01a80d917260ddc03884cd099e363424682b7056a0a3c27e4097812e00d406c8e2908f2052408486570a6a0d4a04bc20b006a0364714811d012e0ddc0a4820f0a821044298838f07121274023844b048604bc065815b1662087c0d58aef14a9052606c8c18823b0a0401a4097841600d406c8e29012e13442a88541032e3064208838b04ee052459881d4812f082c01a80d91c52025c10b811d14c602742b38572812f076c105803501b238a460c804704860ae40ad85351696028c2088353042209e41c4809684231cbc393858d0e39076e01a80d91c520ddc18f8317041e15046f28c1907160e2418f81db1bf20faa107c0d9099d076e18f83e8832f2d3c29081da81eb15e422c886081d3163c2be873e81cb33d45e0826081b300d40748035041609ec1ae803501ca056c10580a306aa03d418f84cb091a120c098834901b2083c12b81970ce608441c98755000a0bca108c3771b1a0a0c41640f5806a03d4108827b8b9a37ba108c03501ca056c1a480d9099603d4133848d17260ddc10782571bfa2e145988211001602bc05e831906362d146c385a908f10846246835d17260ddc0088765042216c45a584df062a0fc2108c4790b520e7c5a2420f9bde00d207ac3771b1a083c25a8dee81cb00d407a834901b22e4c1bb84cb01ca12343c08e1b015e2d1207ac03501d3090c26381d881cb0ddc6c6803504860ae42f8803504860ae4280820f059208440cc80e881b3090c1bb8813015a054464c80e11c3603d411883cf062e039460f8dad0f0900d606c803506ba16d42678377097a09ea0a4c38b07120fb201ac0d906ba30645c680350292315201ac27d01b22cac01a80a106ba1f1c190803318320ddc26784bd06a616ca01ac27d091a03641ae8b9306ee133c6c684bd09fa02bc256848d06ba0ddc26784bd1726363427e80af00220ddc6c680351a7a074a13ec5b501b109ee1bb802d092a00441958c1881b315ec06c412f81ea031c1338b3103a5036606c820b025e173413d80bb8176074a13dc3771b1a12b410585f1025f036409780bb0965066e1108706825f0ddc6c685450afe082c27a80d9025e16840cd814715fa074c6fe827d0b5215cc30285ba8337082c06c83771b1a15140b580ad050e074c6f28dfd04f60e7c065412f84160ddc279819b06ee02b40e98dfd04fa09ec2d885a90196136c1eb83c881b315141468241025e0ddc6c68afd0f02366428d8cf501560364634428d84160a342f8c1d30b9b09d46fe428d8a8a0ddc6c6828d0aff131c519428f815e03341c48542851b082c27a857f09e60a3c2d086ef051a1bb22bfc20b0a8a04bc1bb819b95fa074c26f85a904ae09f457f412f86ee36342468b93049a04bc0568e1b0c6e085c14380e31bca21e40cd45738ae616442bf873e8b431c4c38887188b0f1bbc37a82950dd513ce022805309e60372072c26701c9161600b8c6e89eb082c10b809c89d713ac5ce8ac884f31d0413c8e1d0e4112fe386870f0e150a7625f84f50b0e0a74149878e854b005c3da42a18542161415287688adf1cb42b787308b3302b470d8b66892b147432e421f88f2028c24a871f043e1c5a097c0ad025d15ee1bb8d8d042915ce39085770e4915161bb8d8d03b2090467a82e9038112ae01984ab1bd109161228044896709041bb8d8d096513d606e847d88fa13d44cb447d828a04e45104245970209144c542f388fa33ac179898b131a346c4ae447d92fa2b0c4e58a3f08fa2b12097c24d025d14b61cf8de48a03083c06380f504ce2d6227ac13d12ad083e0558d3d03a6090410740e984c233d41e2842501d113ae199832d124512fe3ad8757052a1d621a1c7970ea60d0c2c18798896b07dc259ccf5002112b659e801081cb039467a8b3a86db21e46f241ab83560db2255c3cb063912a600d8e5c838b117c43541a5834a071216bc17b027e0a7a012c2d70049128e00c8d9a893f04ec1fc8b9e892b028c23c8708891312242d24493827a2c82231c01b012511860cb8084885f04dc0b7837108aa2094216c5f70bea17bc20ccb091af1105e6dd8d568807027c1f240fb81f609821f2c02d17890d462d08d5685bb1e1416e434b85822012193c25505b10c0609d8dbb1ab103e6121815b01f23622167c1131ac9) (q (ReplayFast.packedGroup 6 0x3284060855506b200d41038ca90f4e02cc175814d1be20e0402b82d301ca098202bc14d195237c42418de7017e07a402b8d3c818300e4058855506b200d42b18ca90f4e0bac1c080b3018208ac07481b7154d03061ac87a719520bac01a8573045202fe11c814d062211cc08480110256072a059c6031aa502c601c80b10a5e2c5c5aa81d8816300e41408049107204244bd407189c22b1a01cc85700e200e459581b9171900e60598071007218a401a821a807300d40388569007202cc265848f091a37dc15980b10996123c24180bf01ba030456d89df13222b245758017028a06a403240c1801e2b7c4c48ac115c6087c09740bf806a132c6fb848f017e07e406184be817f083c19e81da816308b404c833d098101c61278070812f13842778a8680e300e40588035197a00d46418039016602c40388097006a132c6fb834301ba086c12d825d04aa00ac28982e9017611f409640b18996123c01a8de70ce20cf4058822f03a215a406040b18996123c6f3833d012e00d46fb82290981025e53184ca8073093c05980b101da153404b8317063e02fc670803880af203c44f887d00ae1f5a01cc4f90fa600d42b481d300720a246198491036e0e4c07487f1114e227c457863501b902fe12c8466812f132c243854d016202cc01a80bf012e2ca205fc035016602c405f8629043502fe05882d319ea074c01c8011017e02ec10380d481db0acc24684ca816300d405885170a320d0c072c89f09c622ca058c0350a9a132c24380b101ca2be46c740b1816200d465e84cb01620274246803501da03bc08e40ed816602c404e84f3006a03b410d858704b6166423e40ef96ba095410d40b18996121c2a68035012e00d42658487094215a46f3848d091e1f4c2a680b301620d0c06e84eb01da081c0e98b590c6e090406a829d07960eea076c0bb095a074a058c0b116b902ce6f080ed0fe601c401a8c671bdd01c626580351bee12342478671067a02740df872f00e21c7415980b280e3162c03840ed81da097401a87f3043503b607684cb0a9a00d424384a104360a0c12a8de5077e0eea076c4cb090e153401a809709420a0c6f283bf102a0eea04bc1f715f2025c69e40e981d21ce42bb873681970fe421740af80c203b203fc32f0b4501be1ac844880d304343004057865e1dfa02ac4870901013e1ac8be680971454443404981c6067201acc650096095c01a80550092166c105854b06fe363451a804f02222412027c03504ae0154024859b06fe28d4154820b067a0842025c03504ae01542a5820b00920aa402585b5035601fc0ea404b84ae01a401a805500920aa4105853d0a96012c027848304ea015c16c88711042327c065404f806a015412b854b04160124154804b00de327c027406f80d200d402a82570a92152c1058049055209940258483022e0852025c4c7015e0782024c05504ae152c024804b00de01fe5d88c7d001a3634428406f842e00d4105804b00fe083c02485b518ca01ba03fc1dd1709012e0ea8049841601a401a805504ae14f42a584c702062cac025827900fe02bc02480ee80ff2cac0a4807f002102be5c6819b1655012e081803504ae0154263848f0a7a152c2a4804b06fe2a8451a833d0a5602ba025c103165600d412b806900aa082c29e854b047a065c057804b04f203be0778de484f3212c2788880832f00d402a82570a7a145c6f2819704ae015429e85171bca145c13c828d1bd508f65c68b2b098e066e1f180a08207085c01a810304ae09940348055091e120c105853d0a92045c0cd805703c3123c107809d03c1066e29e81dd00ae2e12081c03504ae09940348055091e120c29e854b0a92045c6f28103032e066c26e857e8337123c01a806900aa095c29e854904ca120c08b8de5146a16bc1a683d107ae331a0cbc59707b60f5451a834d198d040e01a805504ae14f40578069006a015412b8549091e0994241853d022e3794081803504ae09940348055091e120c105853d0a96152419e819706fe02bc2cb8a34832f0cf4107809d037e065c38e819b05260a3a10cc14518dd06fe107833d013a1c52057c9b1037e13046f280af03cd08462e684b883c30cf405981e1136507ee0bf86a503b106ae107806f867a027403740cb90e2212c42f80cb0fc105260578de4822f21c441081aa80af015c6f240cb840216e2059c72d095e1caa02ac4cb00aa0dec6c68035019628d202cc0291491015612b80350996133c2a682111b1a156c6f2820b0292015c02c8055009e08442ad8de505aa09f202ac2570996133c2a68d8d006a08442ad8de50292015c3e980b300aa1d5408b85b107a2331a08bc05702070a340e940b384ae132c267854d1b1a00d4108855b1bca052402b81d3051a323202cc2570996133c2a68d8d006a08442ad8de5029202cc02bc1fb054e214202ac149041615346c684cf06ba015404f802700ae045c081821880ab015402c8bfc8167052412b854d1b1a132c01a84cf0422156c6f281d3047a2ff400880b31b310a3e4b58ceb14dd0526105803504ae132c267821118ca0cf40a4859f0b9a0a420a4c2b5006a082c12b84cb09063834632833d041e133c1ae814903a20ad401a820b04ae132c7068c65067a083c2a68d8d099e08442ad8de506ba0a442a68d8d0996120c632814904e60a3a0a4c03500d2) (ReplayFast.packedGroup 6 0x71e0a381090392071c23b83050465049e093877a842b138c4df414b86ce052a108c48f030d083e271892883ef2c240fb41fb8ba217bc42e8d2e83ef05ec3b94149834e05220f9c3550651076e1aa833503b5078623b8196820f319408341db86ea0c5c30941d1859a072a0dfc03513a906ee01a89ae833b0de401983c507821182083c4e30376041c104819d1c3200d452289cf08be0d9c1ae8b8d026206fc50683f907ce33a20dfca450816273c1998bdd155906761048e19006a2b3c522819d139d041e0df8107041607362718980820f041c271820904162a740a28c050b9e2c2401a8d71139d06fe007820b1bde138c55f887b16fe12d205ac243105232646f5823104c10036143800d016a21440ea40bb971a32f405d855e8373320c2d541b790a201420d8c3f9027635dc6ac414b86ca26fa05fc363017d035e0078abc81830d6417d408d806a02340608ce50ada11b465e853303a6099c5a78790811b035c007814b006a023468e80de83430b2c130414b89e2035e64f808d01ae317c538896d1a3a29e400b8ce5006a2a1c4dc81a1140d035e04680d718be339468e8949130a00d44c782ab10dd035e04680d70262052c3e783ff008a10fc0d8414b81ae02340db81b915d604ec0a541b9922606da06bc08d19ca06e406b89df037e0e1456441bf837e355a06bc1b902b60234168803519ca035c1108223197a1d420dfc5cf16122c3468e8ada8373011410080d798be023468e8ce50372324406b41b99a3a3394272803513ba1a8c56c41b79c5e09120d8c1391c5e286a06bc0d71575052e1408a1a811b327c0464105801e261a05fc36719e1023662f808d06722ae401c808d006a041432f808d0672052c17f8105006a02fc0d5c4e314e902fe082803506722ae427189bf017e2a420a5c08d09e2041623b8035020a29c40d58a8506720bfc022896d06722a0c0a28ab9029626e20d0c48303e5061e65e81d48297337420b89f8820b00d408284e5131d041601a810509ca2b1a082c33905fe11dc01a81ab008a080400b8339006a2ae466e80670b9e13944ee8a1915d2124c576408d820a0232085c47705cd04162788035020a037e2718a7e811b0234225803515010236554808c81af2c344e5408d88ee00d430881130216037c0468a85158a2bb44c68ae7142e094406b89130089035e09d801700b60b8c56b8895040201ac2e7861f0097170426184c50646222c66782a501ae012a06fc7e7103621cc449884f03423644448813b0a960e4c18f804504020a92046c08d01be056c16740df811a042c23b8113006a037c0a58d7f004e06c40c381cc836306c404283450f4d037e23b811301bd06d66758483038102360858477011a00d40a581ab85a2152c64185ac82970114122814b14e225f455d8a0913960804045414b848a052c4dc84e513b9052e0a58807131e21bc4c2414b9aae173c5848b21161a2842085c03502162274272884e8217051c23b8113021611dc08980ad046600d40468381029606d4642827304f5052e0a38b3502960c1a0d4cdb51cb506760bd83331559066e2548942832f042458d40a181422c9a05bc243004e380c0088deb016d05362188aa68293233c0b988cc825f0004651412d954e1f0440940df97d607245fe8c3d0022037c42840e381c6118208ec371023904ae67c83af173104760098462822f18846b741118a36071a081c371012503ce1d9852881db0dcc6744071806a01c427684e115d903765838b531b5d01c606e8bd5006a13b407680dd00e22c2c02284e1058a116c4c7813f1aae17542fc880502da05cc5538a1881bb03b422d84ed018215b401a847901ba011416280f302060b7c08b81430a7204445de879306ba191432585630c3e17ec3ca87910ab2141c2ab84bd06be04744ee837915b204ac724893082570c946ad843b053d04760bd829e822f2ba42748a8282230b1422d856d07ee14e43c985630f2a1564077898e820703b427680dd008a0b14060856d08f2116c01a810306ba1dac0888ae90ab21e5410489d902f60b743b841118ada00d41ae876b008a0b1422d81110ab21e5411587388223050c6aa80351262045c10489dc820703cc07684ed01ba0114270845b006a2ba44c783f7028614e42c240f381da13b406e8045006a2b0c08881430206355448e80f3022f05ec7218cff053d040e561814312fa2ef432585fb05ae03ce10489ca81bb011c27680ed0182040c01a81110ada11e408b836f0ab2116c2748a8312da0fdc0a0803501ba193c21e8441076a05b40b989f902a215a4079411788b600d45748a8707ee011c4c7814101de35b429b85d50bf22c1c1578a1902da1f4c64c411194e213a45634103808e01c407684ed09c200d4081845b15d2263c1fb8017028204444ee808f126234cc63785d50a6e162c2fc87d3035a05b40b98c99143104461b8817b0cc6355a081c45b0ab215c4574898f07ee03be00b8dc880e313b401a807081db0304276803509c2294a074c7c71119039616b813f1cb103762e88d5681870d643d340c1818215b401a820900ad03062b68038817f003c5468a7f19ba0c044fe40b388a602c629c8218812f0dcc0be8df5196d015e00280968073015c01a80390a5e32f410d825b04ba09540588cad00de02d428940b18a5e07ec6f78b5480af02c465680390162)))) (q (q (ReplayFast.packedGroup 6 0x91c243824d0c6d028601a80a109c624dc0a289168143355c27185d1126e17ac49d4057807a024401a8005009e015c196805280ff237c590893a80a71e6c029807f118a22d420d88c680ff355c27185cf126e237c688893a80af00f4002804f065a00d43cd805700fb003c107405786ea00d4048805309c624dc46488df122e0fe41fd8ceb156e24fc241839308de0f0408484cb1bc6110c1f6405388d204ec09e88bc807b001401a850c800b001401e8056800b001402980de800b013c03e8053000a015c050800f01e629f4014826b00fd03ce2a4803503021f1c1bc803301e60e4c6e786190c6636ac2278d73074a169c28184fb0ad503ce2a48359002a0cbc2da848305ee18643198dab089e1f4c21340a1800a2e9c02bc07d006a014c0c08005009e0cbc177805701e603d40aa80a081eb25c40cd895881e70bbc55480a080af01f4029800f000a013c02b896b006a003c53f818102aa162202bc07d00ae028c1bc8053000a097c071405780fa014c002804f05de015c050c0710895015e1bc87c706b211d42a48ab3095603cc23f8c9680a7001403e80f500ae014c050405787fe00d40b0843f00ad03d601a800f000a01f407a847b14fd03d6002807d009e11ec007832f12d6092c2c440d787fe0d6411580f7074e088a029cc6b000b013c03e800500a6035c07a832f002a00d40c0863f1b55035e029800500fa10dc0238e39029d014e0028421007b01f41ee400580fa013c00a832f000a028c007803d00a61f744b8895912d6389c318862f0c2e07dc17a8943072600cc339881117761422029c07d000a00f40278015065e035c5168a8b1c4e18c42e886171aae04fc692805281af00d407a8015030236ac31885d107a6355c0a2828100a500f603e80050146013c06b896f12b201f4027832f002a00d44b98365155618c4317861716120bd417b8393090600f46b88942807b003c4b583750fba00cc43381e5084a00f206bc127006a035a093c035024e11ac02bc0570895049e1978127030a052c69a8dab0306268a0c2c00f065e0cdc0a08d3519d60d9453f83c10ce606440b689fd0976127a093c45f066d037e03e844b009e0bbc038400580fa0014489804f00fa049c06f800f002a0cbc0c2896f0fba25ac4b880331016120c0cbc1d9048214220c2c07d00a6013c06f803501ae0cbc0a28d570ba218c460484e3152106061b283631521037e489846f024e062c007807d030a037c0c08a7a830b11bc0c5800f12d606060c28c0d08120a2206fc04f00fa014c0a2832f19d6120c55b8393024e003c01a80df08de062c321837d00660f046068447063a0d240f284c916b214ac1f6412780fa013c04e81ab032e00d40a5800f065e014c0c0812712d629f413b8170830326ec4a189bd028a0d42093c053024e06040a282208303006c029801510a62a2c0f089fb038e06042cc41e182fa04e41874127865e25bc4b88451024e2d944a881cf82da071a0cbc00f032e29ec4b589b71b6e38bc71289f6832f11bc0cb8035042a0614029801b039e0edc0f082219b6e355a0f0c03509c625ca0e7c96f13f604e43348d5683570b440f0419785a2065a03ec20900f905562a4832f05ce113c3c38daa8217058c1bc87c7039d01f60d58bd50356013c1978155045a00d405f810b00fa088427189af1c4e18c42e88d57183a04fc2aa89c6844300d427189e682170cbc01a810b044200d405f807c845b06ac01a868682ab06ac027800f006a0554271847b13a9088e5a08484835708240d540e38066038c33941ab8416088c0d5804f045e08b405f8015065e386431f8c09155626b2116c00f09c627541ba835d08722cac1168b8c845f088c0d5804f065e006c70c822f09c608cc52d8127181208c41dc423380360cbc14d8e231cba288c118c63106d218ca117c04f0356088c70c84e306ba0054007832f052e2e34117829b1c46284c411863306ea21e42e584391bca1ff4253422f86ba00a441e837510f210e46f285b4845b08a40e982ad0a460a22111c2230356013c11689e11c3226ac03f8483045d08b611181ab009e0cbc00d8e1909c6295c72e8af28447013c0d58e19044608b427189e2845f340c59541f183e20752116c01b0866138c52b863d07522dca111c36706ca278a0d5c20b035507361e0844c835708240278015065e138c0d581cd02aa088c0dd845f028234d4675834109061d8c2654223865e04241108913138e051455b8ceb0726120c24881c0839b05544f1407d803601f20d5c4e3009e25340aac01b0c7a366a083c31d03aa0ba40bf862715f101f631e807a809f00d403e804f0355035e2718a8c80fb32840278107001e354453d404f80fa041c06b891f17aa01f406b804f001e246a027c07d01ae041c48f820b0412248445f804f06ca23e446a847b029a3814473404f8f8a013a06bc10700fa3544650800f124d01f610581cd020e01f46328bd501ad01f60e681071bae2f5403e407382aa01ca0e6c20b0412319408381cd0446138c0078acb139e2afc522822d1c2e04fc0998a9d05022832116c16d02f60b6c567422b88ca36e2111c10718ca003c03e84e310f62afc027c473074e0bfc0ae8b6b176e04246038189169e0fb40278cab06261202110c4e3043f13b44f442198a962aba083c107043200d400780de843300d40838d510355) (q (ReplayFast.packedGroup 6 0x9660028a5284af00144614255800a2572128c00512a5093e0028990849b001444f424b800a2272123c005112d08f60028830847300144014233800a29c2118c005150d08be0028a82845b0014427422b800a262a111c00515cd0886002898c843f00145284215800a24ba107c005123908360028aba8417001456141fd800a2b120fbc0051591079600289ca83c3001443941c7800a2b1a0e2c00515d906fe00289308377001457441b7800a2bc20dac005150906b60028a2a83570014527419b800a28220c8c005134106160028a188307001450b4181800a28520b1c0051435058600288ea82bf00145084155800a27e20a8c00515b1053e0028924829700144c24149800a2b5209ec00514f104d60028880825f001456d4127800a24b2087c0051265042e00288fa820b001448540f5800a1f2a079c00512f903a6002896c81bf00143f340db800a277205fc005135102e600289da812300144ec4089800a274a043c00511b100b60028948805300144ef400f937200162718005005a00a40478087002e0cb4044809109e2003c01a8005151a29fc51c8d1d0301024627180350052003c074809106f2015a048c4e3006a00a4002808f001e0242044c005011a00d426b4087800a00a427180350112021a014c02d09c600a401a8089000a273c00b832d0172278c06d81bb0aa628e40df8d1d017d036e002808d0132138c014803503f2335410f40b98052138c0168061000a02e400781bf080600a401a84e3005a02e40dd800f037e02244e7832d002e001468e8e0d017e16546d080f28173001406d808c805b037c0028e4901be00b405c40df81be001405c821d011a00a404f800f07ca251a05cc0050172392400280b90177355405d40df801e037c3e387e081bf12c4002402d800a087405d402b98ea0042014c0f500c2001403a8029043a023404f802a805303d40308075000a00a40cf802d005203d400784e3006a022455f832d18522b741ac8cd309da2b92014c4e3000a00a47268035020a0012014c0f5001e138c0028367006a022455f8a7f065a00a400b81f90132037c66a8add15ca075422e8da0820b023451840f589e2138c0028035011202e46aa8c9f171a29d45188131065a003c53f8d1d1522389c3178b21052e27f205cc4e3006a00144b981f919f20412015c00500ea00d465e81d30436096c12e802b017206da079cbff000902ee01a80ba81cb05bc18740df800a036e0fc8592805b00b419c8d08816b054405a40af99020c72048c4f114fd022662f800480fb0224046407788160baa02bccad1bb20d1a024c39301a900f6239815d074e04240e48cfb0091001e1d38153015a386c03b8cfb01b60982002c035000a01f400380470079001e003803d00ae0244057405780ae00f2057c21d086d0246715803c800f00f40238006807b13c401e406f99520d1a02bc29706f2014e62a850e809f32f46f7404d83aa07641098e60800b13c4002403d80a6001c002804f00de00f402b855501be0cb401a8c1d0c62389c49d836509ce0e0c1ef893c807b01bc0298007007a001402782e3006a024445c88c51192231c104804c81230cb400b80350412026c06f80af126a24dc048856d08f209a206fc03517c102be6b68b7b01e9024649a893912aa0b0a037c47b00a6001c01e8005009e0cb4140803500de23f446288ed126e04cc048406f806a08243cd806f015d02462738ceb12aa24e2029c053000a00d403e4053800e00f42f680070502013c002803d000e014c105809102c615543e7815f065a02fc3cd80df0c6218bc30b8c1d1612348445a812f118d037e27183831276115c49f4091812208340854053807a082c0038005009e014c196879b09c624dc039c13b1c1e05fa029c7b302fe2984610400781be001c029835b00e5014e093800500fa037c0038053080a03dc6a14053809e0014087803d00a6037c0038405026a101410480f701ca03cc46440e5827a138c49d80e5127d04f646f84e711c104d607b868a821f001c06f837502a60a1c115846507220f041d385190aca10ac2a3859709fa0fb4087842509360eea003c0df17aa001c093c20b0079001e0a4800f00a60014027800700521eb447488c111ae36bc0b7807f988e173a003c0530292037c002804f08f6001c09e88f6800f02fc0cc809b000e22dc45c88c7116a04d41fe817308b2049c21687030df206b421182950e09001e0508d570b9e052c3cd8d570b9e0d6403f800709ce334c49e414b919e0ee459088fe8293082401e413d91ca22f448b800714d1037e06f8297000a04f401a8526827b037c029803d000a013c105813c809b013445a413d84120524104813d065a22d422f8da70c5e2c2425182e8827b082409e4149917204f6196806e824f026c0cc86e9029223fc477816f11b903d60e28c0911520e0a06fc1fd00a600f4002804f065a00d4104879b00de2314057c8b5053622e2037c4e3126e237c614890080a7014c5ad806e814304e43c5406f80de014a02bc35900ae334c4654057806a139c4644053807a386401e8005009e015c196803500a602bc05088c9028e042432380f2815f38bc029c0af006a082402940af806a02bc46480df01e7139c46540df8b7e0a22057c0af0369015e01e8005009e015c196800f1c5e02843d988c1028e02b40848d031c36) (ReplayFast.packedGroup 6 0xb24002403d807e0ee4009803d001900fe0068373002600fa056c0ad002600341b980c3007e0552061c007015a00341b980011c5e06b4059c66d1a6502b6006837309a601d410e80938e9e0804056400b8266002a045c3311a4900360038001006a00340dd83a707fe1194049808b178e0962049c007000200d400680d70375022e0038001006a00340dd8465074e06fc0098151080206141ac8428801b022c0a08007006a3194121800d037d022e6328243006a001c0df800104b238bc0c2813b001b0cc42858c1719d5001e01a800d0496022c0a88007038e0e8c03e81bb04b2098c14e8184800f00d4006808b02a2092c0038017053a0a940c280990802096203dcc4b068a0eac0958b8680a309c46b6400d800e014403d800d012607e45fc80991bde01140a280b304d203ea059c0ff028e1fb427c85170a3211c41eb8c5b05420932049c18104ce03fa006c07b00a200340c082670539003603d800d047a0a741dc400d811601ec1b9803b0282317c00685dd0ba2355c0f0829d0335022e726800680f7001c08c8075105201ec1528099040e0b0c307826080f7001c08c81f91bde0e82028c91905fa030a005c01701c9001e086808d00c201d404f803500ea001c0058cbd00a1001e00881e30435000603d80070002004c049837300c2022c11a80b30ef605f414c85dd1b0a082c30b8005026605fc0d584831c2220ea059c0610116024c000800700f6004c1b984d300ea0604134811d07722cb42ee85d100ca00146f780f91a7a32f2045c07501162fdc19a80070002004c00d809306e6018408a809b025a0b2a045c07b000e00040498373074e2cb42ee85d10bde022c134819b1aae04c414880a1910637bc0ee8424811705f41fe8123023e02940988139019901ee04585dd0ba201ec111800703060004009809309a601d405081b51c0e02b6027804481430e9c1238207084a03540988d5718ca07f2045c0011862024a03dc00703060004009809306e600fe3368e0a800f040c01f807b000e088a03dc07500f500fe03a803f00f72d6c0a6403f8126134c03a807b04ce02b401f8109028e0a1c063849104820e7c6f2818703aa07c46818227022100fe03d80010026006c04983730356390c0bd85df0b96087c022881301d637fc01f407b8002004c049803d850201140a28002800f000404981450026000e03285cf161230c2000c26b042a024c1b98003021605ec0008045007a319409f820f002e01ec18781270046001c0a74001842a000c085817b00c201d404d828102c206641598133164205a42e781271a5e07ec00085dd19e500f6001810b008a04fc10a817b00c201d404d809306e605840cc82b307fa10b40b582d71c1a043a001c00318ca083a012c3ab02122e440ad80ab019e08fc1474003842a005c00182810f3a058414c812680070854022800302c202840d44003808a000c0828215004a00f45ad8126807b024c1b9814500fe355a012c10902da05f40b08e55028e0a045538c33041e0094022812707ea005c059810e8007000c0308075043a027410a8093007a049c03685cf161234445f681cf02c101b610e80750422083c14d8d568007042c0498215138217742e8817b09a601d413580fd029e0e04011817102c2000c03681330116049c1078201056d05c61358171041e0eac0f985a482e30dcc53b81038502011207ec26b1aa2083c0368d6d02c2001c0934093806a024c0dd827b006a03f403081c506e2040c12c828d056a3614140813f0089040e1d3847302ba2dac603855500dd024e07e827b006a004c00d81c5038e0dc4049829904b206140b881450d02011207ec27b006a004c00d80fd02060aec0e2410384f600d407e81190026006c1d581c503760dc40be8bf7063e2da40758115104e0b2a07ec075030a040c1d58e5501fa06ea081c013003639540e2810304b109ee01a81be80f734bc2e78b091a01003603d8b0d1c0a00640a7813502be003400842718b9e187c3944243806a071a0cbc5e3165903461008664809b123c017401d803a0342017c197005e013211dc37102f609ec7214125824a0232066c0cd048601120acc05d06e227fc15c40038276008c15d800302b103f667d80fd0fd1087e09f8d8483870504138412d874e104c03a828b048604b40b48199043e033437f86fb01ce141438081c304750b2e030821f03be0c3a0d0c1a103950b2607c8d3d1bdd059e19e83f281ff051c084809902ce03fc61587ec85872dd428d42b985c618b213dc4550ca9087e13d821e806f0a4c01b82e884df09bc65342b797ae011215ac25d030a071c03681c485671d743c5875f11dd0abe0b6816f1932094213ec27d0e2509ee0b7827a855b2f3c69742ab881a103c6f28de283a7074c59e82e88553186c17c42a7960a1062152c1f901f50a76414865a8537051402282810085069610e8d55041e30fc0824077887201dc14440e386f2038a068c0d103490a561b883608527051c31b429180de2ec424c421189a60842147c20704c10a360b68aa7034d087e0d3821e84fb0c9c10d427b82f6060a122c0150662176a07dc829040e03ea002c005048909e600284b683bf00140ef4277800a1fe213ac005113509ce00287c884d700143e64269800a206a133c00511250116002804484cb00143f1425d800a263a12dc0050fc9))) (q (q (ReplayFast.packedGroup 6 0x104c01e80051906086403d403d8762000400d814b0046000c110804907ee0cfc000822102fa047a005c3b1000200f400580f2807b0ec4000800d0036052c0018221009205f41fb8255026e1154010821d05ca04641b98413007e0e541cb82a70c8a10740de800100ea04640cc822102fa099412d84c50986181c2fe866f007a0a2c0b582030e9100f6102853b04fe1dba010c3b10002000c11080490232003401085dd0bde00f43ba825480370ec4000800d1aa203cc028825700820ec40008257000608841fb800d003609540ac84d50475006e02e83b10002095c00d8003044201240be800d06e6042403685dd00f101b600d80010762000c110804902fa0fdc006806d00f7093c229809680db17bc3238131023d01761d8800104ae00540018221009201d404e877b0bba185c19882f70906340a028c3b100ea0f9467c8229011a027a024c3b100020124001805104ae002c079800d06e6088412a8e430bbe188c1fb823b00ba178c15c84d90ec2052c00a825101be0cc43d481e903a5014600083b104a2337400680010762000c11083f706e6014402e806d0bba1714024825508aa05ec2f08651088213642ef862304a2037c01a807502960e04011830b0252201c079406d80020ec40018221009209540bd8bed0019014600083b105c603cc01a82e500f6052a024c3b1000209441d88001007a037c15580df040e0a4a01ec0010762003401a807501d2023465e8257166e0914079402198622fb46738161011a069a006c0350002097400682970309003601a802106e200340e24021806a00f412c816f026e00840df801b07b1008601a8049038a34740a88023007a008412c4049806a000412e8049037e0d7401a803d04b2000412e816512f201140658230809300d401e8259026e006c14a403d806a0004715825c804304dc0b783d8801b0ec4001c003004200342358001001603cc06f8075007a052c68e837504ae0124103807706923034161818f1a7a074a024c03500020974020c24501d100f6000800b01e600d412e8b9500810036000800d05020942006c0010006095400685dd0bde1dd2006c0350002003412e4021800200d412e800304aa008401e828104a2003607687a1001900f6001800104aa17742f78001050200f2010c0410bba182c000824f008a14e40018255058a050c01082a3046e0762020c035000209746188b0d001900fe0118373000209440b7881f18a21912010c001049e000c00580f3006a09741b98255090600fc0a58d1d04ae00540108393050a010430a8045161203b45b9825108160aba010c003000200fc0a58d1d04ae120c12a800b01e600d412e8021002a000419882f70c2a038458480ed04a100860008003001603cc127803f0296347412b8015003601d404d83c106ea120c01a825d06e6037c13282550866011429c833105ee068c30a81ef03d6036458481790042150c1298732807f000c000800b01e621e401a825d007e0952020c2a9083d00fe00080df0e5218846f285ef050e00f63ba8250801700d4000825d1aa2317c0a5800b04ad003612b8d1d0295000e7158001000638bc1284003800238ac06f800d00061a0c12b4003801a38ac000800300360fe41988015006a09741b9826504b6067c209803f098a130c02480a9014e00f430b82f5072e13dc2de80410cce171a020c01b1b1635f402040498002006c08c803504ba0dcc06f80490186309a024c0010212046401a825d08da05b4024803d0bde0482024c13103a2001201fc0011c56000c00d803504ba0dcc17182f1189d00f62ee8c30801b00d40008e2b04ba000c04680e9048a095a003c4e5037d000e0018007024a00d4000800d04ba30fc00083e104b900360008e2b1a16052c005cd6f0c4a178c618400780060494000807504ae06941ee4003800600041ae80f28007000473680f2800300341b984d3000e000401e88790006049c13583ff01ae0d6423283a7178e12140a78429021614fc011816100a2002c1074003802600340038001007e0e9c3358131000500fe01f803d001a0dcc2698075012608ba01fc03d000e000400684d3007e035c6a8820b04ce004c1b98331040e2cb421285dd0ba2185c0328d810262012201fc01b000e000443c800d06e601d401f835908ca0e9c17d8429090a065429f805100da057c02c800b041901b603a8007000200fc232835905f60e9c214819510f2121429f80510ce20cf4030809b001a134c24b8043940a1caa01fc03d001a0dcc0a48d6f032e189201ec007007a00fc0b083f9008600341b9806d054e0f642e787ea80db00fc036803d000e058457e800102da05bc085846d06ae1e9a036c007007a00fc0b083f9008600341b9806d021605bc13182a7029e173c6a88d6d041d01b6003803d007e05841fc8043001a0dcc000806100ea11b4084815b00da173c153816d0392072c166809c80db001c01e803f008609ac006806d1aae0414012820e807f00fc0b68007000200f4717810b04d621e40068373050e0144107807f1ad900fe00380011c5e102c00684d3050e00fc5d98533015900fe003803d000221e41358051007e083a028c3ab091100fe003814f02160144006403d801a0dcc01f80b3007902b61ba81cc807f00341b98b2d015a00fc00380011c5e09a4009841300c217742e880650187) (ReplayFast.packedGroup 6 0x11c0034017802e008c19883b10052004c007804d00a60dd41e08d330282174c67585cb09061ff4083402380be076c026400f807a01140118077076200a40078079005a004c140805d027601942e986190116017a007c023076200a403b803d008a0a0402e813b00f200b40098d0b009a00945f4800e807b008c01a828b007a38bc14485bf00ea006201ec023007a139400740778046030400640238046085c299846d057e062c1ab864300ed008e03f807b004601f41e78387031611bc32182170786020c29e84fd00aa02144b380bd03ce1292042c2d512e9020e011807b070e01fc1e683c3031611bc32185a70b62157416a84fd12ea015203fc3ad00f501f61e0802280f732240c5846f0c86008c1e183c119ca04045f7851f02cd01de20484071bca1332011c18b08de0df42228349004601da010c09f0042026a012c001004901e6010808c80eb138402d40478076011a035c1ad14da016201ec03500b50086047800a80372f540064017801600b2003c027001639240138c5f0042001c00d8141002e0124013401780d2005c1c9800b0f8e208455b4021804e0084005403198be01a2013c031000f01ac0138007007a0412003c027006a001a037c7c70269009e145800b004e0ba41d084b080db01c40fb4069806a071c03484e5046501ae585804480d3082402f4001800208e202fc00103c90176000819080b7000406d4053800202fa027c001017101360008088805b00040434029800200b200cc0010051003e000800e802f00d41768017009e002c047808d003216040b540198016023c0468053002e0064005815304d212c200cc2ed002e002c00c8131009a173c6ab8020809b002c02d804d160a005c09882488033002c00c81e10961016e635800a809f0064005804f03c202da027c17f0016005c098804f090633ac18f802716860ebc6f488210961013e176800b01be02da00bc019002e0784024c4b10015005e00582ed002e008606f84b0802f002c027810d019e00ec00d8cfd10aa0084024823f00b60fe400b800b004e023c04683d30b9e2c14015405b84d22fba024c03b009e006c022804900420434067805b0582080400b82370235016e005808f011a014a027c00b011e02340278053847a12c2027c00b011e02341768cfd198a0294635804f01be08841288053160a17d402d804503be05cc176829f0312093a02dc777106d014e0b98d9e809f002c67e8cc5014a31ac00c8017009e27140c4807102c5013e0058c6b009b091c25840498016023c11684b08043002c047808d038609dc40c80448033002c04783a3011a0cec010810d0a3a145c1f7400b8002006404680bf0092011405d802d001e080400582c1006a09f2025c199026605cc0b486e8809300d4027801998be00040f281f917fe120c025800100320124675802c809700041918cf9011100660008049005a006411c8133027e05040c880450122101405a40498002025411c82a48033000405f80191c3200b200cc00103f202fc04c8113188201f43b68c11063e07940448019006a036c1cd81d4808f00c401f804718ca0782023c047041200d42ce804d014603cc0e38041002629b41064047841208b40268232807f0bbc1048035007e011c116826d005e1674591833d04f2028c3954047807e00c4024804b06ba011c14b80831655012e177804b029604d40a0802f0ce2383a025c035002a012c028ca6d04b9012e00a8dca809300d411e805904b216743a6825480830de401982130f8e0ba4017819d015d00fe1048379007e011c14b8052807f084c1bc87c7006a028c020803306f218ec0424031824e3194107803f00920004043842104ae08540848193006204140c5846d04d6016c022820100960c7c028830c80970004043842104ae085471781610276005c018810504d611b40c581930212016c022820100d6173c30f83f900be00d40df82e304e605d40a7836b0095016e0ad8213034101260008087007e08540938c6504260124000810b041e09ac043859d005e095c2418671102d0126000808706fa00d41358041878200cc18e8c81005d00fe0008c65041e021c0938209006a06fc1b783f701ea09cc082803f04ae0104022828102c2016c085845501de037471681b109fe131426180490319016e0008041008a09ac0438283107614b40174049872a0e5c2e1404185c6041401f8257002e016c01a81bf01ea09cc0a282010fea01ac08785cf0ba6034c6868619098601040cf810908ee01741ca83970092170c2f280f10e890176000801704d6021c17c8051890600ba024c109033e00d40df84c301ea09cc1c98395072e10542e185e501e21d1c3a1849105610106171825700b6051400b8105040201ac2e78d0d0986175458e85f901a6175c2ff80f504e6042c22a860d05820d2c1ca8397044a06bc0bb85e6807f0004135859d010d00f60008209010d008e235818b021235ea010cb25004e01a405b834e8037049c0068267096100360008090800713940dd4001800600041d8822b001a121c656400d87620004001822b006a003465080df00ea006c127802300421194038402380de153c29f8bb109fa2d5c1c883bd0701008665483591799006e65480f6801b037c050400b813e023404e4003801600841d880010036052c01180490232000c110800d006a)) (q (ReplayFast.packedGroup 5 0x1e41634023806a008c272825880470e9c005800102ba11cc0848bb716d60bfc0fa8bc7169e14445f883ed06260152005c02300160ec400d400b804a03140054025804600d400fc4e504b9002e03480250762007c0058007004600ec01f822a804b007c03480350016001c00a802317aa0142011c0350046007c0058007004a01a41928031006e03440228555183a17246ca40378062007c01280690016001c1928023002601842e985cb0c322a641cc8c4305c207a4075839309061efc67d81d7008a077c11b82c10402046a018c01f0016001c0128069064a00ec030804b06060cf402f8042804b3284011c01f0016001c00980350046372c3a681ba8047007c0058007002600e4011803c803f01e4013801f18ca011c018874d004900c671580f2804b00d463281c6803f01e401382ef002a00c408482ef001e0c0c01a861100f2009c1928015003e11dc01b833d07e60fac28f83b501ce009418486210c2e305201bc00f060600d43088079004e0c9400a801f07260bd430a861f0ec201e40138035073a017a018c03500f2009c007807100b629b40db400b80c60954005802704de00da005c00b0061018e00580c500d1002e0318027002a00d412c83030015018e11e8048804b018c012400180de0002005c00b00d501060208000807f00fc000402f805e0002039c0e30001017e005827880bb002c302405b8016112a029c5090001013e0d98000809b2e24000404b8016028a023c00b046500f600582308073002c1174037801606b2019c00b02a900b610980008053002c09e4025801607fa010c0810001006e00580e880330de4000401780660002006cbef0001002e10480018016000401a801680030064000800d1c1a00e200cc0190036011200cc001001a0064650805e8033013c1d88029004201740298173027e00040068daf0baa17e414f8e0d00310086000800d080a014c01a805b076200a409f8021009e054c64186f70ab203dc00c401b85020ec401080530052013c000800d00960172000c00b006a000200bc05b0002006c014800d004e3284232835907fe017c19880d70cb2045c0264001802e0fdc1d88029004e004c000801908a600940588044804b000400b8385003210cc03840018762009c000802500be0cc4014828100e60172012c0010a960d5424784d08003005c1d8805b004e0004632805e800300a402281450662383c0228145099607046f185371aae00042e785d50c3e2c746b78af5009a00dc0294017804a005c0274025804e0ec4014801300b6013c007805300470ab46b74017802e008c0078dc500d2104c68e803e8047005c00780590826) (ReplayFast.packedGroup 4 0x30046002c63280690002052402c8005000d000600580010092000c01a83b100960102002c03b007d000e63283b1001e000c110802304560fdc03c8027002601a4198800b0296005c00a8109000220ec248800504a200bc24185b70055000e01a800b000600c40144003804600d4006815b008a00640018147026201a400880a500f2009c00a80650ba6172c2eb85ff0402002401a84e504ea06140f6833115361eac0ab801d044900660068017009e051c00780350016000401280530a3e0b5415881b8801b004c084800b0002033c12080c901560032009c079001e00d41d8800b0726006c009806d00e2093c09784eb00322dc46e8805c80370e4c1d8800b026202f4008814b041a19c455b4011802e0042009c393076200d400d8013003d006600b80191c01004e1c9801b005a00cc23b8109004201e401381ed0026019c2eb85ff03960af411240338402244c022402d88ee04240e48beb00160004016804c803701e401380230762006c01c80470662360430e85d9156e35640a2810300650096038805a8047008c00580250051008e0058023006a00c6272815080470ec4011819f000e00ec025803501ae006412f8072804b0064005800100ad008e011800b00b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25534 : (runProg 6 (evenMask 217) (s25534,get4 s25534 0) p25534).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6685 := (m.poolC false [46, 63] [24] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h56 h74 h82 h85 h104 h108 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u86 := (R u118 (R u85 (R u82 Z1128 82) 85) 118)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u87 := (R (R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86) u117 117)
  have u93 := (R (R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86) u117 117)
  have u23 := (R u87 Z1148 87)
  have u89 := (R u121 (R u93 (R u91 Z1293 91) 93) 121)
  have u29 := (R u93 Z1447 93)
  have u95 := (R u93 (R u91 (R u87 Z1590 87) 91) 93)
  have good : Claims4 f s25534 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6137 u104 104),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1109,Z7343,Z1109,Z1109⟩,(R u101 Z2307 101),Z3569⟩,⟨⟨(R u87 Z334 87),(R Z6572 u104 104),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u93 (R u85 Z1481 85) 93),Z7659,(R u93 (R u85 Z1481 85) 93),(R u93 (R u85 Z1481 85) 93)⟩,(R (R Z2537 u81 81) u117 117),(R Z4032 u8 8)⟩,⟨⟨(R u108 Z598 108),Z6791,(R u108 Z598 108),(R u108 Z598 108)⟩,(R Z1763 u66 66),(R u57 Z2953 57),(R Z4776 u8 8)⟩,⟨⟨Z751,Z6999,Z751,Z751⟩,(R Z2009 u104 104),Z3274,(R Z5461 u86 86)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6285,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u56 Z1214 56),Z7387,(R u56 Z1214 56),(R u56 Z1214 56)⟩,Z2361,Z3644⟩,⟨⟨(R Z404 u104 104),Z6653,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R Z1522 u29 29),(R Z7697 u104 104),(R Z1522 u29 29),(R Z1522 u29 29)⟩,(R Z2642 u116 116),Z4308⟩,⟨⟨(R Z643 u29 29),Z6846,(R Z643 u29 29),(R Z643 u29 29)⟩,Z1819,(R Z3100 u116 116),(R Z4856 u8 8)⟩,⟨⟨Z778,(R Z7060 u104 104),Z778,Z778⟩,(R u74 Z2150 74),Z3302,Z5851⟩⟩,⟨⟨⟨(R Z163 u8 8),Z6449,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u82 (R u74 Z1347 74) 82),Z7447,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,Z2406,Z3722⟩,⟨⟨(R u74 Z497 74),Z6722,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1620,Z7740,Z1620,Z1620⟩,(R u56 (R u52 Z2666 52) 56),Z4572⟩,⟨⟨Z686,Z6886,Z686,Z686⟩,(R u37 Z1879 37),(R u118 Z3193 118),(R Z4903 u8 8)⟩,⟨⟨Z821,Z7117,Z821,Z821⟩,(R u108 Z2201 108),Z3340,Z5985⟩⟩,⟨⟨⟨Z247,(R Z6501 u104 104),Z247,Z247⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u95 95),Z7633,(R (R u91 (R Z1393 u89 89) 91) u95 95),(R (R u91 (R Z1393 u89 89) 91) u95 95)⟩,Z2451,Z3840⟩,⟨⟨(R u91 Z554 91),Z6747,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1657 u95 95),Z7789,(R Z1657 u95 95),(R Z1657 u95 95)⟩,(R u56 (R u52 Z2864 52) 56),Z4704⟩,⟨⟨Z712,Z6941,Z712,Z712⟩,(R u37 Z1959 37),Z3251,Z5175⟩,⟨⟨(R u91 Z971 91),Z7158,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u108 Z2266 108),Z3386,Z6068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6152,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 (R u85 Z1177 85) 87),(R Z7354 u104 104),(R u87 (R u85 Z1177 85) 87),(R u87 (R u85 Z1177 85) 87)⟩,(R u101 Z2316 101),Z3579⟩,⟨⟨Z381,Z6584,Z381,Z381⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u95 95),(R Z7666 u104 104),(R (R u93 (R Z1496 u89 89) 93) u95 95),(R (R u93 (R Z1496 u89 89) 93) u95 95)⟩,(R u82 Z2577 82),Z4116⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z6820,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,Z1787,(R u121 Z2974 121),(R Z4792 u8 8)⟩,⟨⟨Z757,Z7008,Z757,Z757⟩,(R u121 Z2096 121),(R u56 Z3278 56),(R Z5507 u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6305,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1233 87),Z7425,(R u87 Z1233 87),(R u87 Z1233 87)⟩,Z2377,Z3663⟩,⟨⟨(R u1 Z424 1),Z6681,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u93 Z1529 93),(R Z7706 u104 104),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u56 (R u52 Z2648 52) 56),Z4432⟩,⟨⟨(R u93 Z654 93),Z6854,(R u93 Z654 93),(R u93 Z654 93)⟩,Z1825,(R u57 Z3116 57),(R Z4862 u8 8)⟩,⟨⟨Z790,(R Z7074 u104 104),Z790,Z790⟩,(R u108 Z2157 108),(R Z3312 u120 120),Z5906⟩⟩,⟨⟨⟨Z173,Z6457,Z173,Z173⟩,⟨(R u27 Z1362 27),(R Z7453 u104 104),(R u27 Z1362 27),(R u27 Z1362 27)⟩,Z2432,Z3746⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z6729,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1643,(R Z7747 u104 104),Z1643,Z1643⟩,(R (R u118 (R Z2800 u117 117) 118) u120 120),Z4612⟩,⟨⟨Z699,(R Z6893 u104 104),Z699,Z699⟩,(R u101 Z1891 101),(R u118 Z3198 118),(R Z5058 u86 86)⟩,⟨⟨Z825,Z7127,Z825,Z825⟩,(R u108 Z2250 108),Z3352,(R Z5997 u104 104)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z6512,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u27 Z1400 27),Z7638,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2465,Z3868⟩,⟨⟨Z560,Z6770,Z560,Z560⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z7806 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u56 Z2868 56),(R Z4751 u8 8)⟩,⟨⟨(R u74 Z716 74),Z6972,(R u74 Z716 74),(R u74 Z716 74)⟩,(R u37 Z1969 37),(R Z3262 u95 95),Z5190⟩,⟨⟨Z989,Z7172,Z989,Z989⟩,(R u108 Z2270 108),Z3437,Z6080⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z6233,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R u87 Z1184 87),(R Z7362 u104 104),(R u87 Z1184 87),(R u87 Z1184 87)⟩,Z2325,Z3613⟩,⟨⟨Z387,(R Z6605 u104 104),Z387,Z387⟩,⟨Z1513,Z7680,Z1513,Z1513⟩,(R u82 Z2587 82),Z4224⟩,⟨⟨Z608,Z6828,Z608,Z608⟩,Z1798,(R u121 Z2979 121),(R (R Z4800 u8 8) u86 86)⟩,⟨⟨Z765,(R Z7015 u104 104),Z765,Z765⟩,Z2112,(R u56 Z3282 56),Z5735⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6320 u104 104),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7432,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2381,Z3690⟩,⟨⟨(R u65 Z443 65),Z6709,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u93 Z1536 93),Z7721,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u56 (R u52 Z2653 52) 56),Z4524⟩,⟨⟨Z671,(R Z6861 u104 104),Z671,Z671⟩,(R u52 Z1834 52),(R u121 Z3143 121),(R Z4867 u8 8)⟩,⟨⟨Z806,Z7081,Z806,Z806⟩,(R u74 Z2161 74),(R Z3316 u120 120),Z5946⟩⟩,⟨⟨⟨(R Z188 u66 66),Z6469,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u27 Z1369 27),(R Z7463 u104 104),(R u27 Z1369 27),(R u27 Z1369 27)⟩,Z2437,Z3754⟩,⟨⟨(R u27 Z518 27),Z6736,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1648,Z7762,Z1648,Z1648⟩,(R u118 (R (R Z2804 u86 86) u117 117) 118),Z4648⟩,⟨⟨(R u74 Z703 74),Z6920,(R u74 Z703 74),(R u74 Z703 74)⟩,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R u118 Z3202 118),Z5077⟩,⟨⟨(R u82 Z924 82),Z7136,(R u82 Z924 82),(R u82 Z924 82)⟩,(R u108 Z2254 108),Z3373,Z6009⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z6536,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,⟨(R u91 Z1423 91),(R Z7644 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u108 Z2473 108),Z3879⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z6777,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨Z1726,(R Z7817 u104 104),Z1726,Z1726⟩,(R u56 (R u52 Z2878 52) 56),(R Z4758 u8 8)⟩,⟨⟨Z727,Z6977,Z727,Z727⟩,(R u37 Z1973 37),(R u56 Z3266 56),Z5297⟩,⟨⟨(R u82 Z1016 82),Z7306,(R u82 Z1016 82),(R u82 Z1016 82)⟩,(R u108 Z2274 108),Z3446,Z6100⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z6261 u104 104),Z88,Z88⟩,⟨(R u87 Z1193 87),(R Z7375 u104 104),(R u87 Z1193 87),(R u87 Z1193 87)⟩,Z2345,Z3635⟩,⟨⟨Z396,(R Z6621 u104 104),Z396,Z396⟩,⟨Z1517,(R Z7689 u104 104),Z1517,Z1517⟩,Z2632,Z4276⟩,⟨⟨Z618,Z6838,Z618,Z618⟩,Z1813,(R u121 (R u91 Z3038 91) 121),(R (R Z4811 u8 8) u86 86)⟩,⟨⟨(R Z774 u95 95),Z7029,(R Z774 u95 95),(R Z774 u95 95)⟩,(R (R Z2140 u10 10) u44 44),Z3293,Z5751⟩⟩,⟨⟨⟨Z139,Z6332,Z139,Z139⟩,⟨(R Z1330 u10 10),(R Z7436 u104 104),(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2392,Z3708⟩,⟨⟨(R u74 Z488 74),Z6716,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1552 u86 86),Z7732,(R Z1552 u86 86),(R Z1552 u86 86)⟩,(R u56 (R u52 Z2659 52) 56),Z4544⟩,⟨⟨Z679,Z6873,Z679,Z679⟩,(R u108 Z1853 108),Z3174,(R Z4888 u8 8)⟩,⟨⟨Z817,(R Z7110 u104 104),Z817,Z817⟩,(R Z2194 u44 44),Z3322,Z5965⟩⟩,⟨⟨⟨(R Z193 u66 66),Z6488,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u91 Z1382 91),Z7478,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2444,Z3823⟩,⟨⟨(R u91 Z541 91),(R Z6740 u104 104),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1653 u95 95),(R Z7774 u104 104),(R Z1653 u95 95),(R Z1653 u95 95)⟩,Z2817,Z4676⟩,⟨⟨(R u74 Z708 74),Z6934,(R u74 Z708 74),(R u74 Z708 74)⟩,(R u118 (R u101 Z1939 101) 118),Z3219,Z5138⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u86 86),(R Z7146 u104 104),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u86 86),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u86 86)⟩,(R u108 Z2261 108),Z3380,Z6032⟩⟩,⟨⟨⟨(R Z322 u8 8),Z6561,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1427 91),(R Z7652 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2485 u104 104),(R Z4008 u8 8)⟩,⟨⟨(R u74 Z592 74),Z6783,(R u74 Z592 74),(R u74 Z592 74)⟩,(R Z1737 u38 38),(R u121 Z2935 121),(R (R Z4769 u8 8) u86 86)⟩,⟨⟨Z732,(R Z6984 u104 104),Z732,Z732⟩,(R u101 Z1997 101),Z3270,Z5405⟩,⟨⟨(R u82 Z1027 82),(R Z7335 u104 104),(R u82 Z1027 82),(R u82 Z1027 82)⟩,(R u37 Z2285 37),Z3472,Z6121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6140 u104 104),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1118 u18 18) u21 21) u54 54),(R Z7345 u104 104),(R (R (R Z1118 u18 18) u21 21) u54 54),(R (R (R Z1118 u18 18) u21 21) u54 54)⟩,(R u101 Z2310 101),Z3570⟩,⟨⟨(R u87 Z336 87),Z6577,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u93 (R u85 Z1482 85) 93),(R Z7661 u104 104),(R u93 (R u85 Z1482 85) 93),(R u93 (R u85 Z1482 85) 93)⟩,Z2541,(R Z4040 u8 8)⟩,⟨⟨(R u108 Z600 108),Z6792,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1765,(R u57 Z2954 57),(R Z4777 u8 8)⟩,⟨⟨Z752,Z7000,Z752,Z752⟩,(R (R Z2033 u8 8) u38 38),(R u56 Z3275 56),(R Z5462 u86 86)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6288,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u56 Z1216 56),Z7390,(R u56 Z1216 56),(R u56 Z1216 56)⟩,Z2371,Z3645⟩,⟨⟨(R Z405 u104 104),Z6656,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R Z1523 u29 29),Z7699,(R Z1523 u29 29),(R Z1523 u29 29)⟩,(R Z2644 u116 116),(R Z4328 u86 86)⟩,⟨⟨(R Z644 u29 29),Z6847,(R Z644 u29 29),(R Z644 u29 29)⟩,(R u52 Z1821 52),Z3105,(R Z4857 u8 8)⟩,⟨⟨Z781,Z7070,Z781,Z781⟩,(R u108 Z2154 108),Z3303,Z5872⟩⟩,⟨⟨⟨(R Z164 u8 8),Z6451,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u82 (R u74 Z1350 74) 82),Z7448,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,Z2429,Z3724⟩,⟨⟨(R u74 Z501 74),(R Z6723 u104 104),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1621,(R Z7742 u104 104),Z1621,Z1621⟩,(R u37 Z2712 37),Z4580⟩,⟨⟨Z687,Z6889,Z687,Z687⟩,(R (R u37 Z1888 37) u38 38),Z3194,(R Z4906 u86 86)⟩,⟨⟨Z822,Z7118,Z822,Z822⟩,(R u108 Z2203 108),Z3341,Z5988⟩⟩,⟨⟨⟨Z264,(R Z6503 u104 104),Z264,Z264⟩,⟨(R u27 Z1395 27),Z7634,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2455,Z3854⟩,⟨⟨(R u91 Z555 91),Z6764,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7790,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u56 (R u52 Z2865 52) 56),Z4708⟩,⟨⟨Z713,Z6944,Z713,Z713⟩,(R u37 Z1960 37),Z3258,Z5176⟩,⟨⟨(R u91 (R u87 Z979 87) 91),Z7161,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,(R u108 Z2267 108),Z3390,(R Z6069 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6161,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 (R u85 Z1178 85) 87),Z7356,(R u87 (R u85 Z1178 85) 87),(R u87 (R u85 Z1178 85) 87)⟩,(R u101 Z2317 101),Z3599⟩,⟨⟨Z382,Z6593,Z382,Z382⟩,⟨Z1500,Z7673,Z1500,Z1500⟩,(R u118 Z2584 118),Z4152⟩,⟨⟨(R u74 Z605 74),(R Z6821 u104 104),(R u74 Z605 74),(R u74 Z605 74)⟩,Z1788,(R u121 Z2976 121),(R Z4796 u8 8)⟩,⟨⟨Z759,(R Z7010 u104 104),Z759,Z759⟩,(R u121 Z2102 121),(R u56 Z3279 56),(R Z5508 u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6308,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1235 87),(R Z7426 u104 104),(R u87 Z1235 87),(R u87 Z1235 87)⟩,Z2378,Z3666⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z6684,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u93 Z1530 93),(R Z7707 u104 104),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u52 Z2649 52),Z4464⟩,⟨⟨(R u93 Z656 93),Z6855,(R u93 Z656 93),(R u93 Z656 93)⟩,(R u52 Z1828 52),(R u121 Z3132 121),(R Z4863 u8 8)⟩,⟨⟨(R Z799 u8 8),Z7076,(R Z799 u8 8),(R Z799 u8 8)⟩,(R u108 (R u74 Z2158 74) 108),Z3313,Z5918⟩⟩,⟨⟨⟨Z174,Z6460,Z174,Z174⟩,⟨(R u27 Z1365 27),Z7459,(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2433,Z3749⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z6730,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1644,Z7757,Z1644,Z1644⟩,(R (R u118 (R (R Z2801 u86 86) u117 117) 118) u120 120),Z4616⟩,⟨⟨Z700,Z6895,Z700,Z700⟩,(R u101 Z1894 101),(R u118 Z3199 118),Z5065⟩,⟨⟨Z826,(R Z7129 u104 104),Z826,Z826⟩,(R u108 Z2251 108),Z3353,(R Z5999 u104 104)⟩⟩,⟨⟨⟨(R Z272 u38 38),Z6513,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u27 Z1402 27),Z7641,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u108 Z2467 108),Z3873⟩,⟨⟨Z565,(R Z6771 u104 104),Z565,Z565⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7807 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u56 Z2869 56),(R (R Z4753 u8 8) u86 86)⟩,⟨⟨Z721,Z6973,Z721,Z721⟩,(R u37 Z1970 37),(R Z3263 u95 95),Z5191⟩,⟨⟨(R u52 Z999 52),Z7295,(R u52 Z999 52),(R u52 Z999 52)⟩,(R u108 Z2271 108),Z3439,Z6084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6245,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 (R u85 Z1186 85) 87),Z7368,(R u87 (R u85 Z1186 85) 87),(R u87 (R u85 Z1186 85) 87)⟩,Z2329,Z3620⟩,⟨⟨Z390,(R Z6608 u104 104),Z390,Z390⟩,⟨Z1514,Z7681,Z1514,Z1514⟩,Z2594,Z4228⟩,⟨⟨(R u108 Z609 108),(R Z6831 u104 104),(R u108 Z609 108),(R u108 Z609 108)⟩,Z1799,(R u121 Z2982 121),(R (R Z4802 u8 8) u86 86)⟩,⟨⟨Z768,Z7022,Z768,Z768⟩,Z2117,Z3283,Z5736⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6325,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z7433,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2382,Z3691⟩,⟨⟨(R u65 Z447 65),Z6712,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1538,Z7722,Z1538,Z1538⟩,(R u56 (R u52 Z2654 52) 56),Z4528⟩,⟨⟨Z673,(R Z6862 u104 104),Z673,Z673⟩,(R u52 Z1837 52),(R u121 (R u93 Z3144 93) 121),(R Z4881 u8 8)⟩,⟨⟨Z807,Z7107,Z807,Z807⟩,(R u74 Z2162 74),Z3317,Z5956⟩⟩,⟨⟨⟨(R Z189 u66 66),Z6472,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u27 Z1377 27),(R Z7466 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2438,Z3756⟩,⟨⟨(R u27 Z522 27),Z6737,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1649,Z7768,Z1649,Z1649⟩,Z2806,Z4664⟩,⟨⟨(R u74 Z704 74),(R Z6924 u104 104),(R u74 Z704 74),(R u74 Z704 74)⟩,(R u101 Z1936 101),Z3203,Z5083⟩,⟨⟨(R (R u82 (R (R Z930 u66 66) u81 81) 82) u86 86),(R Z7137 u104 104),(R (R u82 (R (R Z930 u66 66) u81 81) 82) u86 86),(R (R u82 (R (R Z930 u66 66) u81 81) 82) u86 86)⟩,(R u108 Z2255 108),Z3375,Z6021⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),(R Z6540 u104 104),(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,⟨(R u91 Z1424 91),Z7646,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u108 Z2474 108),Z3881⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z6778,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R Z1733 u38 38),Z7835,(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u56 Z2879 56),(R Z4761 u8 8)⟩,⟨⟨Z728,Z6980,Z728,Z728⟩,(R u37 Z1974 37),Z3267,Z5376⟩,⟨⟨(R u82 Z1018 82),Z7332,(R u82 Z1018 82),(R u82 Z1018 82)⟩,(R u108 Z2275 108),Z3463,Z6105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z6264 u104 104),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u87 Z1199 87) u95 95),(R Z7376 u104 104),(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,(R Z2351 u38 38),Z3637⟩,⟨⟨(R Z401 u104 104),(R Z6623 u104 104),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1519,Z7692,Z1519,Z1519⟩,Z2636,Z4292⟩,⟨⟨(R Z639 u29 29),Z6839,(R Z639 u29 29),(R Z639 u29 29)⟩,Z1814,(R u121 (R u91 Z3040 91) 121),(R Z4828 u8 8)⟩,⟨⟨(R Z775 u95 95),Z7030,(R Z775 u95 95),(R Z775 u95 95)⟩,(R u108 Z2144 108),Z3294,Z5752⟩⟩,⟨⟨⟨Z141,Z6341,Z141,Z141⟩,⟨(R (R Z1332 u10 10) u18 18),Z7442,(R (R Z1332 u10 10) u18 18),(R (R Z1332 u10 10) u18 18)⟩,Z2401,Z3713⟩,⟨⟨(R u74 Z491 74),Z6719,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u27 Z1559 27),(R Z7733 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u56 (R u52 Z2660 52) 56),Z4548⟩,⟨⟨Z680,Z6876,Z680,Z680⟩,(R u108 Z1859 108),(R Z3180 u54 54),(R Z4895 u8 8)⟩,⟨⟨Z818,Z7112,Z818,Z818⟩,(R Z2195 u44 44),Z3327,Z5968⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z6492,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1390 91),Z7481,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2445,Z3833⟩,⟨⟨(R u91 Z544 91),Z6742,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1654 u95 95),(R Z7775 u104 104),(R Z1654 u95 95),(R Z1654 u95 95)⟩,(R u87 Z2850 87),Z4684⟩,⟨⟨(R u74 Z709 74),Z6936,(R u74 Z709 74),(R u74 Z709 74)⟩,(R u101 Z1940 101),Z3239,Z5155⟩,⟨⟨(R (R u82 (R Z935 u66 66) 82) u86 86),(R Z7147 u104 104),(R (R u82 (R Z935 u66 66) 82) u86 86),(R (R u82 (R Z935 u66 66) 82) u86 86)⟩,(R u108 Z2263 108),Z3382,Z6044⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u23 23),Z6564,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u91 Z1428 91),Z7654,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u57 Z2490 57),(R Z4012 u8 8)⟩,⟨⟨(R u74 Z593 74),(R Z6785 u104 104),(R u74 Z593 74),(R u74 Z593 74)⟩,(R Z1760 u66 66),(R u121 Z2939 121),(R Z4771 u8 8)⟩,⟨⟨Z733,Z6991,Z733,Z733⟩,(R u101 Z1998 101),Z3271,Z5409⟩,⟨⟨(R u82 Z1029 82),Z7337,(R u82 Z1029 82),(R u82 Z1029 82)⟩,(R u37 Z2290 37),Z3475,Z6124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6145,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1119 u21 21) u54 54),Z7351,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,(R u101 Z2311 101),Z3572⟩,⟨⟨(R Z348 u69 69),Z6580,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u93 Z1483 93),(R Z7662 u104 104),(R u93 Z1483 93),(R u93 Z1483 93)⟩,(R u118 Z2573 118),(R Z4048 u8 8)⟩,⟨⟨(R u74 Z602 74),Z6818,(R u74 Z602 74),(R u74 Z602 74)⟩,Z1773,(R u57 Z2956 57),(R Z4782 u8 8)⟩,⟨⟨Z754,(R Z7001 u104 104),Z754,Z754⟩,(R u57 Z2067 57),Z3276,(R Z5463 u86 86)⟩⟩,⟨⟨⟨Z113,Z6289,Z113,Z113⟩,⟨(R (R Z1222 u8 8) u23 23),Z7423,(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,Z2374,Z3651⟩,⟨⟨Z406,Z6665,Z406,Z406⟩,⟨(R Z1525 u29 29),Z7700,(R Z1525 u29 29),(R Z1525 u29 29)⟩,(R Z2645 u116 116),(R Z4332 u86 86)⟩,⟨⟨(R u93 Z647 93),(R Z6848 u104 104),(R u93 Z647 93),(R u93 Z647 93)⟩,Z1822,(R u57 Z3106 57),(R Z4858 u8 8)⟩,⟨⟨Z783,Z7071,Z783,Z783⟩,(R u108 Z2155 108),Z3306,Z5874⟩⟩,⟨⟨⟨(R Z166 u8 8),Z6452,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u82 Z1351 82),Z7451,(R u82 Z1351 82),(R u82 Z1351 82)⟩,Z2430,Z3742⟩,⟨⟨(R u74 Z504 74),Z6725,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1622,(R Z7743 u104 104),Z1622,Z1622⟩,(R u37 Z2714 37),Z4584⟩,⟨⟨Z691,Z6891,Z691,Z691⟩,(R u101 Z1889 101),(R u118 Z3195 118),(R Z4959 u86 86)⟩,⟨⟨Z823,(R Z7120 u104 104),Z823,Z823⟩,(R u108 Z2205 108),Z3343,Z5992⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z6504 u104 104),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u27 Z1396 27),(R Z7635 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u108 Z2462 108),Z3861⟩,⟨⟨(R u91 Z557 91),Z6768,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7796,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u56 (R u52 Z2866 52) 56),Z4724⟩,⟨⟨(R u74 Z714 74),Z6945,(R u74 Z714 74),(R u74 Z714 74)⟩,(R u37 Z1961 37),(R Z3259 u95 95),Z5177⟩,⟨⟨(R u91 (R u87 Z980 87) 91),Z7162,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,(R u108 Z2268 108),Z3432,(R Z6071 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6165,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1180 87),Z7360,(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u101 Z2320 101),Z3602⟩,⟨⟨Z384,Z6596,Z384,Z384⟩,⟨Z1511,Z7676,Z1511,Z1511⟩,(R u118 (R u82 Z2585 82) 118),Z4172⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z6823,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,Z1796,(R u121 Z2977 121),(R Z4797 u8 8)⟩,⟨⟨Z761,(R Z7011 u104 104),Z761,Z761⟩,(R u121 Z2106 121),Z3280,Z5606⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6313,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1244,Z7428,Z1244,Z1244⟩,Z2379,Z3670⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z6685,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u93 Z1532 93),(R Z7710 u104 104),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u52 Z2651 52),Z4516⟩,⟨⟨(R u93 Z660 93),(R Z6857 u104 104),(R u93 Z660 93),(R u93 Z660 93)⟩,(R u52 Z1830 52),(R u121 Z3137 121),(R Z4865 u8 8)⟩,⟨⟨(R Z801 u8 8),Z7077,(R Z801 u8 8),(R Z801 u8 8)⟩,(R u108 (R u74 Z2159 74) 108),(R Z3314 u120 120),(R Z5922 u104 104)⟩⟩,⟨⟨⟨Z185,(R Z6461 u104 104),Z185,Z185⟩,⟨(R u27 Z1367 27),Z7460,(R u27 Z1367 27),(R u27 Z1367 27)⟩,Z2434,Z3750⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z6732,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1646,Z7758,Z1646,Z1646⟩,(R (R u118 (R (R Z2802 u86 86) u117 117) 118) u120 120),Z4624⟩,⟨⟨Z701,Z6899,Z701,Z701⟩,(R u101 Z1895 101),Z3200,Z5066⟩,⟨⟨Z828,Z7131,Z828,Z828⟩,(R u108 Z2252 108),Z3359,(R Z6000 u104 104)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u86 86),Z6525,(R (R (R Z294 u66 66) u69 69) u86 86),(R (R (R Z294 u66 66) u69 69) u86 86)⟩,⟨(R u91 Z1421 91),Z7642,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u108 Z2468 108),Z3875⟩,⟨⟨Z570,Z6773,Z570,Z570⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7810 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u56 (R u52 Z2876 52) 56),(R Z4755 u8 8)⟩,⟨⟨Z724,(R Z6974 u104 104),Z724,Z724⟩,(R u37 Z1971 37),Z3264,Z5192⟩,⟨⟨(R u52 Z1008 52),(R Z7299 u104 104),(R u52 Z1008 52),(R u52 Z1008 52)⟩,(R u108 Z2272 108),Z3441,Z6093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6249,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 (R u85 Z1187 85) 87),(R Z7371 u104 104),(R u87 (R u85 Z1187 85) 87),(R u87 (R u85 Z1187 85) 87)⟩,Z2341,Z3632⟩,⟨⟨Z391,(R Z6609 u104 104),Z391,Z391⟩,⟨Z1515,Z7687,Z1515,Z1515⟩,(R u52 Z2597 52),Z4252⟩,⟨⟨(R u108 Z610 108),Z6833,(R u108 Z610 108),(R u108 Z610 108)⟩,Z1811,(R u57 (R u27 Z3015 27) 57),(R (R Z4803 u8 8) u86 86)⟩,⟨⟨(R Z771 u95 95),Z7025,(R Z771 u95 95),(R Z771 u95 95)⟩,Z2122,(R u56 Z3284 56),Z5737⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6328,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z7434,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2388,Z3692⟩,⟨⟨(R u65 Z450 65),Z6713,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1539,Z7725,Z1539,Z1539⟩,(R u52 Z2656 52),Z4532⟩,⟨⟨Z674,Z6869,Z674,Z674⟩,(R u108 Z1846 108),(R u121 (R u93 Z3150 93) 121),(R Z4883 u8 8)⟩,⟨⟨Z811,Z7108,Z811,Z811⟩,Z2170,Z3319,Z5957⟩⟩,⟨⟨⟨(R Z190 u66 66),Z6473,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u91 Z1380 91),(R Z7467 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2439,Z3757⟩,⟨⟨(R u27 Z531 27),Z6738,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1651,(R Z7770 u104 104),Z1651,Z1651⟩,(R u56 Z2808 56),Z4668⟩,⟨⟨Z706,Z6927,Z706,Z706⟩,(R u118 (R u101 Z1937 101) 118),(R u118 Z3204 118),Z5085⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u86 86),Z7143,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u86 86),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u86 86)⟩,(R u108 Z2257 108),Z3376,Z6023⟩⟩,⟨⟨⟨Z300,Z6548,Z300,Z300⟩,⟨(R u91 Z1425 91),Z7650,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2477,(R Z3988 u8 8)⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z6781,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R Z1734 u38 38),Z7836,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u57 Z2918 57),(R Z4766 u8 8)⟩,⟨⟨Z729,Z6981,Z729,Z729⟩,(R u101 Z1995 101),Z3268,Z5377⟩,⟨⟨Z1021,Z7333,Z1021,Z1021⟩,Z2276,Z3469,Z6109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z6269,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1201,Z7383,Z1201,Z1201⟩,(R Z2353 u38 38),Z3641⟩,⟨⟨(R Z402 u104 104),(R Z6624 u104 104),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1520,Z7695,Z1520,Z1520⟩,Z2639,Z4296⟩,⟨⟨Z640,(R Z6840 u104 104),Z640,Z640⟩,Z1817,(R u121 (R u91 Z3041 91) 121),(R Z4849 u8 8)⟩,⟨⟨(R Z776 u95 95),Z7036,(R Z776 u95 95),(R Z776 u95 95)⟩,(R u108 Z2145 108),Z3296,Z5776⟩⟩,⟨⟨⟨Z161,Z6344,Z161,Z161⟩,⟨(R u82 Z1344 82),Z7443,(R u82 Z1344 82),(R u82 Z1344 82)⟩,Z2403,Z3716⟩,⟨⟨(R u74 Z492 74),Z6720,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1606,Z7735,Z1606,Z1606⟩,(R u56 (R u52 Z2664 52) 56),Z4552⟩,⟨⟨Z681,Z6877,Z681,Z681⟩,(R (R Z1867 u104 104) u116 116),(R u118 Z3186 118),(R Z4901 u8 8)⟩,⟨⟨Z819,Z7113,Z819,Z819⟩,(R u108 Z2197 108),Z3337,Z5969⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z6497,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1391 91),Z7482,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2449,Z3835⟩,⟨⟨(R u91 Z546 91),Z6743,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1655 u95 95),Z7785,(R Z1655 u95 95),(R Z1655 u95 95)⟩,(R u87 Z2852 87),Z4688⟩,⟨⟨(R u74 Z710 74),(R Z6938 u104 104),(R u74 Z710 74),(R u74 Z710 74)⟩,(R u118 (R u101 Z1941 101) 118),Z3240,Z5165⟩,⟨⟨(R u91 (R u87 Z967 87) 91),(R Z7150 u104 104),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,(R u108 Z2264 108),Z3384,Z6056⟩⟩,⟨⟨⟨(R (R Z324 u8 8) u23 23),Z6568,(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨(R u91 Z1429 91),Z7655,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u57 Z2493 57),(R Z4024 u8 8)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z6787,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,(R Z1761 u66 66),(R u121 (R Z2945 u89 89) 121),(R Z4774 u8 8)⟩,⟨⟨Z739,(R Z6993 u104 104),Z739,Z739⟩,(R u101 Z1999 101),(R u56 Z3272 56),(R Z5432 u86 86)⟩,⟨⟨Z1032,Z7341,Z1032,Z1032⟩,(R u37 Z2291 37),Z3530,Z6125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6149,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u87 (R u85 Z1175 85) 87),Z7352,(R u87 (R u85 Z1175 85) 87),(R u87 (R u85 Z1175 85) 87)⟩,(R u101 Z2313 101),Z3578⟩,⟨⟨Z380,Z6581,Z380,Z380⟩,⟨(R u93 (R u85 Z1493 85) 93),(R Z7665 u104 104),(R u93 (R u85 Z1493 85) 93),(R u93 (R u85 Z1493 85) 93)⟩,(R u118 (R u82 Z2574 82) 118),Z4080⟩,⟨⟨(R u74 Z603 74),Z6819,(R u74 Z603 74),(R u74 Z603 74)⟩,Z1786,(R u121 Z2973 121),(R Z4789 u8 8)⟩,⟨⟨Z755,Z7007,Z755,Z755⟩,(R u121 Z2093 121),Z3277,(R Z5506 u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6301,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1232 87),Z7424,(R u87 Z1232 87),(R u87 Z1232 87)⟩,Z2376,Z3661⟩,⟨⟨(R u1 Z417 1),Z6672,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u93 Z1527 93),Z7704,(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2646,Z4428⟩,⟨⟨(R u93 Z650 93),Z6850,(R u93 Z650 93),(R u93 Z650 93)⟩,(R u52 Z1824 52),(R u57 Z3110 57),(R Z4861 u8 8)⟩,⟨⟨Z784,Z7072,Z784,Z784⟩,(R u108 (R u74 Z2156 74) 108),(R Z3311 u120 120),Z5882⟩⟩,⟨⟨⟨(R Z167 u8 8),Z6456,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u82 (R u74 Z1353 74) 82),Z7452,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,Z2431,Z3743⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z6726,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1626,(R Z7746 u104 104),Z1626,Z1626⟩,(R u118 Z2796 118),Z4588⟩,⟨⟨(R u74 Z698 74),Z6892,(R u74 Z698 74),(R u74 Z698 74)⟩,(R u101 Z1890 101),Z3196,(R Z4964 u86 86)⟩,⟨⟨Z824,Z7126,Z824,Z824⟩,Z2222,Z3351,Z5993⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z6509,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u27 Z1397 27),Z7637,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2464,Z3866⟩,⟨⟨(R u91 Z558 91),Z6769,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z7803 u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u56 Z2867 56),Z4728⟩,⟨⟨(R u74 Z715 74),Z6971,(R u74 Z715 74),(R u74 Z715 74)⟩,(R u37 Z1962 37),(R Z3260 u95 95),Z5184⟩,⟨⟨(R u91 Z982 91),Z7165,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u108 Z2269 108),Z3433,(R Z6072 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6168,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1181 87),Z7361,(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u101 Z2322 101),Z3603⟩,⟨⟨Z385,Z6600,Z385,Z385⟩,⟨Z1512,Z7677,Z1512,Z1512⟩,(R u118 (R u82 Z2586 82) 118),Z4188⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z6827,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,Z1797,(R u121 Z2978 121),(R Z4798 u8 8)⟩,⟨⟨Z763,(R Z7014 u104 104),Z763,Z763⟩,(R u121 Z2109 121),(R u56 Z3281 56),Z5715⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6317 u104 104),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1253 u86 86) u120 120),Z7429,(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,Z2380,Z3689⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z6688,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u93 Z1533 93),(R Z7711 u104 104),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u56 (R u52 Z2652 52) 56),Z4520⟩,⟨⟨(R Z666 u69 69),(R Z6858 u104 104),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1831,(R u121 (R u93 Z3138 93) 121),(R Z4866 u8 8)⟩,⟨⟨(R Z803 u8 8),Z7080,(R Z803 u8 8),(R Z803 u8 8)⟩,Z2160,(R Z3315 u120 120),Z5930⟩⟩,⟨⟨⟨Z186,(R Z6464 u104 104),Z186,Z186⟩,⟨(R u27 Z1368 27),(R Z7462 u104 104),(R u27 Z1368 27),(R u27 Z1368 27)⟩,Z2435,Z3752⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z6733,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1647,Z7761,Z1647,Z1647⟩,(R (R u118 (R (R Z2803 u86 86) u117 117) 118) u120 120),Z4644⟩,⟨⟨(R u74 Z702 74),Z6900,(R u74 Z702 74),(R u74 Z702 74)⟩,(R u101 Z1898 101),(R u118 Z3201 118),Z5072⟩,⟨⟨Z829,Z7135,Z829,Z829⟩,(R u108 Z2253 108),Z3372,Z6005⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z6532,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u91 Z1422 91),Z7643,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2471,Z3876⟩,⟨⟨Z582,Z6774,Z582,Z582⟩,⟨Z1712,(R Z7811 u104 104),Z1712,Z1712⟩,(R u56 (R u52 Z2877 52) 56),(R Z4757 u8 8)⟩,⟨⟨Z726,Z6976,Z726,Z726⟩,(R u37 Z1972 37),Z3265,(R Z5215 u86 86)⟩,⟨⟨(R u52 Z1009 52),Z7305,(R u52 Z1009 52),(R u52 Z1009 52)⟩,(R u108 Z2273 108),Z3443,Z6096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6257,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 (R u85 Z1190 85) 87),(R Z7372 u104 104),(R u87 (R u85 Z1190 85) 87),(R u87 (R u85 Z1190 85) 87)⟩,Z2342,Z3633⟩,⟨⟨Z393,(R Z6612 u104 104),Z393,Z393⟩,⟨Z1516,Z7688,Z1516,Z1516⟩,(R u52 Z2600 52),Z4272⟩,⟨⟨(R u108 Z611 108),Z6837,(R u108 Z611 108),(R u108 Z611 108)⟩,Z1812,(R u121 (R u91 Z3029 91) 121),(R (R Z4806 u8 8) u86 86)⟩,⟨⟨(R Z773 u95 95),Z7026,(R Z773 u95 95),(R Z773 u95 95)⟩,Z2134,Z3291,Z5750⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6329,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1307,Z7435,Z1307,Z1307⟩,Z2389,Z3696⟩,⟨⟨(R u74 Z486 74),Z6715,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1542,Z7726,Z1542,Z1542⟩,(R u56 (R u52 Z2658 52) 56),Z4536⟩,⟨⟨Z675,Z6872,Z675,Z675⟩,Z1848,Z3158,(R Z4886 u8 8)⟩,⟨⟨Z813,Z7109,Z813,Z813⟩,(R Z2193 u44 44),Z3321,Z5960⟩⟩,⟨⟨⟨(R Z191 u66 66),Z6485,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u91 Z1381 91),Z7477,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2443,Z3763⟩,⟨⟨(R u27 Z532 27),Z6739,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨Z1652,(R Z7771 u104 104),Z1652,Z1652⟩,(R u56 Z2811 56),Z4672⟩,⟨⟨Z707,Z6931,Z707,Z707⟩,(R u101 Z1938 101),Z3207,(R Z5092 u86 86)⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z7144,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,(R u108 Z2260 108),Z3378,Z6028⟩⟩,⟨⟨⟨(R (R Z321 u8 8) u23 23),Z6552,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u91 Z1426 91),Z7651,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u108 Z2480 108),(R (R Z3992 u8 8) u86 86)⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z6782,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R Z1735 u38 38),Z7848,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u57 Z2929 57),(R Z4767 u8 8)⟩,⟨⟨Z731,Z6983,Z731,Z731⟩,(R u101 Z1996 101),(R u56 Z3269 56),Z5379⟩,⟨⟨(R u82 Z1026 82),Z7334,(R u82 Z1026 82),(R u82 Z1026 82)⟩,(R u37 Z2278 37),Z3470,Z6112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z6273,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1212,Z7386,Z1212,Z1212⟩,(R Z2355 u38 38),Z3642⟩,⟨⟨(R Z403 u104 104),(R Z6628 u104 104),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R Z1521 u29 29),Z7696,(R Z1521 u29 29),(R Z1521 u29 29)⟩,(R Z2641 u116 116),Z4304⟩,⟨⟨(R Z642 u29 29),Z6842,(R Z642 u29 29),(R Z642 u29 29)⟩,Z1818,(R u108 Z3097 108),(R Z4852 u8 8)⟩,⟨⟨Z777,Z7058,Z777,Z777⟩,(R u108 (R u74 Z2147 74) 108),Z3297,Z5780⟩⟩,⟨⟨⟨(R Z162 u8 8),Z6348,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u74 Z1345 74),(R Z7445 u104 104),(R u74 Z1345 74),(R u74 Z1345 74)⟩,Z2404,Z3718⟩,⟨⟨(R u74 Z495 74),Z6721,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1614,Z7739,Z1614,Z1614⟩,(R u56 (R u52 Z2665 52) 56),Z4564⟩,⟨⟨Z685,Z6883,Z685,Z685⟩,(R u37 Z1878 37),(R u118 Z3192 118),(R Z4902 u8 8)⟩,⟨⟨Z820,Z7116,Z820,Z820⟩,(R u108 Z2198 108),Z3339,Z5981⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z6500,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1392 91),Z7488,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2450,Z3837⟩,⟨⟨(R u91 Z550 91),Z6746,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1656 u95 95),Z7786,(R Z1656 u95 95),(R Z1656 u95 95)⟩,(R (R Z2853 u117 117) u120 120),Z4700⟩,⟨⟨Z711,Z6940,Z711,Z711⟩,Z1958,Z3245,Z5171⟩,⟨⟨(R u91 Z970 91),(R Z7151 u104 104),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u108 Z2265 108),Z3385,Z6060⟩⟩,⟨⟨⟨(R u87 Z332 87),(R Z6569 u104 104),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u91 Z1430 91),Z7658,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u121 Z2516 121),(R Z4028 u8 8)⟩,⟨⟨Z596,Z6788,Z596,Z596⟩,(R Z1762 u66 66),(R u57 Z2952 57),(R Z4775 u8 8)⟩,⟨⟨Z750,Z6995,Z750,Z750⟩,(R u101 Z2000 101),(R u56 Z3273 56),(R Z5441 u86 86)⟩,⟨⟨(R Z1040 u116 116),Z7342,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u101 Z2304 101),Z3550,Z6133⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25534 ok25534)
