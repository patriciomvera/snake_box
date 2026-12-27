import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1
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
private def s23416 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 756690506821730332) (lf 90119) (lf 90119)) (node (lf 101166412513416) (lf 720654007852449804) (lf 101166412513416) (lf 101166412513416)) (lf 14430134471) (lf 3359007)) (node (node (lf 147336437276682) (lf 135800021008396) (lf 147336437276682) (lf 147336437276682)) (node (lf 8120639513) (lf 999877188910350350) (lf 8120639513) (lf 8120639513)) (lf 105785658223678075989245982) (lf 3391829)) (node (node (lf 1319065) (lf 936847139521822752) (lf 1319065) (lf 1319065)) (node (lf 1614019) (lf 7674737335355692335136) (lf 1614019) (lf 1614019)) (lf 1876173) (lf 125357412974692)) (node (node (lf 7010483411371519295630) (lf 999907975236206643) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1810637) (lf 1144052860663316666) (lf 1008916280780783688))) (node (node (node (lf 1597603) (lf 1026906484464451612) (lf 1597603) (lf 1597603)) (node (lf 1369129474381430824) (lf 87963346403340) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 1008923978503880856) (lf 3244337)) (node (node (lf 114909770817679) (lf 114354578415628) (lf 114909770817679) (lf 114909770817679)) (node (lf 16845856923) (lf 7674737325460087685134) (lf 16845856923) (lf 16845856923)) (lf 123710025212113) (lf 3318163)) (node (node (lf 837756402579759250) (lf 120952453488676) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 98531217785703672605851654) (lf 107756703416368) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7583965233) (lf 107212585238552)) (node (node (lf 53330676293657) (lf 882780298318807048) (lf 53330676293657) (lf 53330676293657)) (lf 13893165199) (lf 17114587327) (lf 1144037463741677664))) (node (node (node (lf 13355786375) (lf 135804584968243) (lf 13355786375) (lf 13355786375)) (node (lf 11363716797751741530148) (lf 114354578391052) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 14967070931) (lf 3277117)) (node (node (lf 14295670937) (lf 936847138313863182) (lf 14295670937) (lf 14295670937)) (node (lf 1564735) (lf 84666422263834) (lf 1564735) (lf 1564735)) (lf 15101206689) (lf 3506547)) (node (node (lf 10478164998020239958042) (lf 114357195898928) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 13490512069) (lf 936856480001851452) (lf 13490512069) (lf 13490512069)) (lf 8121131093) (lf 107212987891742)) (node (node (lf 123708011454609) (lf 7305604282303086018568) (lf 123708011454609) (lf 123708011454609)) (lf 1008921229187940496) (lf 3547567) (lf 1144000076923781148))) (node (node (node (lf 110512261111943) (lf 882803942382665736) (lf 110512261111943) (lf 110512261111943)) (node (lf 1466535) (lf 999913472794427404) (lf 1466535) (lf 1466535)) (lf 139103053766813) (lf 3227975)) (node (node (lf 14429642887) (lf 1112503467505221658) (lf 14429642887) (lf 14429642887)) (node (lf 12819226783) (lf 87964151742496) (lf 12819226783) (lf 12819226783)) (lf 13208400238163494748198) (lf 3359103)) (node (node (lf 86441664369572064459407374) (lf 120958292295740) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 745551) (lf 8191291226307494019142) (lf 745551) (lf 745551)) (lf 974935) (lf 107214464286772)) (node (node (lf 3154436103) (lf 999873890375565320) (lf 3154436103) (lf 3154436103)) (lf 14832804037) (lf 3162383) (lf 117657408766038)))) (node (node (node (node (lf 286739) (lf 7895990175650529263644) (lf 286739) (lf 286739)) (node (lf 12550791331) (lf 882783596853706764) (lf 12550791331) (lf 12550791331)) (lf 118211661586583) (lf 3211553)) (node (node (lf 9961593105864873598986) (lf 135800423710732) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12953526441) (lf 936826793187737614) (lf 12953526441) (lf 12953526441)) (lf 9371954918371161194654) (lf 3473751)) (node (node (lf 10805780617) (lf 999887084515123232) (lf 10805780617) (lf 10805780617)) (node (lf 55531042054213) (lf 8191291205416773091360) (lf 55531042054213) (lf 55531042054213)) (lf 8523751531) (lf 138551552508028)) (node (node (lf 8191210140627843072142) (lf 1112510068198965328) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 663631) (lf 1711436586065756220) (lf 1135017070347386952))) (node (node (node (lf 1613957) (lf 1144000075715706908) (lf 1613957) (lf 1613957)) (node (lf 1369155863667154984) (lf 891800691847462924) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 123159531028632) (lf 3473717)) (node (node (lf 114358941237384) (lf 120958292295692) (lf 114358941237384) (lf 114358941237384)) (node (lf 33539064504349) (lf 8191291195521168441358) (lf 33539064504349) (lf 33539064504349)) (lf 1843423) (lf 3514795)) (node (node (lf 981886983952621714) (lf 7986446384) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8486430125394151096454) (lf 122052099407920) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 811059) (lf 878304192388087836)) (node (node (lf 88521357631633) (lf 999873890375270408) (lf 88521357631633) (lf 88521357631633)) (lf 62128917192777) (lf 17114603713) (lf 1144040762276560998))) (node (node (node (lf 13355901063) (lf 639585917299965960) (lf 13355901063) (lf 13355901063)) (node (lf 466967) (lf 108856349261836) (lf 466967) (lf 466967)) (lf 16846119067) (lf 3408193)) (node (node (lf 954862087519273106) (lf 999877188910473230) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 8523358271) (lf 990876586591256602) (lf 8523358271) (lf 8523358271)) (lf 15504023779) (lf 3408249)) (node (node (lf 14832378013) (lf 120954265763888) (lf 14832378013) (lf 14832378013)) (node (lf 1646791) (lf 990900775847247932) (lf 1646791) (lf 1646791)) (lf 8389566517) (lf 878300895061114926)) (node (node (lf 8265006124671624741008) (lf 7231844327605877866504) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 102157552558725185994768402) (lf 3490055) (lf 92368641327144))) (node (node (node (lf 110512261177481) (lf 1112497968739041288) (lf 110512261177481) (lf 110512261177481)) (node (lf 2023615) (lf 7674539167076483022862) (lf 2023615) (lf 2023615)) (lf 9298167940976811278492) (lf 3424585)) (node (node (lf 1261025489527685128) (lf 98417028399136) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 35738222010417) (lf 891800691847594016) (lf 35738222010417) (lf 35738222010417)) (lf 1108012517094375590) (lf 85771571191836)) (node (node (lf 122606352326811) (lf 135804584968252) (lf 122606352326811) (lf 122606352326811)) (lf 1695949) (lf 206716307161204) (lf 1008913531397734458)) (node (node (lf 11745419399) (lf 990866690986704904) (lf 11745419399) (lf 11745419399)) (lf 1745093) (lf 3293455) (lf 139647641436272)))) (node (node (node (node (lf 1204357) (lf 9371729701549977747484) (lf 1204357) (lf 1204357)) (node (lf 3288719375) (lf 999877188910170124) (lf 3288719375) (lf 3288719375)) (lf 14430150809) (lf 3195173)) (node (node (lf 113811198713999) (lf 7986348044) (lf 113811198713999) (lf 113811198713999)) (node (lf 1531963) (lf 891790796243042318) (lf 1531963) (lf 1531963)) (lf 1843297) (lf 3195229)) (node (node (lf 32437673631771) (lf 4026949668) (lf 32437673631771) (lf 32437673631771)) (node (lf 8412670172896167502018) (lf 891820483057057828) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 8523751471) (lf 878300893584719896)) (node (node (lf 35736342749213) (lf 999920069864292403) (lf 35736342749213) (lf 35736342749213)) (lf 5302181903) (lf 2072821) (lf 1135023667417153620))) (node (node (node (lf 4764803079) (lf 837765196256067630) (lf 4764803079) (lf 4764803079)) (node (lf 417827) (lf 4026826764) (lf 417827) (lf 417827)) (lf 8255152219) (lf 3408183)) (node (node (lf 1204243) (lf 1112477078420455438) (lf 1204243) (lf 1204243)) (node (lf 68723839311925) (lf 720660606801412122) (lf 68723839311925) (lf 68723839311925)) (lf 1843421) (lf 3539303)) (node (node (lf 51129505521691) (lf 107760126033968) (lf 51129505521691) (lf 51129505521691)) (node (lf 44535120453701) (lf 999906875724562480) (lf 44535120453701) (lf 44535120453701)) (lf 2056419) (lf 1035935127148740636)) (node (node (lf 106113677910161) (lf 7305550239107557474312) (lf 106113677910161) (lf 106113677910161)) (lf 1513271053890756680) (lf 139654889996480) (lf 1008889889079164952))) (node (node (node (lf 1188972293469052934) (lf 720650710592782344) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 516119) (lf 891820483057057804) (lf 516119) (lf 516119)) (lf 68725987057749) (lf 3178821)) (node (node (lf 1237015) (lf 1112477079225761818) (lf 1237015) (lf 1237015)) (node (lf 8523341871) (lf 990876586591354906) (lf 8523341871) (lf 8523341871)) (lf 64328208785445) (lf 3506553)) (node (node (lf 18144022454287) (lf 135804584968240) (lf 18144022454287) (lf 18144022454287)) (node (lf 14027399365) (lf 999920069864292412) (lf 14027399365) (lf 14027399365)) (lf 16980549845) (lf 963877534318641198)) (node (node (lf 55528894308389) (lf 8191075019440519381000) (lf 55528894308389) (lf 55528894308389)) (lf 51132995625029) (lf 3293449) (lf 1008905282241953844))) (node (node (node (lf 7379454317793297612932) (lf 1112503466297262088) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3825639465) (lf 7305631307199385174030) (lf 3825639465) (lf 3825639465)) (lf 53332690034775) (lf 3195211)) (node (node (lf 1261038684137005064) (lf 87964957171744) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 11806208975238511067168) (lf 891800691847692320) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 15436906696) (lf 107214061830190)) (node (node (lf 122606352326799) (lf 1112503470323793988) (lf 122606352326799) (lf 122606352326799)) (lf 1794255) (lf 8523849851) (lf 900827140743299136)) (node (node (lf 26940786663461) (lf 8117450172732132589576) (lf 26940786663461) (lf 26940786663461)) (lf 1761367) (lf 3424537) (lf 83570937692184)))) (node (node (node (node (lf 1335431) (lf 7822284264148849655836) (lf 1335431) (lf 1335431)) (node (lf 35737416622121) (lf 891797393312530444) (lf 35737416622121) (lf 35737416622121)) (lf 15101239449) (lf 3457321)) (node (node (lf 927837191354318991) (lf 135802839924748) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 94905178124558541550665754) (lf 7305793436785970806798) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 53332555735073) (lf 3342685)) (node (node (lf 85232590957988797898440714) (lf 114354578415652) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1630279) (lf 936857579513495588) (lf 1630279) (lf 1630279)) (lf 8523669551) (lf 963877532842246168)) (node (node (lf 53330676293663) (lf 720650709317550088) (lf 53330676293663) (lf 53330676293663)) (lf 14027448519) (lf 8523833439) (lf 117660831383638))) (node (node (node (lf 79187223900077411688054791) (lf 1008916275210747976) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1466531) (lf 120952453365772) (lf 1466531) (lf 1466531)) (lf 14967087323) (lf 3440955)) (node (node (lf 1728659) (lf 78069352521742) (lf 1728659) (lf 1728659)) (node (lf 95509714830349899919687708) (lf 8117288053041151606810) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 15101304993) (lf 3359091)) (node (node (lf 33537319477261) (lf 108859637678128) (lf 33537319477261) (lf 33537319477261)) (node (lf 1477220814650114056) (lf 990906273405468720) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 9224480056518695862450) (lf 878307491057238046)) (node (node (lf 123705863938193) (lf 5903651732698609958920) (lf 123705863938193) (lf 123705863938193)) (lf 8265082710607389065360) (lf 3162371) (lf 810733704497758236))) (node (node (node (lf 1188989886728962057) (lf 74770213634056) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1515687) (lf 936857579513495564) (lf 1515687) (lf 1515687)) (lf 12839366271999406669852) (lf 3293509)) (node (node (lf 10671562903) (lf 84666422288410) (lf 10671562903) (lf 10671562903)) (node (lf 12953575583) (lf 7674737332057157451802) (lf 12953575583) (lf 12953575583)) (lf 2007269) (lf 3375485)) (node (node (lf 52231030448159) (lf 114361222430780) (lf 52231030448159) (lf 52231030448159)) (node (lf 1712329) (lf 8117504248913009967172) (lf 1712329) (lf 1712329)) (lf 16443416757) (lf 900827139937992756)) (node (node (lf 1315106070263562277) (lf 882780298319101960) (lf 1315106070263562277) (lf 1315106070263562277)) (lf 14832804051) (lf 3244301) (lf 1008911879311720512))) (node (node (node (lf 122891) (lf 999897532694511624) (lf 122891) (lf 122891)) (node (lf 4362543129) (lf 882783596853886990) (lf 4362543129) (lf 4362543129)) (lf 69825364418591) (lf 3244369)) (node (node (lf 10805780631) (lf 891800691847618592) (lf 10805780631) (lf 10805780631)) (node (lf 565315) (lf 7305793446681575456800) (lf 565315) (lf 565315)) (lf 15302459560) (lf 109964250185800)) (node (node (lf 122606218076303) (lf 936857586157355078) (lf 122606218076303) (lf 122606218076303)) (lf 14832771277) (lf 16980599003) (lf 107215269593152)) (node (node (lf 10920724715757726105608) (lf 8191246156226359771144) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 12618104422856248672278) (lf 3195163) (lf 711654510547943452))))) (node (node (node (node (node (lf 155655) (lf 9371702679952213475356) (lf 155655) (lf 155655)) (node (lf 1433763) (lf 78067741605900) (lf 1433763) (lf 1433763)) (lf 14967038151) (lf 3408159)) (node (node (lf 1171471) (lf 87964353036300) (lf 1171471) (lf 1171471)) (node (lf 12953526453) (lf 78069352497166) (lf 12953526453) (lf 12953526453)) (lf 140202699612375) (lf 3490133)) (node (node (lf 12416393353) (lf 1112503467907874848) (lf 12416393353) (lf 12416393353)) (node (lf 1630403) (lf 8117459193125526880288) (lf 1630403) (lf 1630403)) (lf 2072781) (lf 126456924602470)) (node (node (lf 8191075032088930599054) (lf 999907976914124870) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1695823) (lf 2072701) (lf 1035937878545055816))) (node (node (node (lf 873787397950718084) (lf 9371972895929856196636) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11216124835161333678120) (lf 87964151709708) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 123159665344664) (lf 3260721)) (node (node (lf 114909770817673) (lf 114361222430732) (lf 114909770817673) (lf 114909770817673)) (node (lf 1126004372998078618) (lf 8117459183229922230286) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15101321437) (lf 3342687)) (node (node (lf 981871590655615122) (lf 122052099334180) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 98531217821735768159698950) (lf 108856349261872) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 958515) (lf 1135014318682636312)) (node (node (lf 10625756950164884652056) (lf 891787497707765768) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 14966972559) (lf 1148555360443547838) (lf 126456924340326))) (node (node (node (lf 10134610055) (lf 74770213339144) (lf 10134610055) (lf 10134610055)) (node (lf 16443187381) (lf 120952453464076) (lf 16443187381) (lf 16443187381)) (lf 16846151899) (lf 3309885)) (node (node (lf 14295670941) (lf 936826795805245454) (lf 14295670941) (lf 14295670941)) (node (lf 4362592315) (lf 882790193923751962) (lf 4362592315) (lf 4362592315)) (lf 6913040483) (lf 3539315)) (node (node (lf 10805813403) (lf 135803645329456) (lf 10805813403) (lf 10805813403)) (node (lf 14027399367) (lf 990899676335603772) (lf 14027399367) (lf 14027399367)) (lf 8121131061) (lf 1135014319085289502)) (node (node (lf 8264866511433774596240) (lf 7674539163777948139528) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1728595) (lf 3358983) (lf 1008893187614048286))) (node (node (node (lf 92918464454789) (lf 1112496869227397128) (lf 92918464454789) (lf 92918464454789)) (node (lf 1466519) (lf 999920069864292364) (lf 1466519) (lf 1466519)) (lf 9298167940976811344076) (lf 3260743)) (node (node (lf 7895918115861830975622) (lf 990876586591281178) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 17114325167) (lf 936836688792289312) (lf 17114325167) (lf 17114325167)) (lf 15504007367) (lf 3383707)) (node (node (lf 88521357615255) (lf 122052099407923) (lf 88521357615255) (lf 88521357615255)) (node (lf 876623) (lf 8191345269503022563398) (lf 876623) (lf 876623)) (lf 2089207) (lf 1135014320561684532)) (node (node (lf 11745435815) (lf 882780298319200264) (lf 11745435815) (lf 11745435815)) (lf 16443482325) (lf 3211535) (lf 123154966904928)))) (node (node (node (node (lf 548883) (lf 8412499009715336232988) (lf 548883) (lf 548883)) (node (lf 12483674274) (lf 891790796242665484) (lf 12483674274) (lf 12483674274)) (lf 9076798001593970114710) (lf 3277089)) (node (node (lf 81605370723245044522893318) (lf 12012781580) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12953526425) (lf 990869989521489934) (lf 12953526425) (lf 12953526425)) (lf 9371954918371161129118) (lf 3490135)) (node (node (lf 12416458905) (lf 999897534305124384) (lf 12416458905) (lf 12416458905)) (node (lf 1459212463588810818) (lf 114354578391076) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 7584178223) (lf 139651064135806)) (node (node (lf 8191210140077751713934) (lf 999913472794427443) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 5436465167) (lf 2072827) (lf 1144024269602144328))) (node (node (node (lf 1105927) (lf 1144000075715772444) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 936836688792256524) (lf 1466419) (lf 1466419)) (lf 1794139) (lf 3506485)) (node (node (lf 114359947894926) (lf 693632411363393550) (lf 114359947894926) (lf 114359947894926)) (node (lf 68723570860085) (lf 8191345238716696985614) (lf 68723570860085) (lf 68723570860085)) (lf 15101321377) (lf 3457381)) (node (node (lf 1286173) (lf 16576380976) (lf 1286173) (lf 1286173)) (node (lf 8486466154191170060422) (lf 891820483057057840) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 111830139851395718072385586) (lf 878307490923020316)) (node (node (lf 106113677910173) (lf 5903597689503081414664) (lf 106113677910173) (lf 106113677910173)) (lf 1513262256791076936) (lf 16980385985) (lf 13087211632))) (node (node (node (lf 13356032135) (lf 693629112828510216) (lf 13356032135) (lf 13356032135)) (node (lf 516147) (lf 114354578489356) (lf 516147) (lf 516147)) (lf 1810525) (lf 3440961)) (node (node (lf 954862087250788484) (lf 720660606197432346) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 4228341791) (lf 999883785980215322) (lf 4228341791) (lf 4228341791)) (lf 1035953273856082082) (lf 3424633)) (node (node (lf 120957017759898) (lf 122052099334192) (lf 120957017759898) (lf 120957017759898)) (node (lf 13490512009) (lf 999907975236206652) (lf 13490512009) (lf 13490512009)) (lf 7852564565) (lf 878304193596047406)) (node (node (lf 8265006124671490523280) (lf 7305631303900850290696) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 14430150867) (lf 3178761) (lf 864786795630952494))) (node (node (node (lf 6198790635083801870468) (lf 936823494652878856) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1368215) (lf 720654008926339086) (lf 1368215) (lf 1368215)) (lf 9298154428528259072156) (lf 3457353)) (node (node (lf 1261038684137005078) (lf 87964353167392) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 35738221944865) (lf 936836688792387616) (lf 35738221944865) (lf 35738221944865)) (lf 15504023753) (lf 107212853870620)) (node (node (lf 88521357582479) (lf 891820490371940420) (lf 88521357582479) (lf 88521357582479)) (lf 1679555) (lf 1693419988264583224) (lf 1035935129162006586)) (node (node (lf 15503581351) (lf 999873890375663624) (lf 15503581351) (lf 15503581351)) (lf 2007253) (lf 3326223) (lf 6641530511643681980440)))) (node (node (node (node (lf 1335429) (lf 837755300114546716) (lf 1335429) (lf 1335429)) (node (lf 11745419407) (lf 720660604922314764) (lf 11745419407) (lf 11745419407)) (lf 15101255881) (lf 3227941)) (node (node (lf 783713206245908614) (lf 16576282636) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 34638710399003) (lf 936826793187835918) (lf 34638710399003) (lf 34638710399003)) (lf 53332690051153) (lf 3244381)) (node (node (lf 85231410240267290920763402) (lf 107764152565796) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7822338331541218279556) (lf 936856480001851428) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7583948847) (lf 878307490654584856)) (node (node (lf 53328528793629) (lf 1112511168515915868) (lf 53328528793629) (lf 53328528793629)) (lf 778319) (lf 2072797) (lf 1008923977362178134))) (node (node (node (lf 1543626759) (lf 1144009971320422446) (lf 1543626759) (lf 1543626759)) (node (lf 417811) (lf 107756703219724) (lf 417811) (lf 417811)) (lf 6241869851) (lf 3522871)) (node (node (lf 1812127763) (lf 78068748419086) (lf 1812127763) (lf 1812127763)) (node (lf 68723839311901) (lf 7231844337501482516506) (lf 68723839311901) (lf 68723839311901)) (lf 15101304993) (lf 3285391)) (node (node (lf 33537051025421) (lf 135802839924784) (lf 33537051025421) (lf 33537051025421)) (node (lf 40136939708425) (lf 936857579513495600) (lf 40136939708425) (lf 40136939708425)) (lf 2056403) (lf 107212853608476)) (node (node (lf 88521223381137) (lf 7674485120582419595272) (lf 88521223381137) (lf 88521223381137)) (lf 114912858284177) (lf 139654889996480) (lf 83572548304920))) (node (node (node (lf 1188989885655097350) (lf 806232303356608520) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 93696104730989123072213014) (lf 936856480001851404) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 53332555767837) (lf 3195205)) (node (node (lf 2080579607) (lf 84665818185754) (lf 2080579607) (lf 2080579607)) (node (lf 8523341855) (lf 999883785980313626) (lf 8523341855) (lf 8523341855)) (lf 1603345245797105700) (lf 3539321)) (node (node (lf 52229017165851) (lf 107764152565820) (lf 52229017165851) (lf 52229017165851)) (node (lf 1646789) (lf 7674737355146901635140) (lf 1646789) (lf 1646789)) (lf 16980549813) (lf 1135014320159031342)) (node (node (lf 1315079681179164706) (lf 882780298319003656) (lf 1315079681179164706) (lf 1315079681179164706)) (lf 64327672045637) (lf 3326217) (lf 98965711093812))) (node (node (node (lf 7379454317793767399558) (lf 990866690986631176) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3825639449) (lf 7674566188674247294990) (lf 3825639449) (lf 3825639449)) (lf 69825498701911) (lf 3342667)) (node (node (lf 10805780631) (lf 98417028595744) (lf 10805780631) (lf 10805780631)) (node (lf 12953575585) (lf 936836688792485920) (lf 12953575585) (lf 12953575585)) (lf 15436906664) (lf 107214464483380)) (node (node (lf 122608365609119) (lf 1112510067393658948) (lf 122608365609119) (lf 122608365609119)) (lf 1794243) (lf 8389615675) (lf 1008913531800387648)) (node (node (lf 31339370061861) (lf 8191237149027105013768) (lf 31339370061861) (lf 31339370061861)) (lf 52232641470535) (lf 3490073) (lf 6420178592157042720796)))) (node (node (node (node (lf 1597575) (lf 864776898415689756) (lf 1597575) (lf 1597575)) (node (lf 62125695688745) (lf 936833390257324044) (lf 62125695688745) (lf 62125695688745)) (lf 14295834777) (lf 3506473)) (node (node (lf 927837191354310790) (lf 108856349188108) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11585104751532957909018) (lf 7674728318260832927758) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1585320401457250336) (lf 3162463)) (node (node (lf 85232590957989897410068490) (lf 114361222430756) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 56630687899719) (lf 999907975236206628) (lf 56630687899719) (lf 56630687899719)) (lf 13503584177088205996110) (lf 1008913529116033048)) (node (node (lf 35736342732825) (lf 74769206706184) (lf 35736342732825) (lf 35736342732825)) (lf 14966989007) (lf 14093884496544902398014) (lf 1135024766928781398))) (node (node (node (lf 9597689991) (lf 135800423866400) (lf 9597689991) (lf 9597689991)) (node (lf 1466515) (lf 4026925068) (lf 1466515) (lf 1466515)) (lf 14832853203) (lf 3522875)) (node (node (lf 14161240211) (lf 891811142040076302) (lf 14161240211) (lf 14161240211)) (node (lf 11658900736126696767516) (lf 8191075029336124031002) (lf 11658900736126696767516) (lf 11658900736126696767516)) (lf 1843409) (lf 3391859)) (node (node (lf 51129505521677) (lf 135802974158896) (lf 51129505521677) (lf 51129505521677)) (node (lf 1477224663142154248) (lf 999913472794427440) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 2007157) (lf 900827138461597726)) (node (node (lf 123708011454621) (lf 693629112627183624) (lf 123708011454621) (lf 123708011454621)) (lf 941365585509941392) (lf 3195139) (lf 837755302262030364))) (node (node (node (lf 92918464454791) (lf 98415417884680) (lf 92918464454791) (lf 92918464454791)) (node (lf 1515671) (lf 990900775847247884) (lf 1515671) (lf 1515671)) (lf 12839492374438441861148) (lf 3342661)) (node (node (lf 14429659287) (lf 891797393312735258) (lf 14429659287) (lf 14429659287)) (node (lf 17114341567) (lf 8117504225823265783834) (lf 17114341567) (lf 17114341567)) (lf 1876165) (lf 3391869)) (node (node (lf 52228882915351) (lf 114357195898940) (lf 52228882915351) (lf 52228882915351)) (node (lf 14027399305) (lf 8191291225207982391364) (lf 14027399305) (lf 14027399305)) (lf 991351) (lf 1008913530995081268)) (node (node (lf 3154452519) (lf 891787497708060680) (lf 3154452519) (lf 3154452519)) (lf 14295916741) (lf 3260685) (lf 105562780860480))) (node (node (node (lf 221195) (lf 999873892053663752) (lf 221195) (lf 221195)) (node (lf 8120705081) (lf 891790796242845710) (lf 8120705081) (lf 8120705081)) (lf 105785658228184424664186958) (lf 3293521)) (node (node (lf 10268893321) (lf 891811143248035872) (lf 10268893321) (lf 10268893321)) (node (lf 581699) (lf 7674728328156437577760) (lf 581699) (lf 581699)) (lf 876643) (lf 116561319952468)) (node (node (lf 122608365592731) (lf 936857582130823238) (lf 122608365592731) (lf 122608365592731)) (lf 1712333) (lf 16980598971) (lf 1135014321366990912)) (node (node (lf 10920724719606218145800) (lf 8117504215927661133832) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 12618104419007622332438) (lf 3244315) (lf 9297870667660967264284))))) (node (node (node (node (node (lf 286727) (lf 7379481341585722294300) (lf 286727) (lf 286727)) (node (lf 1532079) (lf 78068546912268) (lf 1532079) (lf 1532079)) (lf 14967038103) (lf 3440927)) (node (node (lf 9961593097067773902854) (lf 98417028366348) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12416622761) (lf 882783596853985294) (lf 12416622761) (lf 12416622761)) (lf 9371954918371161194702) (lf 3359063)) (node (node (lf 1253513) (lf 990879885126164512) (lf 1253513) (lf 1253513)) (node (lf 1728707) (lf 8191246169420499304480) (lf 1728707) (lf 1728707)) (lf 16913301708) (lf 13087408240)) (node (node (lf 8191210140627843104918) (lf 990906273405468723) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5436465223) (lf 68727731888189) (lf 109964249923656))) (node (node (node (lf 1122437) (lf 85769960947740) (lf 1122437) (lf 1122437)) (node (lf 1369155862660497448) (lf 87964957016076) (lf 1369155862660497448) (lf 1369155862660497448)) (lf 117661972889752) (lf 3309873)) (node (node (lf 87970662170760) (lf 114357195898892) (lf 87970662170760) (lf 87970662170760)) (node (lf 35738222026805) (lf 8191246159524894654478) (lf 35738222026805) (lf 35738222026805)) (lf 123710025212065) (lf 3440993)) (node (node (lf 981886983952629915) (lf 4026949680) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8486466157489772093634) (lf 114354578489392) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1007699) (lf 878288799225069596)) (node (node (lf 10625756967207516225564) (lf 936823494652559368) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 999913480378695822) (lf 17114833121) (lf 126456924405862))) (node (node (node (lf 11208351879) (lf 98415417589768) (lf 11208351879) (lf 11208351879)) (node (lf 134152768102578) (lf 122052099309580) (lf 134152768102578) (lf 134152768102578)) (lf 14967070875) (lf 3350935)) (node (node (lf 810733705035399300) (lf 1112503466699915278) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 4362592303) (lf 891797393312710682) (lf 4362592303) (lf 4362592303)) (lf 7181475939) (lf 3252619)) (node (node (lf 121506840682651) (lf 120952453488688) (lf 121506840682651) (lf 121506840682651)) (node (lf 14027399367) (lf 999906875724562492) (lf 14027399367) (lf 14027399367)) (lf 8389566565) (lf 1144021518340046878)) (node (node (lf 8265006124671624773784) (lf 8117261021547782684680) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 5839167571) (lf 3383707) (lf 783718703803252776))) (node (node (node (lf 110510650499205) (lf 891787497708085256) (lf 110510650499205) (lf 110510650499205)) (node (lf 1564839) (lf 5903651735997144842254) (lf 1564839) (lf 1564839)) (lf 8265136760400524181660) (lf 3293511)) (node (node (lf 1253401) (lf 999883785980239898) (lf 1253401) (lf 1253401)) (node (lf 17114325151) (lf 87964957147168) (lf 17114325151) (lf 17114325151)) (lf 15504007335) (lf 3506559)) (node (node (lf 88521357615247) (lf 122057803939900) (lf 88521357615247) (lf 88521357615247)) (node (lf 876635) (lf 8191345275000580702288) (lf 876635) (lf 876635)) (lf 2023655) (lf 878307492936286266)) (node (node (lf 15503532199) (lf 891787497708158984) (lf 15503532199) (lf 15503532199)) (lf 1810645) (lf 3244303) (lf 123154966970464)))) (node (node (node (node (lf 9518817198302440800262) (lf 783712105122873372) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1433647) (lf 936826793187459084) (lf 1433647) (lf 1433647)) (lf 15101255893) (lf 3326241)) (node (node (lf 96216999387271) (lf 3422945292) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416524441) (lf 999877188910448654) (lf 12416524441) (lf 12416524441)) (lf 9371954918370892693662) (lf 3539287)) (node (node (lf 12416393353) (lf 1112511164489383968) (lf 12416393353) (lf 12416393353)) (node (lf 1459221259681833026) (lf 114354578489380) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 8523751527) (lf 878287699444989976)) (node (node (lf 1318945) (lf 999913478498795600) (lf 1318945) (lf 1318945)) (lf 6375989319) (lf 16980599005) (lf 1035944475614822484))) (node (node (node (lf 1006706695) (lf 9372080982320913285148) (lf 1006706695) (lf 1006706695)) (node (lf 434227) (lf 990879885126008844) (lf 434227) (lf 434227)) (lf 6376104027) (lf 3522869)) (node (node (lf 936836693155233928) (lf 720654009127665678) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 68723570860061) (lf 720660605190799386) (lf 68723570860061) (lf 68723570860061)) (lf 15101321377) (lf 3506533)) (node (node (lf 18143888236557) (lf 107756703342640) (lf 18143888236557) (lf 18143888236557)) (node (lf 8486466157489704943750) (lf 936856480001851440) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2056437) (lf 900827138327379996)) (node (node (lf 88521357598865) (lf 639585917098639368) (lf 88521357598865) (lf 88521357598865)) (lf 1513271052884099144) (lf 17047716064) (lf 138551552344176))) (node (node (node (lf 1122313) (lf 806229004821676040) (lf 1122313) (lf 1122313)) (node (lf 417831) (lf 120952453562380) (lf 417831) (lf 417831)) (lf 53332555817045) (lf 3522881)) (node (node (lf 954862087519223940) (lf 806232304564568090) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 8523341883) (lf 891797393312808986) (lf 8523341883) (lf 8523341883)) (lf 1876069) (lf 3449251)) (node (node (lf 1302559) (lf 122057803939888) (lf 1302559) (lf 1302559)) (node (lf 13490512009) (lf 990906273405468732) (lf 13490512009) (lf 13490512009)) (lf 7852564533) (lf 878307492130979886)) (node (node (lf 1335331) (lf 7674566185375712411656) (lf 1335331) (lf 1335331)) (lf 8043744303020015894674) (lf 3211529) (lf 95667176210478))) (node (node (node (lf 7379382255801213173892) (lf 936847137911209992) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 9076653869361316282518) (lf 720654009731645454) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 9298167940976408625308) (lf 3490121)) (node (node (lf 1261038683667218440) (lf 98417028497440) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 11806208975238779568176) (lf 990879885126139936) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 15503794345) (lf 107212988088350)) (node (node (lf 122606352326807) (lf 1112497972765573188) (lf 122606352326807) (lf 122606352326807)) (lf 1794253) (lf 206716307161144) (lf 107214866874426)) (node (node (lf 15503515783) (lf 7305793433487435923464) (lf 15503515783) (lf 15503515783)) (lf 14832804037) (lf 3375385) (lf 7084252369413516525592)))) (node (node (node (node (lf 1597573) (lf 9371783744745506291740) (lf 1597573) (lf 1597573)) (node (lf 12819226767) (lf 84665616777228) (lf 12819226767) (lf 12819226767)) (lf 15101255833) (lf 3309861)) (node (node (lf 927828394321764486) (lf 12012978188) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 67624059232283) (lf 990869989521588238) (lf 67624059232283) (lf 67624059232283)) (lf 53332690051105) (lf 3277149)) (node (node (lf 85232590831888008332066826) (lf 135802839924772) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8412634141899923931268) (lf 990899676335603748) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7181492271) (lf 900827138058944536)) (node (node (lf 35736342749209) (lf 639585914816921608) (lf 35736342749209) (lf 35736342749209)) (lf 6375989263) (lf 16980549853) (lf 1035945575126450262))) (node (node (node (lf 2617368583) (lf 900818889037381684) (lf 2617368583) (lf 2617368583)) (node (lf 1482931) (lf 108856349065228) (lf 1482931) (lf 1482931)) (lf 8255168603) (lf 3359035)) (node (node (lf 1237139) (lf 78068748517390) (lf 1237139) (lf 1237139)) (node (lf 68723570810909) (lf 7305631313796454940698) (lf 68723570810909) (lf 68723570810909)) (lf 15101305041) (lf 3309935)) (node (node (lf 51129237069837) (lf 108856349188144) (lf 51129237069837) (lf 51129237069837)) (node (lf 44535120453641) (lf 990900775847247920) (lf 44535120453641) (lf 44535120453641)) (lf 2056371) (lf 1135014318951071772)) (node (node (lf 106113677893785) (lf 8117206978352254140424) (lf 106113677893785) (lf 106113677893785)) (lf 123709085524113) (lf 17047486656) (lf 711654512695427100))) (node (node (node (lf 1188989886728839174) (lf 74770213535752) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 1515699) (lf 990899676335603724) (lf 1515699) (lf 1515699)) (lf 68725987057693) (lf 3227973)) (node (node (lf 5838675991) (lf 84665818284058) (lf 5838675991) (lf 5838675991)) (node (lf 12953575611) (lf 7305793443383040573466) (lf 12953575611) (lf 12953575611)) (lf 1876195) (lf 3187075)) (node (node (lf 52229017165847) (lf 108856349261875) (lf 52229017165847) (lf 52229017165847)) (node (lf 13490495625) (lf 8117459212916736180292) (lf 13490495625) (lf 13490495625)) (lf 16443547861) (lf 878304193998700596)) (node (node (lf 1315106069458231330) (lf 936823494652755976) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 1531287651155091538) (lf 3178765) (lf 864793392700719162))) (node (node (node (lf 7379454317793767399556) (lf 990890333439754248) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8120639541) (lf 8117288046444081840142) (lf 8120639541) (lf 8120639541)) (lf 53332690001951) (lf 3178833)) (node (node (lf 10268893321) (lf 882803943993278496) (lf 10268893321) (lf 10268893321)) (node (lf 12953526433) (lf 990879885126238240) (lf 12953526433) (lf 12953526433)) (lf 126459139653800) (lf 107214867136570)) (node (node (lf 87421577519247) (lf 1112511166905303108) (lf 87421577519247) (lf 87421577519247)) (lf 119860593524930) (lf 8523833403) (lf 1035935129564659776)) (node (node (lf 26940786647049) (lf 7674737322161552801800) (lf 26940786647049) (lf 26940786647049)) (lf 52232641372183) (lf 3522841) (lf 6862900449926877265948)))) (node (node (node (node (lf 1335443) (lf 900805694897848348) (lf 1335443) (lf 1335443)) (node (lf 62126769446959) (lf 990876586591076364) (lf 62126769446959) (lf 62126769446959)) (lf 15101141145) (lf 3178801)) (node (node (lf 88520417992841) (lf 108863664209932) (lf 88520417992841) (lf 88520417992841)) (node (lf 12819325083) (lf 8117450176030667472910) (lf 12819325083) (lf 12819325083)) (lf 1585320401323032608) (lf 3211615)) (node (node (lf 102815008792731) (lf 114357195898916) (lf 102815008792731) (lf 102815008792731)) (node (lf 98531217821735768226848834) (lf 990906273405468708) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 13503584177088205799470) (lf 1035935126880305176)) (node (node (lf 53328528777241) (lf 74770012012552) (lf 53328528777241) (lf 53328528777241)) (lf 14027448463) (lf 17114816735) (lf 1144031966183538774))) (node (node (node (lf 10134560903) (lf 98417029079072) (lf 10134560903) (lf 10134560903)) (node (lf 1482805) (lf 107756703318028) (lf 1482805) (lf 1482805)) (lf 16846135515) (lf 3178813)) (node (node (lf 12147990681) (lf 891790799531458574) (lf 12147990681) (lf 12147990681)) (node (lf 11658900734477227950108) (lf 882790193923653658) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 15101206689) (lf 3424627)) (node (node (lf 51131384602653) (lf 114354578415664) (lf 51131384602653) (lf 51131384602653)) (node (lf 1477224663142137864) (lf 999920069864292400) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 8389599349) (lf 963877533244899358)) (node (node (lf 106113677861009) (lf 693629113432489992) (lf 106113677861009) (lf 106113677861009)) (lf 1008921229322190992) (lf 3227907) (lf 864776900026302492))) (node (node (node (lf 110510650499207) (lf 135798813229064) (lf 110510650499207) (lf 110510650499207)) (node (lf 2023609) (lf 999907975236206604) (lf 2023609) (lf 2023609)) (lf 12839492372788973043740) (lf 3162439)) (node (node (lf 14429642899) (lf 936833390257528858) (lf 14429642899) (lf 14429642899)) (node (lf 12819325087) (lf 8191291202118238208026) (lf 12819325087) (lf 12819325087)) (lf 1892455) (lf 3416479)) (node (node (lf 52228882915343) (lf 135803645329468) (lf 52228882915343) (lf 52228882915343)) (node (lf 14027399305) (lf 8191345268403510935620) (lf 14027399305) (lf 14027399305)) (lf 1040503) (lf 1035935128759353396)) (node (node (lf 6912548903) (lf 936823494652854280) (lf 6912548903) (lf 6912548903)) (lf 1745107) (lf 3293453) (lf 1135012668878323776))) (node (node (node (lf 147336437276682) (lf 98415820259340) (lf 147336437276682) (lf 147336437276682)) (node (lf 3825541145) (lf 936826793187639310) (lf 3825541145) (lf 3825541145)) (lf 105784551419033653416149022) (lf 3342673)) (node (node (lf 10805780617) (lf 1112497970349654048) (lf 10805780617) (lf 10805780617)) (node (lf 680003) (lf 8117450185926272122912) (lf 680003) (lf 680003)) (lf 1007723) (lf 117660831580246)) (node (node (lf 122606218043535) (lf 1112503470458011718) (lf 122606218043535) (lf 122606218043535)) (lf 14832738501) (lf 17114816731) (lf 954873085252239432)) (node (node (lf 11342766217) (lf 8191291192222633558024) (lf 11342766217) (lf 11342766217)) (lf 12618104422856248573974) (lf 3277083) (lf 9371657643955939688476))))) (node (node (node (node (node (lf 548871) (lf 7822203199355556839452) (lf 548871) (lf 548871)) (node (lf 1532067) (lf 78069352218636) (lf 1532067) (lf 1532067)) (lf 14430036119) (lf 3178785)) (node (node (lf 9961593105863866925062) (lf 87968916439052) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12416622745) (lf 891790796242944014) (lf 12416622745) (lf 12416622745)) (lf 8265145767599913156766) (lf 3408215)) (node (node (lf 1515673) (lf 990890335050367008) (lf 1515673) (lf 1515673)) (node (lf 1859779) (lf 8117504229121800667168) (lf 1859779) (lf 1859779)) (lf 7584178279) (lf 13087408248)) (node (node (lf 8191210140627843104910) (lf 990906279244038224) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 6376005711) (lf 1711436586065756252) (lf 109964249989192))) (node (node (node (lf 13221568645) (lf 1134992876326748188) (lf 13221568645) (lf 13221568645)) (node (lf 1369155863667154990) (lf 882793492458504204) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 123159665246360) (lf 3391797)) (node (node (lf 936836693155233928) (lf 135803645329420) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 68723839311931) (lf 8117504219226196017166) (lf 68723839311931) (lf 68723839311931)) (lf 15101321425) (lf 3490145)) (node (node (lf 981886983818403986) (lf 12012978224) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 7896134315035445444742) (lf 120952453562416) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1007667) (lf 878300893853155356)) (node (node (lf 10625756967207516209176) (lf 990866690986311688) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 1712209) (lf 17114833089) (lf 1135033563021803622))) (node (node (node (lf 13355835527) (lf 74774776741896) (lf 13355835527) (lf 13355835527)) (node (lf 466995) (lf 107756703416332) (lf 466995) (lf 466995)) (lf 14698569883) (lf 3375425)) (node (node (lf 954848893111255172) (lf 990869989521514510) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 4362592287) (lf 936833390257504282) (lf 4362592287) (lf 4362592287)) (lf 7181492323) (lf 3375481)) (node (node (lf 14832345243) (lf 120958292295728) (lf 14832345243) (lf 14832345243)) (node (lf 114912455614601) (lf 936857579513495612) (lf 114912455614601) (lf 114912455614601)) (lf 8389566549) (lf 900827139132686376)) (node (node (lf 8265006124671624773776) (lf 720650710391455752) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 6107619411) (lf 3424519) (lf 864783497096069160))) (node (node (node (lf 92919001391241) (lf 891811141637423112) (lf 92919001391241) (lf 92919001391241)) (node (lf 1564823) (lf 7231817309306648477710) (lf 1564823) (lf 1564823)) (lf 9298167940976811344028) (lf 3408201)) (node (node (lf 18143619768329) (lf 87964353069088) (lf 18143619768329) (lf 18143619768329)) (node (lf 1581121) (lf 882793492458635296) (lf 1581121) (lf 1581121)) (lf 15503777959) (lf 107212585435160)) (node (node (lf 105014166282395) (lf 122053777408060) (lf 105014166282395) (lf 105014166282395)) (lf 12175328519692063621130) (lf 2023639) (lf 900827140340645946)) (node (node (lf 15503515811) (lf 936823494652952584) (lf 15503515811) (lf 15503515811)) (lf 16443416773) (lf 3260687) (lf 9664659568)))) (node (node (node (node (lf 1106053) (lf 9297942725255005323292) (lf 1106053) (lf 1106053)) (node (lf 4228259887) (lf 990869989521211404) (lf 4228259887) (lf 4228259887)) (lf 14430150857) (lf 3178789)) (node (node (lf 96217938927759) (lf 12012879884) (lf 96217938927759) (lf 96217938927759)) (node (lf 864792845361676440) (lf 882783596854083598) (lf 864792845361676440) (lf 864792845361676440)) (lf 9371950412022486253726) (lf 3178845)) (node (node (lf 1269787) (lf 3422945316) (lf 1269787) (lf 1269787)) (node (lf 1459221260487139394) (lf 122052099407908) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 7584145455) (lf 878288798956634136)) (node (node (lf 18144022470681) (lf 1112511167710609488) (lf 18144022470681) (lf 18144022470681)) (lf 647239) (lf 16980599005) (lf 116561319690324))) (node (node (node (lf 1543577607) (lf 6862999535715749363752) (lf 1543577607) (lf 1543577607)) (node (lf 483379) (lf 3221520396) (lf 483379) (lf 483379)) (lf 6241869907) (lf 3359031)) (node (node (lf 114359947894920) (lf 806232303759261710) (lf 114359947894920) (lf 114359947894920)) (node (lf 35738221977629) (lf 720660605996105754) (lf 35738221977629) (lf 35738221977629)) (lf 15101305041) (lf 3539301)) (node (node (lf 33537319477275) (lf 107764152565808) (lf 33537319477275) (lf 33537319477275)) (node (lf 1646665) (lf 990899676335603760) (lf 1646665) (lf 1646665)) (lf 2023603) (lf 1008913529384468508)) (node (node (lf 106113677910169) (lf 7231763262812585050120) (lf 106113677910169) (lf 106113677910169)) (lf 1513271053890756686) (lf 17047716032) (lf 138551552344184))) (node (node (node (lf 40134926082057) (lf 1112473779482869768) (lf 40134926082057) (lf 40134926082057)) (node (lf 417815) (lf 122052099407884) (lf 417815) (lf 417815)) (lf 53332555816989) (lf 3547567)) (node (node (lf 954862087519273092) (lf 720660610760835098) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 4228243487) (lf 936833390257602586) (lf 4228243487) (lf 4228243487)) (lf 55531981545509) (lf 3473785)) (node (node (lf 18144022454295) (lf 122053777408048) (lf 18144022454295) (lf 18144022454295)) (node (lf 14027399365) (lf 999913472794427452) (lf 14027399365) (lf 14027399365)) (lf 7852433461) (lf 900827139535339566)) (node (node (lf 1859747) (lf 8117288043145546956808) (lf 1859747) (lf 1859747)) (lf 1744981) (lf 3227913) (lf 864790094165835828))) (node (node (node (lf 7379454313395251101828) (lf 936823497270362120) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4362543157) (lf 7231844330904412749838) (lf 4362543157) (lf 4362543157)) (lf 1826911) (lf 3162443)) (node (node (lf 10330428900450345598984) (lf 87968916570144) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11806208975238779568160) (lf 999887084515098656) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 15369576617) (lf 107213659177000)) (node (node (lf 105014166282383) (lf 936856486645727300) (lf 105014166282383) (lf 105014166282383)) (lf 1695939) (lf 2056315) (lf 1135014320964337722)) (node (node (lf 1384489) (lf 7674728314962298044424) (lf 1384489) (lf 1384489)) (lf 16443482325) (lf 3408153) (lf 7379400274593406222360)))) (node (node (node (node (lf 1204359) (lf 7379562406379015110684) (lf 1204359) (lf 1204359)) (node (lf 104465350049934) (lf 84666422083596) (lf 104465350049934) (lf 104465350049934)) (lf 15101239497) (lf 3424553)) (node (node (lf 927837190414786694) (lf 107764152565772) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11585104751533025091634) (lf 999877188910546958) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 53332689952801) (lf 3293533)) (node (node (lf 85232590957989897477251082) (lf 108856349188132) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8412670170696942895236) (lf 999906875724562468) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8523702319) (lf 954870333587488792)) (node (node (lf 53328528793625) (lf 693629111150673928) (lf 53328528793625) (lf 53328528793625)) (lf 647183) (lf 2089087) (lf 117660831318102))) (node (node (node (lf 4764852231) (lf 900825486107148352) (lf 4764852231) (lf 4764852231)) (node (lf 1532083) (lf 114354578292748) (lf 1532083) (lf 1532083)) (lf 6376087579) (lf 3391803)) (node (node (lf 1269907) (lf 98415820537870) (lf 1269907) (lf 1269907)) (node (lf 11658630518499585720348) (lf 7674566195271317061658) (lf 11658630518499585720348) (lf 11658630518499585720348)) (lf 123709890896033) (lf 3482023)) (node (node (lf 51131384569883) (lf 108863664209968) (lf 51131384569883) (lf 51131384569883)) (node (lf 44535120437257) (lf 999907975236206640) (lf 44535120437257) (lf 44535120437257)) (lf 1859763) (lf 1144021518205829148)) (node (node (lf 106113677893777) (lf 8190993954647226564616) (lf 106113677893777) (lf 106113677893777)) (lf 1008921229322191048) (lf 16913268928) (lf 783712106733486108))) (node (node (node (lf 9740205152083657170950) (lf 98415417786376) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1564857) (lf 999906875724562444) (lf 1564857) (lf 1564857)) (lf 12839492374438441861204) (lf 3260741)) (node (node (lf 5838725143) (lf 84670381686810) (lf 5838725143) (lf 5838725143)) (node (lf 12953575599) (lf 7674728324857902694426) (lf 12953575599) (lf 12953575599)) (lf 15369789637) (lf 3219847)) (node (node (lf 52229017165839) (lf 114354578489395) (lf 52229017165839) (lf 52229017165839)) (node (lf 13490495625) (lf 8191246189211708604484) (lf 13490495625) (lf 13490495625)) (lf 16443547829) (lf 878307492533633076)) (node (node (lf 1315106070263537698) (lf 74770817613832) (lf 1315106070263537698) (lf 1315106070263537698)) (lf 1531287650685304900) (lf 3195149) (lf 1008908580776837178))) (node (node (node (lf 106507) (lf 999873890375589896) (lf 106507) (lf 106507)) (node (lf 4362543145) (lf 8191075022739054264334) (lf 4362543145) (lf 4362543145)) (lf 69825498701855) (lf 3211601)) (node (node (lf 1253527) (lf 1112496870838009888) (lf 1253527) (lf 1253527)) (node (lf 106115624272032) (lf 999887084515196960) (lf 106115624272032) (lf 106115624272032)) (lf 15436677288) (lf 107215269789760)) (node (node (lf 105014032031887) (lf 936857579513495603) (lf 105014032031887) (lf 105014032031887)) (lf 14027432133) (lf 17114833147) (lf 107215269527616)) (node (node (lf 31338833158153) (lf 8117459179931387346952) (lf 31338833158153) (lf 31338833158153)) (lf 12618104422856248672326) (lf 3162395) (lf 7379409283991684235292)))) (node (node (node (node (lf 1597587) (lf 9371909845535072895004) (lf 1597587) (lf 1597587)) (node (lf 62126769446953) (lf 999883785980035084) (lf 62126769446953) (lf 62126769446953)) (lf 123159665344712) (lf 3211569)) (node (node (lf 114908697059465) (lf 108859637678092) (lf 114908697059465) (lf 114908697059465)) (node (lf 16845889723) (lf 8191237152325639897102) (lf 16845889723) (lf 16845889723)) (lf 15101321437) (lf 3277151)) (node (node (lf 120407194837147) (lf 135803645329444) (lf 120407194837147) (lf 120407194837147)) (node (lf 98530627489893313900199942) (lf 999913472794427428) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 13503584177087937364014) (lf 107212585173016)) (node (node (lf 53330676293661) (lf 74770817318920) (lf 53330676293661) (lf 53330676293661)) (lf 14966972615) (lf 17114816703) (lf 123158389456992))) (node (node (node (lf 11208302727) (lf 135802974158899) (lf 11208302727) (lf 11208302727)) (node (lf 11363716799950966136882) (lf 108856349163532) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 14832853147) (lf 3195197)) (node (node (lf 14295474329) (lf 936826793187762190) (lf 14295474329) (lf 14295474329)) (node (lf 11658900736126696718364) (lf 936833390257405978) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 1843361) (lf 3473779)) (node (node (lf 51131384569869) (lf 114361222430768) (lf 51131384569869) (lf 51131384569869)) (node (lf 13490512069) (lf 891820483057057852) (lf 13490512069) (lf 13490512069)) (lf 8121131109) (lf 1008913529518686238)) (node (node (lf 123708011454617) (lf 7231817306008113594376) (lf 123708011454617) (lf 123708011454617)) (lf 1008921229322158224) (lf 3514795) (lf 85771571560476))) (node (node (node (lf 92919001325703) (lf 74770817638408) (lf 92919001325703) (lf 92919001325703)) (node (lf 1564851) (lf 990906273405468684) (lf 1564851) (lf 1564851)) (lf 12839492374438441811996) (lf 3211591)) (node (node (lf 14429708439) (lf 936847139119169562) (lf 14429708439) (lf 14429708439)) (node (lf 17114325179) (lf 8191345245313766752282) (lf 17114325179) (lf 17114325179)) (lf 6913024071) (lf 3441021)) (node (node (lf 86441664369572614550765582) (lf 120952453562419) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1646729) (lf 8117504250012521594950) (lf 1646729) (lf 1646729)) (lf 974951) (lf 107214464221236)) (node (node (lf 3154436131) (lf 990866690986606600) (lf 3154436131) (lf 3154436131)) (lf 14832804051) (lf 3326221) (lf 109960827371592))) (node (node (node (lf 17985282058) (lf 98416625664012) (lf 17985282058) (lf 17985282058)) (node (lf 8120639529) (lf 990869989521391630) (lf 8120639529) (lf 8120639529)) (lf 105785658228184424664121374) (lf 3227987)) (node (node (lf 12416458905) (lf 936836688792412192) (lf 12416458905) (lf 12416458905)) (node (lf 811075) (lf 8191237162221244547104) (lf 811075) (lf 811075)) (lf 2072805) (lf 123158389719136)) (node (node (lf 122608365592719) (lf 990900775847247923) (lf 122608365592719) (lf 122608365592719)) (lf 1679557) (lf 17114816699) (lf 963880284506996808)) (node (node (lf 12416524425) (lf 8191345235418162102280) (lf 12416524425) (lf 12416524425)) (lf 14967038163) (lf 3490077) (lf 6420223628153316507676))))))
set_option maxRecDepth 524288 in
private def p23416 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfda1fcc56107f11aa62b08b708adb156c2b6456b8ab615aa1fdc56107f5166e2ae859a86470bec191411b80f6046a089c07b0225046603d8118822f01ec08b431d85f60c72190c2fb0641045603d8114811301e40444241845a0902045c0790115021603c8084863f0bec18f408180ee0202337c143185d193e1d18ab08c77193c31d45f58c9e17d2322c6cd0cdd171e36685c68bd719142f543678dae0d9a006c6d70019184636b86108b771aa42dd468b8d521a2a341c6a90d0519b6354866c8bff1aa42ff46ab8d6e1aaa335c6b70cd51a8636e86ba8d371b7436d46378dba18da01cc6e30071180637186008c871a8432143c98d8a0f222dec6c50b79198636286608b871b542e145b98daa16e233fc6d50d3514ae361852a8ce31b04295466f8d7a14aa2e4c6bf0a550f2633f83c886cf19c41b345c38cde0d9a01cc5c30071171e2e380388b77172401c400d8b7600322dec5bd001916e62dc800c96f30e4403c8b78978b009c18a432d86060cb2192c3030649168e2b185a2879b0c141e6431386020c4a5b4c56516d113a62b284e886570c0c195432786060c9a265c30709950c461808310862f0c0418b431586020c52205c56708151ace1808bc48d3f1acc34f443d887a30ea627c303067e2f12626cbeb159d312e150853898930e7c5d94c4786d20dc423246b58d421ad2622c30106a62f1201fc03d007d310e26681ef09ba13d261fc077187d00fe01f826c98830f3c5be407d866201f41d645d38c8a174a61fc07d00e92df61f880e5084101f633b85d700f901d619a83ac80e701cc00780748c630d64213425384a614ac5be863085170a0c14580c4987b05d41364c3b887614e25fcc38f17f130e61af806c986f07fc1364c1d986e04e460e4c37945604cc55b463384a6193c3194ba780a20cbc57ac0e5085117e636b85f895bf09b4022821301351a465d3869095a313e427b84c909d12ac6222817915bd285e5588a25142e04c45264ab1956204b409d8ad095632bd409a8ab0986b17342ebc6d70bad12d625a83b69867129c1db4b6d846e2db2618c1b10b691a5634a86b30cad2b7e09180170129287e56f8a63026e287a56fc133027e2b7a617c16517d530b62608c169857187c1134c29842a09b2035c02500d5309616c8c2503110a8e11b82dd054528766148139025e04f450e4c29985204fc09b8a12985328b40998ab88577160c15d4c27846e0a8a612c25b05ed308e17582269843129421c8bf0983f0f2c29c46bb8d7614aa60ec12f1435306e2fb863c86af0c041ab8bc4983311645f98676982f0d641df4c1386ee304a60ac26705ed304e1a783b68cd31b343344bd388722f4a306c6450c19304617581a4981f2f7c2db4c0d85060bda5fcc38917f1302e0a4846498130de425b83b8824b11140924c07839e082a392c72503621caa602c5510a71300e1ba8c01860e14e231fc6d70c7d2ffe14582f697fb08f40ec4bfb97be07225fcc39316c12fde1e7845c97eb032c1f2814a8c831acc32045df8c8a177a305c6b30c152fce36b869097e30f942324bef81322fb604d803b015d2fae05b8b9897d300ec04e809487630ec41148be78c4a19ea5f2c5670ac612122fec6b30bf92f8e1f480c697c304041f480b70052031a5efc2f305ea09b25eec23b0472008a5edc1f503a52f660808428853f0a7c2c046258d4218925ebc1ff020601c25e2c02906fa2f12246c38106e905be0b5816f04d912262468371091117862f086d50b952f56511813515d9062e12d825703152f4e25284688ce719cc1b34bd18ca619da5e7c07f07562f362ef86450cf92f2e03f85d900aa173e36285ce853304ec5644111845e044414c418184b6095c0c046e18dc61b825e4c43702ba04525e3cbbf00fd194e36b8652978b0f841894bc38bee17525e0c07d06162efe2ef86450cb52ef634d86d50ce92eee082806c8c6b1b8c31a4bb989aa14e25d4cba9047d2ede1ac83b6976b04240364bb38806121a5d8c3d90a712ebe08080c48c5b041406545c18b8218b211fc22d047d1a0636e8680975b28a4513833114552eae5d680ec8d9709fc2ad8baa8c331adc30c464b8c961b3436540ef81de2eb62df86d0975707ec2b586190d6e1b3a5d4c6270d91061e17281808307060c1338186974f1b5c304464d8b8219322f8c6cd0be11ae62f680ea8b8b171435c852a974b17bc313c6dd0c4d18be2e2862f04a5185e366861696f703ac1298b7b0bd92e8e2bb853890cf0d7c08480708be70cc443345bf8b7e17ca5d0c2370ac615fc29c4245846a09125cfc10500e12e762b98297845e0a5a342c6e30d092e6e25981010292072a5ccc43f02452e5e1298b7b0c8d2e560b48b93816e048a5c8c403064d1956362865487fb15841fe432986060ca25c7c07f171b089430fc5d70dae187a5b7c095012e01bc03680df05c20a345b74b8b8bb62e2635986948c2b1a8430a4b878422021a309c61300ff01dc03f4b8583ea2e0e1998b8180620152043c079010d2dfe1fc852b0d0e2df636e86ba8cbb1b5432e4b7b8dc618ba5bcc037010d2dde2ea8b758daa17822fbc6d50bed2dce2fc86d70bc5184e0ea85d907831b1430943bf877e0da41e046a78d521a9a5b8c3c507f12dbe2b281e504d92db616f857f05452dae2b18b6983d613a25b3c40b01b610a22b4c55b0ad1) (q (ReplayFast.packedGroup 6 0x33e605b8ce899ef03d41364cf5809609b2679c397010933c61ca8157010933be05b802519d30f946744ced804a33a608280c699bb0ffc1e64cc5806e0e440a8812d18df32740424b6f86922dba626c3df079911ae1c0859507de11aa5e4c01715e605340a88c4c96df292c1c0832f002e2bcc4ac895d168e0e4401b8b6f06a62d045e485e30bca175c329866101020c2c186831f064204b41e784cd07e21374567843f016e11ac1e685950b1e338429c4b6f968e00dc1c88a4b002e2bcc09580810baa2dd45b7808497af00b40294bbf977e02025e4c01715e63314042814d02a22f5a5b7c1510793051c56740178792042400b41b389ce0caa00bc3c919ba06cc4ac895d002e2a4c04e807303fe07f46374017879206cc5b781ff1792005c0078cc09793292c1e48cdd16de01fc2ea85f703fe06cc0128ce9169a330400e801f016202dc5678433026a046435d8291169e2f245ba8b79041a082a675c01d016202dc1058acf052210cc09a811899d30f245258b6f00fe17545ba85dd0c2a07fc0f783e507022c340d980cf047a09140e98595000a33142354ce78b1e339629c8ce389c633860e784ca97e312cc5f84b6f879233745928a4b00fe17545ba802500e201045b74cdf8d9a2de266ec35f0791336e1ca815d011115660628559018d31be0b78c6e99b305c41d18be899af0dc45f44cd587ca033a666c28504892efe5df830c9983031406385590489327e17382288af310fc24643c9949601dc0d9895912ba279c6588c9f164a33045a68ccd168e0c0c1d08047064e0ca41f884e709c615e45a082f919aa1adc2008407169e10b41c98b0d03ea01fc2ee85d50bb2176c30a85c30caa2e2427d84fd02022ff418784d10792033c20683eb0a72335c09a8acf016e333a66bc42d12b2257436accd708b90f2621681b312ae256c11e81d300120f2432286df0daa04d45678165016e0484102809a8dab10b436a4bfd879e0c245fe80ce99af160c6074cd583662c340fa807f0bba176408086150b9e195402a830b000a0f3c65dccbb03a515e64ac895d0af133060d9895912ba0e0466083030742011c19484e30966123421e859507c611b2669c3670d393346180837f06e9327e4f38a4b193e2a4a667c4490542049a5f1c02917c533365868b2500fe17642e78b8516820c561bf84db00520c52664c07f19921752665cc5d0bc20142664cb7518b9331e29c84e309e1331621c843f169e2b3c2bec3950af9330e27184ca99832d1c65eccbd164a2c3465fc1f5194e2e0265ec38106662d0426d83e1062132c61a48cb0997708f4067c0cf0022032265cc1f5179532de0b2809a996b111c29c4cb19496279c1a98cb1168132ce0b2864899632d1c657cb2519562c325d8c38109b2135421e846908ca163c5d84cad93ce292c64fc6cd193d32ae5c28ca7986a01fa64fcc5d16491b362f185d700fd15f60ae8084836715f40d98a928afb32ac64f857d0082256404e83a106520c9c01286cc836715f40958a4b010217546558b0d193e01045ba85dd0c2a18940c6895712b60e5c65381b3164a08440448087000a00d40198cad03de00940384cad8442074c163826f172d329e2be80fd0afa32ac0208c9f194d32ae2be8b4719562a4c04e803b0212329c1af857c9957292c09580810baa2dd45b38b2499530fc42134ca7804a01b2652cb7716f1328e2c8853899430e042c98504993f0d2c2be4c9d8bc6324e2eb80808dab162422e457d93ce04ac5258b25161a07d404085dd0c4a1b545a38303193a0e840238c93041a085411082e70afa0dd42818c05897e16da2bec30306921adc25f85b50afa168a2bcc30306fe0d0426d837506520c9c188850509c60f2c2bc8c04993b279c5258b25025602042ea8b7518ba2a4a36ac12b0102176c5c485d90b9e17545ba81f500ee2e145c08b41065e0c041bf84db06220f3c1f08b4d071e317454986d506ea10ac64d46d58daa0d9464dc45d1933160c2824c978b6e16d464ac5770b45324e04b81a901350b7e16f857f0b45324635085ee977313645dc4c8f86060be403b83490d6e2d3c1c98c52991b134c35585c8991710f41ba4c5d872e3172644c3db07ce14e2643c4330231321621684589907196c640c5df010131fe185865d0ca131f620380e298d3009c1f48c6898f70cbc63cc10118ef12fc2144c7596ea0212639c4b308d131c60808c6f897e070a636c01700d9135e18a831307b6155426b853898d70fa41894c6986aa0c4a633c04100453196201832498c70cbc3594c6186660c2a62fc10900e531760168b8698b70fc462cc4bf084d315e084835f085119260a18b928c6f0bbc31b864898ab0fc419146d587460e845a78b47085a1b52629c42d0ce531461d08047041a026a61fc433022d30ee0a18b70972f2e5c1774c2f89ba13c25ebcb93159d01ae07e806a81ff00b404240f381e603fc1364bc98d6e2d1a5e0c02d010d2ede1d0804701352e46108808896e302dc0634b6f968e2d9e1088b789563057435d86e38006021236ec34906511b6e1d0804701291b5e01685d516ea021a36ac2fb0b851b3601d8b6e8d8b01dc5e046c38ace2d9a360c385187d01d61c280748d7f12ec5db46bd804a2f5a35dc07b17911ade1cf8b9089c3157c270430b85f20c2a187c2f9061d0c3617c830c853708bc14d43f78ac2) (ReplayFast.packedGroup 6 0xc7a69bcbd106151b2e09a8080809f013c3654d3580520fee19f83fa9a670cc41d54d3186f212dc1de4d2f808e0e8404b4d2d8a8e09e4158823e8547047415142ef84f615ac32582ee9a5712fc2114d2986f60eda684cd0900e9185e30b86de9a4f0b942d14d0b8962342a692c02b012918a601b80848c331864314417582ea2e4a691c03105f2173432f867700a60c7c1d580e7092e067404086c50bb2102432a854b061934862c985b69a3f34745e68d0c9a3b04ec0404d1b8ba60eaa68ccc750b952e560a18b949a2f16f42ec4d15874605c404a4d1398ea19d2688c5eb0cf9343e33a8b7501fd343624c83aa8ba7174c33e4d0b8b26118a684c6610cf1341e5e6807e9a0b10cc1b3461d96ea1872681c39502ae0222680c4e704d933e65ba8b8699ef155c12241d5861a196432d86150ba60754002805499a7334c23e4c39820a30e2613c57b184d33a62548422990b05f404a4bef88860dd25c3c037072202125a7c407064d2d362548426968f0d7c0394b2586a631aa048c3e901212c3623e83f1064d2a4e549830a95e70104181834b0d6d2b3e1cb8b8695271a544f34a4b84ea15aa30bc61703f52576023895986060d2435b4313879e0c2a0bac2dd024d041e34d8588819317ac34c4091867e0c4a00bc01715e6292c0838025012204ac096813b159e33e45a64091820e00940648a9301220e84525803b12b225745868b4d0102176c3058c85064e2c9435e81750136101c6144b2581922a4c083803b01220e845258b0d190a2b3c35e8017029602042ea85f7004a04145f74b0d820e009468080c9152602441d08b0c8123292c083801715e60244095812d02762b3c6778b4c812302440838025168e0bec52580c9152600ec03b801715e625644ae8b25010217742ea85db0c4a19fc3058cf7016e33a45a6810506be05d435e8071013607bc10682251852038c1f88405071e2d3c216849519ff11ec28485c299d302dc083802519d133de5258017010217542fb8107004a0324549803b159e2c340a5810506be1af45f7cbef19812c3652580810baa17dc2ee8615161a041c01280c9152600ec00b8af3020a0f941af86bd17de33dc0658009039a091463480230aa62d3c1b5837319d7127c2314bef81922a4c083803b06be1af4012810500e2005c579895912ba02c405a8c69185230dc5a7817f17dd02460648a9307462d3c1b78107004a292c586803b002e2bcc67f8b4d012202dc01181cd010217742ed8615171204144f383cf19e5024652580c9152633fc5a68107004a00ec00b814b020a0d7c03686bd012233040408bc319d533fe083802519fe340656780b719d3051c6744cff81922a4c1d18b4f14962c34083803b002e2bcc04085dd0baa18542fb8c690162002467bc025020a0f94679c35f00e2032c5b7c1ef02ef08f40e9417581922a4c083803b12b225740ba817716de30dc0728070997b164c25885b2986f07f461b4cb1821a33da657c29d0415324e21c848c991f0e4c2e14c8586be041a614c21318512d060be817f04d9279e24a8c8492b7051c05b81268487324c2e641079496279c00b8af301922a4c6588107027602042ea867f12b6323c5a08333168e0c0c1214c8f99620c52121c3a1008e1adc1938b4f07e212542168c8f029a090a647c0c91526005c05786da96df005c579814d02f2068c24a8b4e92b72c34525801715e6041c09d80810bb62e242ec86550bbe32c40648a9312ae256c18a8b4106160c341e983d1099e2dbc5a38303008e1adc5a78495085a323c22d84fd0b8a1b642c44b6f99620c545b74c3d81ca068a121c39308f9041e65889e701922a4c525801715e625644ae8b4d187a2d1c1d08047064e0ca42038401195e04ac0968acf087e0f9405b8b9302ee138c273826d020e033c1218ccf0a7132be4f38cb1187a2d1c18180c91526011c35b8b4f07420c9c1f88b4d149602042ea867f195e15e45674caf8726005c5798153086e120423e85970922164c2d64cad8c7614aa634c153086e045261ecb4d197a292a5b7cb6f16812e6627484f296df279c6578a4a8d0f010c022826c8d0705dc61e46718d0619c2235c38f063d10261e283f907aa1a0434342d186fe31a2064ca4b01922d3400b8af3027602042ed8b890c16175433f8b75195a255c4ad835f08122d1c18182d08813292c0648b4d195a0d7c00b8af3027602042ea8b75010625644ae8391006e33140428cf1159e05345a78445004a041405b83fb02522d0467e846b099a10240ff84f888d7292c0648b4d002e2bcc09d80810bb2195418783cf195a005c041895912ba009405b80cb19fa0a7401f824308d51a36201839f088a2dba1fdc37f18d50b4602086b7169e0e540ab8495085a33c423e847f0112068c0d28459006a00cc1688279078a18cc34683fa96df12a42434103820600fa235c0cb048a07fc055807288130a7401f43df820e03dc13643c9804610fc05b812717320b74235830307bd032600b808307020f240958a4b15e604b4567843f016e2e64235812705ba03221efc48d199e073c1cf853903120f7c20483cc81930f94232849f0312096c07b824501910f265258017010217545ba8b6f01060f24679802b005a279c012810519fb02ac0364cfb8c16179a5e4c4db06210f2600b8af302a20f245e44b71820a2dc25cfc025173d))) (q (ReplayFast.packedGroup 6 0x63409d8e570d8a33f246dce551c920e5c73188f911b62e544c089351cd7124c733c5211ccb341c1d74e6380820d2c5cf81ef020a00940368083015621dc46a82111ca714845c7487780820d2c0828025016e050c2ac80c50d7a091235bce63072e0be403c8e5310d6399472a8d1d0276126443285d50bae177c68b830316ea19dc01583ab1b9a0cbc35b8877085a055c339850b0111394e17c8079005a394c4abcd17027e255a732ce671cc939a61978c769ccf392417c8e6710d6212c7348851172a21da734c5211a0e36da733c079046608c40168c5d0b7a1792732c93d1ca62162731c2f900f208cc1188e63005a16f468b85e5027e31744924e639cc6219401b82f900f208cc11885bd0bca2b3c42c4e6386860e640418d291b6612f40524e618b7a17945674e5f9cb623e261cc0251871070e05181c29c97245c7258e5b15e6239c58689229cbb050c0b3812105aa071272dc0a31769396618186b69caf0be401580411a2e04ec47c4e5587160be403c8233046200dc19885b91a2e194433a830b08a60eaa729c38b05f201e41198231005a16e468b86510cea36a42298d7c9ca30cdc70d4e4f8bba185471b4e49826a1b2c5e18e4896e300945b84e4b8696245a362c32f0d8a34742eb86771c060d2c4bb46c5865e0be43628081079e17542fb8e491c9639341a588f89c9b009407e8c3a9c970d2c46d4e49846608bc6434e47806e345e11982311a2e0202722c4a508c9390e1a58b9e9c8308c411681d69c7f0be43624e3d8b2638ee0a484669c73126422c4beb828e2faa5edc231045a2f6a71bc231045a074a71ac22f045a04e417582b69c6700c46b64e31870a0cd41904d4186f23502675c43919d50ee61bc83b8976b00945da4e2f804a027c01d8c389c5b08445c74e2b996201c2714cdcd1c4f2f3468e4e25807602745da4e2387320c9a710c39f06e9387e61a80589c3b0e042324e1b870e124c1d54e0b870e382a70cc42d08b530061828c009c2f07d403a4e15808e3662709c2fb085a0e342e14b95888a2e52635c37f06a231aa708c4bd1a51383e216845c9c1b0dfc19f8bc8961b0e545864d0f8716343c6864e0b892e0eaa69fc3331a7d174e0ab8395092a10b42e94e09816e04a2703c403084138161a786b29c070e2c6864e01872a0212647c4bd077d28762168c8e824302dc0904a17943a285a6ffc27f0ad537f61408d72973b18d45ce4dfb8a7a15aa6fcc549047d37de1418df58aa609122b8c5710b3537ce1c58c7598ea02026f8cd1119b50bbe29e82ee9bdf345c03f4dbd886635846de4ded879e0c3a121c02d048601526f5c081057a37a632085da9bcf173c0284de58dfe008a6f1c3e508412eee0128bba9bc308a430f80809bbf07ac10b4ddd8b4205cc24545d38ba611f25b9c5eb0d451aee0ae86bb16e6022a6edc0fd1ba537665f382269baf089413b82269bab04fc0404dd387ca10a26a0c4af1a8137460fa8228816702cc06981148c3b3174108861c9aeb0e546ba461d8c3a08926e7c40318b1373624c83ae9b970a341004dc98742011c36d8327029a0fc423e4dbb84d6080228dc0470cf636ec35a83650a3531961cf8c649b1b2f040ed802d010a014c06982cf1b19371e141803e9a9b0c0c6a64dc5820a01ca68ccd1900a5370e1c783208ba71a8c2f5808480eb0cd403a85d3170137062198151022d2e361088b8d010136fe09e8c109b7b04d408a4dbb874219ec33a86b50cfe11fc23d814d07e2026c196820d09ba147a6dcc1710806026c1968489041a13742cb851e9b6f124c6dac387075d348e1c28d229b4f0e446d34db386f60eea5bec5d90b9e175432e8031071e014c5be831e9b630e241d64c8d89fa32326d7c2eb045136b62198131022936ae09c80809b530cdc1854b0d885a19fc5ba849519e2055c0158b0c9b4f19745ba80371a7e02141f88d4e896b0de425a43b9873212bc1a183b8864300c41904da586f21afa6d1c0950392010c0228bde9b4312ec1df4d9f897610a26cec13b1903116c6408698879b02ec1e64d9b86f630ca6ccc303067e1ada6a3cd470101365e21c8d0b8702342a124c27301d503c606b86a881d303c412480e88367012c0d94cf5809233d26cacab10ba9364e1cc839b081536460bc81289b1f10e41cf8484810f0cdc016838b0baa17645ba85cf010e021402a8d6d01a60b3c0ed8d8d84fa2dea68dc02d0716346c0294d8b86b6362608284289b0f00c419980529b0b007400980ca87ab0f141ea46198c3209026c1c12d0101360602383a1064d35fe0e882be9afb0cdc1d54d7b871214841d64d79872234fa6bbc38b075535d60ae80fe9ae715042b54d719ac204626b7c475081135b619b80529ad70e2c0434ab18bee2dd41ca8ab09ad3135421e4d678ace108a6b2c02d006e268a06ec0dd0045358e1f284669ac317f42ed80809abf0e2c044408b806e0e440454d5d87160eb2525c5431495356e1af84269ab32f1c1854d57870a0eb26aac02d00a9354e01f80709aa30c0c57986b7008e029263ac02d18ea17526a7c14d090d353602386b69a971b8c08a4d49826a10cc08a4d47971611626a2c42d070e0d9a6a1c5d90bae195433b830b07560f3c248846688db00dc190446788ce0db42364d41873a0ee269fc037063d1a56185869508b134f65e683ae9a770cc46864d398062) (q (ReplayFast.packedGroup 6 0x185401c892117b621ca1b0c039073a0d840508d1686c300e44a28bc300d701fc2ee864306f608bc1168925057a160c314850480732414117822d00fe1774321803900d6261400b8e49027e237415b810102ca050c17384bf038901ae0358e4900fe17743218615045e08b41b088e311b2370415b8d3b043e38da1b0c06b00fe175c33b85dd0c2a23c41b0858317d2215419b8bdb1c362e54491485590aa11f465984cd06da14125f4c16517d223fe1b88cb291e305944888bdb1966335c42f4039920a00e40d1c8ff02c2005a01cc1a31786003401c858300fe175c33b88f100fe177430a864311ce38dc2eb8677045e08b415b82e7043e34f424885b691e323c4692c4991933148469e49059a4a08bc116807f0bba190c4a28905124a04fc3148cb3057a0db464c4d25920a01fc2eb8677128a24f44758917126a34940268337015e386c36d81791295349617c8077046208cc2ea85b90bba1854006824f049a16ec30d890f048e09340fd8e3699df05146774c73887e31ca4c5c0811bd20ada4afc233045e005c4358cd9131619bc46e8133086e35c2471c8e31c9204fc46c48e392be04cc4714d1785f201dc4928945120a04fc0b28d251a2d37064908e4911a536f625d83b691cf244471a88e6978704fc5e188f090a338bc42848739c5e21ca65ac449196936d601d88d5813a2ed2314c4cd08fa243a302c233045e249430288d5026602042ea85f7022604640a6842b086e252c1d186288c0b043c21f86049b3705e45f54d6f879e342a69fc4971b6934f61c483ae9a7701ac72488d300fe17742eb86150cee2f6c6db884b19b22392035c233046208b417c8077124201fc2ee85d50c2a16e45ed81d3005621cc0f7809d00d5241646a8e4912890d86117822d06c1181665988d4807308bc11681a3007223c41b0c13f1bd5068e4af8945120a058671a8de900fd00e668e813b093200e42ed83371a3e2e241b0845a807339241278247049a092c17c80771a3a04ec24c85db0bae345c3058b890cee116c48b842d0b8e00e430285ed02c203b40d148c9972a232266ecd3d010130861d181710131302e1d1809a97a315942794bc3827204ec4af4b25873a0d746d94981866226446ab48db86c6236a26bc35309ad25fe09a8dbc922f0e1469d4865872234fa42cc1311b81185e2568ddc8a7f14fc2b5446d872211b21e4c39b1b350ae60148b24838f110466e4091805202420e1c991075900364bf82b9001a070c17c8079010608cc1188981079201fc43285dd0baa175c18186250c2a190c5ba85b90cee00b442c884b0c2e10fc428848d028a0e0c1cc8211015221ac0448521075e0534113849105ce071a1e4c04d130225fc15c800d03860be403c8083046608c4116807f0bba175430a86430b7200ac30b83c9122e390441dc4cd1941185e1238527049a148c1178231045a04e471a82bd121e074c30b858687930d3401286bd0792052407e8071198207bc05b81d311a50f26181822b1076232c0a380b7079125fe15c800d03860be403c82330462238c4a2807f0bba175432185b91c6a00dc016890512fe21dc439499197a20c324c0c2f900f208cc11880371bdd1ade1a286b690cb0be403c8233046221940168dee92ab0d7c27c42b9924a0ae4016885f0386257c00688d911f3051c67742b985f2392a08dc0411c850036119822f057204cc006896302ba10dc08d85fd0bb601fa006c1c3057204cc4af83810256308400642b9801a070c17c80791a2e020401685d515620ae447c89910702260425c89549303070c1f2899092ab02042ea8ab103862644119822f0bee04642158c0a91f3070c5de8af310e50ae6119822f010217542fb81190856044c0a68ab10bba190c03c82f91a2e00b401b800d038608b44aa897f10ca26041c084a501fa05240e2846905ce160c15c4629894a08bc649848b16da0524394400d846608bc484800d02a202045e18112801b0be403c800d1c8e23e2006c00d11fe0e6418181c3120a02042ea8ab10c512426096813311e1003600681c3046608bc04085d50bee2ac40898151120a242447c8bbd873e0c0c64946c5887e051423446b7873236ca314cc9312110036118807905f208cc01b800d0cbe16f42f285b90cea19441c881c3049e148c1988629061635dc6b7831e88fb01fc2ee86151c810c9e216847c83870e5c17c8079038610b45de86b7020a1b141ad80251c920be46e38b9f1cb607bc46588eb1c9639541cc83271cae04ac4738e4f0101395e05b80c7081a34a2725c079046608c47304dc785f201e41198231005637ba420c5d500fd070e0e186b7020a1b141ad80251c9208ac42088e5016e392c48480a3097a396c0a18e5d0396371c0624e4b83861adc362835b05f201e468e813b0bba175468b8615005600dc5cf898103de0e6471b8e4a83871adc17c807915e6070c68e813b0bba345c3218037126a38d44aa41c38d6e2bcc36284a7020a0d6c1cb82f900f208cc1188e550b7a1794042814d0385395601580371cbd070e36286b705f201e468b812b027e070c4784bbd9a3a12540ab85d516ea19fc2e1808912ef145c23f49578a2211fa46dc42d0926142c28b8db7177a11fa362c6c50d6e0be403c808311b625dc01b895691b7041472488dd004a01041a5887719f91b1635b802500f2020c72a810511b6) (ReplayFast.packedGroup 6 0x39262668e4789ba07bc27944f586a613d2649c3a31925002e24b800a9c8b12a42db4bc986fe0d4c5e44e4387e208b2720c1790a5138de1978dc8804f0c040138bdc9c6b0dc409441a382660202005c43702a604b403b8393128a020400585d50bae19fc0d1867708fe142469f488186aa2eea021c3a3008521fe440887f04d910ee211843b0815389e71389169c570f946854dad996207bc0394a6d94da29d409c8a948dc705443718dac9c4701041a38e229c4b0e146994e1f839e13a270cc54b07a222b2704c4af077d34c609a8ab098e70e6469844a1873612846394e0782020d2463b42cf84fa00b45e0808503b60b3a6f7c43902923912536c13b027e29b26f5c359079137a667483f11bbb141c18e4dc78956381a634c4dd09ed2ece5ba865d08d92dee03f8c69010d129e253839917650b3e06982cf16f537161c48d1e822f0d2408b4d37879e13342ec85cf1a6d37061ac83e5095e311c25a4da78bc62dd432986750616114c6bb4193832632460ce8c908207162c29c406f80de040c0394d7186be37126b1c49106be36226b0c56509ed355e7138e0288db2de4287846c9a2f0e6468b4d3d86b2368269dc359094e0efa473c23511cd34de1ac8bda9a630d141db4d1986b213e268bc345096931a603f85d70cee17545ba838b18d203fc0cb8d76831f0e2c33b86750cf2175c5ba85cf010203fc0c78bd69a0308dc11c820a99df04fc0998ada99af05a46244cd3872a170a036c5df00fd004e00c801300d932ee0a4895e992300b468c4c8d885a115a642c0f3084d21ce080814907ca21cc4af4c738872369a634c07f186a2f5a62fc5630b692fee1c5824c8c8f171432382f097d332d409443ad9a6e0eb25f3c36f06d60ef25edc4bb022d2f4e1c4824c9787001465d4b7f83ea387c03f499187262642592c4951c31264621a85c4930b12fc2da495f8966358a1c6c1010966052423381c51bee033a0b0c38d02c1256e3418bb6928b04b46b08920924712a42028d5a886b13f421a85c2924304b463449198a1211ea488c3cb0815243e0828dd2921307bc34841178852045c27c49059a0e355a478cbdf0b6e16d42bb85a31a4e0b8c5db48e7850609b2472c07f0bae19dc6bd48e38726058246ec3a302e2026a46cc10111a523561f8814d064d234e25f8bfa9193159c2b18488918f0d7c71248b98bea03aa355c1f50a4201d2344c6890d56134a36ec3a10db922d61e788b387e234aa456c4fb191922ae04e859490e737d4067485f87a60f445bf46718692372205cc3dd0171071e0a9843708fd02e605c81c687ab0f1433883d490ab09f464880ec90a308ec11a80ca9097126459e4849875a2f9c11240f5804a03d405a80c682ff0414212417d82fa05fc61b8690907f0fc421246df80761a42356c35f1c551a461af8b9e81c703d405a80e28c37054c30d4629869a1af468083288c3704bc60845b18c0a2edc16c82e50b61181617182d70b61093e1d0824e8b7710cc2dd4601841a34ba22fc69108bd171e05a80b9081516ee09884588b2b00ec61c458f885a1254669416180f60582294c4451c11149e16c82f68a4704e40d2447d887e256a1b0c139027e2c1a184ce090295010e0218c84849f15942b380470659093668383ac81ef010c0be8405016a03dc071424b8702322a123c13b13cd08b61c78d3883f7264470541a3870e058621b85c2822f03940f7805880d710dc0a98116807308ec11b8126801b003401c88b300fe177430a8039001a058445f806b08fa2f6c71b84cd109207bc1ae84f882c301ac03f85d70cee17743218615001a00e40b088ad045e08b445988b917b611f471b8849099a068c15e82b70b06087c2828381118e39246db88c91155068e09f8133118e33bc455416180d600e400681611171044e19883ac80d700e400688b48073044c1ce803900d60284698406b822601fc2ee806b0c862142035c1a300d623aa0d1c605007101ae0898925027201aa089c03900fe177430a81fb0226068c4af8bdb1231044e01c859300fe175c33b82f900ee08c411985d50b7217dc2ee86430c2a00e41c0844b001a093c293824d0496148c117822d048e06341b08309057a0adc2c386df0db21804294811311a62f6c71b85c7043e04661988d5682270464089843702bd14a60a28c728613091c01c814906110d8612382f900ee08c4119807f0baa16e40158039070204ac5e98309026631cc47283871a860cbc46a833710950c26123803907022f4c03f85dd0c2a258c1c389111a862f6c71b832f10be07bc04e8c5e848f01fc2ee864300720e04473836108f907ee01c860500fe17743218039045e08b4492893d03f610fc1238583057a242409c88ca848f16ec01c41fb80fe177430a890f1c8208b411885290a460934123824f001a0be403b82330baa16e40fd8309079e175c33b864300720e0411785bb0b06163c2ca82bd0c3604ac1d5849108c916ee03f85dd0c2a243c2dd8e408c3708ac1c1838506ea0c0c41f8c008b770e041b0c4cd0a0907ee03f85d90caa177430a8d591b520c3c19885bb0c361ab40fd81d309a500e601c839d046608c417c807700fe17742ea86150b7200ac1b08855014202540b286291b8239245ed8b25109521561b0807f0bba190c01c885191ce01fc2ee861517b621440b08e2f10bd18a61b0807f0bba)))) (q (q (ReplayFast.packedGroup 6 0x1524f5c4d5179525863ee8c4c92bf27ac4af8961152e00b425b801707160db44b1896707020dfc5a88a4f168a0cdc68f808701021b2c0958ad3172605346d3808492c312dc00b838906da0e041bf8b51149e2d1419b8d1f15ee32cc56986cb0bae19dc6bd8b2892bf2ca44f582b9168a12dc00b8521096e005c19b8bd3149d12de5278b29096e27ac4a3839d19922a5a4a9c40d1b0125361cc894786f61afa49bc35b11f524be1688b44896f0dec59484b716a21afc454839d07322bdc54b8b4b120f34741088ca491f712ec69448f587e2356a476c02918d512de25b88ed152d12de47a8af7149e052425b83e5188e2ca466489eb01460d6c60448f5949e23b454b88c715a6054409680810baa2dd459488f3872e2e42476c39d1b4923a61ac8d28918f12bc1bc83e5028d22ee5ca8e4d079e2f845a2887711760cc46ac48bb96962e5457848af86620c2a454c0a306ba323a008c01118d922762cb847a912b2da40f5853704d90b8617082168cdb19b4368488f94a200dc504488b99060c3a43fcd8d00a921f62f286610b9e178c329833310ca0c2c6208bd6828f10fc0a3846488c32e6c0a484611bee257a092c309024921e622283031c4121d62908b750cea373242bc5f916ea1b8a429c2f900ee10cc42948518bc6197c33b885087db0fb46f748538b861754365485188da3572315c205013117fe01d8c0a828308fc0a085ff0c5509061398240908b025c17080948aeb15d414b4837871637cc0c78c911aed1f7619a83851a3d1f261ce83bc8f8f00b470047c58f921f1c10e87c48fb3009c4b747d79a1238c232dc35308510ca602383a1065111860a4810119a908e611c84610cb624bc1978d011226225c10687d710c207d472947d784c2097c10b8db5004d196e2308239112e118411c865a8fab08d411d8bae8cb723944974169888a08dc11d816888c311843ea8e5f04aa09841008521004e063432d888f078e24da32dc349066e13e4266830d0cb6177c03f888e8fab118411c87d510ae0cdc5e9888a8fab1f5419785f3066e211403f85d70cee009c080825510e621d46db8dcf10f11f56680820d17a6211444781f5044a189433d8db08f9f07d45c74461804a11823b4c10918ed13d62058c5888c3009c23088c7004e21f403f85d70cee1da445d8385066234cc6ac8491079e315a230c08310790aa61e7826382120d7c63b42398052009c08087d884570c7c029835307e2039462c416982d204a2097c35318ed047e1068d00811b136c27a40658b4616b202ecbbf00fe04ac6a140278456019412f825505ee009c44a807f0bb2175c32a867700ba34944b0405d8b260e0429a825f0a0a133426d8953061e0f3c67587d6804f08ac130825f04aa098c11b8027027204bc09e887f08fa22a2013c11f070a019411582eb047208dc105820d04be095417b83a700ba1f7405780ab011a009c15488970a42376408942a98552019202ec11f00ca08ac1758239046e082c106825f04aa0bdc27f8503055201941d385210fb61ddc057805d178a20dc1988896823f047c032822b05d608e411b820b041a227409c82a9810217743128521044d047e032822b05d6097c12a82f7074e20f408f8e6f015d047e1d08303046e08d43ee87cf0faa1b6c28182a906ea39b4230811f029520f611c82370416097c1308216845708ac72e88f4845708ac44288f311da02042ec8655107a214c42883311cde23ea428c88511e623b404085d90caa08ac41e88531ab20f3c731483d910a019419b8da9079e21440728b7f11d108ae442883d0456241c457802911ea0094429890b866e2dea483c8f304be095417b888511da251c73689070b2612c42db4907910a23cc47680810bae19dc11b8907029600940148e4110a623d4728890a928f0e9c01280ae91db08dc09f8133120e11f446647dd846e08d43e787d505561f7242dccf90ba91f661f488508be717cc430833512d517ce19b85f28faf168c65e4769847208ec1818c6680cb01944a683870ed212443ec83031cde216c3eb8bdd0052223c49788b7866e2f3a3ebc8ed0fb239bc42d8065129a0e1c3b484910056011c45b8cf10bc62dd42eb86751afa24bc6bb832f0d661f5c4a34e6f860608e411d802518cd1f6649b87d9066a0cc442d892f07d2398a3ecc7690fb201944a6838711da347c4474e63804a041442847d98962251a3ebcd1d111d0196254876880bb01740328bdc8fa301045dd476984be095417b892711da1da411b82350fa21f543e787d9055612643ee8593128d1f4647687691cc608dc11a87d7054a1f42736c237046a1eec3dc82a50f791da647687691cc712644a38497129a398621c8e2a8ed3249c12f825505ee0e9c3b487731cc11da611c82370476398c3b480ab015e009401d80229cc708d4152875b1cc302ac057803b004a2f7272fc52110b52f2e26c824a88e30b9c64b43f98aae14e205dc40101750f1e03b833500620e3c17d8bcb00fe09342ea85d90bae19742e786771c6208b402983ab0a0e035413e85c301d60f1c23885ed0d0a0fe272ec4db062d396e19783149caf218c4308e55994238ac6b4c4d91ad10aee17382ba862f00a41f48353062d3136199807f0bae348a05dc0bb1899123e245840d091d393e2c185970b59392e01883310cee19d433c86530cba173c1868e3100aa) (q (ReplayFast.packedGroup 6 0xc4e1e78d8a8457028459083310456175c428422b81422c842bc8b270662020c1d380ab1c4e014c3658081158204ac45d8e4d194a0c4a050c2d100a715e45938a3b00a6005c05480a10102176c5c483b3164208ac70a84b7092610b422c83cf1c1908ae1d98b211476014c00b89d7014202042ec85cf0baa19740578b2307120cd4018822a876728ec029801713ae028404085d70cee02a42bc8b2716a20cdc5918e1b12d1028602980a9015e28ec2bc8b271256249c09581351582059405b810117c62c8425f8b51038a2c8c17a8047176e31f4614405380a623b4590405393ae28ec2bc8b2700a62b940508a83124a2b0425e834507662c8a54bc37b18e5014e51d89d700a60ccc4a68b228af328ec54b83570af12a5e5eb8a971c0a2c825ebc6c1015d2a5e4eb8379152e2c360528af5873a1afa54bc0a1094115e62bc80a3013e2b94494ca8306862c8c474ccc5125115e6590801711d22c8c198857891d32c8400b88f915e623a456084b700162b92474caf3096e02744748a8292cf311459346c18b2632ea2bccc4516420e9c3608b2312ce2b942bc80aa92cf3114590809d15060e044748c57096d1b066228b2112ce027454184a511d212da252cb21172a1294360496795ca2c841988967158204b45ed4967874e02ac6cd83a715ca02bc25b8e0b0cee175c51d8d83125323e456041b3880606cc62448e991d20d7c5918331006e2e6c4578ae491d3020c1d3892913ae01044748945815630e2494c337125212dc24f8469147524a6016833717362b9425983490202374a474c349115f12cc6ed487d870a0e1c4b38b228d8321f400b833110fa005c56086c1079e38fc09a894490fb028c57a8a8306b636d2360cac11c7a2c9c36581350bae01f433b8cd515050ece5ca84b70766275c0518e4d002e0f3c1988ca5115d0ece5ca84b70d8223a41b883b30c9221f40a687c6894324a454b84a1158124a603f8a3a89432a0c2ea8b751aea12dc2508b0d1645128619984a0924b2a0c49489250d9604d42ea85d915622dd42e784b7161a2c8c19983911b1a2e0a54bcbd70baa2dd4541836d152e0ccc5918b0d096e1f1c0a6864897af2a0c54b8ca706e21afa54bc5d90b9e17545ba818d125224945eb8d55059e2e5454b4ca78666320c5914b0d868631ac57241b382e606ca1a1ca8306860e6468b8b27147634742ea8b0d1bd612da616c39911f52df601685d2810b01e45ba85c3010a10ac6a74af586ba28ec01b8db3194e0e6c59384b7185a2b9468e8b7719e120de51d805395ea2c8c0298af51646005c5be8b270af22a0c41b814d02a2338a2bcc30307422f6c096857897b720ec5df4b7d95ea2c8c68f8d57070e25a45414af5809a2d4457a8b2706f20d6425783e5028e2b045be8d8295eb01345a8813b1a3a2efc69b8e3e928b0f9459340538686014c5938d1d027617642e78bbf099a38fc1e78bda80a70d0c0c68379095e0ee41f28d51028e12dc5608d83128a176400185cf15ea014a671cbeb1581329e1ad8e0896a32d444eb8a3b0d83329c360801707ca00c4199805319c6176403f4ce381ca0e141998661116634e2360c01706662c9c51d8c4706660e1425b8b9515821b2c09a86c096a3005c4eb8ae516a22c9c3ee8a3a96a3275c572801706660f9451d8b510bae360c560843f1a1515e62bc8ac0836706cc6424cd782ae23ca66acdb519b20cbc70d84b6994b0e2c328865516ea197433c8b871af211d41d54c9596ea173c167805488d30e0421c85931b2e11a41e7812b1c7d32461f48d88991f04fc5df41878b26119a024c49f0872100c72c8c491b1e01240c345438a86292c083c1070d91320e181839906e931fe1328257040131b61c588571c0531ae201810109560d2421346c18d82214c2ea8c098cba141c190407d870a01dc3658c0900f9319e5c38d111c49315e1f28dee868b0e641a28e10989b04b455885d51b05311e6838e1a9883338c6444c0b8956111466b4c099766175226bc36d06022fbc26b45338a6214cc205826b09d12fc61428df497c30b8c64a4bd383820bda5e5c39d076d2f16150820a9753150c5d48a4a9737382c6888cf0972f011c69788dd015d0fb60fa8b8086fb0df41f64b9387022fc25c8c3591b3d058617d8160871b0f941c64175816e05d2120c54f04810b3616685748177111c05d40e3807a038a36ec0470db92dfe13f8dfa9203009c4804b7b873e36e228dc3930a352d467138d22969712bc6f14b2987361afa587c8ed002d2bde0fa807f0c2617640028de6952f0e5425b4a4f867e04041f48dc690eb0e1443a8b6692d3257425b496795e612da4b2c34b1775258e33a8b7516cd257e1c5802d1a2635f2497c3f1079e31fc6bc4905872a01e45ba85c3000e33c2314c0410c5114a633f8dc889c305ec14e8528896f2ca44af84b7002e293c29084e1125e147e198890489c32c3c527895f1696010418184b7002e14841c4896912ca01fc12685d7065e19dc270820d04222a5c1d08d2f0dba02742718af71b9a2d4428ecbcb1941138652784b7002e14841c4807f0bae19dc2ea8b750bba18944af896312ce2e3c1138dd703de07c41738b7b031a0424039809d152e2b3c5c88033058e2e5a263c51f0a3a131c2704b7b896e005c1d7849115ee37346908b5090af19dc42b8674968b0d7c27b4ad383ea) (ReplayFast.packedGroup 6 0xf1621683c483d307a429c45e1866a32fa02fc57300bd147614481e30401128e458824f11f911a62518468830b21140c243d787ae2ab2263c0a51a790f5e557851d14ca08442f08aaf07ae07d44dc84c7156e15c61cc8936898f14745328aaf07ae07d44dc81f103e6284c5578521063208441cb88cb119e01fc68385dd0baa326431286b516ea089c6b588f315e60b1c0198abb0c6611dc35884c68a3b2abc1eb81f513720b4455988d1119a38bc55b8a130a420e2403f824d0a3e175c1978ab50cee0ca418183a109c62bcc55d8db70a3a2ae21ebc571156e2abc29083d714ca08445c78a1287af0f5c4dc82d1156615c455b8601156a0d3455785211b02284c03f8b8f0bba175c10686250cee2edc11480df15e60b9c55d81851b6e0b9465e8ab88c030e24557852106620934509457187ae26e45578e2f14ca08442b885e1956a337c5094571955e0f5c4dc8e2f14ca08441cb837b06ba0b4455982f91c460d1c1f88a13092201fc5c785d50cfe0f246418abb085624641e2454d805a35542f08ace87af0f5c1bd804d161a34f21ebcaaf156e14841eb807515690f5e5578ab70a421874532804d142602bc3008b8e878b01e466942ef83360bba169c3c507ad09061208ba5049107a6221848481c311e416981e90ae21a2c37240dd81c203720fcc54d03a218640fc409f813e1f221a3c399068e0eda3dfc4cd037d1ede19983208daf0e6c61946b3885a124c640458796ee1f1a2c0c58317ed15e620b85b685830b04216898c894b129411c893f0a5f38bc41e44a5894a098412a820106b230b4130852f15a1157636b807e8ab71254193454580fe30d45c144a5847224fa233c27517510b2e11b8235054e0ac441742c1846e08ec21584331b22237a121c337061908be577846715d906fe5e3830e82b7160460041118a8215a206bc7050de2086c377405f85960442029c28700be099402940938e5a008a02fc2871bea017a046c03b0125017e046805f0b5901ce34d858680bf0a1c67b80bd037e017c16c82c10486023403980c1094a035c40387f310222034405854b02b61ffc6ff86c70dc215c423c84151011056e63f80670f6d035e1438cf701ae208c288882081af0b04252854501ae209440987f91052056c4008c7f00ce1efa0adc573045e056a06bc4a501ae144440a40d78a8a0b04117851110561ff42ad855d1006076c13f8dff0d8e18bc06b8415103d157663f80670f811296416880f0a22209a0adc1db0aba09fc6ff86c70c6a1b84317829b02b615c2250c01713c60cd459f4467892a124c57543b995fa125c5ac41bf80be0b64039812b02420a1c1dc81bf142e33dc65043b98256017c16c807301820a1c0808121142e37d4233437d938a269c09989e8868700a409f813714290b8650f84b684870a1c16b8052835f06bc16c81848457307400b41e988f203c2051c5630b5902362b182db11cd01ce16a805f850e014e08082f68087078c04782e08053014c59089671476014c5908043096e01cc5728101005223b41f48c3b002e2b0436585d70cee39a470d40539476017c0518043096e014c59380170926275c19b8387179d01f61ca824300fa0202029c0730d822b92021c04300e62b940298017147602345908b951582017c4eb892509422c9a029c05f011a2c840398ae5074e2d446358b22808701cc57280531a2a30840f4804302e224ac49388d8811b2c3c1c4805f13ae01cc5728b9515820df45938a3b0d9617642e785d50cba293c591833506422e0426e81ef011901f62ec85cf0baa2dd46c6405f85a201cc572805f1152005a02fca3b164201cc572805f19b22a0c5798b2306622e542528ac1164e04d403e405f80be01cc572805300c304245a3405f86be014c02f8073176a2b9202fc041007a017c030822b08160f2c0398c7715c908ae0398c5915c901be1af806e80e728ec1158b2306862c842bc8b510772014c0398a8300762eea039c343164215e41158b2316a201cc4748b268af30ee40398b2700a635042bc89d7125228ea2bcc343164208ac5918333106d0ee61a18b21065e0ee41ad883713ad0ee61a18b2104562c8c1af8b5086870d4c03986b3164d08ae0398b270456313c590422b8456275c1a583428457014c0398b27077208ac00b434380a61f42039c073002e028e0298d3c80e7028c590807313ae08ae19b883680e701cc54180530b29028e1a182d113ad01ce039832f0146380a039c22b164201cc4eb8343805228ec3ee83fb164501ce1158b210052014c0828073002207fc1f4831719ee032a037cc3700dd08ae1158b231c4e28ea115c38b0932014c0518d7d1c06275c19787d0814719dc2eb8d1d1475014e0298a3a8143055c216838b0932178c33b869d0112255c6e6405380a608ac59180a1002e028c04f834315c90286029822b1646028459080770af22c9c17c83a710a22a0c055838b06962bcc08484b7092610b443e8579164e21441d380ab04562c8c02986cb10ee2b0243ec5d50bae19fc2e18677075e142462d847a90a308ac59180a1164201dc2bc8b2705f2014c04e8ae51a3a12642ea85d70cfe19dc1a58af310fa360425b8dcd07e20ece2168cfe8457028459080530af22c9c1158a83013a027c5728e27002d08ae2bc8b2700a600dc115801701462b9468e85d516ea33c41ad83c9096d))) (q (ReplayFast.packedGroup 6 0x169c02fc78b0f0a017c18383030a1a2da43c1405f8f161e14288874e80a71e2402987870a7a0b6c01c880d0e2a21dc363863500be0bdc14480d909ed017e01c83730042005400d801f036206dc39d80930246017c5b6876681b30c1c181825909d1014e2d6804f809e1e1c08e878b033609ec14082750ee21c543ac85ab0832014c3c4877d01b603643bf80e10e75066e3c2878b0072066c3b881c1051214443a782d705ed066e3c387850f160b9c2d7856d0d8e1b4c31a864d0336067c3b3878b040a1d3c43e85190f05067e1528bf10eb1066e16482ed043a1d3c10285750ecd047602787870b4a16a43c487710a7a09ec2b586c90c4e0474142828d0eb21c541588272823b013c01c811d00ce1e1c3c285a90ee209ec2d287890a7a0c1c182856b0da6193405f84d904022e840f187670e9e087442641419c96245a08ec04f0b52169408e877d017e1e1c2d287890a7a16a43b8827b0ad61b2434d8307060a15545d087670ae60a9c2c4411d8e2a1dc43c487871bfa1b243138d2d0eb233dc05fc87d09e1013e3c384f90f0a013c3b885a90f1614443a784bb05ae00e40e0801500362034038c071015d013e3a38785043e129402787891ac2186205ec021002a006c00f84190e2a066c0ca80930e76030c08e880e809f0b9c13f8785060e0c142c18b7f117616bc36486d30c4e193440187670afe2e841fc85550eb21df4158854e807302f426e8039009e169444a40bd8e0a1c0c01c804f0b4a0c1c181870b0a222da437840398072164c02740398dde1bdc3778c5f17ce013c01c80170472186201cc039017a063405f8141009e1bd408e84ff0dda1c04163853f0e0d050637a8705040a087437840bf8dde317c02782a50c3208d437940bd8e0e067c377804f017a050441385b4817b00e437781a1017e02f437f86f7009e09ec0cc86fb0de635cc37685410d92047431386f5054a08fa0cfc591009d00e600a801f0072156437780390342072c0a0804f06e60dbc41386ff0dd61c2c0cf81dd17ca24320cfc307060a1bf429c414197ce240201cc6ef009e0dcc01080150036007c40a810f0072333c37b86eb1bca067c2a986f304de0abc428853b0aa2050437d48518042007c00a801b1bca013c1b98307060a0dbc41385390e162f940ee84b68aa7008400f8015003637940278373060e0c141b780c10aa61bec413853908a61c2c5f281dd132520560808a170dd52046369856c8517005400f828a9003005400f8bae8e13097413482f68dfb0dcc00f857b0b1a049c50b46f98aa2209a377c04f0b4e1c1438585110de21c14183830310ad07760ee885084ef0ccc46641dd88de11cc06f86fc809f200402786ef0e121c1437b82770b5e16dc38384a90ada1b4c326880303b9013e02786e78506076e1b580d799ee1412027c7070de6119c027880101ae1bcc38482ab040a1bd2027c8b10e121c1438386f30a92013c37381db1196204415581b505aa1bd20edc70708ce1bca027c8010dde076c379804f0df213ac23386f30e120c1c18282ab0dea13645d08814919b0cc44ee48cb8e121bcc15a86ea90a311dc3764637858618dc14b480186d61414400828519ed200642882050e121524465880087f30c1c182823507f11d9642787649003200437b48cb90a20a2428e836b0a0a13bc16b801b176a0bda45dc5630b5d22c61b58504912b205438248518de21c14428887d860e0c0c40f40df860a0c0c06f840a90ef0a042b545498a9214f43b041a18042005400d801f0dee37940d086e6852f15cc16182a7052d200638386f504f615ac16182a71001219e27484f083bb0b7c37a41db860e0c0c0ed81dd0de22da4381485796d22052428c50f0e0509c623a879c83f309c40fc484f85620a9c3aa480384ee0b0c1538802909b0b0c15382ec82b70b6c0ad454f8a9e08fa156c3551921017e156805e907b011c5bd48379ac22b42417c565112910d61c984348e5f05741eb41bb8e5e06ec0e086ea8e5f008400a801b003e1cbc0db8de482b70dcc13482d502b51e8e18d87a2905b005400d8866905708e44b748278ac615dc600482586020c0c5ac833516a9208e0ab8c6e8ee7005400d8cfc8e731dcc39f81a10e712086290824c903f079427448158e061434385481386be02ba3b2c75705561d923b9c197032a1dca3fec4990ff9204637b870905621bca089c5210225203e3b382a50eb10a3e079828e8b7b2e2c22e41e199f630420efc1e103be16f2406c1bd17fd202e173821f0f8920261408bab1ae5026616c82d7013118be06982c70c5d201e0a48b389007087c1764801973a1b1a08ec11d05ba309a077c28101dd06d60da8bfe8c970a2417b453f84f60bc4325853e8d0f30dc1af8d528a4f1a1c04d427384e637e20c0c1810a4d1ffe5f78c02811310b41c58079093202846a2850b0a1202245b9847e8ffb0e2c42b83ae835f03640d747f98b1614123eec2eb027237823e8c567084d1f266f88db68093353402447bf8f7e0f5c09c89bc8f8f05c40e247bf8f7e271409f89bc825f04041f4812e8f830e2c73247bf909e213409586e5972635a465046b1879e1efa345c567083d0c962b38565064906ce25984390365095e12d82570311050622981408c670a34213461d85aa0b5c10546198b161644600460183ea15321bbc385066a3432188c3770621) (q (ReplayFast.packedGroup 6 0x10643c3871500be0a0418383050aee16a45d087890ee21d9c29e82c3054e15ac17786c90e5a189c0618df90eb1017e010805e808709d403982730c3200843c0827500e609cc600804300d200e4180878908aa1cb405680bd0932124c57f81b7180902f613a802100e609cc60080ad0602010c3c0878908aa1cb4061806900722d6c24a8afb036e050c3b885b316da213c00b40ad8b3a16b2039c36b06de36f2021c02100d20c042b78043097e12c420c878715fa1c5405687890a7a21dc03986c8815b01a418085ab0ee202f45a1404380421e14034836b06020dbc1db83e516b201a41808521165d00860108043060201a418184bf15f212c45aa80ad09522d5c2168491079e351c52840ad80d20c04181813d167d010e05f830300d20c04010836b06de1afc5a9896b04ea0f3c1b98c0100862be40568427024e167424785ad0b6a05342c1858d05ce2cfc5aa813d0932117c0d24127860201a41818af9060a037c2058b5704b6099c24b871b05ee1ce2056c301004201a4181804315f225ac13a8c0106d60dbc35f8b530822072c5ab84970f3e14845954043820201a41818301004225ac13a8c0106d60dbc35f803906e6007c213804304fe1be42bd858d094216d45aa82e7036e06c4093848b15aa2d5c09b81ba808701a41818301004225ac0ad402186d60dbc0218419076e01a4180819d00421f644168284804313e42aa84f706d60dbc20c83b70606104413a83071802072c41b8b6904ca325c0828039037a104460081cb0042006c1b780ad01362f140d740ad815a00e20cec36b06de010c20c83b704ea00e403382850c3216dc0de80ae8087010c05fc555017d010e1b5836f00860edc0ce8285084e09d430c827f84ea0dac1b783b7050a300418185b70b5a1674299827f09ed0a160348301060617cc4b7427f85120c141818dbb081506761b5836f00860edc03483011056056e13a83eb1802006c35e858b0b6e056c17b81db0339010e1808069095212ec0218b5b081a006c13f804d173e21f414287990e320a042b6866d06790a1618d83f50f4a03c438e427f897612fc0578038808701a418084a9081a0cd402189f313b214843cb87ab0e3e0fd4078c281175615b2044c1570111010e0348301097612fc3ec827507d63004206801b173e21f419a828501e21e6438c82810ada1b442df80ed01a2034c39e803900861d44288879d0b3e30da078c33506361e9438e828101e215b213ac06906020c0c2b3856512da09d413f87d1097625c44998521050b1e8c3cb427f860209d4181806912da0dac1b78419020a0edc431833512e109d63c285650ac61e0c286878a84e701a4180882a848b1e9c28787528247124c6334071870a392c1d54069848a01a4091857900e1091603481230b6e01c420e8039002a007c06381b9048909c600a801f019509be01b85d2824701c401c812304d306dc122c03906d60dbc35f88128247048c038841b002a007c12280c5051633da122c069116107062ce8bb88247048c16d824501c300e400a801f01c20702122c12305b6087e40680388383005400f8c0d0195048e038835f024600e403883b5038202ba0cfc25b1829048e03485ac81c306dc0634069843e01a42da80e1007206dc09140e181c2087c03485b50247067c09187090c31048e12a82f681c3164c10f806900720dcc1b781230b6a06c424582450c32159c2b280e105c21cdc399850d0e61091600a87d4824700e41b9801f1862048a10fc21f046a091412e8618848b087c5f8823519ee2f4430c423f882e031a10fc071043b107400a801f082e032a0f1c41b018901a62b180710072078c034861904aa098410041e38606158c18384ff09e62dac680861883bb08e448d41bb80721c940dd84770e6d072e1b9836f0b3a12120d0ce2b0295067e134825f0c31067601c81b71001066e12f815a80e302fc27f8071007200842d785ad0382066c30e864a833700e403885af0b5a066c1818836833709641328bd2823b084466f40f18da203542df80ec81c3036c3d082710e89036e06d873f08e61cf206dc47708f21e4a05fc0bf09f101c603880bf00e213e206ccc3709f101c627f80708127019c6e54071809e024c03885a9060e0c1406c87ad0f5e1dec13a846714960a9415786c70da61dbc39a86850c9a15fc5d08205054615543a987430f22087416282f1032a1c8c06d80f1082a1e6a06dc46f05bd03662d4823d01b21de415884bb0606133400b8331066e279406d81bf1491036e00a801f079e18b206cc23d0072006c1b7846705620ad43b2872b0afe081415181b9013612ec055407181260dac1b783b70b6e0b6c11e8039002a007c40680c50072203400a801b00e1024e027836b06de036c06c82db0b520edc049875f0a921d6c3b083a90ad21b443538039002a006c406871101c21c9c038c1b70c9601c2070c455033a1272049c09301b3038406c875681c303643b080d901c1041e12c8285106d038606d8563060a03843b282370afe2ee2070c75f04f614f42b586c70c6a00a410e8749040a0a5c3aa40db8ec6036606c8cf7050a13da06cc307060613a412c8cf68127155c141824480a709ec29e81070ad5013e029804f0b6a024c029804f0b6d024e0498053009e317c30c409380a61dc43c283070606129410e874f16d613fc278405380a6) (ReplayFast.packedGroup 6 0x14844ce40d381e2078c19889170cee194c185830d0406050426783d107a6245c33e860d0cf6189433b863f093226744218847133e04f41758daf184636fc6bf81a703e607c410780d30b0a094a0a0c14101e1080e0f184990406266a10ec07b1a09080e198807083c7078c0f6c5211485078e08c86790b9e290c51c8b85134d03c607880b5139628a41af8ae900fe177431281e314e20e9c0558521042208940f78b45106e1f341328dde83c702d451480f113960b4457c88fd004e078c58181e7994213346b48d6f037d078e05a80f113962ba4514852100fe175c33b85dd0c4a00ec47e8db7160a01ce34883a30076009c1d381ef03fe07f41128b41041a01cc04a41df86aa04140088be283b707bc6b84015802a1ffa0e5c0151915037600a80dc837b005464941bb802a27aa0dcc015049506d600a8bdc835f005424641ad802a0dd2011c015004502d672e80b4833b00ec5cf415b86be1f7a02ec38500b902d601380b5035a009c0ce838501a2056a0d6c331033b23dc72a415b804e222472a40b581e20e9c0d680b5065e0cc45d68ae700fe17542eb8b750cee056c5b38a6e82b72bf401d86bd0d2207bc0fe852111ee009c5c78db7041a2bfc5a085fe816b0e1405a815b070a067403f824d0baa2dd432e846d104229aa0ceca23032a280205ac38502b606b41c2819d002a06b401d802505f6009c1d38a231112221c4418a25145a0d7c35e81050b2a1a440fe80b5016e1a0c0118203040e38d403940b587ae285c0a5807b19821fbc00e80b1016a03a4614826d0bda082c402829105ba0b5464387f7102e17ec17481df0c5d06b61c289c71392067c4cc41a187d60f746258be8833f0cc4410415b82b62b9a0cecd59179e0f3c6b1419b8922243a0cac52112c604620c8cd111c3505fe0828d5a8247057409140f19cba03c40bf86ab078e288a0bfcae1070a0cd40ad852101a9056e4108a26824f2ecc32840d5870a0cd408c807503860eb43eb86750cf2152c261865d0b9e134c69c8d870d5e035413e88b880db01b434c40f19452049c19b8af901e20c5a093cae90712208451441218b16328a05fc429017e109a078c07f0bb2195426684db04862be2077c1430241037e133840a811b027404640db846208cc2dc40d18b26017641d805c819b05741ca813518dd02fe2aa8c1e817b09dc599833713b502b66888cd6811f10fc70e407397da02aa034c01503ce07b401140539c8a0b7a01cc2790c5e1ae200fc33507d9006e00d812d0531006e5ea83d6802b006c1b580ad002a13ac2824015815a007c2db80150f4a007c3ba827b00d202b43d3853d0036104c3ca856b0d921a0416984170f19007e00f80390aca014a01cc01f0b4e00543d485ab0072014e0668618807301a401c837306020dbc2b38be50e1225d40d880da803f0dac00f85050dce005400d8307060a13642758ba10f4a1e9c3ae876b0ae60aac2a1401f8036007c20e85ac803f1b9c00d8271082e16b200ac0ad00e60dac18383050a0a155c05e83f90ade076c14185af174200543d687770eda0a9c0294015803600e4056806900e6076c14185b7076a0dac28280bd07f216bc181859d17f212441978301002a005c5e78a46802b0054039836b015a141405e83f903b60a0c2d7859d060e155c1828ba1007216dc1b9801f017e06e4068812904ae023c26e850f048a1d2c153874c81a300e4056807303b60a0c2db830706d614142ab83050b5e2e8400a80bf03720dcc0d040bf8e561ca41538734802b01cc05681db0506006c2db8287002a007c095823e80a702b43d587ad00a61dda05ec25d03b502b603982350c3209746fa4073815a02fc0398039019a186405e8c5e819b01a41b5830106de1afc41540bf843a006a05ec1b70e1102b6039836b0a0a006c00a801f09b202b4065841d0b6e066c0da40ad815a105c00d40ad8072006c13485b680e7006c00a801f03c60332027c4b1121d010e254890e804306b462c401b80d20c0400d836f0042013c0218073095212fc25880ad07e2105406f80bf01a21b3c33580bd013603bc07881270ee62722093c04f00e601a402184a9097e12c405683f10042105405f80d10d9e19ac1b780df003602f404d80ef01e20c04093877313e5049e027807300d2010c25484bf096202b41f8836f01be006c05e809b0042105405f80d10d9e19ac07780f10602049c3b989f0824f013c0398069008612a425f84b1015a0fc40108415017e0344367866b06de037c00d80bd013603bc0788339060209bc3b989ae81e301a41808303104a0cd45ab8af916fa2a62077c06906022d6457d8b5b067a2df454d40bd808601cc25f8039017a013405740d1822215b41408716817b00840278073008612fc0568415060a0c0c254840b01a202fc05e80df096203bc387819f0e2606443868373040a0c22077c043015a0c1418184a90816034407880be817b01a4180830315f22bec05e83350f1e1c7c0778dfc81c309ac41b40bf860a0c0c02184a9015a102c06f841500e612fc01087410e421eac13380bd032a03843bc40bd80d20c0457d852115cd02b60398043097e00e4057802102fd017e09d8822808700841b5836f076e1a2c02186190b5a0c14181841f0d861684214821f0b6d010e027802100d20c0414287690fb100861f5802100e609cc13a8c010086))))) (q (q (q (ReplayFast.packedGroup 6 0xa40388e1b148a2e5450a834300f610cc04e85cb0c7a194402a8da9061a07dc0e883d307a2114426782bf057a0a541498646813b0bec0504075870a0cc408c83ad0cea0f3c32e810d1a71018644984a500e5017603a806100a6007c18c80f11c4e01744b089de80eb007c029806100ba147c03f85d50cba0cc46ac83cf070a2f3c03b82fb00ea277c249844d13c2170c0808de880eb01fc2ec8655061a13342ea865d0a8a391c1904061803e0d7c1988385179e356403f8491079e17542ec841f0cba19541f8830d063a1334617405d86620172029c01f00a6018404e899b0632009c0c68074813b0c640138521032a280c04e833102b5043608088b281a70cc408484bf04c624bc6ad407382921b92030c01f00a60cc40ca8385022619d432e867b0c4a14841d683cf1302133470b8319004e01844ca8101097e34ac1f8846b063a00ac26e84f303de31fc114816f0449018600f80530632009c290838506620aa41d6405d8b260172029c385033e007e72e801f00a627640398061165d028660485c280c30e1451e83351a3e0f1a029c01f00c2034c0298b31147a0c6406980f1165e04ec25483850932337468e85d50cba2dd40508a85006e2de4287832307e205fa050c933094a00ec050817d0bfd02861af8933094a084c10a883719620502029ca3d063203c4597813b070a126466e8d1d0bb62e2430585d50cfe175c1af8077126224b449984a505f610b400589e70d6610d450e80a1079e160c2a384fb0a161424542847f08f605641f883f3084a171429580e5021a03ec363863b034e30a4088829b05ce20cc029883081a728f45978077070a0bec084807f0baa066c5ba865d166212ac66c8a851ab600dc5bc83f1064614545ca80d30b85066e2168493021217542eb867f143a19dc1d7850908f612fc47a406180c22cc424f824280e724cc2528e5480c328f418c824501e2002c125401f803e078c0308073070a2084197807f0bae19dc0cd8c9880e701fc2eb867719320e14410832f0baa2dd45b385dd0a42176c5c48625063207ec10f80f11c5225cc54e8b5d007601ca10fc1fb0472087c24881090fa209a466c8c7712460f3c0128b9514ce04d4219845d0b0630142d682db05ea1a1a134cdb5153d07ee1d38493077236d454e4061803e01840f181fb0bc2395a0fdc07f0bc221844318385104217545ba8b6703f6175c33b8c9909220cbc29085db17120c644f88e291b6e03c44f98171074609a41398c77084e0f3c2028b9515be26fc12c813508661b52139c10b01f22b7a134c26518fe20da129c58b0b5d078e00f806103c60e14631882083c701fc2eb867719321244156838510420cbc29085e1063204bc0788e2909b613e40f787dd13d105be10682e711ba325a046c2a70c6d018600f8e5d0632078c4e9835f04a62c5403088f9157a22bc6c180f080c314844898385063217742ea85d70c4a2dd433b8b67075e29e403081c101e2125c58b406186be245448984b30212027403081ff03fa05bc04682690391094e29083850632094c71480f084a7078c4e9835f0a4236d453c8b670bc62dd42eb86751b6e2c5c5ca86cb1579078e1c283351041007e18c802703c6094c139801f13420d7c6da8897074e0c64101401f896614840fa801f0ba218942c98c9f0b6d09ce622825383c60c6401382530a42295470b89a106be36d42908e1713420d7c0848899112e0e1418c8a09111e2d9c2f28b750cc219d46db8a5718b2248c1ff83f1064613745a284f1186e2ee42d0858b08860a7a138c32f04df04041f28c7684d30b9c10682d71b5a0882133c3f11139095e5e68e1a84a70c640978026849723e456142458966090e1af890e847f31dc4698c5902e6244210fc21f153908d624c80f08467178c32f867708da04620c5cc5701ab0e340c5887280eb148403a81f501a9087e66c8b5c83f70cc419a89ae81a710cc561404f86be013a013c1fb01a60f946228899004e083a0d7c43f035d07ee07880d30662087c1198a45107607ea119c0d30a4220ec4c04231988a282210fc0270381083e6508d691a15080e2c984b10382028c1d281bb837632820f9c52103ea36ba0e0c49f0b26365c05185ad07b2070465041ed87e209ba0a0c923186d038e20280e281a7034c078814105a228f42908a55070a12641d7867b0c4a21d4504803b0d2207bc6d78a468283034c1c280f1074e02bc0a081ed1b9a0ddc0f941ed874e02bc0f68e5d147907b60f683351cba26820f6c6790b9e078c00f89a106a614843ef41e39cba28ca0a0ca55134e07b41a983350fbd034e07880d30282078c19889170cee194c18583cf0cea1974082820306be083c502883f1af1083e1af81050662245c33b865306160f3c33a865d0c220e1417d821f142a083c10e8507107e0c7210fc03b0d2207bc0828025016e032c011823d039a074a107c35f06622854098814b1039080e07880d303c60cc448b86770ca60c2c08283cf0cea19741c283a706be080c0558c39005620fc18f420381a60d7c07881e3122e19dc1988653061a148401284cd00761a440fe8203016e008c0e7886684070d7c0a58a171039078e07880d3070a290c0f681950226283c33d86250076290c34881ef1b5e29320a0ca39145e148448b867b0c4a0654501803b0d2207bc6d78a3081a7078c069814103e7) (q (ReplayFast.packedGroup 6 0x42c56181350d961acc2ea85830cfe1b7427381a501f22f7a085c3a1008e32dc07ec205028d033669a8a8507160e9c51e80a9019a2b9c112813b1be60544598814d0d1a2b0a066ca3d005a24cc25280cd1662302c20184ab158604d407e814d09120d244ac8c590b42042c67a40cd947a00b40668ac30716112c18e814d18de09d4014431d828631c2154c3411b020ca427183a1049e383405783e719a232d40c24191832235d214bc14d01f909de1f383db0ff23392131cb7502ae078446d8d5e847f1594632417386820e7c6cc840309560c94025823f02e6321210fc387092610b410f423f873e12ac6cc8c49001e135a11dc4030952107a0c2c3a1008e101c201818483f70e246e68db701e2257457f41e1885a24120d2c3490b5e099c6c041a192b2100c02583df084d05fe0a6868c80d70e4c0a9849500f60be41e783d307a210941f8858f0ab613ec27e869d0d4619145f985f90c1a18e4592806b052e0692092c35f12aa20dc27f825904ca0bdc2db4075807605e403a810c822702dc0d040e3827a12540714109888a0492071c15703c2335a05dc01f1669024e00f8a5a811f0e042598145011e02ec3628bb107c6339a009c109002612b40498239004a038c05c835f0fa2044c2c58bb901b216841798984828304d40fd897e81fb0e2c63740938026024c07e844b0872201c5c940fd94822ce40a084ad128612940128b9501c62b1c219826302260f3c2c1817e8127004c049812b04760caa049c01301fa024c45181c08127004c07e8a5f095a33645068397114e228c0848af314b200dc0128b9501c602e450d843306be098c1e783eb0226160c2c5845d177214e434784f101b2139432e8093047d044e1af8c0505b630dc13b40fd802603f40958113047710e45c9411381fa0cac00940fd802603f421c8149172503f6168801301c62bcc5ca80fd095a336411d831d02263274190411395e63364237818d009a02042ed8b89066210cc154845d111638fc22c8583099a126c282828b0d4a0db430b8669066a23040894335823a0cea198cb5f023a2a9a0a0c13502810cae5ca817c84772e5411d432186422d4a11dcad9023a29a2009c0130696010408484bf0fa2316407c8c770802046c35e83eb066208ec12f832a866307f461b8bdf057a2ee4663432b992e00945da81b7198109ee249827b19b90c9e16d806486432cb45b38a9a863b229c47089711312359c3e88135079e0c061978e3e8027009400984bf02120c040db835f18b231dc06fcc970796037a180c02506be0c0218dc85b010109161228a04862f007c51f43078aca0caa182c4970159086663f8218860731746888c98815b02b464c428181d20a042fa8810822f12fc08b40dd885203742134301820231e462c83dd0b8e096c66042db8b6e0b6c2d64013897e04241af82631ab6004c06ec3cb01b90bc600f8a5085df02ac0f142ed872a08920e2c5b5192e0b940e242e18baa0cbc29442578926095a16ecd8111aa2eda16ac0a90fbd0b4e2db8be10b690b26216813b092a351a163c0e51785096e12d810b09e90b16278881f09f1024e27884f909ba0794191809318b50b0e5b98326857b167c2da42b583de1f720e5c3ef03950abe1e78e0681f30d2407c840718b10ab60cb87e283870cdc0e142a786923602152cbe9003a2f12151c0ab0fc50a7e00f8b2a8533306c15b4295985601fa146c58700fd01c62598070843701dc5ba85c30a162f0210cc7c50432202c10d42198fb608643e6428b86d214120b1c1630c910a26127895a841310cc10442698ac609a207dc0fb124502d618c80b4850f028c60742858ac20f52141c56110bd09fe255883c83670d240d9416d82da2d841ca8aa08437086c3e5427b84f604fc09b8a1884f729245668135169109e60788b0084ef0bcc17a81091aa5037606e840a84db0c94136422f845e125c425426d99ea2d3c1364275965e04fc51e425384a6328c2d7424b808e092c194417d82fa005a134c551174505f6677817d14bd095e24b89ce8497103c19640a18142386a122c02d173506a611e80af0352033a121c0471a5e32dc0574233879e31e2112c02d00bd06160c28094843f38dc70d4209826205441ca84950c36182430385f916ea352a101c1331b2a02020fdc00318dd078e0208964821b009408641d784ae02020cfc6531bd9066e1758522832b124c2168c191b6d05b61c3838b1549028633b8bf30141038e0b680e28317124422c4187886604d46a3417f8b7a02020bec137143505be0ab872e82b70e0428286b108c5051e0b280ee82832e545634127986e1ab2091c42d0b0104660f28200822730dc4aa410d816e008a069c7bf026a0df2034c06909d102862498c8c80eb390410485fe80e30e041f2814703150186258818680bb02cc07540538556075a013c4cd039a075a00fc319003e014c02e8027145e018450280a1148601d4069899d070a00dc03c818d1122223419882fb1c9601c470d8a45024e36a418683d307a2114c22684cf04662ecc1b385f9172a172c27e8a1500aa38cc35080b303ee17bc0754075870a0cc408c83ad00ea19d41e7899d0cba0d7c0848d791c9a0fc450a8421024612ac52240a1874e0c64252820280c3007c029805d145e0c640138061148622ac4ce807506620e14455899d00620634448888d1c96) (ReplayFast.packedGroup 6 0x267a024c001005e02144cc805900ca14846bd8d3f065e01244d4408f80ca19f43068bbd1352125c056861b132a265c1d081ae80930344024408580b2019401cc07f0bae19dc64c849100710166032852107120e9c01780af000201644d38999133e373409e84990cf619f4312860d1822053436d899500bb0844611405980ca14841c483a7005e02bc000823911ca0cbc02e849104ae016463284e308060c643f387e10476109c06087d314961b1c370868507ee0ff41e1852504a2166c3f482690b422ffc2db405d8a420e24732405993fe38a44e84033869201646c0402f806609c40174039847200d62c98ca109b21354051843d02b500ce032852100020e9c0178033134e00e40548995042231ac4d48db70f9219d401a89968073000419783190472023c6c08329080e12fc01c4059880e00e612784e711e100ce03283a700b202a4019403596ea00e2019c521031a000403f85d50bae2dd433b8c6b020200cc6db89b5006a00e619088f2806b034c04289c4806701fc2ea8b75001a1484000887b136e084456788f3052a00d401980390f650166017832f0472093c081402f80ca14841c482af0759000602e80010712148441d81c28003045c0af805d003e0cdc6bd867b0c4a00040788a49003e07cc51a400180ba007c08b815f14b60cdc1c48521075a35ec33c85cf0cf6189433b83d10386152c33a8a49031a227c44d82f900b2297451a82f9099e2b4c0178001132217b202cc18d113e226c5ca8a19043a13ec27e86a10bde28d4017c1f515a608a402c802f05d203aa0bfc1f515a60b1c02c4005879e01741d381f515a6212402c8005041a03940e98d2f03522eda08bc3a700ba045c05783370a420d243ef415f80ba0cdc472411780ba0cdc1c485211af6070c1d6832b0cf103f633f83b281a30e0443c408f865e35344d1408780562562042c9ff156226d2032c05d010a277c03289c7019a267404389e1001626ec21f85930962056a043c05d010a277c00f8bbd13b50216066805d133a01944e38d1d0bae19dc2ea867f074e007c4ed80af05f20e24714808513c2022410f89ac810b0174066899d00ca271c09d8d1d0712347c19785db1712175400f89db05f20e7c4ae89590952100c11d89ad00560f3c04283651c710196032805d133a2174252801f13b6021c4d680d1065e06cc4f08029011e080c4dd40d187120344066408780ca017400f89db094a03f2032c05d13be0e9c4ce885d003e276c03289e109260404043832f022e02a40c684bf0f620a043f24117894a040e1948d8109ce138c203840118f22f7c1f581031809021e02e8c4713bd019602e801f18d6276a02ec08707120174066833700ca1b0414f8a45048a288a032c01f00ba03340328a3f07120a7a032c3a7010e0174252824f0742011c08b80af108a164c258815f07c601920afc24f041d045e043805d0742093c25284b90b26045c1f185b100cb06e42988064822f093c252820e81fb0e8412783810972164c71d824b03961324650408780ba007c0668337177a11a451f405d819a0cdc1d3805d015e007c043822f01fa290c5228a23147e0e1c2168e0b0cea19fc1318671140903f602e8087019a0e9c1178389116d021e02e80cd010e290c51180cd066e007c51f815f140a31b4687817f1429021e043801f166a2bb419b838901fa2a2c016818f047e35dc3468193052d03f600f81d6810f0cdc1c480871a3e23aa043c337010e03f41c48d1f1afa23bc53586750cf200b464a8d1a81fb0cdc6e28274810f0cdc17c8499046a23bc1c4895d14d6021c040844f08a636a41d6821b0ca10176066805d003e0cdc07e8a43147e291470d86770ca60abc18540fd805203340c8805d074e007c08b8b35074207ac0998ac901fa090a0f5c01f166a0cdc0408e3f177e0cac2ec4117803e0cdc09f80811c7e2efc2ec85d7079e13342e786771c36045c59b405d8322007c0af805d03af257459a415f803e257451f405d87120334014813f0102175c33b8337177e38fc1e8854b079e1754006807708de0644041801f074e063417c84a51afa11342e184c502be24e427e88ad0b8a1a842f6860300ba2e54562405d827e02042ea85f700b9057e256817111920e8c0238403172e122419685a103d603ce079842280bb0174001802f1a92321c149815e80bb10cc04085d90b9e17542fb833700aa35b40fb805c83230e9c06680a905c20cdc014819115162814546813f03ad0646014818d066e06440068331027e02042eb80870cee386c4a74331801a2524485432b8b9e0f3c266811683230cdc5218a45092606444af8a150643053418e42e1803e06346358b35147e2a1c49c8935010e2e543658ac4853f0cdc068427581e2011c085406b8262054c61e806a8217256407840cd821609d414f82e1074203345978933094a06ea183cbbd16610b861d380a904ea2a1451e829f019a2cbc5de8b3108c22b9c0ab8df304ef04e40144275988a033400f8d35166908fe564801b15da05446f9407390c601ca0d9c23f036508962b38306834b136c706833f06fe1fe4278856509c63222066c0cd021727641bf801f13b6217425284db04ee3832066c0cd1cba0a7a066cd35019a042c4ae8b30821734d451e8389019a0e9c249842d02162b9c0578d1d05c2347a085c42d092628f41c48933094a))) (q (ReplayFast.packedGroup 6 0x1c11c80b501e2128c043400580020d7c03283a70066004c0028ae7125a24c4597801f1656360457983f1166210b4024801f0276126403b8389000201347148d1d1a3e1acc2ea85db067219fc07e8b890cce11ec17f82fd048e16642a386a080730be403b8d1d01fa1752019c00100720104019818d074e251201cc049007200cc00f8389000e2a8c54385211c5100ce044803900920e240038001074e004c0198e6b14e9022601c800100920e240038089003e023c2908e2915562bcc551408f803e001c0008a8715e62a32044c00700020e9c05080410026042c53b403980920e2401c808f092e399c02480930002034404440938072023c24b80490712001c0028a8f027233742908a84811f01241c48239012600cc290808e8127001c0028001074e004c5374039803e024c05180390091023e0478e648147001c0028a9f177a2a62049c00701122ef45464089803e001c543404980020d7c11c80490082089404483a1065236042718401080e017635e8629047230a402e8bb681130e9c0008013128901261d380010092004c2908065000e024c07882351932007c33d8a0b0c4a00ec34881ef1b5e2922024c00106be08e418b8041044a0124043c3a1065236042718401080e18a402e8bb705c60b5c129405d84720b9416c82528093001c5024033800e00041d3801314d500be27d8cac800f00bc019801f031a020c1d380010a42021c0558049000e0be404481e3166d001e024805d010e00bc2908033071600145988089000e017a024c083006606341d380ab009200bc290800103c602ea02ec087005e1484019805d05f2028c0448a44814700bc29080491485021e0178521009200cc00f818d0716020c11c83a70002021c0558af3166a24ec68e80fb0baa2dd42fb86e3158a0094270806e810f00bc29080d2809302b42c984b10146030401785210962164c0418033031a0e9c0558049000a021c59840ad805e14842c984b1009200cc0c68083074e29140558087892e055c3e18c250b6d00be019818d010600041d380ab03c600bc0668033010e0e2c71480ba805f00040198103060a00bc08b818d0159045e00f8a5c805f000457980cd0066007c1c580931b9a19ec312802e820700cc066818d07160e9c069822f075e19d452182631489034e00f800115e628fa02ec05d00650336019800101a6040c5fd8087065e012408b80410199045e00f8b37092e1f02081c0d30066007c00280870f822cac24b830681a700cc0818305003e063404183a7000202ac06981e314b9034e00f800115e6034a081c033031a020c00083a7062e2bcc522849709620a8a02ec00100ba2bcc0028a3d060a295a069c23903822972068c041069a033611280c18472079a019c03301e20004056c083074e0bba050c03301e1021e03f87c10bba17543128b75042223cc0cc822680e707bc08d4065809e000202ec00505e100ce00083a7002500be51f805d149100161688001803e00bc002800113da268c0668e5b11c900be0178c4500020334017801f000a29445888521003e07d403f8e2d0bba175c54c86250cee06f46e88b5705ce34fc0788593180900be72e8001019a007c0028a5116aa2c4400f83890a4238a407881f50f9e01fc7328e2d041a17742488493153218945ab88dd1ba20e8c00c82e70b6e082c4c2850316da11140d64005847200140178033188a2ef400089af13e60004066830500e62722019c239000a00bc0d28001019a26bc4d089f10a42084403f87c10baa124c5ba89f3010e35aa017c005047200cc19f83291c2a0e9c01782a88067000406685210712268403f85dd0bae093435a8677065e0ca401989f1177a27cc69f802f139100ce00080cd0a420e246e68db7139209fc4f9402f897e00ca002c001019a001411c81a5005a00bc6648a570a422b3c5ba86751b6e295444c8e5480b31b34567402f977a332452a8303093231ac5134005805e001411c8001019a019402c8231065e00040668c45153e148403f85d70cee34fc1378a6e80b308e402c406580b223941184059849e0e840dd402f977a00160178239034a00141978001019a0e9c1c480651132282452a8a570a4201641948d81092610b420384010cea1374271851b0cfe165c16e8dc904a630a417a80ae80cb001403f85d70cee016600080cd1932016454e8493153d01660008491065e0e9c194805916ba00cc1dc4059865e0ca42488001019a148401981fa800b34d400080cd071223945048a5514ae14846bd86770cf218442e784930002291c0668a3303ea00141d8819505660282017c23907120e7c017832f064a016466884db1c1a110c620405980020334290805912ba2a746358e2914dd01664ae8a08805f000406683a70a4225741a482d480030194017801f0002016411c89a300fe175c33b8c99011f124401a405980b20194290802f003e00044f289f70712268c09f8e2919ba03c42498b9513f101660178001003e2704032852113ee01644d887fd01e2279409b82110f9227e425689a311ca0a545c6832f05ce07bc2db808589fe13e202cc01f005e00044f289f7138204dc21980650a4221a41c482391346375413d88e51c52176c4fc832f01e22e2407b8c79079e222c22e84cd0b0613c427c8c0503ca2f7a024c239038100be017800100b202144cc8049011e) (q (ReplayFast.packedGroup 6 0x3fe4768ae681df0a4416f85b5057616b203ec14511da06c40a280ff00fa231c0778b3d028604fc25b41438362253c0a28175097a063403e800d02c60e5c0408c750bae053406a8649065e0d2a077c14501fe05d425e807d118e06c40b180ef06b201fc146833b0ba903be0d88029085a01f40ba814305f2058c1cb8079027e020463a85d5029a2dd450e821b01de2f0428b835081ab00b42e685e310fd01f60d880d5028a058c1cb8029159601f41eb816f062101f646b800d0106063425e82cf00fa01c4564407d868601f2167c333152e2b1207fc1b101aa2b0c0d8814502c60e5c03f85d516ea03fc0a688c716622cbc0ab8ae70c9225341b88b2b1c220cbc1a641b19992058a06ac16305da12dc06a8c5d16ee068a06ac2ed096e04cc087814502c60e5c041894f129623b4598808118ea17540a88b7515de12f406a81b1152e0b3c18142ed82c61b346ba41b198ba35d459e41758106029469e8145828a058c0ba8cc9032105d60ba81631aea178c2eb81a3002d05d60a28163034a005c09981b0828b005c0a28175043e058c09f81b1810217545ba8c5d038505d60b1839717d6053436680fe828b058c176814505aa0a320a2c4b3028a10fc5f5846102ea06c464b42ed85da058c18ec3970aba084411c42ed82c60e5c04182ed002e04fc63a8081029a17545ba8c5d01520c740e0416382c60c84078435185be20a2190c35102c6020c05481fb08c2042c03f85d516ea34c4479832103290d460b1810302c607ec1a2c6cd19ad058e1a88163129a27e20b1c35102c607841aa894d13ed058e0b18351129a272a0b1c351068a276c1a8834506f6040425e821100fe17545c886bf16ea0f74318837119b6102c0b189c086ab313446384af06f231cc4e043518d9a2d9c4f08351006e33c45b389c686a32d9c01b84bd06b234a41b88b870afa053432489ba869b0e5c03c807f0aba175432e8e130a2a370a1a5c3711a510b3e36585d90b9e17545ba83911b0e33141678b8283c334740f085d4868310bc21885c883c319fc5ba839703c10bbe685837105dd0cfe0eb8cd703cd09d62af8561064609d219ecc5d047d078624a842d02ae07844bb8d02854b14b429882a105490cee32e8a97166a0ccc4328bb308ea20e219cc47104410cde64e8b6680a303440f981f50062014219ac1cd02190cc617587dd065a08842898852865b0884285822886570bac2c4432983ea37442858220864b0fa408084ab0cb50c5e2e380ca862304e463a43079152004a182c4bb01b90c0e59a8ac51a622cda17fc4bb1a7a02940828630851f02946d0422b851e08ac637416d81060e440b642fd8816096c6dd42f185f2314a177c4af06f20bbc05283bc85df0d6c25a42c79152288a147c28f058d0b9621f81ac85c7052c50b87bc85870e5c0ab82c319ad03260a885bb019223ca159c13102760942147c151056500e624a803884bb097414742e189aa330a16ec44707990a3e12a828e817f1f4405f42d995f2047457342d78982304a16ac14d17d605ba163c16f04050b061758220856b00b40fa8cca8567055c0d2417d86a2136c1884001800205f2157c001058108ae000822a855300041b042a3800221aa14fc00110d90a5e0008870852b000447042938002262200bc001002d0a2600088a285030004450427f8002229213dc001131909d6000897a84e300044bc426f8002230a131c0011239095e00089a484a7000451542518002286a126c001131d092e0008902848b0004462424380020cea11fc001165908e60008b38846b00044a04231800224f2117c0011285089e0008a5e844b00044c3421f80022d9210ec00114c1080e0008b0883f700044fe41f7800227ba0f9c00116a507ae0008b5883cf00045ad41d780022bea0e9c0011535072e00089708387000459d41c180022baa0ddc001160d06e60008ad68367000453441a980022afa0d2c00115b906660008ada832b00044e1419380022b620c8c001158d063e0008b6082bf00044fa415b80022c6209bc00114b1046e0008b5e822f00045994113800225f2085c00113f5040e00089cc81e300044ee40d3800221ba068c001162503360008b1e8183000458540bb8002275205ac00115c502b60008b1c8147000451b40a18002247a049c00114a5023e0008a40811300044534087800229ca039c001155101960008a7c80bb0004553404980022302019c001117d007e0008aa0803700044d9400b80022832003c00115110016000801315d500060248005000e14840008d071a7d000602480050a420004003800b15e612dc03987dc8017012400283890a42001c7148065003e00047328491074e004c09282b516910016044803300020d7c0438d8107e2001c024800500ba002c24b8065074e004c1c4801b159200e466e4089800200cc043835f1b02101c19484e70076089411c808912aa03640ff8215051102260008033010e0d7c19484e3074200ec112823909b232d428081ac810f001c024800500ba002c24b801f00020d7c032803300760e2411c8b3512762b1471481050d221af4086803903fa1a0c0e783f10226109202ec0010066021c1af8d81080e100419484e3074200ec112823900b9021e00f8b37000200cc00f80fb12760d7c01d82390d221af40fe8041968230a42ff400780020d7c1d380330026) (ReplayFast.packedGroup 6 0x19e0088359011613746d08b4500ce2e42045c02b001200bc522801100fa29745b385e50cc200dc1ac839706460fc425d841e80fb2534008407980220d640158009005e291418389a918ba179433085e30ca6004425e8397152e297403c8a57066601643db8c430a9901e601780b8801300240c6846f072e00440158079058e01f44ce8037017e022c51e40bf929a0ccc1ac80bf0ca608cc18540bf86b2173432f8d8701ca036203cc009085a004405f835900560c1c4a68d6505f211bc1cb8079159e178c2f283670cc2035c4d1810101b30c1c62c8b9107e20f2c19182fd18d1035e0158307129a359456785e50cc2173c2f18653031a11bc1cb837b01b228d406b87b710ca0ccc6c3850707ea0c2c120883481b30c1c15a80e518b22e441e580d58816032617e80e0817f00242378011129a02e40158307134231741ac85e90c4a12f41088a3303ea0ad411080e505ce316406f8b9081730044045c34f129a0c1c26d8d1902fa018e27883db03ca096c1004009802200ac031800900fb253451f406380c6004404181ed05fd002603180090022020c161806b87e20bfa031c02b1446018c26680110106253451484db1a7a00dc51380a5159e178c0cf817480c70044237808309762534029400988de00440418491129a0024029c3591a7a346405284f100ce07f40318e1f01b9002624a802b0022288c1088889110a1244237844b0106002402983591a7a1354052806b0b16041405f406b8b6e0c9c61282a480a711bc041818302de285c0a587f280131334015849501060044510894d1452288c108846f08962894035818302de0f5c50b814b01161aec2f1800909fe081430887fb00a61fd2035c083092211bc27f82050c0a02dc10b826b04b2062417b81290b6611242d14043899a2ee418783cf05b900be6f58011805601ac09b80370022087405c810f050209fc1cb8079011e01f42f185e70bd617e434f804304a6397424a82090ba6216404981c701920fcc1788599059a0f4c0174043805601ac09b801304ae04bc0498333008501f6015807d011d01ae0158011043a02e40ae810f085a0e5c2258d350126035412b808f008601f419785e30bce2fcc305869f00d6040463c8c59097e0f3c1f8800108ba393c240406b843a0a0413f806b04a5035604181e3060e02aa05cc02b0172094c008821d002e038c04740b98056028c01580b90422023a05cc02b04a200440158083011e0c1c054825718ba07d415a85e901ca189411082e7097e325c0b381c880d704c424a806b13cd01f61088c5d11e6336c0ca801302dd0166199830c807f07bc0924011805600fc03e80b904ae00442f18058802312a40158e5d01260d7c082842907d60f3c07d802501120a240418653061e13344aa80d9199a13840558011028902e601580a31cba024c03e813706661804047407d895202e4015808905120e7c2018959069200640d0823b05c216841f581e880b300ac0478c5d16ce016202fc17b0952068202cc25715e604da01fc02b1bd600fc183825700860ccc6358136808700ac0478601014500fe1928deb012600ae015807d1bd600ac03e803f008639840854043805601f4730831d007f0e5c015807d007e010c0ca80f1042201fc2ea814116ea05445bc810318d6057a021c043029a00ac03e803f172a040c68e85d516ea23cc0784043805601f45ca868d005600fc081813b02be0cdc078403f999200b41cb802b00fa08c411a803f03221b2c09a85d50bae31bc5ba8151038203541978315067a31ac05e403f8056020c0548cc9005a0e5c03e8b950382347409d85d50bb231bc5ba85cf029a12a434681171cba0cf405e8d8717660ab2015c307010603fc05581e3187200ac01f8059022d00fe183808301fe02ac0218c39005635c40ff8391023a129411781c1047200fc662805f032213840e14043860e020c07f80ab11f2078c1af8c390056010c0b6822a81ff0414012835b06f637ac2b880ff07ca2d2c06b831681ff03fc2b881571bd6041c1bd8307001a01340ba83cf00fe17542ec85db16ea19545c4830f0616133412185050cd6160c0d881df15e22c1409f8e0e83bf04ec0f0845d1636260c26784d1068106c65818cd716c505d60828b9082af37ac083830715d22cdc62681e1158a23e459a41079bd60c641bd835b020a0094183808301ae041c0a285c705fd05165fa8174820f0d6c18c8107020a009405b817502560cda083cdeb006e0e4418c837b06b6041401284a5028a33140ab8951159623e405b8b3d0276347463785d5029a2dd45bc820d054a035c06583dd07d614e40e7830481af041c6fa80d682eb03140838cc082af00dc1c8815704ee31ba0a2cdeb060e2bbc0a28aed1b820b54095831a828b03fc1838deb15de00dc1c882f9010601fc2ea8b750cba0f1417f8b790a2a315202dc1ef00b60cd430940ff828a23b40a284bb028a0d6c487814506f622a41ad80ff0dae0d1c5ae8aff1662241c5ab416386b612bc48741458106004c05582d1047e075c0f1821103e6058c5bc40ff81fe004c0a282d103ad05160a280ff002611bc168833f02c7178c2eb8081025a04ec0dc88f903d5051604180ff002602ac1ca8005047e055c44081df005604ac63740ff9152051407f81e111da020c0a18b2e828b0d1445488ed129a0b620a1c3e505dd)))) (q (q (ReplayFast.packedGroup 6 0x8f44c582910416085460687ed1032202440d4097806a00ec01281b50026092c1eb8c87007f0a44011c03f04150016002808f002e36ac2ea85f7012e070c04c85dd0c2a041401a803b004a008c0e68cf30181026605880b71242064204bc035011e001400b822f1b5617542fb802502721294009804d037a01d400a81910296041407b8433018e02c408a814d012b00fc2ff408b821a04143488b6f1b09020e00982a9002d01be1298495043900fe01d82150426049a01ec04d002900d6004800b009200f402e835703a612c401a403d8106002401f8013002e001c00580871a3a1774312806b05d609140248221041a0d7c5dd8025003200f4657806e810701ac0ed403f8012004c00b80070016021c68e85dd0c4a177c225813900ee01ac17581b302960b8c21986e903021ed40a9807315e612a400f838f0ce600fc1964069808e397411f805b008e397406881d703ea02bc04980771a3a17742ea85d90c4a19742e780170fba00442858513041a143c69781f300a200c45c08e130646039419781e707e22d32023c069008e016c05a815b01460ccc03b800d0276347471f8bbf0baa17642e78d8701ce01f632e83d307a20ccc17c8263115a0e3c6e1822d0b86384c26f8431050501a6023805b00d209e40e08cab04a501a6023805b00d217542e58d1d011e2e1409b4069808e016c034808f0cba07d400b813705d60ccc6e18b850ba21894008850f045101a6023805b00ee347405785dd0bbe189403481f51956005c00882eb06621f7419481930a260bc4041818e80d3016c68e85d90b9e04ec32e8047017a045c5df8b811c92370a023c05b00d202bc02381c11a3a175433f895d0692070c216849507263722023c0af008e0e8404a814d012e083403b82f900fe17742ea85db0c4a182c03e81f5171e022c0088016811719fc4ae8349040636042168393143a0fc4284848080fb02d402383a1012a053400b819b092a25740664079830a0a9a034c3a1008e016c034820d002e023c05782530146004404a8623029a182c6df849512ba0872034c0af1a5d016e0858e5d03ee00bc03c80090036095c0fd8b95032a04d4219807b031a0be406982a3002e02042ea85d90cba1954034832f0616323c05d84cf12ba057c1c785c309fa016a034c25703f62e540ca81350866095c04085db1712176432a810118ee0f3c03440798012040c00d802f03f60e8c0858e5d03ee03c400b8257015e02ec09f808105d617743128083032a052c17183310132192c60682f70f72096403c81f103f201f4197883681070e8c0bc862b1c8101f609d8bbe80f300244ae801a805f39740fb810b005e005a038c3d107a61712017c2f904ae01dc1c9842d01a60a8c09f80810baa17642ed865d086a287432a8b8909f600bc0c6806900b70f441e985c50bda1b1c074805a80d30c2c187845d065e13342c18c0509e213e417a811880b70f3c0808c791c0e34ac088832f02be0fc46ee87f0805f0be412b8077027e03c404085d5143a13ec2ed8b890c1610d42ee862501a60a8c0818495048e0bac0cd83d107a60cb40d3815510a900b600482d114dd009e00482d1153d005600a802d00122a2c7178238802b0024016801505a200bc54e800900ba0dec0348a75141e01fc2ee862500b60834321861514fe2a5453682eb0fba01c415f898b0b060a442828027041501c60048a7f00ba283c0e8888b079e05d2034c0091152017202dc00900ba2a5461188a914e900be0168015005e089c36f8013037607bc3ee8016805f38bc016401585a200bc02d803b002a0da4348806906be02b4113807f0bba175433f8625002606ec1498225007607bc0fe81ff00ce010410f839300e21a0c04a8025006d01c610f8199086e054c0828ca9090101060ff81fd01f6010200ac06906be02b40f582f9002606ec14982250076089c03b859500fe17742ea8625002e04140128b9f05d610a421381ef006e0fac1e582c1065a066428988e30b86087c21583a3002901a61bd809e80b7002401782d100ba2a741bd834706ba0f240048a0f00ba22a46c583cf037e1334029402f85a200bc2488e2f03d612a4012821f05f2016c11340678a220b0400b405b8726004c0dd835f0526089401d8bbb173e02b403f85d50cfe00dc0cc88e30a12071a01bc07f0bba18940fe81ef00761af405b810d0d06016c0e784cd002e13c41608c5100d100be00484bb00b900b6004810b06f62bd44da402b9a520dc4685400980e201e403388a9097a00dc004802b005e269c1cb802d056a180462e80e5065e17946f58a970cc2036452d402f805e019a038c067001200ac04180711485019e03c8deb00f20024015808300ce050c516406780ce00ac04180790012050c521406780f20024015808300ce050c5264067805601f40048a6300ce01e203ec037042201e4004802b19ae17a431282c1002207bc03e89a709762534092407d8422335c2f48625058207bc03c8083095e345c60b8125014901e601580890512002472a822680d702ac18380a8806f00dc01580a2806f00ac01b80091472019e0418142806f00240158a39005f020c038401183ea0b02004c011010601e41ac828f005600240178a45002201f452e8b670bca19842f18653006e01e41ac839701060b4452b8067079e022c26e806b0645022e27884cd061d) (q (ReplayFast.packedGroup 6 0xccc0fa803105f606341c185fd0052172c328805700b2318405984cf079e114469583f1063e197c1b384fd00e217b4075824905d20afa014cb890bfa01ec2168333006206341c1865d02c202743db846b0a2a0fc423a82231a5630fc17483cf011a1172011c44b0026016c04883a1016e008c0c781c300c602840664023802602441d080b7092200a4011806303e5008e1d082f90896004c02d811700ee005c0ad813f00fe07d42ee85d50bb6189430a8a1d17120ca41738101130a301416982df0b06082c70783cf004500a6048807d0051018e1a98bc909b6018c27c40298896004c02d83a106d20e0c014813f00fe175432e80a9057208fa054c0bd177e151472487b680fb112c009805b006210b403b8369002e04fc03f85dd0baa17642ed86251c26173c32a8b89015201f46558cb906520cbc17383150006048c602407d85f600c403b80db0bee06a415c80d106662efc6c3830b016601f2054c8ff012302dc1b48491074a002c05d80a9012203d205dc13f002d02a617c8073006a112c0178077010217742ea8625143a00d4054800700ca0ca41738c9705a6086205bc36907460e6c1cf801d0163006c15c80f4803700d400d8333001600c40038cb900c9028665581e6813701340344075849e041a033c50f0f6d002e005806711da033a033c07501d20e3c04d80d300ce002c45480d700620ccc1ac8ad30b9a172c329865d1a720fc400584bd06160f3c08084208137002c050809b02c603ea050c4c70015026e04d83cf001637ac0658075021e02840058deb0d26195418784cd0976014a050c9e7027a03b204dc175001501d64a6800a806f12f46394015802e005405d801500ea00da04ac24f022501d600283cf031a028c09c83e100a220ec4454037802a02b40518035014200ec01281b5000a0f3c0c68d1d05921764066865507d20144185832f00822e7a00ac01507ca001414b829f1ca9005600a805b000a0f3c01a803b031a04f401283eb020a0fa40da8051012a375471f85d50bb60cbc2fb8b89173e333401b807502960314058809b027a10cc0c38d49190e11740cb82ab0fd5026e01a8295008100de0c6813d01ca00141f48051079e0b246ea85dd0c4a00d401d8e3f065e2e7c0f78025036a09340e18331006e069204ac08f0136025410e409b806a063400283e900a204f41e7803b092a279c54986970d320cbc312860d173e07bc6df861b05820534128820d013602dc0868371040e04a204ac03500760d7c5cf8089004a06d407b86bd03fa2d0404a40e5800a0f3c01a803b11022eec1808051802e004404983e503ae07ac09c80810bb62e2400883cf13ce079c0e5882b01ea01a41af804103390046049800381ea001411f800303ce01440eb80af002204ac096864f0371014600b80510102068c08c81b880a317642e7823f0006079c00281f701ea257406881f500a1000e237823f000a07dc08a81d7000606e400b81190222039208cc0f5027e19bc0f540e5847e04540eb800503ee02042ec85cf0bba189425f80e503e600c45d38b8081cb12fc07a81b902ca04745db4051847e00140fb81f300a22e040728e68800704540eb846f047e00140fb8119010217743128615097e000c14880d103ea047410581010045047607a820d042a0ce2001c23f022a075c08c800503ee047404085d90b9e17542fb81eb190e000c0888c7b00a904760e5882b041d04660998016822b08fc0088139002d00460c68005015e07dc07a80810bba17542ec86250cba173c08a80d1002e0044175820d045234bc287851303e601440188b8101ca0c8c197883e822b00140fb811183ea0342004c00914d9043e0048a008217002413741078012091207fc009151503ee0048a0e81eb00240e940f1801206ca076c009140d03a60048a0a81c7002455140e1801222f206fc00914f1036600489aa81af00244ca40d380122812067c0091411032e0048a10818f002454840bf80122a3a043c009010d02e60048a8481570024552409f80122a3204cc00914ed01ce0048072812f002454f408b80122a1a041c00915310196004806480cf00245014061801229ea02ec00914fd013e0048a9c80930024540403f80120172019c0090091007e0048032803b002400f401b8012006a005c0090015001e0048006800b00fc01a803b003a004c027814b021a07340958005016a02042ee86150115001601a803b003a004c027814b021a01d400b8005007e02dc0128105019608f40e6804d002a04ac175807f0bba176c31286150c86182c15b82bf0ae6018404580cc80c30a44175814b021e04ac24a819b034e05340ac815506120a6c1b88639013617c410680ed04fa088201fc01d006a004c027814b020a00ec086804d002a005c002825305d601d4051821d007e0d7c2128495085a0e4c30783c1173e0fc433f862103de11ec0338228807f041401a803b1212008e0e681771b09007667680b1003a2dc401a803b004a06d407a8005002601340308015020a033c11e802304a6022412882b3002e0bac01f8299190d008e0308035009a00540418105019e08f467680b1003a2dc401d8025036a03d40028017010217542fb809705d6262c1488099052a008a04cc04d00c2005400b8005006a020c0408105019e03d45b88ced003a02c42ea85f7012e0bac0098d49029e) (ReplayFast.packedGroup 6 0x13401b823880070c6400180118702052400083e5096604041c68465004210ea001c12f000608e411f808f0202004c00c8333002e04fc6ea8e3f0baa0f3c32e8e431a55000e0978013003200c400083190046040400880d1000632e41ee832f01aa3162008c023000212fc080801300320c64655800d015a004400b807b006a04fc32080ee804704bc051800106322fe4113821d085a004c00c81f501260ccc1448089020212fc03d8b890d3e00f4095803f003e06ac01980230d2a116c1e785831a56099c2d6403f897e006400081b703aa26141698c97099a0b7c1328c7f180e2e6201ec01300320ccc000831917f200c40e282e700aa17442e586250cba08a40338220804b009472e8050804f3114028402584a6009400c81c1195602d2012c319004e001401283cf04a6005c03f8d59037e176c19784cd1712041434883e503760aa400283cf0496240401e82c50406073c216818b01b9001e04a8006807b0104003403b80d2001a01bc047000d00d60a380068067368c003402f9b02001a016c6dd000d00ae4ae8006805334bc00340278076001a010c16b000d00761d0800680370e74003400f825e07ca005c079000d0026003841712a5001e003800b0012003c45484bb1b160f3c6f5894d004e0b240144007800e003e0078009095e0f941ac802a801f0024476804f001603fc01e8019001e038c655805c801f006c004c009007e00cc0838e54801300d4003c0091cba03d4004800f072610b4237800b003201dc17c801d092212540438017027e01ac04085dd0baa18942e180070202007c1738020803f261464b82bd1a4e072200ec009001e002c00c8007003e0d2400e8cab00c9007e216801f18f20f3c00b813f1a8d007e00382f9003e042c1c9842d00ee021c03f8d9d0bba17542ed86250b8610d45c484fb048e01c42a386d906560086194806480130dec35f80190016003c216802d085a00bc1e7839906b20084225807f0bb62e2401b828b0b06116c00484bd17b100de2ed8b890bb219542ee86150c4a177c2ea842d099a00dc22d813f017e176432a8059018d00de1c980770a8e00dc17c800d00b20bc41e8843501c2018404584fb0a5607d41948af70b8234b40ec403780ee020c06f80b91c2607d419481d9056202fa017c35900420dec03f85d90bb619545c4845908ae04fc2c18505099a0c3c05f402d86b2008400584db02fa0f3c016828b0b0601b422b402d86b20dec1dd82d70149008624880231a51003e0058019001e00840398359005a0c5404b402d813e32ac0244021801e006400580011bd6021c0108e5d01e9008668e85d90caa173c2ea865d02760e3c01883331706361c71f87b700b2001c23580e70a961aa426f81f50d11003e010800f1bd60072007c001003200b4053806512b2003c1fd80f5001600040438d1d0bb219540258403069200cc03a839f008a00bc01b82a1053a010c13684a90c6613e201bc00b002e021c68e85dd0c4a00da017c00b0002021c09d844b0f7600bc0a540458016005c4ac800f07f603d400080871a3a17743128291005e00de078800703ea0cc2017c349006601d4000844b00be0422016c001014a1ada010c0ab00e6006e35b837b006e029200cc019002a00b414f829700b61b9400c8015005a052402d40199bd60d6447d84bb005e014a000cdeb000200cc00c8173003a0dfc0584019800203d400d8c6b003900460ad81a9071e1b2c42983630bb219542ea865d006201646558c6104ea3862000c0190042000400c8cd9094a0a7c0ee81f5053e0a244ae8bc904e2151400840018002008400c4001879e006412a826119b212941008169053e07740fa81bd023e0894000801705120abc03f85dd0bb618945c482210596117200cc019080a05c425688c90746011424180571309011600c840502e212b446483a30c2e06b456f82590a060a1a00cc95d00c605c4256806f119212242d083a30a4e109c17a87c711ba01140798019090e11042218bb900fa13b426582690b6d018e0378171095a12241d1848708823364031851d19d2316427684ef0b6e3384134406382e212b446483a300de121c220844319d20fac29c806317723382031c4ad02e20e8c24384410886232403784890b4203dc67483eb0a72018c272882f0f8e01f6061825c80df05c425684890b420e8c464827280c70bcc17a882f0a4d015e17982f515bd014e1bd8bcb014a0efa016c10306f62bd406c4021805a2ca41ac852f04c20954010820109ed00860168d3b06b20db429b826109d235442018021094d00b6016825f097614d42d1825505ee16d2016c359005e23ea011c0b7004600b4017c35911520e640808c7907ba31640648d92805b008c1cc839d016e124401680278132002c09d8d3d014a009c0178052805b008c1cc839d016e124424a8029801600a406c844b005a014c004802f899a0c4c4454029809a029460b4023889602dc01180910052080c04d8014805302dc011806f01220da4216844b005200bc00283cf05a2014400b813f1baa222c2ed84cd1712326a014c44b0135008e011808f01220e8409b80a30122004c1d080b700c6024c05b821d0896004c02d83330062024413f828106e2005c0808cb30002094403d80290cb2199402b407b866600c432b866300af318445a846a8053190c312807b085a))) (q (ReplayFast.packedGroup 4 0x12442c185b6800b00840048381003a0f9400280af05ca002a004c00d069200bc2038401005a138c00e8003000e00640028e6f0c52002409082da801b0084006804d015e00a4106803b0472089c3e780ac801b003400b84a50006001c01680231c0d005e00681c1002a013400e80af001606bc01d8238801b34d4010805100560d2401783f1001a08dc13d8e6f12020e4c14480af001600e423e8224801b000c0038e550042005c1298841004200ac00180071caa005c101839304a601dc0dd8d35005a138c1a4802f0802048420383f100a20be400e80fd001a124416d8628802f005402680af0052083401d8017015a089c6d581f50c3e0b02010c003000e00b41a484e709c600bc2008407004200b427383490002004c12a8535097e0c9c1008084804703e41ee84e709c600865ef81211809003601b81ba800739740018051004a0034010808905123952010c015009a00dc113400d8006009400a804d0042003472e8051195600dc056400d80060094013844b002a01dc17d8333001a0e3c01885d50bb219742e786550f6e34e46c38c61061a130c073854b004500c66d58016804301fc06082310006009400a807705f617542ec865d0b9e195472e8051071e0ccc6c38c61061a34e4073854b099e00842258023881210d41424021802a) (q (ReplayFast.packedGroup 2 0x600280031cba07cc0008279002a013413880071caa00dc08d400180060014007800500220014001813705f2045c00980190002063c03b811b0202056c0fa807f0bba17542ec85db0c4a185450e85cf17120ca417380bb00120f3c00584bf18ee007c197803e80170f3c0fa8bfd02fd002621684591c1e) (ReplayFast.packedGroup 0 0x801b128d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23416 : (runProg 6 (evenMask 217) (s23416,get4 s23416 0) p23416).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5895 := (m.poolC false [15] [24, 58] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5934 := (m.poolC false [46] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h2 h8 h38 h54 h55 h74 h85 h86 h108 h116 h118 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u22 := (R u86 Z1095 86)
  have u88 := (R u118 (R u86 (R u85 Z1125 85) 86) 118)
  have u82 := (R u118 (R u86 (R u85 Z1128 85) 86) 118)
  have u94 := (R u118 (R u86 (R u85 Z1130 85) 86) 118)
  have u70 := (R u118 (R u86 (R u85 Z1131 85) 86) 118)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u119 := (R u55 Z2806 55)
  have u120 := (R u128 (R u118 (R u116 Z2896 116) 118) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s23416 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5084 u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1036 u82 82) u88 88),(R Z6886 u70 70),(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,(R u108 Z2198 108),Z3460⟩,⟨⟨(R (R (R Z272 u2 2) u22 22) u38 38),(R Z6040 u70 70),(R (R (R Z272 u2 2) u22 22) u38 38),(R (R (R Z272 u2 2) u22 22) u38 38)⟩,⟨(R u27 Z1404 27),(R Z7090 u82 82),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2408,Z3708⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z6318,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7453,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u118 (R u86 Z2798 86) 118),(R Z4028 u8 8)⟩,⟨⟨Z771,Z6581,Z771,Z771⟩,(R u118 (R u101 Z1939 101) 118),(R Z3155 u117 117),Z4564⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5179 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R Z6932 u70 70) u82 82),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,(R u108 Z2271 108),Z3547⟩,⟨⟨Z388,(R Z6069 u70 70),Z388,Z388⟩,⟨(R u85 Z1493 85),Z7137,(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2463,Z3756⟩,⟨⟨(R Z665 u69 69),(R Z6377 u82 82),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1788,(R (R Z7633 u88 88) u94 94),Z1788,Z1788⟩,(R u55 Z2869 55),(R Z4112 u124 124)⟩,⟨⟨Z796,(R Z6721 u70 70),Z796,Z796⟩,(R u101 Z1997 101),(R u128 Z3247 128),Z4672⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5934,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1331 u10 10),(R (R Z6974 u70 70) u88 88),(R Z1331 u10 10),(R Z1331 u10 10)⟩,(R u101 Z2313 101),Z3602⟩,⟨⟨(R u74 Z501 74),Z6138,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1553,(R (R Z7332 u88 88) u94 94),Z1553,Z1553⟩,(R u128 Z2481 128),Z3840⟩,⟨⟨(R Z694 u10 10),(R Z6463 u88 88),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u116 Z1847 116),(R Z7689 u94 94),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u57 Z2949 57),(R Z4244 u124 124)⟩,⟨⟨Z823,Z6770,Z823,Z823⟩,(R Z2063 u120 120),Z3339,(R Z4767 u8 8)⟩⟩,⟨⟨⟨Z177,Z5990,Z177,Z177⟩,⟨(R u91 Z1384 91),(R Z7011 u70 70),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2365,Z3645⟩,⟨⟨(R u91 Z558 91),Z6264,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1596 91),(R (R Z7399 u82 82) u88 88),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2618 u52 52),Z3880⟩,⟨⟨Z750,(R Z6510 u94 94),Z750,Z750⟩,⟨(R u37 Z1879 37),Z7771,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 (R u27 Z3015 27) 57),(R Z4460 u124 124)⟩,⟨⟨(R u27 Z953 27),(R Z6824 u88 88),(R u27 Z953 27),(R u27 Z953 27)⟩,(R u108 Z2154 108),Z3382,(R (R Z4879 u8 8) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5107,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 Z1079 85),(R Z6891 u70 70),(R u85 Z1079 85),(R u85 Z1079 85)⟩,Z2211,Z3470⟩,⟨⟨(R Z324 u8 8),(R Z6044 u70 70),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1425 91),(R Z7110 u88 88),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2431,Z3721⟩,⟨⟨(R u108 Z609 108),Z6329,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1726,Z7463,Z1726,Z1726⟩,(R u55 Z2808 55),(R Z4044 u8 8)⟩,⟨⟨Z775,Z6608,Z775,Z775⟩,(R u55 (R u37 Z1961 37) 55),(R (R Z3180 u54 54) u64 64),Z4584⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z5189 u120 120),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z6937 u70 70),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,(R (R u108 Z2275 108) u124 124),Z3568⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z6078 u70 70),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1506,Z7147,Z1506,Z1506⟩,(R u128 (R u108 Z2467 108) 128),Z3763⟩,⟨⟨(R Z670 u69 69),(R (R Z6451 u88 88) u94 94),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1814,(R (R Z7638 u88 88) u94 94),Z1814,Z1814⟩,(R u57 Z2927 57),Z4144⟩,⟨⟨Z805,(R Z6726 u70 70),Z805,Z805⟩,Z2028,(R u128 Z3300 128),Z4708⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5957,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1365 27),(R (R Z6983 u70 70) u94 94),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u101 Z2322 101),Z3615⟩,⟨⟨(R u74 Z508 74),Z6149,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u27 Z1560 27),(R Z7337 u88 88),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u121 Z2516 121),Z3859⟩,⟨⟨(R u74 Z710 74),(R Z6471 u88 88),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z7699 u94 94),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u57 Z2953 57),Z4372⟩,⟨⟨Z828,Z6783,Z828,Z828⟩,Z2086,Z3347,(R (R Z4795 u8 8) u120 120)⟩⟩,⟨⟨⟨Z186,Z5996,Z186,Z186⟩,⟨(R u91 Z1389 91),Z7060,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2379,Z3654⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R Z6294 u82 82),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨Z1617,(R Z7425 u88 88),Z1617,Z1617⟩,(R Z2646 u119 119),(R Z3979 u8 8)⟩,⟨⟨Z754,(R Z6516 u94 94),Z754,Z754⟩,(R u101 Z1889 101),(R (R (R Z3073 u44 44) u52 52) u64 64),Z4488⟩,⟨⟨(R u91 Z979 91),(R Z6833 u94 94),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u108 (R u74 Z2158 74) 108),Z3388,(R (R Z4900 u8 8) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5114,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u55 Z1158 55),(R Z6896 u70 70),(R u55 Z1158 55),(R u55 Z1158 55)⟩,(R u108 Z2253 108),Z3489⟩,⟨⟨Z336,(R (R Z6055 u70 70) u88 88),Z336,Z336⟩,⟨Z1447,(R Z7119 u94 94),Z1447,Z1447⟩,Z2435,Z3743⟩,⟨⟨Z621,(R (R Z6357 u82 82) u94 94),Z621,Z621⟩,⟨Z1759,(R Z7522 u82 82),Z1759,Z1759⟩,(R u55 Z2815 55),Z4072⟩,⟨⟨Z780,Z6653,Z780,Z780⟩,(R u37 Z1971 37),(R u128 (R u118 Z3195 118) 128),Z4616⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5529 u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z6948 u70 70) u82 82) u94 94),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u37 Z2284 37),Z3574⟩,⟨⟨Z406,Z6112,Z406,Z406⟩,⟨Z1513,(R Z7296 u94 94),Z1513,Z1513⟩,(R u128 (R u108 Z2473 108) 128),Z3792⟩,⟨⟨Z675,(R Z6455 u88 88),Z675,Z675⟩,⟨Z1819,(R Z7647 u88 88),Z1819,Z1819⟩,(R u121 Z2939 121),Z4172⟩,⟨⟨Z811,Z6739,Z811,Z811⟩,(R (R Z2037 u8 8) u38 38),(R u128 (R Z3313 u124 124) 128),(R Z4744 u8 8)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z5969,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R u27 Z1372 27),(R Z6992 u70 70),(R u27 Z1372 27),(R u27 Z1372 27)⟩,Z2341,Z3632⟩,⟨⟨Z512,Z6236,Z512,Z512⟩,⟨(R u27 Z1571 27),(R Z7347 u94 94),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2561,Z3863⟩,⟨⟨Z726,(R Z6476 u88 88),Z726,Z726⟩,⟨(R u116 Z1856 116),(R Z7718 u94 94),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u121 Z2978 121),Z4392⟩,⟨⟨Z898,Z6788,Z898,Z898⟩,Z2122,Z3357,(R Z4831 u8 8)⟩⟩,⟨⟨⟨Z191,Z6000,Z191,Z191⟩,⟨(R u27 Z1396 27),Z7073,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2383,Z3663⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R Z6305 u94 94),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R Z1631 u64 64),(R Z7435 u94 94),(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R (R (R u116 Z2694 116) u120 120) u124 124),(R Z3996 u8 8)⟩,⟨⟨Z759,Z6540,Z759,Z759⟩,(R u101 Z1895 101),(R u57 Z3106 57),Z4516⟩,⟨⟨Z990,Z6842,Z990,Z990⟩,Z2170,Z3434,(R (R Z5051 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5139,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1206,(R Z6923 u70 70),Z1206,Z1206⟩,(R u108 Z2262 108),Z3512⟩,⟨⟨(R Z350 u69 69),(R Z6064 u70 70),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1470,Z7128,Z1470,Z1470⟩,Z2450,Z3749⟩,⟨⟨Z643,(R Z6369 u82 82),Z643,Z643⟩,⟨Z1765,(R Z7531 u82 82),Z1765,Z1765⟩,(R u55 Z2824 55),Z4092⟩,⟨⟨Z787,(R Z6716 u70 70),Z787,Z787⟩,(R u101 Z1985 101),(R u55 Z3225 55),(R Z4640 u124 124)⟩⟩,⟨⟨⟨Z113,(R Z5770 u120 120),Z113,Z113⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6953 u70 70) u82 82),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u101 Z2304 101),Z3593⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z6125 u94 94),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1523,Z7301,Z1523,Z1523⟩,(R u128 Z2477 128),Z3833⟩,⟨⟨Z685,(R Z6459 u88 88),Z685,Z685⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z7661 u88 88),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u121 Z2945 121),Z4212⟩,⟨⟨Z818,Z6764,Z818,Z818⟩,Z2059,Z3317,(R Z4755 u8 8)⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),(R Z5981 u88 88),(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨(R u91 Z1380 91),(R Z7001 u70 70),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2351 u38 38),Z3639⟩,⟨⟨(R u91 Z544 91),(R Z6249 u94 94),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1585 91),Z7362,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u118 (R u116 Z2578 116) 118),Z3873⟩,⟨⟨Z734,(R Z6502 u94 94),Z734,Z734⟩,⟨(R u116 (R u108 Z1861 108) 116),Z7742,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u121 Z2982 121),Z4432⟩,⟨⟨(R (R Z909 u2 2) u22 22),(R Z6819 u88 88),(R (R Z909 u2 2) u22 22),(R (R Z909 u2 2) u22 22)⟩,(R u108 Z2144 108),Z3375,(R Z4852 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z6010,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z1400 27),(R Z7085 u82 82),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2401,Z3691⟩,⟨⟨(R u108 Z598 108),Z6313,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7444,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R (R (R u116 Z2699 116) u120 120) u124 124),(R Z4012 u8 8)⟩,⟨⟨Z765,Z6570,Z765,Z765⟩,(R u101 Z1933 101),(R u121 Z3137 121),(R Z4544 u124 124)⟩,⟨⟨(R Z1013 u52 52),Z6851,(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R Z2193 u44 44),Z3443,(R Z5069 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5087,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 (R u85 Z1069 85) 86),(R (R Z6887 u70 70) u82 82),(R u86 (R u85 Z1069 85) 86),(R u86 (R u85 Z1069 85) 86)⟩,(R u108 Z2201 108),Z3462⟩,⟨⟨Z300,(R Z6041 u70 70),Z300,Z300⟩,⟨(R u91 Z1421 91),(R (R Z7107 u88 88) u94 94),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2420,Z3713⟩,⟨⟨(R u74 Z605 74),Z6320,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7455,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u118 (R u86 Z2799 86) 118),(R Z4032 u8 8)⟩,⟨⟨Z772,Z6583,Z772,Z772⟩,Z1958,Z3158,Z4572⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5182,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1223 u22 22),(R (R Z6934 u70 70) u88 88),(R Z1223 u22 22),(R Z1223 u22 22)⟩,(R (R u108 Z2272 108) u124 124),Z3548⟩,⟨⟨Z397,(R Z6070 u70 70),Z397,Z397⟩,⟨(R Z1496 u94 94),Z7139,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u128 Z2464 128),Z3757⟩,⟨⟨(R Z666 u69 69),(R Z6381 u82 82),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1791,(R (R Z7634 u88 88) u94 94),Z1791,Z1791⟩,(R u57 Z2918 57),Z4116⟩,⟨⟨(R Z799 u8 8),(R Z6722 u70 70),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u101 Z1999 101),(R Z3263 u119 119),(R Z4696 u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5953 u70 70),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u74 Z1349 74),(R (R Z6976 u70 70) u88 88),(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R u101 Z2316 101),Z3603⟩,⟨⟨(R u74 Z504 74),Z6139,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1554 27),(R Z7333 u88 88),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u57 Z2490 57),Z3841⟩,⟨⟨(R u74 Z698 74),(R Z6464 u88 88),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u108 Z1849 108),(R Z7691 u94 94),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u57 Z2950 57),Z4248⟩,⟨⟨Z825,Z6771,Z825,Z825⟩,Z2064,Z3340,(R Z4777 u8 8)⟩⟩,⟨⟨⟨Z179,Z5992,Z179,Z179⟩,⟨(R u91 Z1385 91),(R Z7022 u70 70),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2376,Z3647⟩,⟨⟨Z560,Z6269,Z560,Z560⟩,⟨(R u91 Z1597 91),(R Z7403 u82 82),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u116 Z2623 116),Z3881⟩,⟨⟨Z751,(R Z6513 u94 94),Z751,Z751⟩,⟨(R u37 Z1880 37),Z7782,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 (R u91 Z3038 91) 121),Z4464⟩,⟨⟨(R u91 Z967 91),(R Z6829 u94 94),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u108 Z2155 108),Z3384,(R (R Z4885 u8 8) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5109,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R Z6892 u70 70),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,Z2222,Z3472⟩,⟨⟨Z326,(R (R Z6046 u70 70) u82 82),Z326,Z326⟩,⟨(R u91 Z1426 91),(R Z7112 u88 88),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2432,Z3722⟩,⟨⟨(R u108 Z610 108),Z6330,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R (R Z1734 u2 2) u38 38),(R (R Z7504 u82 82) u88 88),(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,(R u55 Z2810 55),(R Z4048 u8 8)⟩,⟨⟨Z776,Z6609,Z776,Z776⟩,(R u37 Z1962 37),(R u128 (R u118 Z3186 118) 128),Z4588⟩⟩,⟨⟨⟨Z88,(R Z5191 u124 124),Z88,Z88⟩,⟨Z1254,(R Z6938 u70 70),Z1254,Z1254⟩,Z2276,Z3569⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z6105,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1507,Z7158,Z1507,Z1507⟩,(R u108 Z2468 108),Z3780⟩,⟨⟨Z671,(R (R Z6452 u88 88) u94 94),Z671,Z671⟩,⟨Z1815,(R Z7643 u88 88),Z1815,Z1815⟩,(R u57 Z2929 57),Z4148⟩,⟨⟨Z806,Z6733,Z806,Z806⟩,(R (R Z2033 u8 8) u38 38),(R u128 Z3306 128),(R (R Z4712 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5965,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1367 27),(R (R Z6984 u70 70) u94 94),(R u27 Z1367 27),(R u27 Z1367 27)⟩,Z2329,Z3616⟩,⟨⟨(R u74 Z509 74),Z6233,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u27 Z1565 27),(R Z7338 u88 88),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R Z2537 u117 117),Z3860⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z6473 u88 88),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u108 Z1853 108),(R Z7700 u94 94),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 Z2954 57),Z4376⟩,⟨⟨Z829,Z6784,Z829,Z829⟩,(R u121 Z2093 121),Z3351,(R Z4815 u8 8)⟩⟩,⟨⟨⟨Z188,Z5997,Z188,Z188⟩,⟨(R u91 Z1390 91),(R Z7070 u88 88),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2380,Z3656⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z6301 u88 88),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨Z1620,(R Z7426 u88 88),Z1620,Z1620⟩,(R u116 Z2676 116),(R Z3980 u8 8)⟩,⟨⟨Z755,Z6534,Z755,Z755⟩,(R u101 Z1890 101),(R (R Z3076 u44 44) u52 52),Z4496⟩,⟨⟨(R u91 Z980 91),(R Z6834 u94 94),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u108 (R u74 Z2159 74) 108),Z3390,Z4908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5134 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1186 85),(R Z6917 u70 70),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u108 Z2254 108),Z3491⟩,⟨⟨(R Z347 u69 69),(R (R Z6056 u70 70) u88 88),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1450,(R Z7120 u94 94),Z1450,Z1450⟩,Z2437,Z3745⟩,⟨⟨Z639,(R Z6362 u82 82),Z639,Z639⟩,⟨Z1760,(R Z7523 u82 82),Z1760,Z1760⟩,(R u55 Z2816 55),Z4080⟩,⟨⟨Z781,Z6656,Z781,Z781⟩,(R u55 (R u37 Z1972 37) 55),(R u128 (R u118 Z3198 118) 128),Z4624⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5585 u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6949 u70 70) u82 82),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u37 Z2285 37),Z3579⟩,⟨⟨(R u1 Z417 1),(R Z6113 u82 82),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1516,Z7297,Z1516,Z1516⟩,(R u108 Z2474 108),Z3823⟩,⟨⟨Z679,(R Z6456 u88 88),Z679,Z679⟩,⟨Z1822,(R Z7652 u88 88),Z1822,Z1822⟩,(R u121 Z2940 121),(R Z4176 u120 120)⟩,⟨⟨Z814,Z6740,Z814,Z814⟩,Z2044,(R u128 (R Z3314 u120 120) 128),(R (R Z4747 u8 8) u120 120)⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z5970,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨(R u27 Z1377 27),(R Z6993 u70 70),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2342,Z3633⟩,⟨⟨(R u27 Z518 27),(R Z6237 u82 82),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1572 27),(R Z7348 u94 94),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R (R Z2563 u52 52) u54 54),Z3864⟩,⟨⟨Z728,(R Z6494 u94 94),Z728,Z728⟩,⟨(R u116 (R u108 Z1858 108) 116),Z7733,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u121 Z2979 121),Z4416⟩,⟨⟨(R (R Z904 u2 2) u22 22),(R Z6796 u82 82),(R (R Z904 u2 2) u22 22),(R (R Z904 u2 2) u22 22)⟩,Z2134,Z3359,(R (R Z4834 u8 8) u120 120)⟩⟩,⟨⟨⟨Z192,Z6005,Z192,Z192⟩,⟨(R u27 Z1397 27),Z7074,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2388,Z3670⟩,⟨⟨(R u74 Z592 74),(R Z6306 u94 94),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u128 Z1642 128),(R Z7436 u94 94),(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R (R (R u116 Z2695 116) u120 120) u124 124),(R Z4000 u8 8)⟩,⟨⟨Z760,Z6548,Z760,Z760⟩,(R u101 Z1898 101),(R u57 Z3112 57),Z4528⟩,⟨⟨Z1000,Z6843,Z1000,Z1000⟩,Z2181,Z3437,Z5059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5145 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1208,(R Z6924 u70 70),Z1208,Z1208⟩,(R u108 Z2264 108),Z3514⟩,⟨⟨(R Z352 u69 69),(R Z6065 u70 70),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1473 u21 21),Z7129,(R Z1473 u21 21),(R Z1473 u21 21)⟩,(R (R Z2460 u44 44) u64 64),Z3750⟩,⟨⟨Z644,(R Z6370 u82 82),Z644,Z644⟩,⟨Z1773,(R Z7534 u82 82),Z1773,Z1773⟩,(R u55 Z2827 55),Z4096⟩,⟨⟨Z789,(R (R Z6717 u70 70) u82 82),Z789,Z789⟩,(R u101 Z1986 101),(R Z3234 u64 64),Z4644⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5894,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z6971 u70 70) u88 88) u94 94),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u101 Z2307 101),Z3596⟩,⟨⟨(R u65 Z450 65),Z6134,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1524 u22 22),Z7302,(R Z1524 u22 22),(R Z1524 u22 22)⟩,(R u128 (R u108 Z2478 108) 128),Z3835⟩,⟨⟨Z686,(R Z6460 u88 88),Z686,Z686⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z7662 u88 88),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,Z2946,Z4216⟩,⟨⟨Z819,(R Z6767 u88 88),Z819,Z819⟩,(R Z2060 u120 120),Z3319,(R Z4756 u8 8)⟩⟩,⟨⟨⟨Z173,(R Z5982 u88 88),Z173,Z173⟩,⟨(R u91 Z1381 91),(R Z7003 u70 70),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2353 u38 38),Z3641⟩,⟨⟨(R u91 Z548 91),Z6257,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1586 91),Z7371,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u118 (R u116 Z2579 116) 118),Z3874⟩,⟨⟨Z737,(R Z6503 u94 94),Z737,Z737⟩,⟨(R u108 Z1862 108),Z7743,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u57 (R u27 Z3003 27) 57),Z4444⟩,⟨⟨(R u27 Z941 27),(R Z6820 u88 88),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u108 Z2145 108),Z3376,(R (R Z4855 u8 8) u120 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z6011,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z1401 27),(R Z7086 u82 82),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2403,Z3694⟩,⟨⟨(R u108 Z600 108),Z6314,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7445,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u55 (R u37 Z2712 37) 55),(R Z4016 u8 8)⟩,⟨⟨Z766,Z6571,Z766,Z766⟩,(R u118 (R u101 Z1934 101) 118),(R u121 Z3138 121),Z4548⟩,⟨⟨(R Z1014 u52 52),Z6857,(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R Z2194 u44 44),Z3445,Z5071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5105,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u86 (R u85 Z1070 85) 86),(R (R Z6889 u70 70) u88 88),(R u86 (R u85 Z1070 85) 86),(R u86 (R u85 Z1070 85) 86)⟩,(R u108 Z2203 108),Z3463⟩,⟨⟨(R Z322 u8 8),(R Z6042 u70 70),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1422 91),(R Z7108 u88 88),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2429,Z3716⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z6325,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7456,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R (R u118 (R Z2800 u117 117) 118) u120 120),(R (R Z4036 u8 8) u120 120)⟩,⟨⟨Z773,Z6605,Z773,Z773⟩,(R u37 Z1959 37),Z3168,(R Z4576 u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z5187 u120 120) u124 124),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z6935 u70 70) u94 94),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,(R (R u108 Z2273 108) u124 124),Z3550⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z6071 u70 70),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1501,Z7140,Z1501,Z1501⟩,Z2465,Z3760⟩,⟨⟨(R Z668 u69 69),(R (R Z6449 u88 88) u94 94),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1812,(R (R Z7635 u88 88) u94 94),Z1812,Z1812⟩,(R u57 Z2924 57),Z4124⟩,⟨⟨(R Z801 u8 8),(R Z6723 u70 70),(R Z801 u8 8),(R Z801 u8 8)⟩,(R Z2009 u119 119),(R u128 Z3293 128),(R Z4700 u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5954 u70 70),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1355 u82 82) u94 94),(R (R Z6977 u70 70) u88 88),(R (R Z1355 u82 82) u94 94),(R (R Z1355 u82 82) u94 94)⟩,(R u101 Z2317 101),Z3613⟩,⟨⟨(R u74 Z506 74),Z6140,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u27 Z1558 27),(R Z7334 u88 88),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u57 Z2493 57),Z3854⟩,⟨⟨Z701,(R Z6469 u88 88),Z701,Z701⟩,⟨(R u116 Z1850 116),(R Z7692 u94 94),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u57 Z2951 57),Z4252⟩,⟨⟨Z826,Z6773,Z826,Z826⟩,(R u57 Z2067 57),Z3341,(R Z4785 u8 8)⟩⟩,⟨⟨⟨Z180,Z5993,Z180,Z180⟩,⟨(R u91 Z1387 91),Z7053,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2377,Z3649⟩,⟨⟨Z565,Z6273,Z565,Z565⟩,⟨(R u91 Z1598 91),(R (R Z7423 u88 88) u94 94),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u116 Z2624 116),Z3885⟩,⟨⟨Z752,(R Z6514 u94 94),Z752,Z752⟩,⟨(R u37 Z1885 37),Z7803,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 (R u91 Z3040 91) 121),Z4472⟩,⟨⟨(R u91 Z971 91),(R Z6830 u94 94),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u108 (R u74 Z2156 74) 108),Z3385,(R (R Z4886 u8 8) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z5112 u124 124),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z1148,(R Z6893 u70 70),Z1148,Z1148⟩,(R u108 Z2250 108),Z3475⟩,⟨⟨Z332,(R (R Z6053 u70 70) u88 88),Z332,Z332⟩,⟨(R u91 Z1428 91),(R Z7113 u88 88),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2433,Z3724⟩,⟨⟨(R u108 Z611 108),Z6332,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R Z1735 u2 2) u38 38),(R (R Z7514 u82 82) u94 94),(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,(R u55 Z2811 55),Z4052⟩,⟨⟨Z777,Z6610,Z777,Z777⟩,(R u37 Z1969 37),(R u128 Z3187 128),Z4604⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5192,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6940 u70 70),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u37 Z2278 37),Z3570⟩,⟨⟨(R Z404 u88 88),Z6109,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1510,(R Z7293 u82 82),Z1510,Z1510⟩,(R u128 Z2471 128),Z3782⟩,⟨⟨Z673,(R Z6453 u88 88),Z673,Z673⟩,⟨Z1817,(R Z7644 u88 88),Z1817,Z1817⟩,(R u121 Z2931 121),Z4152⟩,⟨⟨Z808,(R Z6736 u88 88),Z808,Z808⟩,(R (R Z2034 u8 8) u38 38),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R Z4716 u120 120)⟩⟩,⟨⟨⟨Z141,Z5966,Z141,Z141⟩,⟨(R u27 Z1368 27),(R (R Z6986 u70 70) u94 94),(R u27 Z1368 27),(R u27 Z1368 27)⟩,Z2330,Z3619⟩,⟨⟨(R u74 Z510 74),Z6234,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u27 Z1566 27),(R Z7344 u94 94),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2541,Z3861⟩,⟨⟨Z724,(R Z6474 u88 88),Z724,Z724⟩,⟨(R u116 Z1854 116),(R Z7706 u94 94),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u57 Z2955 57),Z4380⟩,⟨⟨Z830,Z6785,Z830,Z830⟩,Z2112,Z3352,(R (R Z4822 u8 8) u120 120)⟩⟩,⟨⟨⟨Z189,Z5998,Z189,Z189⟩,⟨(R u91 Z1393 91),(R Z7071 u94 94),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2381,Z3658⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z6302 u88 88),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R Z1628 u64 64),(R Z7428 u88 88),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u116 Z2683 116),(R Z3984 u8 8)⟩,⟨⟨Z757,Z6536,Z757,Z757⟩,(R u101 Z1891 101),(R (R (R Z3077 u44 44) u52 52) u64 64),(R Z4500 u120 120)⟩,⟨⟨(R u91 Z982 91),Z6839,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u74 Z2161 74),Z3432,Z4910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5137,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1188 85),(R (R Z6920 u70 70) u88 88),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u108 Z2256 108),Z3495⟩,⟨⟨(R Z348 u69 69),(R (R Z6058 u70 70) u94 94),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1457,(R Z7122 u94 94),Z1457,Z1457⟩,Z2439,Z3746⟩,⟨⟨Z640,(R Z6364 u82 82),Z640,Z640⟩,⟨Z1761,(R Z7525 u82 82),Z1761,Z1761⟩,(R u55 Z2819 55),Z4084⟩,⟨⟨Z783,(R Z6713 u70 70),Z783,Z783⟩,(R u37 Z1973 37),(R u118 Z3201 118),Z4632⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5613 u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6950 u70 70) u82 82),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u37 Z2290 37),Z3589⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z6121 u88 88),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1519,Z7298,Z1519,Z1519⟩,(R u128 Z2475 128),Z3824⟩,⟨⟨Z680,(R Z6457 u88 88),Z680,Z680⟩,⟨Z1825,(R Z7654 u88 88),Z1825,Z1825⟩,(R u121 Z2941 121),Z4184⟩,⟨⟨Z815,Z6742,Z815,Z815⟩,Z2055,(R u128 (R (R Z3315 u120 120) u124 124) 128),(R Z4751 u8 8)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),(R Z5973 u82 82),(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨(R u91 Z1378 91),(R Z6995 u70 70),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2345,Z3635⟩,⟨⟨(R u27 Z522 27),(R Z6245 u88 88),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1580 91),Z7353,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u118 (R u116 Z2568 116) 118),Z3866⟩,⟨⟨Z731,(R Z6497 u94 94),Z731,Z731⟩,⟨(R u108 Z1859 108),Z7735,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2980 121),Z4424⟩,⟨⟨(R (R Z906 u2 2) u22 22),(R Z6798 u82 82),(R (R Z906 u2 2) u22 22),(R (R Z906 u2 2) u22 22)⟩,(R (R Z2140 u10 10) u44 44),Z3372,(R Z4838 u8 8)⟩⟩,⟨⟨⟨Z193,Z6006,Z193,Z193⟩,⟨(R u27 Z1398 27),Z7076,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2389,Z3689⟩,⟨⟨(R u74 Z593 74),Z6310,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u128 Z1651 128),(R Z7438 u94 94),(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R (R u116 Z2696 116) u120 120),(R Z4004 u8 8)⟩,⟨⟨Z761,Z6552,Z761,Z761⟩,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R u57 Z3118 57),Z4536⟩,⟨⟨Z1001,Z6848,Z1001,Z1001⟩,Z2188,Z3439,Z5061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5153 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1210,(R Z6926 u70 70),Z1210,Z1210⟩,(R u108 Z2267 108),Z3545⟩,⟨⟨Z384,(R Z6066 u70 70),Z384,Z384⟩,⟨(R u85 Z1487 85),Z7131,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R (R Z2461 u44 44) u64 64),Z3752⟩,⟨⟨Z647,(R Z6371 u82 82),Z647,Z647⟩,⟨Z1786,(R Z7540 u82 82),Z1786,Z1786⟩,(R u55 Z2830 55),Z4104⟩,⟨⟨Z790,(R (R Z6719 u70 70) u88 88),Z790,Z790⟩,(R u101 Z1988 101),(R u128 Z3240 128),Z4648⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5895,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1307,(R (R Z6972 u70 70) u88 88),Z1307,Z1307⟩,(R u101 Z2310 101),Z3598⟩,⟨⟨(R u74 Z497 74),Z6135,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1525 u22 22),(R Z7310 u82 82),(R Z1525 u22 22),(R Z1525 u22 22)⟩,(R u108 Z2479 108),Z3837⟩,⟨⟨Z687,(R Z6461 u88 88),Z687,Z687⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z7673 u88 88),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u57 Z2947 57),Z4224⟩,⟨⟨Z820,(R Z6768 u94 94),Z820,Z820⟩,(R Z2061 u120 120),Z3321,(R Z4757 u8 8)⟩⟩,⟨⟨⟨Z174,(R Z5984 u88 88),Z174,Z174⟩,⟨(R u91 Z1382 91),(R Z7004 u70 70),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R Z2354 u38 38),Z3642⟩,⟨⟨(R u91 Z554 91),Z6261,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1591 91),Z7372,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2594,Z3875⟩,⟨⟨Z739,(R Z6504 u94 94),Z739,Z739⟩,⟨(R u116 Z1863 116),Z7754,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u57 (R u27 Z3012 27) 57),Z4452⟩,⟨⟨(R u27 Z945 27),(R Z6821 u88 88),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u108 (R u74 Z2147 74) 108),Z3378,(R Z4857 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),(R Z6030 u70 70),(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R u27 Z1402 27),(R Z7087 u82 82),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2404,Z3696⟩,⟨⟨(R u74 Z602 74),Z6316,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7447,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u55 (R u37 Z2714 37) 55),(R Z4020 u8 8)⟩,⟨⟨Z768,Z6572,Z768,Z768⟩,(R u101 Z1936 101),(R u121 Z3143 121),Z4556⟩,⟨⟨(R u116 Z1025 116),Z6858,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R Z2195 u44 44),Z3446,Z5072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5106,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u86 (R u85 Z1073 85) 86),(R (R Z6890 u70 70) u94 94),(R u86 (R u85 Z1073 85) 86),(R u86 (R u85 Z1073 85) 86)⟩,(R u108 Z2205 108),Z3469⟩,⟨⟨(R Z323 u8 8),(R Z6043 u70 70),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1423 91),(R Z7109 u88 88),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2430,Z3718⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z6326,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7462,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u55 Z2807 55),(R (R Z4040 u8 8) u124 124)⟩,⟨⟨Z774,Z6606,Z774,Z774⟩,(R u37 Z1960 37),(R (R Z3179 u54 54) u64 64),(R Z4580 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5188 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z6936 u70 70),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,(R (R u108 Z2274 108) u124 124),Z3564⟩,⟨⟨(R Z401 u70 70),(R Z6072 u70 70),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1504,Z7146,Z1504,Z1504⟩,(R u108 Z2466 108),Z3762⟩,⟨⟨(R Z669 u69 69),(R (R Z6450 u88 88) u94 94),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1813,(R (R Z7637 u88 88) u94 94),Z1813,Z1813⟩,(R u57 Z2925 57),Z4140⟩,⟨⟨(R Z803 u8 8),(R Z6725 u70 70),(R Z803 u8 8),(R Z803 u8 8)⟩,Z2011,(R u128 Z3294 128),Z4704⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5955 u70 70),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z1362 27),(R (R Z6982 u70 70) u94 94),(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u101 Z2320 101),Z3614⟩,⟨⟨(R u74 Z507 74),Z6145,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u27 Z1559 27),(R Z7335 u88 88),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u57 Z2499 57),Z3858⟩,⟨⟨(R u74 Z704 74),(R Z6470 u88 88),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1851,(R Z7697 u94 94),Z1851,Z1851⟩,(R u57 Z2952 57),Z4276⟩,⟨⟨Z827,(R Z6781 u88 88),Z827,Z827⟩,(R u57 Z2076 57),Z3343,(R Z4788 u8 8)⟩⟩,⟨⟨⟨Z184,Z5994,Z184,Z184⟩,⟨(R u91 Z1388 91),Z7058,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2378,Z3653⟩,⟨⟨Z570,(R Z6293 u82 82),Z570,Z570⟩,⟨Z1606,(R Z7424 u88 88),Z1606,Z1606⟩,(R u116 Z2630 116),(R Z3976 u8 8)⟩,⟨⟨Z753,(R Z6515 u94 94),Z753,Z753⟩,(R (R u37 Z1888 37) u38 38),(R u121 (R u91 Z3041 91) 121),Z4476⟩,⟨⟨(R u91 Z977 91),(R Z6831 u94 94),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u108 Z2157 108),Z3386,(R (R (R Z4898 u8 8) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5113,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u55 Z1157 55),(R Z6895 u70 70),(R u55 Z1157 55),(R u55 Z1157 55)⟩,(R u108 Z2251 108),Z3488⟩,⟨⟨Z334,(R (R Z6054 u70 70) u88 88),Z334,Z334⟩,⟨(R Z1446 u124 124),(R Z7118 u94 94),(R Z1446 u124 124),(R Z1446 u124 124)⟩,Z2434,Z3742⟩,⟨⟨Z618,(R (R Z6353 u82 82) u88 88),Z618,Z618⟩,⟨(R (R Z1737 u2 2) u38 38),(R (R Z7517 u82 82) u94 94),(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,(R u55 Z2813 55),Z4056⟩,⟨⟨Z778,Z6612,Z778,Z778⟩,(R u55 (R u37 Z1970 37) 55),(R u118 Z3192 118),(R Z4608 u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5340,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z6947 u70 70) u82 82) u88 88),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u37 Z2281 37),Z3572⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z6110,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1512,(R Z7295 u88 88),Z1512,Z1512⟩,(R u108 Z2472 108),Z3783⟩,⟨⟨Z674,(R Z6454 u88 88),Z674,Z674⟩,⟨Z1818,(R Z7646 u88 88),Z1818,Z1818⟩,(R u121 Z2938 121),Z4164⟩,⟨⟨Z809,Z6738,Z809,Z809⟩,(R (R Z2035 u8 8) u38 38),(R u128 (R (R Z3312 u120 120) u124 124) 128),(R Z4724 u124 124)⟩⟩,⟨⟨⟨Z161,Z5968,Z161,Z161⟩,⟨(R u27 Z1369 27),(R (R Z6987 u70 70) u94 94),(R u27 Z1369 27),(R u27 Z1369 27)⟩,Z2333,Z3620⟩,⟨⟨(R u74 Z511 74),Z6235,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u27 Z1570 27),(R Z7345 u94 94),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2551,Z3862⟩,⟨⟨Z725,(R Z6475 u88 88),Z725,Z725⟩,⟨(R u108 Z1855 108),(R Z7707 u94 94),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u57 Z2956 57),Z4384⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z6787,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z2117,Z3353,(R Z4827 u8 8)⟩⟩,⟨⟨⟨Z190,Z5999,Z190,Z190⟩,⟨(R u27 Z1395 27),Z7072,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2382,Z3661⟩,⟨⟨(R Z590 u44 44),(R Z6303 u88 88),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1629 u64 64),(R Z7429 u88 88),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u116 Z2689 116),(R Z3988 u8 8)⟩,⟨⟨Z758,Z6538,Z758,Z758⟩,(R u101 Z1894 101),Z3105,Z4508⟩,⟨⟨Z989,Z6840,Z989,Z989⟩,(R u74 Z2162 74),Z3433,Z4911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5138,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1199 u88 88) u119 119),(R (R Z6921 u70 70) u94 94),(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,(R u108 Z2260 108),Z3510⟩,⟨⟨(R Z349 u69 69),(R Z6062 u70 70),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1469 u21 21),(R Z7123 u94 94),(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2444,Z3747⟩,⟨⟨Z642,(R Z6365 u82 82),Z642,Z642⟩,⟨Z1762,(R Z7526 u82 82),Z1762,Z1762⟩,(R u55 Z2821 55),Z4088⟩,⟨⟨Z784,(R Z6715 u70 70),Z784,Z784⟩,(R u55 (R u37 Z1974 37) 55),Z3211,(R Z4636 u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5713 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6951 u70 70) u82 82),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u37 Z2291 37),Z3591⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z6122 u88 88),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1521 u22 22),Z7299,(R Z1521 u22 22),(R Z1521 u22 22)⟩,Z2476,Z3830⟩,⟨⟨Z681,(R Z6458 u88 88),Z681,Z681⟩,⟨Z1831,(R Z7655 u88 88),Z1831,Z1831⟩,(R u121 Z2943 121),Z4188⟩,⟨⟨Z817,Z6743,Z817,Z817⟩,(R Z2058 u120 120),(R u128 (R (R Z3316 u120 120) u124 124) 128),(R Z4754 u8 8)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z5974 u82 82),(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R u91 Z1379 91),(R Z6996 u70 70),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2350 u38 38),Z3637⟩,⟨⟨(R u27 Z531 27),(R Z6247 u88 88),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1584 91),Z7354,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u116 Z2570 116),Z3868⟩,⟨⟨Z733,(R Z6501 u94 94),Z733,Z733⟩,⟨(R u116 Z1860 116),Z7736,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2981 121),Z4428⟩,⟨⟨(R (R Z908 u2 2) u22 22),(R (R Z6818 u88 88) u94 94),(R (R Z908 u2 2) u22 22),(R (R Z908 u2 2) u22 22)⟩,(R (R Z2141 u10 10) u44 44),Z3373,(R Z4842 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z6009,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z1399 27),Z7077,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2392,Z3690⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z6312,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z7439 u94 94),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,(R (R (R u116 Z2698 116) u120 120) u124 124),(R Z4008 u8 8)⟩,⟨⟨Z764,Z6569,Z764,Z764⟩,(R u101 Z1932 101),(R u121 Z3132 121),(R Z4540 u120 120)⟩,⟨⟨Z1003,Z6850,Z1003,Z1003⟩,(R Z2191 u44 44),Z3441,Z5063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5171,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1219,(R Z6927 u70 70),Z1219,Z1219⟩,(R (R u108 Z2270 108) u124 124),Z3546⟩,⟨⟨Z386,(R Z6067 u70 70),Z386,Z386⟩,⟨(R u85 Z1488 85),Z7132,(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R u108 Z2462 108),Z3754⟩,⟨⟨Z648,(R Z6372 u82 82),Z648,Z648⟩,⟨Z1787,(R Z7541 u82 82),Z1787,Z1787⟩,(R u55 Z2831 55),(R Z4108 u120 120)⟩,⟨⟨Z793,(R (R Z6720 u70 70) u94 94),Z793,Z793⟩,(R u101 Z1995 101),(R u128 Z3241 128),(R Z4660 u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5918,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1330 u10 10),(R (R Z6973 u70 70) u88 88),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u101 Z2311 101),Z3599⟩,⟨⟨(R u74 Z498 74),Z6137,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1526 u22 22),(R Z7312 u82 82),(R Z1526 u22 22),(R Z1526 u22 22)⟩,(R u128 (R u108 Z2480 108) 128),Z3839⟩,⟨⟨Z691,(R Z6462 u88 88),Z691,Z691⟩,⟨(R u108 Z1846 108),(R Z7688 u94 94),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 Z2948 57),Z4228⟩,⟨⟨Z822,Z6769,Z822,Z822⟩,(R Z2062 u120 120),Z3337,(R (R Z4764 u8 8) u120 120)⟩⟩,⟨⟨⟨Z175,(R Z5985 u94 94),Z175,Z175⟩,⟨(R u91 Z1383 91),(R Z7010 u70 70),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2355 u38 38),Z3644⟩,⟨⟨(R u91 Z557 91),Z6262,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1592 91),Z7383,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u55 Z2606 55),Z3876⟩,⟨⟨Z749,(R Z6509 u94 94),Z749,Z749⟩,⟨(R u116 (R u108 Z1864 108) 116),Z7770,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4456 u120 120)⟩,⟨⟨(R u27 Z947 27),(R Z6823 u88 88),(R u27 Z947 27),(R u27 Z947 27)⟩,(R u74 Z2150 74),Z3380,(R (R Z4864 u8 8) u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u8 8) u22 22) u38 38),(R Z6038 u70 70),(R (R (R (R Z270 u2 2) u8 8) u22 22) u38 38),(R (R (R (R Z270 u2 2) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1403 27),(R Z7089 u82 82),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2406,Z3701⟩,⟨⟨(R u74 Z603 74),Z6317,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7448,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u118 (R u86 Z2797 86) 118),(R Z4024 u8 8)⟩,⟨⟨Z770,Z6577,Z770,Z770⟩,(R u118 (R u101 Z1937 101) 118),(R u121 Z3144 121),Z4560⟩,⟨⟨(R u116 Z1035 116),Z6869,(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u108 Z2197 108),Z3456,Z5074⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23416 ok23416)
