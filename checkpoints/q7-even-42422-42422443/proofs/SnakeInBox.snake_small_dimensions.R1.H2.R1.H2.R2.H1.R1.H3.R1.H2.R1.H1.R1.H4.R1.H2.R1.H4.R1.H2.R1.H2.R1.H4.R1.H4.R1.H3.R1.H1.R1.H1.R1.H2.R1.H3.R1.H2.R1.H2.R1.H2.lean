import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s26711 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139648178307096) (lf 57349) (lf 57349)) (node (lf 99517145063557) (lf 12013600776) (lf 99517145063557) (lf 99517145063557)) (node (lf 7121298999747529801888) (lf 8707854071681992327180) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 111830139851395718072385586) (lf 129756331606096) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 122891) (lf 109964048269376) (lf 122891) (lf 122891)) (node (lf 1062952877965025444) (lf 1062947929088426016) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 117661972979858) (lf 8781713106670514438158) (lf 117661972979858) (lf 117661972979858)) (node (lf 141304224768221) (lf 9445804952201567518828) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 828750302635278472) (lf 8486340029205837201436) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564851) (lf 990866690986377224) (lf 1564851) (lf 1564851)) (node (lf 53332690001951) (lf 1153052355081388052) (lf 53332690001951) (lf 53332690001951)) (lf 1157564758855778496)) (node (node (lf 122606352326807) (lf 7084387488397454164012) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557187741) (lf 846753699786293260) (lf 106115557187741) (lf 106115557187741)) (node (lf 6913040425) (lf 8191291205416773091360) (lf 6913040425) (lf 6913040425)) (lf 3440961))) (node (node (node (lf 872488965) (lf 139648446742556) (lf 872488965) (lf 872488965)) (node (lf 11342766243) (lf 12013633548) (lf 11342766243) (lf 11342766243)) (node (lf 15503794311) (lf 936826793187508238) (lf 15503794311) (lf 15503794311)) (node (lf 2007157) (lf 8781532981377116962864) (lf 2007157) (lf 2007157))) (node (node (lf 10604372102) (lf 138552693194836) (lf 10604372102) (lf 10604372102)) (node (lf 1071953480082833550) (lf 16577822828) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1761491) (lf 882793492458504212) (lf 1761491) (lf 1761491)) (lf 9445872510601273245884)) (node (node (lf 18143888236557) (lf 9298167905236374257692) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120639513) (lf 6493992579054663139336) (lf 8120639513) (lf 8120639513)) (node (lf 53332690051105) (lf 8707655920994969059354) (lf 53332690051105) (lf 53332690051105)) (lf 3326221)) (node (node (lf 8191210140077751713934) (lf 8412616116499787612212) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7084401006900703232156) (lf 9445426597056309575692) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8120770601) (lf 120957285662756) (lf 8120770601) (lf 8120770601)) (lf 3244369))) (node (node (node (lf 882795696314450053) (lf 123156577386536) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 89462576903014139050622984) (lf 1062947927880466446) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1646729) (lf 8117288046444081840142) (lf 1646729) (lf 1646729)) (node (lf 16443547829) (lf 8191291225207982391364) (lf 16443547829) (lf 16443547829))) (node (node (lf 46732801155093) (lf 138555109113976) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751766697) (lf 1112518864292118608) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101239497) (lf 14898937876) (lf 15101239497) (lf 15101239497)) (lf 2105473)) (node (node (lf 51129237020685) (lf 9372080983420424912926) (lf 51129237020685) (lf 51129237020685)) (node (lf 105016045559963) (lf 8117414143935113560072) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101304993) (lf 8781713113267584204826) (lf 15101304993) (lf 15101304993)) (lf 3277083)) (node (node (lf 106113677910169) (lf 8412724209487914467392) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575599) (lf 8707601870102859120652) (lf 12953575599) (lf 12953575599)) (node (lf 138554371768492) (lf 8117504231320823922724) (lf 138554371768492) (lf 138554371768492)) (lf 3342687))) (node (node (node (lf 9740205152082650513412) (lf 138550008840236) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59926672416805) (lf 129750358917140) (lf 59926672416805) (lf 59926672416805)) (node (lf 1810573) (lf 140747018862606) (lf 1810573) (lf 1810573)) (node (lf 8523833403) (lf 9445723872015111913552) (lf 8523833403) (lf 8523833403))) (node (node (lf 14429708439) (lf 9297915703657241051164) (lf 14429708439) (lf 14429708439)) (node (lf 33538661720085) (lf 76974940848136) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241869851) (lf 1071964470836232212) (lf 6241869851) (lf 6241869851)) (lf 70926889394241)) (node (node (lf 990895282853224588) (lf 9371846801737359360040) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 33539064438813) (lf 9445732839631948070920) (lf 33539064438813) (lf 33539064438813)) (node (lf 130307497681061) (lf 130852622024736) (lf 130307497681061) (lf 130307497681061)) (lf 3309873)) (node (node (lf 1351717) (lf 9372081006510169096264) (lf 1351717) (lf 1351717)) (node (lf 106115691421873) (lf 8781442889593360089100) (lf 106115691421873) (lf 106115691421873)) (node (lf 909361) (lf 129754184122416) (lf 909361) (lf 909361)) (lf 3416479)))) (node (node (node (node (lf 286727) (lf 95667980976156) (lf 286727) (lf 286727)) (node (lf 125906229502117) (lf 936847137911209992) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445602264933327044768) (lf 8781650055176219508748) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2007251) (lf 130856648556636) (lf 2007251) (lf 2007251))) (node (node (lf 1206988890263601156) (lf 138551351017536) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1433647) (lf 999897534573559844) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 10334978068) (lf 51132995510293) (lf 51132995510293)) (lf 141304224719085)) (node (node (lf 85232590957988797898440714) (lf 9298023790048298139676) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564823) (lf 84671522357256) (lf 1564823) (lf 1564823)) (node (lf 105785658228184424664186910) (lf 8117288053041151606810) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 3252619)) (node (node (lf 87421577519247) (lf 9298023798844391161900) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399599773) (lf 1062926485121302540) (lf 103916399599773) (lf 103916399599773)) (node (lf 8121016393) (lf 8191345248612301635616) (lf 8121016393) (lf 8121016393)) (lf 3195205))) (node (node (node (lf 1409392645) (lf 117658348077086) (lf 1409392645) (lf 1409392645)) (node (lf 11745419427) (lf 990890333708189708) (lf 11745419427) (lf 11745419427)) (node (lf 15436677254) (lf 1152999578522517518) (lf 15436677254) (lf 15436677254)) (node (lf 8121131061) (lf 8707800048277673082928) (lf 8121131061) (lf 8121131061))) (node (node (lf 1812111379) (lf 136353804124246) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 17181335680) (lf 1450033) (lf 1450033)) (node (lf 14967038163) (lf 1071944679626637332) (lf 14967038163) (lf 14967038163)) (lf 115457138711704186634616894)) (node (node (lf 33537051025429) (lf 9150620974244193681436) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711622837) (lf 96766150443016) (lf 16711622837) (lf 16711622837)) (node (lf 70925010313297) (lf 8117450182627737239578) (lf 70925010313297) (lf 70925010313297)) (lf 3260687)) (node (node (lf 35736342749209) (lf 8265006138411358617658) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298010295745849426076) (lf 6936696424625011425292) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1941613) (lf 140748495257636) (lf 1941613) (lf 1941613)) (lf 3359063))) (node (node (node (lf 10134560903) (lf 138549740404776) (lf 10134560903) (lf 10134560903)) (node (lf 101716705222821) (lf 1153057303823384590) (lf 101716705222821) (lf 101716705222821)) (node (lf 745551) (lf 9445453619753585475598) (lf 745551) (lf 745551)) (node (lf 1040503) (lf 8191345268403510935620) (lf 1040503) (lf 1040503))) (node (node (lf 83418980840616371656237060) (lf 7379409283991684235292) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105564995961004) (lf 999920075568562268) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295834777) (lf 936845484885409812) (lf 14295834777) (lf 14295834777)) (lf 70927023841345)) (node (node (lf 103914654638235) (lf 9371720700947792756776) (lf 103914654638235) (lf 103914654638235)) (node (lf 855787295844221082) (lf 8191237149027105013768) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 17248821409) (lf 7231862355198526914592) (lf 17248821409) (lf 17248821409)) (lf 3490079)) (node (node (lf 123708011454621) (lf 9298276011418640646208) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819325087) (lf 103363488743436) (lf 12819325087) (lf 12819325087)) (node (lf 69826438324271) (lf 8191345250811324891172) (lf 69826438324271) (lf 69826438324271)) (lf 3359091))) (node (node (node (lf 110511187370119) (lf 105565196386356) (lf 110511187370119) (lf 110511187370119)) (node (lf 59927477723173) (lf 1112477079225761818) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436465167) (lf 8117414147233648443406) (lf 5436465167) (lf 5436465167)) (node (lf 139654890217658) (lf 8781713142954398154832) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 13745439023113) (lf 7084324429206577840156) (lf 13745439023113) (lf 13745439023113)) (node (lf 134702859460773) (lf 8781280757807751200776) (lf 134702859460773) (lf 134702859460773)) (node (lf 68725987057749) (lf 1062963868517138452) (lf 68725987057749) (lf 68725987057749)) (lf 8657838145)) (node (node (lf 18144022421519) (lf 9371900844932887904296) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738221977629) (lf 6051171644292049518604) (lf 35738221977629) (lf 35738221977629)) (node (lf 134705543946405) (lf 8117360113933724549152) (lf 134705543946405) (lf 134705543946405)) (lf 3408183)) (node (node (lf 88255274414894044227608610) (lf 9372062998708729348180) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 141300197744817) (lf 7674728317161321299980) (lf 141300197744817) (lf 141300197744817)) (node (lf 1056877) (lf 122058407919676) (lf 1056877) (lf 1056877)) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 109961632350236) (lf 1106053) (lf 1106053)) (node (lf 8412526040113757855906) (lf 1112518859460280328) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 55531042054213) (lf 9445804899425009385484) (lf 55531042054213) (lf 55531042054213)) (node (lf 2023603) (lf 140752387571806) (lf 2023603) (lf 2023603))) (node (node (lf 94568470126724) (lf 125357748158536) (lf 94568470126724) (lf 94568470126724)) (node (lf 131403519221927) (lf 13154803780) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295916741) (lf 990876586591076372) (lf 14295916741) (lf 14295916741)) (lf 141304224653501)) (node (node (lf 102815008776339) (lf 9150485866255372320796) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076653869361316282518) (lf 8781343808202534502408) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139653010940118) (lf 8707601877799440515098) (lf 139653010940118) (lf 139653010940118)) (lf 3211529)) (node (node (lf 122608365592731) (lf 9372062976718496792620) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557138589) (lf 84671790792716) (lf 106115557138589) (lf 106115557138589)) (node (lf 827465) (lf 8707863089876363362336) (lf 827465) (lf 827465)) (lf 3342661))) (node (node (node (lf 4630683653) (lf 138549069316126) (lf 4630683653) (lf 4630683653)) (node (lf 15503515783) (lf 1112518859728715788) (lf 15503515783) (lf 15503515783)) (node (lf 5436416069) (lf 7231817309306648477710) (lf 5436416069) (lf 5436416069)) (node (lf 7852564533) (lf 8781641067768174051376) (lf 7852564533) (lf 7852564533))) (node (node (lf 10403111059) (lf 136354475212896) (lf 10403111059) (lf 10403111059)) (node (lf 3288719401) (lf 999906881429028932) (lf 3288719401) (lf 3288719401)) (node (lf 16711868629) (lf 936838887815544852) (lf 16711868629) (lf 16711868629)) (lf 140204578824415)) (node (node (lf 51131384569883) (lf 9372080982320913285148) (lf 51131384569883) (lf 51131384569883)) (node (lf 12416524441) (lf 122054918258696) (lf 12416524441) (lf 12416524441)) (node (lf 15101321437) (lf 8117504225823265783834) (lf 15101321437) (lf 15101321437)) (lf 3227925)) (node (node (lf 53330676293661) (lf 9298113878533520130106) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592287) (lf 8191075021639542636556) (lf 4362592287) (lf 4362592287)) (node (lf 68726792478765) (lf 8707655926492527198244) (lf 68726792478765) (lf 68726792478765)) (lf 3539287))) (node (node (node (lf 11208351879) (lf 102266124582956) (lf 11208351879) (lf 11208351879)) (node (lf 828759099802173604) (lf 417812) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1712325) (lf 8191093037137563779086) (lf 1712325) (lf 1712325)) (node (lf 2023655) (lf 8707863109667572662340) (lf 2023655) (lf 2023655))) (node (node (lf 5838725143) (lf 9371657643955939688476) (lf 5838725143) (lf 5838725143)) (node (lf 483379) (lf 1071977669606621276) (lf 483379) (lf 483379)) (node (lf 16711950489) (lf 1071953475719790612) (lf 16711950489) (lf 16711950489)) (lf 8658083937)) (node (node (lf 121508719730843) (lf 7822257249148155150376) (lf 121508719730843) (lf 121508719730843)) (node (lf 1548349) (lf 8707800026287440527368) (lf 1548349) (lf 1548349)) (node (lf 15504007331) (lf 8707601881097975398432) (lf 15504007331) (lf 15504007331)) (lf 3326241)) (node (node (lf 8265006124671624773784) (lf 9298113886230101524552) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114325151) (lf 122055186694156) (lf 17114325151) (lf 17114325151)) (node (lf 17047609518) (lf 8781650068370359042084) (lf 17047609518) (lf 17047609518)) (lf 3408249))) (node (node (node (lf 110512261243017) (lf 138550545711156) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915728511141) (lf 936847139119169562) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 8707745986390446866446) (lf 1712209) (lf 1712209)) (node (lf 70926889361469) (lf 8781650099156684619868) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10330428900450345598984) (lf 9297933718055750565916) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1098979476296319140) (lf 6936615357632695353352) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12839492374438441861204) (lf 1062970465587003412) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304358969569)) (node (node (lf 52228882882575) (lf 9150620980841263448104) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723839311901) (lf 7674485122781442850828) (lf 68723839311901) (lf 68723839311901)) (node (lf 9003074083391570215076) (lf 8117414157129253093408) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359035)) (node (node (lf 88255274414894044227608580) (lf 9150621013826612281444) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 141300197728441) (lf 8781532961585907662860) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315529777) (lf 114362363281476) (lf 7315529777) (lf 7315529777)) (lf 10603749406)))) (node (node (node (node (lf 1335431) (lf 125354795368476) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855876) (lf 135799081435148) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11953940565910645915652) (lf 9529622542) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1859795) (lf 7674728336952530599984) (lf 1859795) (lf 1859795))) (node (node (lf 9961593105863866925062) (lf 139651399532616) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131403384938639) (lf 14764703795) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248672278) (lf 738678302235164692) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9445872513900345131228)) (node (node (lf 102265051635858) (lf 9298113862040845713436) (lf 102265051635858) (lf 102265051635858)) (node (lf 4362543145) (lf 6936696422425988169736) (lf 4362543145) (lf 4362543145)) (node (lf 139652943757470) (lf 129752707727386) (lf 139652943757470) (lf 139652943757470)) (lf 3195149)) (node (node (lf 8191075032088930599054) (lf 8264979113515059462196) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139101174472861) (lf 7674539165976971395084) (lf 139101174472861) (lf 139101174472861)) (node (lf 6778593321) (lf 9445795903220870905888) (lf 6778593321) (lf 6778593321)) (lf 3260747))) (node (node (node (lf 13221568645) (lf 102265856147496) (lf 13221568645) (lf 13221568645)) (node (lf 3288670245) (lf 12013649934) (lf 3288670245) (lf 3288670245)) (node (lf 1646789) (lf 87970459942926) (lf 1646789) (lf 1646789)) (node (lf 16980549861) (lf 8781532987974186729532) (lf 16980549861) (lf 16980549861))) (node (node (lf 46730922074131) (lf 136354743648356) (lf 46730922074131) (lf 46730922074131)) (node (lf 4362477613) (lf 1153029268759904324) (lf 4362477613) (lf 4362477613)) (node (lf 15101255833) (lf 11811553300) (lf 15101255833) (lf 15101255833)) (lf 9445881521099734106302)) (node (node (lf 33537319477261) (lf 9297942726354516951070) (lf 33537319477261) (lf 33537319477261)) (node (lf 1531963) (lf 7231916385199915925512) (lf 1531963) (lf 1531963)) (node (lf 123710025113761) (lf 8191345245313766752282) (lf 123710025113761) (lf 123710025113761)) (lf 3424537)) (node (node (lf 10625756967207516209176) (lf 8265042170506912530496) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523341883) (lf 7231862344203410636812) (lf 8523341883) (lf 8523341883)) (node (lf 16980484325) (lf 8117450188125295378468) (lf 16980484325) (lf 16980484325)) (lf 3342685))) (node (node (node (lf 1122313) (lf 117659287601196) (lf 1122313) (lf 1122313)) (node (lf 828759099802157192) (lf 120958292295700) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1810629) (lf 114358739402766) (lf 1810629) (lf 1810629)) (node (lf 17249018041) (lf 9445804930211334963268) (lf 17249018041) (lf 17249018041))) (node (node (lf 14429659287) (lf 7379454319987958022172) (lf 14429659287) (lf 14429659287)) (node (lf 1532083) (lf 1153043562411065438) (lf 1532083) (lf 1532083)) (node (lf 1117015867253227672) (lf 1071960072789655572) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70926889590881)) (node (node (lf 990879889489084556) (lf 8412616109902717845544) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723839311931) (lf 8781641045777941495816) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693637) (lf 114359947362336) (lf 7315693637) (lf 7315693637)) (lf 3309861)) (node (node (lf 10699552943005363372067) (lf 9298185943824139583560) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 70922862534689) (lf 7231916387398939181068) (lf 70922862534689) (lf 70922862534689)) (node (lf 7449976913) (lf 107763951239216) (lf 7449976913) (lf 7449976913)) (lf 3187075))) (node (node (node (lf 7379454317793297612932) (lf 123157785346106) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304812916909) (lf 1062947928685772826) (lf 130304812916909) (lf 130304812916909)) (node (lf 5839167571) (lf 8191345238716696985614) (lf 5839167571) (lf 5839167571)) (node (lf 114852675792889672121417788) (lf 9445804943405474496604) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 101715631349897) (lf 7084360458003596869660) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564857) (lf 9126969352) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441811996) (lf 1071978764487606292) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141303956119745)) (node (node (lf 88521357615247) (lf 6862999537914772619308) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570745373) (lf 693631310173995020) (lf 68723570745373) (lf 68723570745373)) (node (lf 1108016365720846502) (lf 8117450185926272122912) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3309885)) (node (node (lf 99517413499043) (lf 806222407751811080) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115288670369) (lf 8707800028486463782924) (lf 106115288670369) (lf 106115288670369)) (node (lf 8657707057) (lf 130855037943876) (lf 8657707057) (lf 8657707057)) (lf 109961363914776))))) (node (node (node (node (node (lf 155653) (lf 86871887822876) (lf 155653) (lf 155653)) (node (lf 125906229469349) (lf 16577003528) (lf 125906229469349) (lf 125906229469349)) (node (lf 9445602264933595545776) (lf 8781641047976964751372) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 2023669) (lf 130855843250256) (lf 2023669) (lf 2023669))) (node (node (lf 221195) (lf 123158187999296) (lf 221195) (lf 221195)) (node (lf 1062946280693858444) (lf 1112518861070893088) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 9445795893325266255886) (lf 1744981) (lf 1744981)) (lf 141304224768189)) (node (node (lf 1269787) (lf 9150422815860589019164) (lf 1269787) (lf 1269787)) (node (lf 1466535) (lf 999873890375335944) (lf 1466535) (lf 1466535)) (node (lf 69825498701855) (lf 87971265249306) (lf 69825498701855) (lf 69825498701855)) (lf 1157563659344150720)) (node (node (lf 105014166282383) (lf 9150422824656682041388) (lf 105014166282383) (lf 105014166282383)) (node (lf 139101174472891) (lf 882782497342128140) (lf 139101174472891) (lf 139101174472891)) (node (lf 991335) (lf 8707800039481580060704) (lf 991335) (lf 991335)) (lf 3522881))) (node (node (node (lf 1409359877) (lf 92369580261406) (lf 1409359877) (lf 1409359877)) (node (lf 11745435815) (lf 16577036300) (lf 11745435815) (lf 11745435815)) (node (lf 15503908999) (lf 990869989521260558) (lf 15503908999) (lf 15503908999)) (node (lf 8389599349) (lf 9445615768031868780592) (lf 8389599349) (lf 8389599349))) (node (node (lf 11678113926) (lf 139652204838996) (lf 11678113926) (lf 11678113926)) (node (lf 1071961176731410574) (lf 15972810803) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1827031) (lf 936836688792256532) (lf 1827031) (lf 1827031)) (lf 2089087)) (node (node (lf 33537319477275) (lf 9371954881531346681884) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953526453) (lf 7674584199774221926408) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329681) (lf 7231970438291049119770) (lf 70925010329681) (lf 70925010329681)) (lf 3162383)) (node (node (lf 1318945) (lf 8412670159695316156468) (lf 1318945) (lf 1318945)) (node (lf 9298023808194401697964) (lf 6051252709085342334988) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7449976939) (lf 122056797306916) (lf 7449976939) (lf 7449976939)) (lf 3260753))) (node (node (node (lf 1105927) (lf 125355600674856) (lf 1105927) (lf 1105927)) (node (lf 97318121824421) (lf 1112518859862933518) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027399365) (lf 8191075022739054264334) (lf 14027399365) (lf 14027399365)) (node (lf 16443416757) (lf 8707800059272789360708) (lf 16443416757) (lf 16443416757))) (node (node (lf 83417800140907063963435012) (lf 139654620758136) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 864788446912544936) (lf 1071971072536854608) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16711950549) (lf 15838576660) (lf 16711950549) (lf 16711950549)) (lf 70927023841401)) (node (node (lf 51131384569877) (lf 6862963506918730334248) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001528627387) (lf 8707709954294892953608) (lf 138001528627387) (lf 138001528627387)) (node (lf 141302345474209) (lf 9445804907121590779930) (lf 141302345474209) (lf 141302345474209)) (lf 3326235)) (node (node (lf 123708011454623) (lf 9150593972437638709312) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575583) (lf 8781388846397831544844) (lf 12953575583) (lf 12953575583)) (node (lf 1957999) (lf 8191291207615796346916) (lf 1957999) (lf 1957999)) (lf 3514795))) (node (node (node (lf 9740205152083657170950) (lf 139649520484396) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 33538393350157) (lf 135805524606996) (lf 33538393350157) (lf 33538393350157)) (node (lf 1941645) (lf 7231916388498450808846) (lf 1941645) (lf 1941645)) (node (lf 17114833147) (lf 8707863116264642429008) (lf 17114833147) (lf 17114833147))) (node (node (lf 14429642887) (lf 9371702679952213475356) (lf 14429642887) (lf 14429642887)) (node (lf 93091568025198314593337380) (lf 6493884492663606050824) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8255168603) (lf 1153029265336860692) (lf 8255168603) (lf 8255168603)) (lf 8658034785)) (node (node (lf 1302559) (lf 8486457129393218813992) (lf 1302559) (lf 1302559)) (node (lf 68723570860077) (lf 8781713103371979554824) (lf 68723570860077) (lf 68723570860077)) (node (lf 125909316706469) (lf 140748226822176) (lf 125909316706469) (lf 125909316706469)) (lf 3391797)) (node (node (lf 55528088969251) (lf 8412724220483030745172) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115691421857) (lf 7231970430594467725324) (lf 106115691421857) (lf 106115691421857)) (node (lf 8657952849) (lf 130853695766576) (lf 8657952849) (lf 8657952849)) (lf 3441021)))) (node (node (node (node (lf 548871) (lf 98966515908636) (lf 548871) (lf 548871)) (node (lf 125905692565637) (lf 990890333439754248) (lf 125905692565637) (lf 125905692565637)) (node (lf 9445602263833815416992) (lf 9445732841830971326476) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 2007219) (lf 140752253354076) (lf 2007219) (lf 2007219))) (node (node (lf 1206988891270258698) (lf 139650862661696) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 61026184060943) (lf 12013928496) (lf 61026184060943) (lf 61026184060943)) (node (lf 12544308438262509879364) (lf 846761396367736852) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 141304224719069)) (node (node (lf 87421711769747) (lf 7822320292945868685340) (lf 87421711769747) (lf 87421711769747)) (node (lf 2023615) (lf 7674539163777948139528) (lf 2023615) (lf 2023615)) (node (lf 105785658228184424664121374) (lf 8707583863400931000346) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3547567)) (node (node (lf 122606218076311) (lf 9298059827641410191404) (lf 122606218076311) (lf 122606218076311)) (node (lf 139100906021037) (lf 1071933684510261260) (lf 139100906021037) (lf 139100906021037)) (node (lf 8121016361) (lf 8707854082677108604960) (lf 8121016361) (lf 8121016361)) (lf 3227973))) (node (node (node (lf 2483134469) (lf 123155906297886) (lf 2483134469) (lf 2483134469)) (node (lf 15503515811) (lf 1112510063635562508) (lf 15503515811) (lf 15503515811)) (node (lf 126458200129670) (lf 84671925010446) (lf 126458200129670) (lf 126458200129670)) (node (lf 8389566565) (lf 8781587024572645507120) (lf 8389566565) (lf 8389566565))) (node (node (lf 1812127763) (lf 138552827412566) (lf 1812127763) (lf 1812127763)) (node (lf 26941189365801) (lf 1112518862949941308) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134423) (lf 1153009474127265812) (lf 14430134423) (lf 14430134423)) (lf 141304358985967)) (node (node (lf 51129237069845) (lf 9298194926834138529820) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953526441) (lf 107761266884616) (lf 12953526441) (lf 12953526441)) (node (lf 53332555735073) (lf 8191237158922709663770) (lf 53332555735073) (lf 53332555735073)) (lf 3326223)) (node (node (lf 53328528793625) (lf 9298023806540972556346) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808193998979228) (lf 7231844329804901122060) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8389501035) (lf 7231916400593078714404) (lf 8389501035) (lf 8389501035)) (lf 3408215))) (node (node (node (lf 11208302727) (lf 139649252048936) (lf 11208302727) (lf 11208302727)) (node (lf 97318121808009) (lf 98416625664020) (lf 97318121808009) (lf 97318121808009)) (node (lf 647179) (lf 7231862345302922264590) (lf 647179) (lf 647179)) (node (lf 974935) (lf 8707854102468317904964) (lf 974935) (lf 974935))) (node (node (lf 1237015) (lf 7895918118056491204636) (lf 1237015) (lf 1237015)) (node (lf 105564995961000) (lf 1112511168515915868) (lf 105564995961000) (lf 105564995961000)) (node (lf 16711852185) (lf 990888681219162132) (lf 16711852185) (lf 16711852185)) (lf 8658083961)) (node (node (lf 121506840682651) (lf 7822203205952626606120) (lf 121506840682651) (lf 121506840682651)) (node (lf 1126004373065261234) (lf 8781532959386884407304) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 141302345375905) (lf 7674584212968361459744) (lf 141302345375905) (lf 141302345375905)) (lf 3178785)) (node (node (lf 123708011454617) (lf 9372062987713613070400) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325179) (lf 107761535320076) (lf 17114325179) (lf 17114325179)) (node (lf 140203773452463) (lf 8707854084876131860516) (lf 140203773452463) (lf 140203773452463)) (lf 3391859))) (node (node (node (lf 92919001325701) (lf 109963242962996) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926403915789) (lf 12013748250) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449862223) (lf 7674728318260832927758) (lf 7449862223) (lf 7449862223)) (node (lf 2072701) (lf 9445795929609149972560) (lf 2072701) (lf 2072701))) (node (node (lf 18143619751945) (lf 7379472334386467536924) (lf 18143619751945) (lf 18143619751945)) (node (lf 846777897163571364) (lf 9445363544462503018504) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 53332555767837) (lf 1071971067906097172) (lf 53332555767837) (lf 53332555767837)) (lf 141304359002361)) (node (node (lf 34636831121423) (lf 9150593959243499175976) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723839311925) (lf 78074720927756) (lf 68723839311925) (lf 68723839311925)) (node (lf 1099008066820260036) (lf 8191147090228696973344) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3424567)) (node (node (lf 88255274378863047984037892) (lf 9372081013107238862932) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197744801) (lf 8117450174931155845132) (lf 141300197744801) (lf 141300197744801)) (node (lf 893009) (lf 129754989428796) (lf 893009) (lf 893009)) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 116558702215196) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 1153019920025387016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940565910847266882) (lf 693632409685622798) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 2056419) (lf 130857722298476) (lf 2056419) (lf 2056419))) (node (node (lf 1171471) (lf 126457259802696) (lf 1171471) (lf 1171471)) (node (lf 105015240155279) (lf 13960110160) (lf 105015240155279) (lf 105015240155279)) (node (lf 16443416773) (lf 1062934181702746132) (lf 16443416773) (lf 16443416773)) (lf 141304224522429)) (node (node (lf 837756402579759250) (lf 9298059818845317169180) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362543157) (lf 9445426594857286320136) (lf 4362543157) (lf 4362543157)) (node (lf 123160269340830) (lf 103364428267546) (lf 123160269340830) (lf 123160269340830)) (lf 3227913)) (node (node (lf 122606218043535) (lf 9150539919346505515054) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472885) (lf 6493947545257412608012) (lf 139101174472885) (lf 139101174472885)) (node (lf 827433) (lf 8781650066171335786528) (lf 827433) (lf 827433)) (lf 3162443))) (node (node (node (lf 4630814725) (lf 139648580960286) (lf 4630814725) (lf 4630814725)) (node (lf 1384489) (lf 1071955127001006092) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 8117261024846317568014) (lf 44535120437257) (lf 44535120437257)) (node (lf 16980582645) (lf 8707863098672456384560) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161207443) (lf 138553498501216) (lf 14161207443) (lf 14161207443)) (node (lf 4362477615) (lf 1062957276212330564) (lf 4362477615) (lf 4362477615)) (node (lf 14430150809) (lf 990882084149297172) (lf 14430150809) (lf 14430150809)) (lf 140204578824383)) (node (node (lf 18143888187405) (lf 7379454321087469649950) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622825) (lf 129751499767816) (lf 16711622825) (lf 16711622825)) (node (lf 15101321425) (lf 8191291202118238208026) (lf 15101321425) (lf 15101321425)) (lf 3277077)) (node (node (lf 10625612834976808796184) (lf 9298167921729048674362) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523358271) (lf 8707583855704349605900) (lf 8523358271) (lf 8523358271)) (node (lf 8389501029) (lf 8781442902787499622436) (lf 8389501029) (lf 8389501029)) (lf 3178845))) (node (node (node (lf 1171591) (lf 105564659515436) (lf 1171591) (lf 1171591)) (node (lf 792726454291169416) (lf 1466388) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1810641) (lf 8707601871202370748430) (lf 1810641) (lf 1810641)) (node (lf 2023639) (lf 8781650085962545086532) (lf 2023639) (lf 2023639))) (node (node (lf 10268893331) (lf 6346436651858344083484) (lf 10268893331) (lf 10268893331)) (node (lf 417827) (lf 1153057309057876060) (lf 417827) (lf 417827)) (node (lf 16711753881) (lf 882808885621522452) (lf 16711753881) (lf 16711753881)) (lf 8658083905)) (node (node (lf 103914654638221) (lf 9150422822457658785832) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222026805) (lf 9445669789237164769288) (lf 35738222026805) (lf 35738222026805)) (node (lf 126459139874978) (lf 96767761055776) (lf 126459139874978) (lf 126459139874978)) (lf 3359011)) (node (node (lf 1008911880453079196) (lf 9298167929425630068808) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1581121) (lf 129751768203276) (lf 1581121) (lf 1581121)) (node (lf 139654017630382) (lf 8781713118765142343716) (lf 139654017630382) (lf 139654017630382)) (lf 3424633))) (node (node (node (lf 756688309476966532) (lf 139650057355316) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 97318390243469) (lf 936833392875012122) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513262256791076936) (lf 9445615749340171108366) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 68726792364093) (lf 9445732885811436437596) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88520954929289) (lf 9150368772665060474908) (lf 88520954929289) (lf 88520954929289)) (node (lf 516153) (lf 8707502788712033533960) (lf 516153) (lf 516153)) (node (lf 12839366271999406669852) (lf 1071977664975962132) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304358969537)) (node (node (lf 52231030431759) (lf 9298275998224501112872) (lf 52231030431759) (lf 52231030431759)) (node (lf 33538661785629) (lf 8190993956846249820172) (lf 33538661785629) (lf 33538661785629)) (node (lf 1099008066820014244) (lf 8191201133424225517600) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3391803)) (node (node (lf 95119098552483) (lf 9298276032309361573990) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115557105825) (lf 9445615748240659480588) (lf 106115557105825) (lf 106115557105825)) (node (lf 1056849) (lf 120959433146436) (lf 1056849) (lf 1056849)) (lf 85772107743256)))) (node (node (node (node (lf 1335443) (lf 126454307012636) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 806229005090111500) (lf 1368103) (lf 1368103)) (node (lf 15369674949) (lf 792711602964168718) (lf 15369674949) (lf 15369674949)) (node (lf 1859763) (lf 8117450194722365145136) (lf 1859763) (lf 1859763))) (node (node (lf 9961593105864873598986) (lf 123159530176596) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 131404458745999) (lf 14765416540) (lf 131404458745999) (lf 131404458745999)) (node (lf 1540295949585891350) (lf 10737680404) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 9445872513900345000124)) (node (node (lf 102265185853586) (lf 8265105201110486532124) (lf 102265185853586) (lf 102265185853586)) (node (lf 8120705081) (lf 8117288043145546956808) (lf 8120705081) (lf 8120705081)) (node (lf 1843297) (lf 140747824168986) (lf 1843297) (lf 1843297)) (lf 3244301)) (node (node (lf 8191210140627843104918) (lf 9297996781644673400884) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103915996946589) (lf 8117261023746805940236) (lf 103915996946589) (lf 103915996946589)) (node (lf 991305) (lf 96768029491236) (lf 991305) (lf 991305)) (lf 3342667))) (node (node (node (lf 11074117765) (lf 105564391079976) (lf 11074117765) (lf 11074117765)) (node (lf 31338833158153) (lf 846775145766289422) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490495625) (lf 6493974567954688507918) (lf 13490495625) (lf 13490495625)) (node (lf 16980549845) (lf 9445615774628938547260) (lf 16980549845) (lf 16980549845))) (node (node (lf 46731190509587) (lf 138553766936676) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362477609) (lf 1153057307447263300) (lf 4362477609) (lf 4362477609)) (node (lf 16711868617) (lf 13153894420) (lf 16711868617) (lf 16711868617)) (lf 9445881521099733975230)) (node (node (lf 51129505521677) (lf 9150539910550412492830) (lf 51129505521677) (lf 51129505521677)) (node (lf 11585104751533025091634) (lf 7674638242969750470664) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 141302345490593) (lf 8707854079378573721626) (lf 141302345490593) (lf 141302345490593)) (lf 3162395)) (node (node (lf 88521357631641) (lf 9150485886046581620800) (lf 88521357631641) (lf 88521357631641)) (node (lf 4228243487) (lf 7674584201973245181964) (lf 4228243487) (lf 4228243487)) (node (lf 139104127590573) (lf 8191237164420267802660) (lf 139104127590573) (lf 139104127590573)) (lf 3162463))) (node (node (node (lf 40134926082057) (lf 123156845821996) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 122057803939860) (lf 1417261) (lf 1417261)) (node (lf 1941701) (lf 120955809267726) (lf 1941701) (lf 1941701)) (node (lf 1153058410315284664) (lf 8191345275000580702288) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10671546515) (lf 8412471988117571960860) (lf 10671546515) (lf 10671546515)) (node (lf 1466531) (lf 1153057309192093790) (lf 1466531) (lf 1466531)) (node (lf 1117015867253129368) (lf 936856480001851412) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 70926889590849)) (node (node (lf 990895282853224602) (lf 8486403086197690269736) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 33539064504365) (lf 9445723832432693313544) (lf 33539064504365) (lf 33539064504365)) (node (lf 7315693605) (lf 120957017227296) (lf 7315693605) (lf 7315693605)) (lf 3457321)) (node (node (lf 11208532131) (lf 9150620998433449492552) (lf 11208532131) (lf 11208532131)) (node (lf 70922862469153) (lf 7674638245168773726220) (lf 70922862469153) (lf 70922862469153)) (node (lf 7449976881) (lf 114361021104176) (lf 7449976881) (lf 7449976881)) (lf 3219847))) (node (node (node (lf 900812294652502150) (lf 125356808634426) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 103915460010125) (lf 1112518860668239898) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430150867) (lf 8707854072781503954958) (lf 14430150867) (lf 14430150867)) (node (lf 114852565098911132447113276) (lf 8781713150650979549278) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10805780617) (lf 9297969746852769595420) (lf 10805780617) (lf 10805780617)) (node (lf 1515687) (lf 792708304429285384) (lf 1515687) (lf 1515687)) (node (lf 1135030266232471708) (lf 1153043558988234772) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 1157564759124410592)) (node (node (lf 105014166282395) (lf 7084360466799689891884) (lf 105014166282395) (lf 105014166282395)) (node (lf 95509714830349899919622172) (lf 720652908340871180) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 843877) (lf 8191237162221244547104) (lf 843877) (lf 843877)) (lf 3326269)) (node (node (lf 125906229436579) (lf 98415417655304) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197695665) (lf 8781587004781436207116) (lf 141300197695665) (lf 141300197695665)) (node (lf 1007733) (lf 140750642741316) (lf 1007733) (lf 1007733)) (lf 125354526933016))))) (node (node (node (node (node (lf 286725) (lf 92369446043676) (lf 286725) (lf 286725)) (node (lf 125905424130181) (lf 846775145363636232) (lf 125905424130181) (lf 125905424130181)) (node (lf 9445602264933595545760) (lf 9445723834631716569100) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2056437) (lf 140751448047696) (lf 2056437) (lf 2056437))) (node (node (lf 1155085) (lf 125357211287616) (lf 1155085) (lf 1155085)) (node (lf 1062952877965025420) (lf 12013830180) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 51132995625029) (lf 9445804900524521013262) (lf 51132995625029) (lf 51132995625029)) (lf 139105067180221)) (node (node (lf 32437673631771) (lf 9297996768450533867548) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466519) (lf 1062924286098046984) (lf 1466519) (lf 1466519)) (node (lf 69825364418591) (lf 6936696432321592819738) (lf 69825364418591) (lf 69825364418591)) (lf 3162371)) (node (node (lf 122606352326799) (lf 9297996777246626889772) (lf 122606352326799) (lf 122606352326799)) (node (lf 103916399665309) (lf 936825693675880460) (lf 103916399665309) (lf 103916399665309)) (node (lf 843849) (lf 8781587015776552484896) (lf 843849) (lf 843849)) (lf 3547567))) (node (node (node (lf 2483101701) (lf 94568603549726) (lf 2483101701) (lf 2483101701)) (node (lf 11342766215) (lf 936847138179645452) (lf 11342766215) (lf 11342766215)) (node (lf 15436792008) (lf 999877188910219278) (lf 15436792008) (lf 15436792008)) (node (lf 8121131109) (lf 8117504237917893689392) (lf 8121131109) (lf 8121131109))) (node (node (lf 11678236815) (lf 123159664394326) (lf 11678236815) (lf 11678236815)) (node (lf 8781505959783715618958) (lf 15973376110) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14967038103) (lf 990879885126008852) (lf 14967038103) (lf 14967038103)) (lf 70927023726687)) (node (node (lf 51129505521691) (lf 9150611967044938924060) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416622761) (lf 8117306057544056471560) (lf 12416622761) (lf 12416622761)) (node (lf 53332689952801) (lf 8117414153830718210074) (lf 53332689952801) (lf 53332689952801)) (lf 3211535)) (node (node (lf 18144022470681) (lf 9298167918430513791028) (lf 18144022470681) (lf 18144022470681)) (node (lf 9298023808194401697948) (lf 87970325725196) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7449960547) (lf 129753378816036) (lf 7449960547) (lf 7449960547)) (lf 3342673))) (node (node (node (lf 1006706695) (lf 126455112319016) (lf 1006706695) (lf 1006706695)) (node (lf 92919941079177) (lf 1071955127135223822) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490495625) (lf 8707583856803861233678) (lf 13490495625) (lf 13490495625)) (node (lf 9298276040562678857908) (lf 8781587035567761784900) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 83418980732527781374738436) (lf 139654889193596) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 864788446912544936) (lf 1153035865829670992) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15101239449) (lf 15972810772) (lf 15101239449) (lf 15101239449)) (lf 8658083965)) (node (node (lf 51131384569869) (lf 7822194198753371848744) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001394393243) (lf 7674728314962298044424) (lf 138001394393243) (lf 138001394393243)) (node (lf 17248821457) (lf 90170691190816) (lf 17248821457) (lf 17248821457)) (lf 3408159)) (node (node (lf 106113677893785) (lf 9298167925027583557696) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114341567) (lf 9445471633052583362572) (lf 17114341567) (lf 17114341567)) (node (lf 8523735143) (lf 8707800041680603316260) (lf 8523735143) (lf 8523735143)) (lf 3285391))) (node (node (node (lf 9740205152083657170948) (lf 105564793733166) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 59926672416781) (lf 130853897093140) (lf 59926672416781) (lf 59926672416781)) (node (lf 6376005711) (lf 8707655914397899292686) (lf 6376005711) (lf 6376005711)) (node (lf 16980598971) (lf 8781650092559614853200) (lf 16980598971) (lf 16980598971))) (node (node (lf 7895918115861830975622) (lf 6641602571436743295004) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93091568007182266614972436) (lf 6936606350433440595976) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6376087579) (lf 990906273405468692) (lf 6376087579) (lf 6376087579)) (lf 8658034753)) (node (node (lf 18144022454287) (lf 9150539916047970631720) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570860061) (lf 9445795890026731372552) (lf 68723570860061) (lf 68723570860061)) (node (lf 134706081079461) (lf 7231916398394055458848) (lf 134706081079461) (lf 134706081079461)) (lf 3522869)) (node (node (lf 55528894341157) (lf 9150621005030519259220) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197744829) (lf 8117414146134136815628) (lf 141300197744829) (lf 141300197744829)) (node (lf 8657952817) (lf 140749300564016) (lf 8657952817) (lf 8657952817)) (lf 3539325)))) (node (node (node (node (lf 548883) (lf 102265050841116) (lf 548883) (lf 548883)) (node (lf 125906229436549) (lf 999897532694511624) (lf 125906229436549) (lf 125906229436549)) (node (lf 565315) (lf 8781713105571002810380) (lf 565315) (lf 565315)) (node (lf 2056439) (lf 129757271130206) (lf 2056439) (lf 2056439))) (node (node (lf 9887652997285959254020) (lf 117661166649416) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11142328850567662002214) (lf 16577331248) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 12544308438262509879316) (lf 882790193923571732) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 141304224719037)) (node (node (lf 102815008792731) (lf 8412616103305648078876) (lf 102815008792731) (lf 102815008792731)) (node (lf 1368215) (lf 8117261021547782684680) (lf 1368215) (lf 1368215)) (node (lf 140202833862815) (lf 90170288537626) (lf 140202833862815) (lf 140202833862815)) (lf 3383707)) (node (node (lf 105014032031887) (lf 9150539918246993887276) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021021) (lf 1152998479010889740) (lf 139100906021021) (lf 139100906021021)) (node (lf 6912811049) (lf 8781641058972081029152) (lf 6912811049) (lf 6912811049)) (lf 3260741))) (node (node (node (lf 4630618117) (lf 125354929586206) (lf 4630618117) (lf 4630618117)) (node (lf 11745419399) (lf 999897532962947084) (lf 11745419399) (lf 11745419399)) (node (lf 15436791942) (lf 6493947546356924235790) (lf 15436791942) (lf 15436791942)) (node (lf 8389566549) (lf 8191345257408394657840) (lf 8389566549) (lf 8389566549))) (node (node (lf 5570256915) (lf 139652339056726) (lf 5570256915) (lf 5570256915)) (node (lf 3288719405) (lf 936856486645727300) (lf 3288719405) (lf 3288719405)) (node (lf 14967038103) (lf 11006148628) (lf 14967038103) (lf 14967038103)) (lf 141304358887647)) (node (node (lf 33537051025421) (lf 9298275991627431346204) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526425) (lf 114358336749576) (lf 12953526425) (lf 12953526425)) (node (lf 70925010313249) (lf 8707745992987516633114) (lf 70925010313249) (lf 70925010313249)) (lf 3391763)) (node (node (lf 35736342732825) (lf 8412670162993851039802) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592315) (lf 7674566187574735667212) (lf 4362592315) (lf 4362592315)) (node (lf 68726792478821) (lf 7674638258362913259556) (lf 68726792478821) (lf 68726792478821)) (lf 3424599))) (node (node (node (lf 1122439) (lf 95669054717996) (lf 1122439) (lf 1122439)) (node (lf 101716168319113) (lf 135800021008404) (lf 101716168319113) (lf 101716168319113)) (node (lf 876635) (lf 7674584203072756809742) (lf 876635) (lf 876635)) (node (lf 2040055) (lf 8781641078763290329156) (lf 2040055) (lf 2040055))) (node (node (lf 2080579607) (lf 8264852999531353325596) (lf 2080579607) (lf 2080579607)) (node (lf 105564995944616) (lf 1062970470351863900) (lf 105564995944616) (lf 105564995944616)) (node (lf 16711950537) (lf 999895880608120852) (lf 16711950537) (lf 16711950537)) (lf 70927023808609)) (node (node (lf 103914386186381) (lf 9297942731852075089960) (lf 103914386186381) (lf 103914386186381)) (node (lf 1126003273486450842) (lf 9445615746041636225032) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9445746397716005126304) (lf 8117306070738196004896) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3211553)) (node (node (lf 864779649745649816) (lf 9372081002112122585152) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12819226783) (lf 114358605185036) (lf 12819226783) (lf 12819226783)) (node (lf 17047609574) (lf 8781641061171104284708) (lf 17047609574) (lf 17047609574)) (lf 3252619))) (node (node (node (lf 110511187370117) (lf 123157382692916) (lf 110511187370117) (lf 110511187370117)) (node (lf 59927477723149) (lf 882803943590625306) (lf 59927477723149) (lf 59927477723149)) (node (lf 6375989263) (lf 8117450176030667472910) (lf 6375989263) (lf 6375989263)) (node (lf 70926889492573) (lf 9445804936808404729936) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 31337759285257) (lf 8264916049926136627228) (lf 31337759285257) (lf 31337759285257)) (node (lf 9002857885867424759972) (lf 78074452492296) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725987057693) (lf 1153035862406725652) (lf 68725987057693) (lf 68725987057693)) (lf 141304359002337)) (node (node (lf 52229017165839) (lf 8486529186987256873000) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738221912093) (lf 6936615359831718608908) (lf 35738221912093) (lf 35738221912093)) (node (lf 1062975421309026468) (lf 8707655924293503942688) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3506487)) (node (node (lf 88255274414891845003001860) (lf 9298185957018279116896) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115557171377) (lf 8191237151226128269324) (lf 106115557171377) (lf 106115557171377)) (node (lf 892977) (lf 130854501072956) (lf 892977) (lf 892977)) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 117658213859356) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 1153057303420731400) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953868501719538221060) (lf 720654007852498958) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2056403) (lf 140753327095916) (lf 2056403) (lf 2056403))) (node (node (lf 9961448981879698046982) (lf 136352864600136) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131404458762415) (lf 13959618640) (lf 131404458762415) (lf 131404458762415)) (node (lf 1098999269653364932) (lf 1071941381091704852) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 139104664527037)) (node (node (lf 86871888846994) (lf 8412670146501176623132) (lf 86871888846994) (lf 86871888846994)) (node (lf 3825639449) (lf 87970057289736) (lf 3825639449) (lf 3825639449)) (node (lf 139653010940062) (lf 114359544709146) (lf 139653010940062) (lf 139653010940062)) (lf 3326217)) (node (node (lf 122608365592719) (lf 9298276001523035996206) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557073053) (lf 6936669403027247153164) (lf 106115557073053) (lf 106115557073053)) (node (lf 8121000009) (lf 9445732852826087604256) (lf 8121000009) (lf 8121000009)) (lf 3195211))) (node (node (node (lf 9463472261) (lf 94569274638376) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 1153057303689166860) (lf 22542605918217) (lf 22542605918217)) (node (lf 4899512329) (lf 8707556835206096961550) (lf 4899512329) (lf 4899512329)) (node (lf 16712114405) (lf 8781650074967428808752) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161240211) (lf 139653010145376) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605737) (lf 1071964475467087940) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101255881) (lf 1062939679260966932) (lf 15101255881) (lf 15101255881)) (lf 140203773386943)) (node (node (lf 33537319477269) (lf 7822176178857304195102) (lf 33537319477269) (lf 33537319477269)) (node (lf 16711622809) (lf 130851011411976) (lf 16711622809) (lf 16711622809)) (node (lf 17248821471) (lf 8707800036183045177370) (lf 17248821471) (lf 17248821471)) (lf 3326229)) (node (node (lf 10625756950164884652056) (lf 9298276008120105762874) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4228341807) (lf 8781370831999322030092) (lf 4228341807) (lf 4228341807)) (node (lf 8389500973) (lf 8707709969688055742500) (lf 8389500973) (lf 8389500973)) (lf 3195229))) (node (node (node (lf 1237127) (lf 109962706092076) (lf 1237127) (lf 1237127)) (node (lf 828755251310133384) (lf 107764152565780) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1941713) (lf 96766553096206) (lf 1941713) (lf 1941713)) (node (lf 13872528070710259515448) (lf 9445732872617296904260) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10671562903) (lf 6420223628153316507676) (lf 10671562903) (lf 10671562903)) (node (lf 417811) (lf 1062971569863491678) (lf 417811) (lf 417811)) (node (lf 1117015867253227720) (lf 990895278289027092) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 70927023611969)) (node (node (lf 121508719763613) (lf 9297996775047603634216) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026797) (lf 8191345235418162102280) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876069) (lf 103364830920736) (lf 1876069) (lf 1876069)) (lf 3178789)) (node (node (lf 1008911880453079192) (lf 8486529204579442917448) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 70922862567473) (lf 130851279847436) (lf 70922862567473) (lf 70922862567473)) (node (lf 909421) (lf 9445795905419894161444) (lf 909421) (lf 909421)) (lf 3449251))) (node (node (node (lf 900803497552822404) (lf 105565599039546) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130304007577765) (lf 990890334647713818) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101206729) (lf 8707800029585975410702) (lf 15101206729) (lf 15101206729)) (node (lf 114852675792889672658419772) (lf 8781713149551467921500) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10805780631) (lf 9297942725255005323292) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730989123072213014) (lf 720650709317615624) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861148) (lf 1153042459476590612) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304358772929)) (node (node (lf 86441664369572614550798358) (lf 9372062974519473537064) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570810925) (lf 8707502790911056789516) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040911075) (lf 8707709967489032486944) (lf 16040911075) (lf 16040911075)) (lf 3440955)) (node (node (lf 99517145063587) (lf 9372081032898448162936) (lf 99517145063587) (lf 99517145063587)) (node (lf 141300197728433) (lf 8117504218126684389388) (lf 141300197728433) (lf 141300197728433)) (node (lf 1056817) (lf 122058944790596) (lf 1056817) (lf 1056817)) (lf 94568200896536)))) (node (node (node (node (lf 89070240841860) (lf 136349911810076) (lf 89070240841860) (lf 89070240841860)) (node (lf 3154452519) (lf 1112473779751305228) (lf 3154452519) (lf 3154452519)) (node (lf 1026937276696404100) (lf 846754799297921038) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1728691) (lf 8191237171017337569328) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723245044522893318) (lf 125358553464916) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 855780697969049742) (lf 14899634270) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1540295950055694358) (lf 792721498568917012) (lf 1540295950055694358) (lf 1540295950055694358)) (lf 9445872513899808129212)) (node (node (lf 1286173) (lf 9371909845535072895004) (lf 1286173) (lf 1286173)) (node (lf 3825541145) (lf 8707583853505326350344) (lf 3825541145) (lf 3825541145)) (node (lf 53332690051153) (lf 7674638252865355120666) (lf 53332690051153) (lf 53332690051153)) (lf 3260685)) (node (node (lf 8191210140627843104910) (lf 8265006135112823734324) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100905971869) (lf 8707556834106585333772) (lf 139100905971869) (lf 139100905971869)) (node (lf 991273) (lf 103365099356196) (lf 991273) (lf 991273)) (lf 3178833))) (node (node (node (lf 13221601413) (lf 109962437656616) (lf 13221601413) (lf 13221601413)) (node (lf 2751766537) (lf 882803942785318926) (lf 2751766537) (lf 2751766537)) (node (lf 1712329) (lf 6936696425724523053070) (lf 1712329) (lf 1712329)) (node (lf 16980549813) (lf 8707854098070271393852) (lf 16980549813) (lf 16980549813))) (node (node (lf 29139004497941) (lf 136354877866086) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215908654132681343016) (lf 990906279244038224) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430052505) (lf 13959299092) (lf 14430052505) (lf 14430052505)) (lf 9445881518900173848766)) (node (node (lf 51131384602653) (lf 9298113863140357341214) (lf 51131384602653) (lf 51131384602653)) (node (lf 94905178124558541550665754) (lf 8117360100739585015816) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305041) (lf 9445723842328297963546) (lf 15101305041) (lf 15101305041)) (lf 3195163)) (node (node (lf 106113677910173) (lf 9298113881832055013440) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523341871) (lf 8117306059743079727116) (lf 8523341871) (lf 8523341871)) (node (lf 15906676909) (lf 8781532974780047196196) (lf 15906676909) (lf 15906676909)) (lf 3211615))) (node (node (node (lf 9740061028098481635332) (lf 125355869110316) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 33538393350181) (lf 129749620252692) (lf 33538393350181) (lf 33538393350181)) (node (lf 1613965) (lf 129751902421006) (lf 1613965) (lf 1613965)) (node (lf 8523849851) (lf 8707854109065387671632) (lf 8523849851) (lf 8523849851))) (node (node (lf 14429642899) (lf 8486258964412544385052) (lf 14429642899) (lf 14429642899)) (node (lf 1466515) (lf 1071986461673111660) (lf 1466515) (lf 1466515)) (node (lf 1117015867118911640) (lf 990899676335603732) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 8658067553)) (node (node (lf 8117414157133615939724) (lf 9150485872852442087464) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 33539064504349) (lf 8707863076682223829000) (lf 33539064504349) (lf 33539064504349)) (node (lf 6778560549) (lf 122056528871456) (lf 6778560549) (lf 6778560549)) (lf 3375405)) (node (node (lf 15235063971) (lf 9298276015816687157320) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228421268288241696) (lf 8117360102938608271372) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1056879) (lf 120958090969136) (lf 1056879) (lf 1056879)) (lf 3375485))) (node (node (node (lf 900812294652502148) (lf 136351925076026) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 130304812884133) (lf 12013797408) (lf 130304812884133) (lf 130304812884133)) (node (lf 14295916691) (lf 8707863079980758712334) (lf 14295916691) (lf 14295916691)) (node (lf 114852675792886373586534460) (lf 9445795937305731367006) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12416458905) (lf 7084387479601361141788) (lf 12416458905) (lf 12416458905)) (node (lf 1515671) (lf 882780298318872584) (lf 1515671) (lf 1515671)) (node (lf 1826911) (lf 1071986461069115412) (lf 1826911) (lf 1826911)) (lf 1157564759124410560)) (node (node (lf 122606352326811) (lf 8412526040109193527340) (lf 122606352326811) (lf 122606352326811)) (node (lf 95509714830349899516968988) (lf 9395404812) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8121016421) (lf 8707745996286051516448) (lf 8121016421) (lf 8121016421)) (lf 3350935)) (node (node (lf 99517413531813) (lf 806229004821676040) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197695649) (lf 9445669791436188024844) (lf 141300197695649) (lf 141300197695649)) (node (lf 958547) (lf 120960238452816) (lf 958547) (lf 958547)) (lf 136349643374616))))) (node (node (node (node (node (lf 155655) (lf 94568469331996) (lf 155655) (lf 155655)) (node (lf 99517413499013) (lf 882803942382665736) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445602264933595480224) (lf 8707863078881247084556) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 2007267) (lf 129757136912476) (lf 2007267) (lf 2007267))) (node (node (lf 1206980094170578948) (lf 136352327729216) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1062952877763625100) (lf 936847139790258212) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327672045637) (lf 720660604922314772) (lf 64327672045637) (lf 64327672045637)) (lf 139105067049149)) (node (node (lf 85232590831888008332066826) (lf 7379562406379015110684) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564839) (lf 1152996279987634184) (lf 1564839) (lf 1564839)) (node (lf 105784551419033653416149022) (lf 7674566195271317061658) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195139)) (node (node (lf 122608365609119) (lf 9371783753541599313964) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100906021045) (lf 990868890009632780) (lf 139100906021045) (lf 139100906021045)) (node (lf 843817) (lf 9445669802431304302624) (lf 843817) (lf 843817)) (lf 3178821))) (node (node (node (lf 4630585349) (lf 109961766567966) (lf 4630585349) (lf 4630585349)) (node (lf 15503532199) (lf 1112503466565697548) (lf 15503532199) (lf 15503532199)) (node (lf 14362935430) (lf 1062927584632930318) (lf 14362935430) (lf 14362935430)) (node (lf 8121131093) (lf 8191291214212866113584) (lf 8121131093) (lf 8121131093))) (node (node (lf 95668115988614) (lf 125358687682646) (lf 95668115988614) (lf 95668115988614)) (node (lf 1071961176664227982) (lf 16577839214) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761431) (lf 1062937480237678612) (lf 1761431) (lf 1761431)) (lf 115457138711704186634747966)) (node (node (lf 15944730714125) (lf 9298185919634883772444) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622745) (lf 8707601867903835865096) (lf 12416622745) (lf 12416622745)) (node (lf 70925010329633) (lf 7674728324857902694426) (lf 70925010329633) (lf 70925010329633)) (lf 3244303)) (node (node (lf 53328528793629) (lf 9298185932829023305780) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298023808194401632412) (lf 6493974566855176880140) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8255299691) (lf 130852890460196) (lf 8255299691) (lf 8255299691)) (lf 3424597))) (node (node (node (lf 9597689991) (lf 136350717116456) (lf 9597689991) (lf 9597689991)) (node (lf 97318121824393) (lf 1153019920428040206) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027399305) (lf 8781370833098833657870) (lf 14027399305) (lf 14027399305)) (node (lf 991351) (lf 9445669822222513602628) (lf 991351) (lf 991351))) (node (node (lf 83418980840616371454885892) (lf 9150620972045170425880) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 97318457409704) (lf 1153057308252569680) (lf 97318457409704) (lf 97318457409704)) (node (lf 16711852233) (lf 17180917780) (lf 16711852233) (lf 16711852233)) (lf 70927023841377)) (node (node (lf 88521223397517) (lf 9297933724652820332584) (lf 88521223397517) (lf 88521223397517)) (node (lf 138001528610971) (lf 8117450172732132589576) (lf 138001528610971) (lf 138001528610971)) (node (lf 15101206689) (lf 6936714450018637217824) (lf 15101206689) (lf 15101206689)) (lf 3440927)) (node (node (lf 123705863938201) (lf 9371954901322555981888) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819325103) (lf 96766418878476) (lf 12819325103) (lf 12819325103)) (node (lf 8523735087) (lf 9445669804630327558180) (lf 8523735087) (lf 8523735087)) (lf 3482023))) (node (node (node (lf 92919001325703) (lf 102266661453876) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538124849165) (lf 140754065293332) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449747535) (lf 7231970431693979353102) (lf 7449747535) (lf 7449747535)) (node (lf 17114816699) (lf 9445732879214366670928) (lf 17114816699) (lf 17114816699))) (node (node (lf 1253401) (lf 6862963500321660567580) (lf 1253401) (lf 1253401)) (node (lf 103916265447589) (lf 7674476113383164837896) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810525) (lf 999913472794427412) (lf 1810525) (lf 1810525)) (lf 70926620958785)) (node (node (lf 52229017165851) (lf 9298113868637915480104) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738221977645) (lf 9445804897225986129928) (lf 35738221977645) (lf 35738221977645)) (node (lf 130307497435301) (lf 7674638256163890004000) (lf 130307497435301) (lf 130307497435301)) (lf 3359031)) (node (node (lf 88253503491431971867082756) (lf 9298276022413756923988) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115691323553) (lf 8781496932788888633356) (lf 106115691323553) (lf 106115691323553)) (node (lf 7449747505) (lf 114361826410556) (lf 7449747505) (lf 7449747505)) (lf 3359103)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105563585773596) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 1062947927477813256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 9445795892225754628108) (lf 1613893) (lf 1613893)) (node (lf 2023651) (lf 130856782774366) (lf 2023651) (lf 2023651))) (node (node (lf 95118293049477) (lf 123158724870216) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318524477583) (lf 12617932860) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832804051) (lf 936833390257324052) (lf 14832804051) (lf 14832804051)) (lf 141304224653533)) (node (node (lf 102814874558611) (lf 8486403079600620503068) (lf 102814874558611) (lf 102814874558611)) (node (lf 2023591) (lf 8707556831907562078216) (lf 2023591) (lf 2023591)) (node (lf 140202699579551) (lf 7674584209669826576410) (lf 140202699579551) (lf 140202699579551)) (lf 3178761)) (node (node (lf 122606218076303) (lf 9298276000423524368428) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557138605) (lf 5903651734897633214476) (lf 106115557138605) (lf 106115557138605)) (node (lf 991333) (lf 9445723845626832846880) (lf 991333) (lf 991333)) (lf 3293509))) (node (node (node (lf 2483200005) (lf 136350046027806) (lf 2483200005) (lf 2483200005)) (node (lf 15503581351) (lf 1062947927746248716) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 6936669404126758780942) (lf 1646665) (lf 1646665)) (node (lf 8389566517) (lf 8707854091473201627184) (lf 8389566517) (lf 8389566517))) (node (node (lf 82814444134824463330082835) (lf 125359358771296) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737416622121) (lf 990899682174271556) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101255893) (lf 882795691481792532) (lf 15101255893) (lf 15101255893)) (lf 141304358887615)) (node (node (lf 51129237069837) (lf 9372062967922403770396) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711688377) (lf 120955406614536) (lf 16711688377) (lf 16711688377)) (node (lf 70925010214945) (lf 8781532969282489057306) (lf 70925010214945) (lf 70925010214945)) (lf 3178773)) (node (node (lf 53328528777241) (lf 9150539925943575281722) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592303) (lf 8117288045344570212364) (lf 4362592303) (lf 4362592303)) (node (lf 59930565189677) (lf 8117360116132747804708) (lf 59930565189677) (lf 59930565189677)) (lf 3490135))) (node (node (node (lf 10134610055) (lf 98967589650476) (lf 10134610055) (lf 10134610055)) (node (lf 101716705222793) (lf 135800423710740) (lf 101716705222793) (lf 101716705222793)) (node (lf 12175328519692063621130) (lf 8117306060842591354894) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2089207) (lf 9445723865418042146884) (lf 2089207) (lf 2089207))) (node (node (lf 5838675991) (lf 8412426952121298173980) (lf 5838675991) (lf 5838675991)) (node (lf 434227) (lf 1112518865097424988) (lf 434227) (lf 434227)) (node (lf 15101141145) (lf 1062946276330831892) (lf 15101141145) (lf 15101141145)) (lf 70927023808577)) (node (node (lf 121506572230797) (lf 7379535391378320605224) (lf 121506572230797) (lf 121506572230797)) (node (lf 1126004372998078618) (lf 8117504215927661133832) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504023779) (lf 8191093047033168429088) (lf 15504023779) (lf 15504023779)) (lf 3277089)) (node (node (lf 1008894837821505688) (lf 8412670170690432434248) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114325167) (lf 120955675049996) (lf 17114325167) (lf 17114325167)) (node (lf 16040902830) (lf 8707863092075386617892) (lf 16040902830) (lf 16040902830)) (lf 3375481))) (node (node (node (lf 110512261111941) (lf 125356405981236) (lf 110512261111941) (lf 110512261111941)) (node (lf 11068532865974057410596) (lf 936833390257528858) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 7449731087) (lf 8191237152325639897102) (lf 7449731087) (lf 7449731087)) (node (lf 70926889492541) (lf 8707863122861712195676) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10330428900450345598996) (lf 9150359765465805717532) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1098981675520925874) (lf 6493893499862860808200) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 68725718556701) (lf 999920069864292372) (lf 68725718556701) (lf 68725718556701)) (lf 141304359002305)) (node (node (lf 52228882915343) (lf 9150611973642008690728) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723839311917) (lf 7231763265011608305676) (lf 68723839311917) (lf 68723839311917)) (node (lf 1099004218327990436) (lf 8781442900588476366880) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3522871)) (node (node (lf 88255274414894044026257412) (lf 9372063005305799114848) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557171361) (lf 8707745985290935238668) (lf 106115557171361) (lf 106115557171361)) (node (lf 8657936433) (lf 140750105870396) (lf 8657936433) (lf 8657936433)) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 123155772080156) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 98415686090764) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940559313576148996) (lf 738668406630416398) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2056371) (lf 140753461313646) (lf 2056371) (lf 2056371))) (node (node (lf 9961593097067773902854) (lf 138551887888456) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 131403519221903) (lf 16577593424) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761367) (lf 1153006175592333332) (lf 1761367) (lf 1761367)) (lf 139104664395965)) (node (node (lf 102265185861787) (lf 9150539909450900865052) (lf 102265185861787) (lf 102265185861787)) (node (lf 8120639541) (lf 6493974564656153624584) (lf 8120639541) (lf 8120639541)) (node (lf 1144037465621446814) (lf 120956614574106) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3178765)) (node (node (lf 7010483411371519295630) (lf 7084387492795500675124) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472877) (lf 7231817308207136849932) (lf 139101174472877) (lf 139101174472877)) (node (lf 8120999977) (lf 8781713116566119088160) (lf 8120999977) (lf 8120999977)) (lf 3244363))) (node (node (node (lf 11074084997) (lf 95668786282536) (lf 11074084997) (lf 11074084997)) (node (lf 2751782921) (lf 98415820308494) (lf 2751782921) (lf 2751782921)) (node (lf 5436416009) (lf 6051252710184853962766) (lf 5436416009) (lf 5436416009)) (node (lf 16712114357) (lf 8117450201319434911804) (lf 16712114357) (lf 16712114357))) (node (node (lf 945853788618670227) (lf 126459138850916) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 3288703017) (lf 1112519962998456388) (lf 3288703017) (lf 3288703017)) (node (lf 16711950551) (lf 1071946878649925652) (lf 16711950551) (lf 16711950551)) (lf 9445881521099734106334)) (node (node (lf 51129505521685) (lf 9150341752166807830558) (lf 51129505521685) (lf 51129505521685)) (node (lf 9150449853405299277976) (lf 140746616209416) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15101321377) (lf 9445669799132769419290) (lf 15101321377) (lf 15101321377)) (lf 3375385)) (node (node (lf 10625756967207516225564) (lf 7896107289032050409536) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4228341791) (lf 90169349013516) (lf 4228341791) (lf 4228341791)) (node (lf 68726792429613) (lf 7674728330355460833316) (lf 68726792429613) (lf 68726792429613)) (lf 3277149))) (node (node (node (lf 1368199) (lf 116559775957036) (lf 1368199) (lf 1368199)) (node (lf 828759099802173576) (lf 114361222430740) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1712269) (lf 107761669537806) (lf 1712269) (lf 1712269)) (node (lf 16712114361) (lf 9445795923012080205892) (lf 16712114361) (lf 16712114361))) (node (node (lf 10268893319) (lf 6862945485923151052828) (lf 10268893319) (lf 10268893319)) (node (lf 1482931) (lf 1071978769118249054) (lf 1482931) (lf 1482931)) (node (lf 1008923978503880856) (lf 1062952873400696852) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 8658067577)) (node (node (lf 846764701413228684) (lf 8265042157312772997160) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738222026781) (lf 8707854069482969071624) (lf 35738222026781) (lf 35738222026781)) (node (lf 6778806341) (lf 107762877497376) (lf 6778806341) (lf 6778806341)) (lf 3227941)) (node (node (lf 1008911880453062808) (lf 9150611991234194735176) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 70922862567457) (lf 140746884644876) (lf 70922862567457) (lf 70922862567457)) (node (lf 8657952877) (lf 103365904662576) (lf 8657952877) (lf 8657952877)) (lf 3473785))) (node (node (node (lf 900812293645844612) (lf 109963645616186) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 103915728511117) (lf 1112511164086730778) (lf 103915728511117) (lf 103915728511117)) (node (lf 15034097864) (lf 9445669792535699652622) (lf 15034097864) (lf 15034097864)) (node (lf 114852675792889672658288700) (lf 9445795936206219739228) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268893321) (lf 6862999529118679597084) (lf 10268893321) (lf 10268893321)) (node (lf 1515699) (lf 738665108095533064) (lf 1515699) (lf 1515699)) (node (lf 12839492372788973043740) (lf 1062971565098647572) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224751809)) (node (node (lf 88521357615255) (lf 9372080988917983051816) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570810909) (lf 8781289767206029213708) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911015) (lf 7674728328156437577760) (lf 16040911015) (lf 16040911015)) (lf 3522875)) (node (node (lf 125905424130211) (lf 806221308240166920) (lf 125905424130211) (lf 125905424130211)) (node (lf 141300197728417) (lf 8191291194421656813580) (lf 141300197728417) (lf 141300197728417)) (node (lf 663601) (lf 129755526299716) (lf 663601) (lf 663601)) (lf 105563317338136)))) (node (node (node (node (lf 1089541) (lf 138548935098396) (lf 1089541) (lf 1089541)) (node (lf 3154436131) (lf 1112477078286237708) (lf 3154436131) (lf 3154436131)) (node (lf 15503909065) (lf 882783596853755918) (lf 15503909065) (lf 15503909065)) (node (lf 9224480056518695862450) (lf 8707746005082144538672) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 96217938911367) (lf 136353669906516) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071961176731410598) (lf 15839158380) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14967038163) (lf 846764694902669332) (lf 14967038163) (lf 14967038163)) (lf 9335178535360133824700)) (node (node (lf 18143888236565) (lf 9150593952646429409308) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120639529) (lf 90169080578056) (lf 8120639529) (lf 8120639529)) (node (lf 70925010329693) (lf 8117360110635189665818) (lf 70925010329693) (lf 70925010329693)) (lf 3293453)) (node (node (lf 8191210140627843072142) (lf 9298023803242437673012) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100905906333) (lf 8781343810401557757964) (lf 139100905906333) (lf 139100905906333)) (node (lf 598057) (lf 114360215797796) (lf 598057) (lf 598057)) (lf 3211601))) (node (node (node (lf 13221798021) (lf 117659019165736) (lf 13221798021) (lf 13221798021)) (node (lf 3288670217) (lf 990890333842407438) (lf 3288670217) (lf 3288670217)) (node (lf 14027399305) (lf 7231844330904412749838) (lf 14027399305) (lf 14027399305)) (node (lf 16443547861) (lf 8117504248913009967172) (lf 16443547861) (lf 16443547861))) (node (node (lf 46731190542357) (lf 138553901154406) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751783081) (lf 1062963873282097232) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711868569) (lf 14764703764) (lf 16711868569) (lf 16711868569)) (lf 9408965512754617893054)) (node (node (lf 33537050976269) (lf 9298194927933650157598) (lf 33537050976269) (lf 33537050976269)) (node (lf 11585104750433446281242) (lf 7231970428395444469768) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 17248821469) (lf 9445732849527552720922) (lf 17248821469) (lf 17248821469)) (lf 3244315)) (node (node (lf 123705863954589) (lf 9371900858127027437632) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575611) (lf 8191093036038052151308) (lf 12953575611) (lf 12953575611)) (node (lf 16980484269) (lf 9445615761434799013924) (lf 16980484269) (lf 16980484269)) (lf 3318163))) (node (node (node (lf 9740205143286557491204) (lf 136350985551916) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941055082509) (lf 129754385448980) (lf 26941055082509) (lf 26941055082509)) (node (lf 1941725) (lf 130851414065166) (lf 1941725) (lf 1941725)) (node (lf 8389615675) (lf 8781641085360360095824) (lf 8389615675) (lf 8389615675))) (node (node (lf 10671546503) (lf 9150341751067296202780) (lf 10671546503) (lf 10671546503)) (node (lf 1482805) (lf 1153057310265835630) (lf 1482805) (lf 1482805)) (node (lf 6376104027) (lf 1062957271447273492) (lf 6376104027) (lf 6376104027)) (lf 8658067521)) (node (node (lf 990895282651873420) (lf 9298059825442386935848) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723570860085) (lf 8781650052977196253192) (lf 68723570860085) (lf 68723570860085)) (node (lf 59930162274341) (lf 129753110380576) (lf 59930162274341) (lf 59930162274341)) (lf 3506479)) (node (node (lf 1017911383462019235) (lf 9372062992111659581512) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 96718788228421268019740704) (lf 8191147079233580695564) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 909393) (lf 122057602613296) (lf 909393) (lf 909393)) (lf 3391869))) (node (node (node (lf 106507) (lf 138550948364346) (lf 106507) (lf 106507)) (node (lf 130304812884109) (lf 16577200160) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430134419) (lf 9445732842930482954254) (lf 14430134419) (lf 14430134419)) (node (lf 141304224768237) (lf 9445804944504986124382) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 12416393353) (lf 7379535384781250838556) (lf 12416393353) (lf 12416393353)) (node (lf 2023609) (lf 936823494652624904) (lf 2023609) (lf 2023609)) (node (lf 69825498701911) (lf 1153051255569743892) (lf 69825498701911) (lf 69825498701911)) (lf 1157564759124213952)) (node (node (lf 88521357582479) (lf 9297969755648862617644) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557187765) (lf 792710503452540940) (lf 106115557187765) (lf 106115557187765)) (node (lf 6913040457) (lf 8117504229121800667168) (lf 6913040457) (lf 6913040457)) (lf 3375425)) (node (node (lf 95119098552453) (lf 806234502379896840) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197630113) (lf 8191345237617185357836) (lf 141300197630113) (lf 141300197630113)) (node (lf 1007699) (lf 122059750096976) (lf 1007699) (lf 1007699)) (lf 138548666662936))))))
set_option maxRecDepth 524288 in
private def p26711 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb9616782e4812b020404a409d8102027204bc081012d021e03f8086811701fc045408d80fe02323c2c2d91e791dde3c287768e5b1f54396477d8faa1e9a3bdc77d0ef51d0e3be87428e6b1df439a472b8efa1caa3b4c7db0ed1003e3ed800e8f2b1f0c3d740af8fc202ba3c9c7e10fbd1dce3f0877283b31fa40ec47798f7e1de23a9c7d90ea51c163ec87048edb1f643dd444f8f32113a3b5c797089d1da63ca844e8ea71e4c22742f58eda0bd2396c76b05e91c1e3b482f483b31d4c0ec40af8e5a02ba007c707001d1c16382800e9e1f051c08a43bd877a3c3a759c6511d653abe21a8eae8d6f193c35b434f85b20d3a35fc64f0d7d1ae632786b88d7b193c35e40b785ba02da177c2d705dd3a163288e848af319442bc41df85b6077a308c6111e613bbe03f812701523bbc0464f6f888201d27b6c7890e213dae127824702f605dc1884f69851e0c427b3c2970b9d3d961fc8d9c8e1300b4135855f0e113d8e04087110e4a017c04b80e702c6073a6cec0491b393d861f382950595367602583108e2b1df438a407d84d6367203dc07b002201f27afc67309e9086629a87008423086400a82109ebb014414c80a29e9706241884d079a0e04e47a54d07975a04b4683476f85ea1e143b7473d8fb61cf27acc18f1eb138ee71d8ba9172a04945f24e3b9c76048409d8d249c7735c40978d04986708fc0314c238e221c663ed8718982738dc3368e3a8f8b1f14098814318251f16611812918651ede3db87c50f193d6e19581d69eb304547abc01701413cbe0108f2e9eab1abc14d85d09e933d240804b8f971e04e4091813d17352e3e7aa814502622e3a7aacbaf025a342239dc52d09e91cbe39d80c50fb21cba7a9c0fb03a93d4607e81d49e9f074c0e7832d08053d3600c82128e931f0c3a44f4b82462e62032c02d0ab21c22031c0650002018a7a4c30908011f3606387318f9a1cc27a3c73b0fb21e1a3d6c7d50f590d2e16c834a9e8b0cd41884f3b8d5a3cea3a8c77d0ea13c9e29d8f269e871ad428a4f418c0e184c34f4f3f8d5a174279ec66506953bce28f84f48897112c2248ef28e431df4390474f8f8a1d3a3dac7db0f693cee29a85149e73011c0504f378042022279ac6530c9e1462799c6530c9e1442798c3030c3615e2767c64f0cb23b3a797c0870e2e1c643ec87db0e761c44083800700c13cb60aa81d69e5700840304f2982423c640548eee8e831f143a04f278d5a1452346c6830d1a187a792c65909b53c8e13882c29e430fac1fe83109e3f0b7416d801c9e3b196438147618f7e1d8278dc7a50f7211cc22484f29dd700b47754f1980fe00a409980869e2f05fc0c183109e2b00fc20e47678c9e0f2c3b346bb8c9e1aea789c039088a1072788c33304ad3c3e32e86490d8a171c3534f0d85ae0c9c177434985b20d22785c05f0e471c8c3ec870e9e132e9c0978d689e0f0bf417c81a08f371e6c2274f058f121e7a781c0891e0311cc77fc7210efa1e921a4c3c906911c4e3e687129dfb128c2884efb8276347a19ec2d1020a0cf277cc2d106793bde17e82f9032d1f9e3f487e69deb13940b781069de702a40834ef19dd202223c4c7db0f113bbe0838eed9d2a1c5a775c087082a3ba6390877d0f211e0e3c187850fc91dc63f487709dcf0f3414e4c8d825e3232772c4c1084d3b8e1e08223057e0a72766c64d1d993b8632683331d993b7e1e785ce9dbb0c1c17c82568cb71934199865a9db7193432d4ed982862e6a3b2c4a30a251c2e38587648faf193c33186b68fa70b5c1c983230c7a0bba3c0c7810f8f1f543e9475b8eb61f1c3eb419d85ae0c8c177419983320c240ce4ed782562e3a76ac1b51da71c643ed874c9da3322c0978cd48f9318f434d47398faa1ce2386c64d0c6e0ca432d46018e1a1f243004ecf85f60be435c86130af11d8e3f087628ecf199c35d4737896e133421340ef81de0bd43b387369d9b18cc32d4c878276321a765c61706213b26331861e9d8f19041784ec58c9e0f3c35d86bd0c2e0a441884ec381ca0c42760ce8b16f604945c34e8b825e048465246a185b21a823d4c2d90c9e199c30f42ed85ae0bb2178c2d705e11dfe6cd8de104d62f1a399c65f06770b4419d46a18cce3a2a151c7e90f510a86150830705451a76062878d0ae71f14399456d82f605dc08c82d90696183418842eb85ae0baa2a8c6a10c0a1a721a6c2d90cca0d321efc2d906910ebe1d783df05ea1d9c3bf422b8ca208ac2a88578881715b43038572880f102c17c84069d7f0be418382549d7b0cc412b4ebb87f60fa41884eb98946109a3c5c7cd0f153ade19582571d6b0c1c201449d8c96127212cc32b06620752129c25305f60962759c22f0a9e15e2758c0a1014601dc03a80e1079a0cc47464eaf881a156401384168e13022438d87090f16105a756c71d1d571f143db4ea9804a08f403047598f7e1d62753c48909ed3a9614580989d2300ac748808980fe022204cc08101313a8e01982390aba07aa750c07700ea0cc41284e9f865a10223e5c6010f561f843e547678fd21d9a74ec24b00ed3a6e07581b49d331c5c74bc7d90e4503ce07983109d2b1f6439d4e938e7a1f6c3924e9183d61d5e38d87cd0ead3a3e23c84989d1b194411383109d170f2c1a74e8983ee081400e4e878af6164c4b84e85844e15e2741c0550859) (q (ReplayFast.packedGroup 6 0xbc2870c0db0039437e0228094875f197484686770f261faa157c2af043a0eba869c46901353a0e2ba8e8292b3434c4ac470b8e161f9286ec7710fb9276e2ce858713b516162c2859b0b3e25c286dc02d1de2105286cc6510c9e173286bc04500c13ede0138fb6a1ab04a46f350d38b36167c2c8896e93af367403c495992b2164c2ce89d692b325742c78958a1a3004c00880e4a19f107c26e4f97808a3e5c38b50cd831e3ce2865c1630a25432601a8074a18f05048508ead09e543163cf87891f89430e1ff80fb03ad12c62588426a1831c6c38c878b0f3e105423984830a3613ea85fc3cd053d40ae08f902aa1471c6474b90a3010d42f6016907ca1773aac27c50b98d4a142a85bc3f3059142d60a58114a16705f428950b1807210ec3df50af8212031c1af84f6a15b19cc27b4f9d89c23e72855c7b709ed1dee3bd87b8a1531d0c3dc50a7882a1edc27950a582f23ce2851c001012d42860148141010d427e01680868b5b103401684890282021c38b871b0e3a1d4c3c58eab0b5a106284ec44100f212fc213509b845e15e284cc01d1e3e08a418840f1819a06ac07850978022006410b50958536060c05250938cc23be2848c62d09de19da847c0530145423632e86a693ab013421384b900e91e061ce8f0c8afb1e044ae895b0afa25623c0c7810b2e162c4ea478193b616044eb43b187621b6c18d86550f020f72845c6630d753bce26f8ef2a11309ac04450878002021a842c55b1d21419609d906520d5420e0278eba9fef008c7fb5081a0fe3bfc835507f804241f609d8086a0f71c1c239507981fa03d418850779f2e1c3a83ac17d03a541ce1ff82cca0e33e5c3ce506f8e561e92836c165012d41ae29584728e0f1c543d240af801e02bc38350698d5a145a833c3ff03ad3f360108fcca0cb3bfc043506389c21da2830c1850a29417e236816d01354176392878908294146320905083d7105c3c787910eb21c540f5800900c1416e11982c6a0b31c5403041938326028282bc0330abe106282ac4a7084d414e29081b6a0a30824176504f8a0e125c213504d8516026a7ffc1191ffe0452825c4410f7f013421487bf084d412602684411d713a962378ea4a08f12247e290458f6e3eca821c66d0a5a13e2820c30d053d40fe2518579085940f63c687910ae61c5481dc0c5000e017a81cc0a9202940de33383cb0d7140d621a8f6d808a00c47fb8f6d1f8b00c47e2503380ae40c62bc84248e5305b42908728a05f3aac227502d9f66401c39587b8a057008c0228ff70e221c3c39e8e97089503fe0b28eea81ef03fc07b8310a0533a547c1502788d61d4a7b4c0a11ed2028a812cfe10119408e0238f50a043064c0ca83109ed30f347b4501f806e011c74e4fb38a423eca80ec7110e323cc280dc71b0f163aba80cc1fb0039405e0758f310e361c4c11e8062a02b059c809c4e5020d3f360998fcd1fed404625383109e9706347a54f9589c205947ca8106a01f006410a500d82da06d2394d007036a1d3c394500b806e01d2804c0570621401e2369006889705942258096a00f05b404b500587920d2a801c49f0901400604b8e99010d3ffe1e487849ffb011402f4ffb805a15647fccfe1010d3fde075805e9feb147c2784ff39dd23dc27f8c5730e393fbe12f80889fdb05bc3d341f583ea00727f5c1851e713fa67ae8f171e713f9e07d8f509fcb00b412f8fe38aba02247f0cee9082d3f7e05481270f313f762ca88de9fb712842404fd988da3a2a7ebc4351f9d3f5600d82129fa73cdc6118f2a9fa300247484fcf804208f47d48f6d1e553e4e0938f929f9b308c0434fcb828212243dd4fc98d12187a7e3c55d082d3e8e01c80fb1f453f1624484149d6309d47584fc38a921c0a7e0c7030e02198c35f4fbf8796199c35f4fbd8a9e15e27ddc6eb0d353ee6050804f06213ede11f843500c23db420a4fb581f601ca7b0c4910926187a758c03704960b1c7b082cd052203cc7584fb389be13ca079c0f901e53ec63c88faf8e42021a7d6c717010d3eae25380e49f53157421a84169f4f110403b4f919f223e727d2c03b04e602427d1c43b1f43013403a4f9f8d5a14427cec0a90256041a7cdc3111f33036c06f801c9f2f3a5c04b4f958e821ca404b4f938152041a2d8c63f092916b62d684f68b5f122401885b10b5e13dc3db8f709f233d1c7b84f8f802e01d27c6c0c109ed3e2e026801c9f13128c2124f879eda105a7c2c0fb00f53e0e3d984f29f030ffc0e94f7f87fe07327bec3ff03a93dee2c8859300c13de629b85129eef076c00e47ef8eee1fba7bac141005202327b9c5630ad2187a7b8c48908313d9635686fe8213138405481089ea300dc12580729e7b0f9c7b24f318042021a794c29701453bd60c083109ddf13943d34eeb808a025a758cf6500e53a3e14b80a49d17011404c47e98cce0f2c1a547e182de1e643efc007012d1f6e123824f06211f6602980a08fab0fe47a847c3808a1c5c74b80988f7f011c75847bb80fe3baa3d7c0831e511e9e0148eee80cb10340324709881a1c223ccc0831de91e5e0938e8a882b103420a4419881a1062209c40d0825105e20684168933192c24c46a98c963a3a32ac6470ca9126e325849a8c93192435446a78c921a9a19fc2d1067d04260418108820f020c083409b8102026a171c2cf05c5) (ReplayFast.packedGroup 6 0x10a4213861101c23a323dfc24f211e0a4c14787d9234a011c78f87bf23b210b4328822b2139481609d8fb294ff29fc53e80f6a4070a5c79f520194a246ba8ffc4e50ea547f62179132a3f703ac7fb80c3800e030a8fcc24923bd47de27084df1a6547d616e82d9023147ce292852f1ce547c62918472a3df058c3ec51ed831e02828f5c24d00e547a63208f0ca3cf10bc75c51e59d563bca8f1c4a10c3d47860c280a4a3bf0b9c10842ed8c820bb28eec3a302920d3a7dcc6050c2615ba78bcf171f71037e14b8f671e52174416382c9014a037c1e8832b1d19476e481859d11ad476632980e1062144761d1810d0755439e16382c906560952870cebb0589427602387db00de43827f6c3f905993e5620b8f059e0a46ea18cc02f21cd0abe18c82ae8897047c2254f91824a3e526b9c0311f2126063eb8d7287bb1b6c1ee435d93020d727e5c04d213927562728fec8763188c1d845af88822752226c44d0b5d256e299911c8b0b16144ad407d84da01f2169c40d1f95076616981d89ee300c47b85153806e454a324c3b90c9143ae2a190eaa1270ee48494f2782fa3c9a084c12b0211438e19390e28f0318f43c048c59186222c36d88c4a3af0fcc16651d585de08428e9cf3d03ad47460268a99887e3a72528cf05082d0b3e22f82cf153117261e082a48a0f137c283450b8b92142a167c2cf14a142e628f90b8a39f151c8c4519d87de075a76fcedf0b991f3601b919c85ab150407d8f2c859f00b416a82cf214212243e64ff3805a3fcc85047cd82821f3438d51cd881a1eea835d0c520d5411e09b9046a39705241a0817b022547260be81490229471e29084df218d3a7601b8e9ca38b3ba47ba51c381ee01e28e0c04d1edd46fe0998ffaa1d346bc8749038a37b156420b4f63808a3d8a8ddc4650a3a11ca8dcc593203946be23291aea36f0114803467789be13d2300c6010fba19da8dac43520b30994032503b886a08fc82c8eaea073047c81c47358a5610cc013848901d604dc78d87150e6a40ea8d9c0532269416e144905aa23713cc2328eab223546c6236904e817b02f403151af8a4a11ca8b2c16d08da148426f9164a35b058408b51ab8946135a8d4c46920d5416682c8790a34f151c23b502789be409a8d2c0471e51468e1dc866106761fbc3534f7780ae3dda20dc41b0ad6117c24a4d738d7a1d9c1e283a69a0b34140b78d729c77197c33b4b8f971e38ea321c6431e1907960f282e2a343198419d519f80b209523c1c7c70ca90f7618d862306b2197c1ee87830ce918a631e82ec862f18a418b519d8496084a8cdc3cf0d7946661e385d0a32f10d47fc4f9788d21e4e7cb8f308e5b1e4c3e8421b84361cb2844c02d21123ba482b51958eae07ba8c9c3cf211519263308648a03b0084022901d00c14646192864104060bc28c7c5931ff1463619482eea3171e2c3b54f49865a07147a44f0f82f23d5c7875189887a11da8c3c6350cb546162ca88b0a2cb459428351838e561f021cac395080d460609d808aa2ff00dc173824d041d3fbe0158feea2f31a2c8bc46978d2e187a8bec053003945ee25385770621440e23691029d3704dc74d51798d02187a8bbc0530fb2109c0b184970a0d45d67258cdf1f3a34b28b9c32705d545c60268076a23f3a2c10e8045012e008402f80cd0776447a8b7c297211d41de83b805ea2db058c07381d09e9b00447a6516b803208ac2145169809a10a28b3c8b10b4221028b2c7c10e56025a8b1c54703ad4586073851b03a9457e02380a2a2bb184c35c4f2d87e63cb28adc15304ee02428acc0b102ee04528abc32505d545560a98090a2a709140ed820ea2a3092c166514f8aca158430f514d837e1f628a5c11d1ff14526109821103ba0ba430f514789c204940834f5f827a148426f8f5ea28b009c2198414a09f137c3b68e970a42401c0b68043209d3f3e21a80451f9d450e132808889e310543db84f0a283151423b513f82763ebe27a8faf0f7144f630c860708a2125289dc4a9227302d42405137830a1f6289ac4391d713bb67768086a267014c75c51318d221702897c3ed225b09241664317862e1952895c02120f5402602a9008a2530c3412b512786620402892c52f0a4e398a891c1b91da63c62890c433008a11a438b871b1d2e1c4c04c809700c243dc06683bb043a447e18e80eea0f70114234907b00bd447621e84a309a9123623c848ca2371e8c23951199e02021a88bc121213d44560298426a2272074888c8190b2e2012887c43308e5403e008900ea00b046480281149f5300cc7d4510d80360852885c35510d144263f9880b0182204a883c46908e5441600481e6a20705bc775510184ce023287fc8111026104440c50fd911e226c20888aea1f7189c32a50f987a21af24edc9db1896156462949db8aba156c638498186da0dcc1b0899692f325e41ae88e506a623a21aec97906ae0d744bd495d84da43e24adc9db12ba160c4ad497991ce25e41b48980a1f3099c6d24985a1f226244bf8353130943e687c898106be25ea87cc35906d625e206bc0d701a6007287bc433004e017a87ac02d011143ce2348098a1e311a4785c0451e160262877c431086e281a876c59d108543ae0aa869309f51f8674a8e9708da1f82874c7410f45439e11c82e103e13fe60168ff8a1cb037400e50e38c86))) (q (q (ReplayFast.packedGroup 6 0x9c48fc4da784d6369a6d4cf751dd23dc202fc05f1b5210bc8d34ac582fa1d924d1d1e50e390bae21a8b5280bf4ad402f8da9085e4a1c916405fa53e36a4217805f0b52103c95a840b0ab24ae495b85e91b8e2b145a98c7701f6093c0269049084e10a403a8e6719da129c00989d51d1a34dc1f3817b2396075485a8de705d612bc73082e10912268a95ccda9085e3e1495a922da45a36a295bc4351b514ad62188da8a53f36a421791a71b5210c4135842f1b3e4a7c9164fe7809a3f9a959c04d08554ac600b84269b5336a403252ad84963d347f350df9e6e1c5c38d8e970e263caa6d4c05f04da36a42f48dee9b53437c02f8da9255a4abc0168559082e1e4438a87871d2e0fcc12d8f2b23a217a459b52af8bd617a470252ad80be17a463052aba01212b42164da980be36a403250df823a3fea6d4c26b0bd236a2795c0451ffa3cac073823321be073283bc04520ed4aa62a09272a54b0b5c16c83a0a52304fc0a28cf4a51704fc046517f9e6e308c7fe40d987e64a2a02fc5a9081e0ffc02f80d9085e4a3c948825b04d609b42ac84311bce152407d81d71efa45fc796814902c632c46e08d731a1d4a7e0268e9ca523036402f929f085e4a3c1ff802d25221564218854901f6075c7be811d011a1c7c38d87590f1603ec01684190906135c03d824f048e08cc82492a503e232f47b882e11bce3cb46fe52a5950e370c65891d913aa05ec6875291885e4a1e1258f84a5071934327870081b3036402f8447251d45fe12583ff058600dc7a880191e9a083c8bf82d70c8215242b58f7d0c1e0f346ce40d981b201948bdc26b0bd6367a06cc05f07fe00b48a8825b04e217ac6f38559082e1e44390808d027e32f202fc5eb253e03648bd83ff00be152c5919291254e427457c4b23a50e096c16682c904660a24941405f964600b42ac84170f221c5439087871d2e0ffc0228f370e12018412d823300be0b1429d82891fb2370a06cc5eb01b245ee2178435251e2cb2501c7030dfe1964357876ba0121136213917b0851036694f855907fe00b420b878b254a152c95492ab04b6017c2ea8b3504b60b341218249059201fc20682951406280418880d9166211b426f876b254204742268af8a5434a840eb52ab805a105c3c887211e6e3dd457c52a98a960ffc954825b00be4a9a954c559005a105c3c887211e6e4a9e2298b2ea54b17ac94f8559005a105c3c887150f0e3a5c1ff806504b64a9429d8b2d005a01140308233058a0a2404c846d1bfd4a96596805f8ab200b420b87910e2a1e1c74b804500be3fec03080e7023a08cc0e890dfa1be0b1294cd29909f54a8e8048eb8a507011480e8f2b023a1c3c0e98e9725054a1e0168f37008a1c5c38d8e970e26017c03080e704664a1a950c0d503a54a7e2f58c59253b10f4947529ba51e152c87584c91e5903660c081d501b2144a94cc4cb0e054a5e32c8310a52b0dac42752938d261bfa948c26b163d4a3e2a58476a51b058c0e9528b84e20b32944c1630ec94a1e0ea82cb21bf058c14490dea50b058c0e8528382c6025239dc13b0cda1cea591c709164519de29086769fd31a4c91340f9808e03e47f4528184660b7c1085267a49a499c6ed527f8a921bfa93ecdff24d2345293dc14b022d42b624484df21590e0e1df83830f0902e605c805ea4f33d2c0524eed82423bb493c52678bda499a834c28310b9169e29a906889c7169c2718752a4f3048480a50d1894a434293bd0491c1949d62f58de0a4e7055427d527186460c42937c4bd085949b638d878b247d49ae12f8da49ae713846b9427b807609ea85fc0530852423c11790bea4d311ac8ff5267a49a3802854d15521523e72932cfc50f6e4552931c49702c6141a930c4c903ad45562708489025613ca13dc27b22a9497e329864f0a2d497602984a3030a14dc28b842d0b96029a8f5c64305de18f427d40f9806e03e48f5525b9e8e2e4292cc3c10805495e32684daa07b009c0758fc5091204dc81e5255878a1af2929d1af1c5949362f5924ca4a317dc594524f9f8a122409b90bba1761e32926c5f71bc1492e2bb842ca4931c443c48fa8893f127c7cf52478d6219a2382c01b042d02e605c8704a0830c24820524581620072921c2d705b60852920c52b1c5908663568218a47f00cc7e3523d85ae0b6c305861b0ad6085291dc24d048a0c4291cd1af17bd48de35186fca46b035418852338bd62f4a918c01b041d48be0c78f57023548b621a8b2c9f07137c290813709123e0a915c2e7041d48a6058811a9f6704dc2448fb2a3ff020c8ff50bf8fb242fc847522782a213ea573c43515cd4896296922387ae06da910c139027e328a90fc047006e3c7a684c293014a0f0c1644c878f2e321c09981411a11321e3cb8c871921406610690189fab004c7ea521d85ae0b6c10b48b7916e160c45c521b827205146bf521984ce367a90bcead0119064e0278192a42b0fcc1d5521380a23da2908c2930149483e02987d902fe3da2906c6510ca6014c216520b82f2045a652c13319a9327e65281450282327a652cd71027e3292904c0fb2389481e1498183014d4716037807a9e8f3f147a38f9c96c314742948b6081bf0a5c8f090950ba2037c164861707fe1aea84ed1c51f89365628e85291b291efe328842c80df423c14987d9234a011c12787bf00de) (ReplayFast.packedGroup 6 0x17cc28d8d991fd20fd434992990e061bfc32c84c70d5e275a1e4c24b006e350c3e68ee91faa076c08c8345079245248ec8a5d891e12023aec00f04b61c243ae8ff90aaa157453082d314ba03ec90c855d25a529762aa8709255a2972530c25b255a32d23aed29b001e1c2408e92cd05a604fc3ae8a611bce114c71e4a61801e4a6c08e92cd027e1d74169870914c20b548e88e5c94c3003c94d811d259a04fc3ae82d30e12103c2058a611b9639742ae927c94c30b54007475d85a6096c384875d006e092c5528a111c7a2aac2a080fb23a63d423aec25b0e1237ac169870907e61d7491f8a5d85aa372a3aec7870f163a5c3d0875c9423092c06c475da51a0a2416440bb81762a6463a40bb9e321c643cf91af209231f2007d29b25ae02f494d80bb0e12003c0d281331abd06966748ca70276114c678400f8e1202f494d80bb18a6078412d802d00fe0aa423481a5194e04fc82d800e817702ec96b4387808a3dea05dc25b0e12047405d8b05259e04fc0938b43161e09bc2298b5084df1c245078a111b4a456496e83f30a82177c2f98b63058a4b6c5b240bb8e1202ec1378cd7259a04fc2298de684df07843848cc3023a1c24016807f055204fc007928507fe03be2f98dee801f103420b84150aae003a05dc25b0e120fcc05d80ef043e0b4c72e85471645087e08e8709005a33a46788f2b082a13ac2a381d9887a223a077c11d04b60fcc384802d01de049c0ec821f0aaa3cac20b421f808a114c8ac8da507e64a94560854125ba08447ea8d43239204640b18e63070e11b49398097090641720ecc4531a6903be2298ce881770fcc1a8811d03460784384802d081a01fc1548469250a105c20a8557001e297453092df19e24ad4275910722561e84077871321ad003e02280bb017e43c47fe8711001e087c13781d90eb94b7e01683f3250a105424190eb0e1217cc67f52dd8492090c18852dba3fe1a4c78e4da582f60d0493d40bd8e12369405e4c53960a04cc58e40bd805a103c6138af318a6276c11e923f1fae3fe43c7879100121d6438a80bd03d94b663848d5f235e49da3efc1650fbe451a6bacd75027205146c54d759aea04ec71e52d78e1200b47fc80870e361c4c2c990d716654b568d792be834b06948dcd1b91ff14b4e384895d1b6936963848b330e123f3c6d24f2b8f0e1e4474b87151e5545861c0811aa2ab3f143c68eab0ae612247a380a922aa058c8b080c4a5a3013421f8426a433092c7a68f50a13348646f3422da13208b4188431d858a0bec18e51238266448a890ca5d19d229848904cd799ae0b4c09f8e3c99af335c0a28cf0a59f2c141698b56a59b1c246615285808a1e1c3c8878b1d2e1c543d0928496c302fc20a4b5b8a8e111c23b431d85f20a9a077c31d008a3a2c04b821d01dd2d565b08b550a462d6a2b6c56d0229485e0168145242e4b2e3388ef2a35714dc8d552c983160c42963c27922614b168ff85cea2433cdc01691bf22414b0e299876481df03341dd80eea5831b7c4dc52bfa092373a95ec46d20ed4aee0908d3aa573362c0978d0aa56f05948a352b58e4a3a5c3c4879d082a13ac88341a78e12357a0d2c469005a069488781a7035e41da82dc7870f223a5c38a905aa50b3ff42349107012e039c28d9284a0b7435c82d8e8aa51b11a4883809b0a364a3294fc04521ae11a482d809898a346ec628529b8e123172949c28904660b12947c3c50ba148869108de6a3ff0a448ff52818d5a0fd4949511da23a48b61a783a2954b0b5c16d820e8e132a9491691d10e1149f621f8890a4e310fc8b8522da45a00b42ac84170f221c8478c85eb197948b602f85eb1ab147fe14a8310a3cb37041698cb09a3746a477f90bc954b00b42ac84170f221c8468d8aa523c947f6296924e9a37346c552caa51d5e1e4439091fd20fe3c642298cbea3fb017c64d82d308a6356a8fdc53308ed32ce09d8133196547e616b9270954b17ac5968eaf0f221c842f58aa51e3232f285ac13301d642d28f2cf1915f1478629a8f9ea37f022438c879f0e2e3a5c234917f1dd606ac88351bd805a04cc0758f191ff21c6c2aa87130e6242d6031928123f5369e0998cc4954f177c6b04709954e1c248df8cac9a8709c40a88fd50229346e02f8b14966f0fd41624aa78e12017c6a241a588d21e7c3ce87a10e323a5c3898f311dd606947fe4aa580be35620c1c5350ec905fe06a810080bf017c8478183085e017c9048183085e469c02f8293052e0a3c0c1842f0bd22a941ff91fd0a9248343ec8053085205fc30883110cb23f02552cb37086638120c2c1490399060e02f916f0bd2017c0168aa50baa2a9c0c291e1014a05e40c191bd0f221c84046811d1a360ffc2a5928f1f82134c0eb4d1b9a86049c6804185954a1754553805f0526017c2f4802d0ab2105c3c88721011a047470b83ff0a964a3c0e981d7030a134c7e04aa78baa2a9a686c145025a34c2552c5e904b6343455290b51c2d2a9e2f58e02954b09b412d805f051e0a4c6d38aa7154a346c6f650b587fe0b2268dd12f1e2d343602f85e9216a168c136826b04b600b403f840d226e1f640bc8559082e1e1c68691e508d647fc8138d1b1a264a6c68b51e5a41a44dc54e91e51bd134366d192691a194796897920ea16b168c016840d226e1f640bc8559082e1e1c2ef927c9dd3)) (q (ReplayFast.packedGroup 6 0xdac4cc499d85b20b5c4ce89a906be27126d3c1211b4d38f693784289bab10c45a44db588661c226d2c053241a090c1248da49b4f3a54934800d202913e609e84f89b4b40840504d7582c602826a1c0b51ee51cbe3978f9c9a2306d4283876d0e95335e09b8bea995f10d43844a5d8942297263acebb1f81314e1fd870294bb02d452e4b65864e47aa5b1c18f0a252aae3d084728f771a3c2e045d78bae395205ec66f017913e633984f880df483403780470f762a44552c0391e3d29fe0968a63805644023ddc7bb211d28760158029195d023609f82e1232a02323ddc28f052629fa079ca6314be0c42037c06f006a423c1478293008e48340798f1f01ed01be8d2806f17aa1eec03785d517a5286e50e8a1b0621288e5118a21062129fe07b80f294f700dc5524a618bbe2f523ddc4550f7525765c5925b18051eee231806f234a2f542ef8bcc81e711048e2407da2e601ea037c7bb04b601bc55590a51e72058c8af828f12ba1c2453f807d049629845318acf1e8e29ea03eca7f0f7601bc555915f05260a3c4ae870900fa2a7c55080f28f7701bc4ae870914fe1eea5a1c1271a492c8e09d92ba955729fc4ae870900de3ce40b18cc31abe381c8238f471a324334706406f88aa01ba53fc45300dd01f6384802d00fa330c70383f3028206148aa8d1894c3011c9039023006e2a94079418582f20612508c0fb0a923df22a1c3ff0a86075a449ced1025a0514648469795022a0c188406f888201ba307c0d5033501be904806e8b03046c08a8149069501be037908f05260a3c80f895d234a284403d840f0c1e20f45308697112616042ef8ff9026632da34bc6510d2d29862ae85df1b4e3fe2307ca930c1d284603d908f05260a3c53f460f81ee1944301860f0c9a15bc2be49d7871604624aed08f05260a3c2178047234a48348e284290d2f184407b46878d0e1a5a476c11b022a0e041c482cc8ebb14ac8f946938a5a396a1e4c13b19c90e1e3068eca834f0dac478407d80fa069a1bdcda914ad09be2ae8da8843f243c2c18910834b203c3698820817f1c9439387890e263dec20b40bb817602fc0078709010a2d6c22384531aea0584408400f817e02ec0078709005a0214044871b0f1648fc0d2875d1fce35d40b0844110210696384800f01764a6c05f802d01121c6c3c584170aaa06943498037049611047e58958834b3f9c01680890e361e2c91f87091b6a32d409f8441257e20444ea814b1a2102fe00780bf08a61c243dd40c3a3622d7205fd29b0176003c38483c9005a022438d878b082e02fc09f802d01121c6c3c584170e12164c80e8b32817f022438d8713070e2d0a05ec3d706f502ee00780bd04e202ec05f81a50186111c42a40c384e21c24061826f194e087c09d8cf084df09c438480c3023a04cc0938d8313ae342a10fc709005a329c67480891dfe29820d2c0bd142202fe05d800f0e1200b410f90db04de11c40d280bf2372114c96741a58e122c140d291b884df003c0168709043e022438c879f21b602ec1e480bf23722d4458e85df235e441c2f98b6316ba146c5b284a31f3d02fe62980bf22fd087e05d800f0e1200b4476821f213a2d5c8bf91b9017e436a10fc8ed001e02f405d826f08e20fcc1388709160a087c8dc48ed801e02f405d83f304e21c24016815521be2cca137c709005a022438d87130f16105c1378387259d09be38490db04e200b4044871b0f16105c2aa8ee909060fcc0aa90eb0a824aa4766826f237223a447688ef0dce2d92137c1550e1209c41e490db005a049c05f917f16a209bc58743c9a2422c1205dc0bd04e2003c384802d12ba092c61383c9188a04cc046871b0f16105c2aa8f4d0175257605e8271001e1c240168af307923114044871b0e261cc43c584170aaa42d461343c98e12003c1e48c7b213a309a1e4c709001e114c63a90db0906309c84e8c7b21d617cc64140bd801e00b405e83c91fc61c243ae802d0e12022438d878b082e1c643cf8b228d2700b47f1802d1b8a354404487190f3e4b521e4c0bd001e1c2401683f307921a4c3ae923f0f221c84046811d01f6458a3ddccc3213a381a3aecdcb213a32d2349c2d501790f26384802d0112436c38d871909061e2c3cf923f1b8a17cc6ea90eb1b9646ec95f41a792ba37aa007c25b0e1200b4007875d034e3fe404385550e321e7c66182d30792092c7a692d9153238021e4c55d1646372a061c02d010e1c643cf840d0f76120c7fc855d0aaa1c2455582d30186372c6c58acf159a092c3e68f4d1faa077454c8e5d220e177c8d785f30a3639d47378e770d5a400c1fa868d0dfd030e01680870e321e7c38b8e951ff215543848b2304963d340618693153241241e48e6302a2335a1e4c24b006e2a9474a8709158241241e48e6319af40e469a46939532360a061cff90aaa1c2401680870e2e1c643cf8b230496084416f8ee9006e1c6c3988e9708d2441c2f985930b1e146c66b869307220b14144809b013206ac0614693a182237c3498ecc99af36641fa86931f961c0a591c55d1aa24b542298dc495571c246538cb5006e092c7a68aab19e2346c54c8ce895571c24530927119d1298638491070bbe46bc2f9851b19fa33dc9408cfe834f4b3409981a693af092c01b870915022a0c1698d8b005a0f242aa84170bbe1e2c6cb87a1220e) (ReplayFast.packedGroup 6 0xf601f80390e4e00f22d9c30305ee09542d9800e8e4f0a24007830305ee09542fb8a8b0b6709e41f982c4807b11a401f803914022a1402280990e4e1c4c347401f807a36d401f8a850b66112400f8f0101121c7c38d87590e261cd451b8a3b05c208f4882868e8e6b007c78080890e361c4c2d980450d1f10dc75445b380722802287c2d905ba05e40a4811289f32a2c12f8a848893112427ac5f7151511260088f2908721844214400f8bee003a134c52b006241ac2448449214d053e434887506be222204dc61b0c160b6c16b8273007611742b58216801f2a2c0a78a7d0136003a047c4310175003e51c808f04d205940908f97001e13e427a8f1913f513e612d868f150a09ac54f408b8f3e428c3ce400f86020c141348103032e023c090846908e2022c38b87190fc21e7c27a84f908e6003c28d8a450eca2ac227cc08f04d2048404584f508d2059438b8e97012e010c3f08301060a040c0cb80851e3e00e478f8037085e186c3058571104a200c4168157073e13e42d9883089f33ae456a44f584d2059404781210e2e11a474b809700861c643cf87e11f2e0c041828103032e28348f3846908e211cc007882708722ae2227c3f50d3d09a65358269011e47d408e8a0105b20b745148f9684d309a428787b484d30c041829049033d023e22789c5011d03fe139868e811f13e474b84f501fe11a40478a0b14263baa047c0ff089e13d439a84f908d20b6c16e8769029a1fc4021804513f6283c502801d007a00ec0478a0704d227fa3f8ce9705b20b7451480968ed303fc4fe843713fa01148d487a10e263fdc5254735a3ea29d44fe845d14da1cd452544f989ea113c07f870f0e961e743d9876909f247d453a89fd086e46a227cc4f91416011452c84371fed13e627c87b58bd629e227cc14d08ba14ac23487b509f2295488789fa89f314ac27c8a171d36281a27cc52b0e6a122427c8a048f6b0c0c18082f7060a03cc5598735141d1da64e2844e8b57030443844f5889e03fc4d98a6a81ff28fc07f844f8bd628ba07fc301060a040c0cb816508d2020451185ab023e02a407f852b09c23e448a3800b0e823a5422787b309e903fe23487691d2e03fc3da47698e1e1da43dac9c514151da602280eb21ee117455745ab9446059423482db05ba291c01a87f1003a010c04b872514b21ed423480810a560494270876909eb16ac27a4a4794b227ec23481651dd61c943da8045010214ac09284e11f2213d400685ab0ed1288e52f8a23141e271601a89c4947f11846da4a23a05610cc22e8ab2813729f40a78a8b06060c0417b830508c6026c5118a3f147129160268aa4947f048451f8a4704b629140454a4782421a3c542802b010e291638b87e120922a7251fc12102ca3e5c500409b88c62a2c53e814f08be026c53581630a1f0b6416e811a813736d4529809b23ea29aa04dc2d905ba05640b0811b04f204cc78c871d0e9e1c5c74b8301060a067c522845b06020c140cf809b147e28f439a8a888137187430584951e321c5c74b82f7060a11a404d82890ba2143c356850d20923b6c08084d8948b29ec16c82d7147e291429585e3036e291c1e9869107452a2682489f894f7186c1818469012e010c81f4a5b84ea1a3a516c2db05ae159c10b4a1382c6284a514c1630235285e16c82dd02c6059408d8a6c94270b6416e811b14e909a62d4861b0c160b5c0f082e104d2157c2b8897c93ef022438d878b133310c491f468f849629ea0a7ca7d151601bc0a7868f1332014c4fb9135141927de0299135086e0b6c16e8053003a00fc52d8a2d151204cc80b49998d1e053c545806f21de3cac03782db05ba014c00e804113322b245098a2913ee1cd450b4a13959201bc16d82dd00a600740208a13153e09d47bd89fb14b214ac09d90bd21023fe438e84490aaa3aac2e0866b09e93dee8de82d314153cae22f85eb153d26665068ab114b628b44cc91bd04ea2b5255cc61b0606146c2978ab909463e7c81f4f0184ce2a3a6dac30306020bdc1828a229593014c30d8303207e480c2f98ab8942701bc8778708933328346da8a2c8d1f053c545916f00de0b6c16c82dd0d1e48bc5068053003a00f45588a5b0e6a26cc564468f8c360c0c18083050fb2066c029903e829f053c34747ed8d4e1fb43d6849a8f4710dc768468f86020c1427e819b0fb1053e2928a8b00de053c54d868f23761e7c3d287190ea21e8c4cc8a13142e3b2e8f78e9a9427284c22e8a909427411c529499980de27ec4fb904708ba281a347c42f09be1494232806f05b60b74347899913f6014c8bb801d0f7a00f43da8fb3140d2666217852508ca10cc26f82db05ba014c8bb87d9003a1f040b1803d0ea23a6c52a468f80de1a3c76547a39e3241fc4fd468f80de10bc2928465086e27ec78c87170eda445493187d8829f01bc16c82dd23ea046c08e814f02a2058c3d18f010d1e10dc4fd468f823a149401480870e3a1d3c0da81b701d60f4c50283d7142614fc4cc868f0bd6283a780c06f1d9710dc4fb47a38a4a11947658ed113ee03ac0da874f0f4646ba768c02922313b2e4fd8a171e023cc24e2c2db05ba3e2a4d9c14f23e926a60238aa4921324241af88fc934b0bcc19d486d90f221b41a98882933b20344058353101d266616c82d7133a26644d983531349266616c82d706b2)))) (q (q (ReplayFast.packedGroup 6 0x162e0e0858a9247015c92548dd8dae2372449c3271d0d084e0ed821290d3248c434889302822d0a434c92310d1334e0a08cd286c7201c4068363103d304e609887f06c22182609c37906ca2142487cd071bcd141645a88a50a0a20aa480c64d0c9e1bea47fc8ff182637aa47fc6710cde392a46ec92d0dc62482104c327041222de31b82ee8b0722dc2ce858311b922de46f85871251162e1e18f8a8b13162c2c485a111b9162e46c858b121d1da647f858912011d6e24086690c3d08c632783c523f108263b49173116e0b1c118820921da3c4a120c31f04821d6c32a47699e2622dc3b490178782194411791f8917b161c45e4f8b8232065a7bec64105dd163648888df0b1a24a2789c2311e1a190445c4e87838a040245bd173049627c48b9820304620c9c16b83e71d1a22da118d173064e08c41218e8707ce266c76cc60305dd3a1e1189173049627c6193810092e33c4c080423184620c9c4b88441020108c62aa900307ce07040e2811704623a1a4b8c9f112e1248e4918ed916f204c45c34ed982523b62491c13f112508c68b9832703f2081c491865123f208c4304801c9d0f45cc0e083e70aaa0c9c16b8f4d0142248c1638651045e47fc15349f18b3216544234971912a165c41e457f91b2165c488457d8afe15f2304c2ef0c1202da4b7c13f19b925b62ac8bea8aff25b42bf85990b2a25c24b6c96d0b1216344b7496d92da16844f849239efa3a1c7c589f0923b00848bf491b89de13b444d48d18862346a466c3bf0695232e46588cd1236141449148cd8a06140448e48cb919a232c27f88d0a02b014414780a6a0070c9c1df82ef0c0a0d2a7fbcfe9102e13a44094fe9903e228427588b2844308941104fe78e361c4c38b8e97223d00e607d80389edf013407d8f6e9fc7137c28e8f3c8f3313843cc851d20513f8607d804d08824322768c4311da13f7e0008ca49f8319b47794a7988da29e27dbce972196025a7d8c16d25793e5e74c90069473009c7f08f368adf05b451c4255903a095440c86250ca90886110801c84ab207412a83178b3a201212ac81d04aa0c5c4054255864a1904101859b0b06204440d82270a9e095421d856e9e7b12248634a29868a19a20f8c12b145107a607d8f85049e091c0f481870302476492b87da83d33e1407d925f03aa3cf41f3807521a21f6a002c1f1000a07a2682c447228125062078d04927324e42e38940985705b40b38c2a9f1f3afc1654f8b8b0e25ba7bec59d0b06163c4b64d059efa35442ae8d7c987b341461e4f7d8ab2156c6a44f7b9092168444b4f75808a3cbe013903a8aa711a42a991a89e57125c780c46d027629e276fc1210fc21c5c88b4e939fbe3a4c8814ed382823b42562c53715891e8e0a0851d08ca1e8a751c5511165388e9368a629c3f10d481e45ad80fe137c23685ac931312248e3497f80f601dc02580f692f70a6c0534371a492435a1b4c36906e20de41b9899e86e30da44c4837712f50da61b6837106d225fa6dac65f0cea19f686e8ef88cf319e42fd867c93370b5c192831091f70f0c0e1819e8e670edc39948f791ee0d6c1ba8373120923de47d88f706f2266a47dc36306c223ea4cbc37506c6265a6cac35506de0d9c4cd4ca5a35e41bc8034039807210ec0268078986704ec65242db807e0b6a4fdc25f13f52f0601e904a972b14ac6ca4ad584e244ba1eed20d241d0eb61d683dc83bb15840ee444982a6112204dc46301352b261dc91a0943b00b450e49a9935242c255fc01f157d2ae60418f2e955f490c8a449d3a582274a552c43501752a7e21a82d2951301147db4a7b9da6427a53cd04f22ca1c5c8434a75886e4202536c1790fb129ae0c78f3a94bf11a40229071221d296623680811d2e1d4c005900694ab3d7484a8f169497058c0b785151bd1291e21e91328fbf0ffc93f45538f3e1f7c3ce41dd83ba15d42a94a45804246fa51fcf291eba420a51dcedf053928e6237904c946f10d46194a2d8cda19cc6f74a2980624552511c0131f1d26f64de89bf0dbe27aa4dec6c50da626f250bc26524d5284e2088856941f283c72b85f51c3d283e2f685e91c4528361e786b89417004c00b8076934705047ba866d1345281e12f82651b950a7e422829e940b0f041e681d493931b2c36986c5139127fe0168fb1083127f62ac855d17811ca609b87288f73481409d902d0f720004390907c93df04cc76a8f189397050c85640b9804602e23efc73d1d2e1f7a4e1c14d1eb125e60c7851491fb14ec7b248f9825e3cc21aec97906ba23f447b835511f123f61b3835b11f926ce4d989cb13861b4c4f749fb84ce375a4e5c6d10dd2272a4d9c6e50dc61b2c4e3486997ca2e040958b948963131c258484581460f34050482d825e021a3f8c47f01ba02da159c83b056620da3dac5eb003d1c9e0298428820f1cf4083401f8e4e007c548473588d23a2a393ca9f08621c9c39a82d314a51cd654f845f15351c9e2318a208b67002475144f580de499a224c2d905ae09dc393401f953e007c224873509ea1ed40f08a01008a11a421b868f047a1c3c74b809905121fc47e985b31e011fc622e8db48f6b2a1416dc30305ee28b416d827504ad1da62c1859d10891cd67d1800e85b70b6c16b85670429112651c801f007b0b6c16e917c803f112451c801f007a2a7a393c3f30741) (q (ReplayFast.packedGroup 6 0xfd411282f31c9d269678a897107e636ba42cc8fb0aae01b4100815700760e441bf839306a20c9c0e0885912e2392a42cc9a510b220624d2c5b71495216645788b9113a21ec42c88ba91f7155c036803b07220dfc1c9835121fa43fc14086430b6e22e444e887b10b31b64311865f0c121f8c3ee87c70ee2269487d46438402055c703462b8b6e381a2abc03b064e155c080861987ee1c32300ce4b04ca386a2c6c85510ba21444038857104a10440828d288aaf01b424544ff87ca1c32245c3270c6e0bc4326803b071e0b5c45b870d07ca48ea109d23b116d01b6269806d088200ec1f989f080db12f4267820100760e441c9867d042608c403681c107c6145c2828acb23f101b601d835107260dfc1c784cf097a0e4433e82130462122c4d6820102ae0c9c03680910eb604040388fd509fe47e41e183e50a2e141408986431a7113fe56782651455122e42c886110a2216c47d861910c61f7427f858c842700ec1c98391099e19f44d684bd0402055c1c7837f06a20c9c1838a0700da102404886c104261d6c42e885910c2214442b86190c9611e431582d10cbe1f8c300877d0aae122a109c06d00760e3c193821300e20402503c43d140d28c61328e06940f00ec1c8838f0402133c25e89ad072619f40e083f70a26281c28289231301281e72d85f91ce526b6267820100760e441c9867d1bb901b6193806d020123ee36c86c713211d6e5038c0104c22ef230cc86110a2217c3118e3a85d328c409d8a828503228445d8411112d0806100828105d1123e1e188fb00de1022174c2010972080424782e90ca2133c95942e9807608040e582e9078a123c19386f5081229dc16b87db071e0c9c26789ac85d300ec247820103960c9c30c863705d21d6a53bc03b05d20c9c10081cb091e18dc3adc4cf0a7e0b5c3ad83e11b3a109a3adc409060e09444ac461980760e4c10084c5091e0e3c1bf832705ae1d6c30c82f0942f285c3bf46198c26186401b8067155d123e10081cb13e108868fc86510af9080601d839106fe0e4c19384fb21c629dc080848f0996132425981c107c60fdc93d80b712b20804110823123f2145c44d4245848a084a56dd25f113529de01d8391072613ec264848f0966438c1bf8a772562046253bc03b071e02dc0338f4d084d26b645b82f0926b05bc85444d58fe202dc23e84d4916f00dc7a6807691371934329850514ee2b6c449c2f3044920ce187921287930f24651467d90663fda321c22505e64444310c621025e04ac5c64621980a049c67a42f385e60d9408288170db2207a1b2c87f0db221e2179c82b0db220c2112c81d10fa04144174209903e203441083b91b6907d65d58137170503260a090a11fe203220abc03b07260e3c2e0403b8076055c11382251c79055e3e98327116e055c801887d2006167441c415783ea0c9c104803b060e10040ab84030d82070431084ef0c5a0d9432f86090fc61f743e38771067a0bcc104832700760c1c20081c1105d0cf61db833c85e7056c87d82f31df20414411462190920c9c17786411176165c46041f58c862284193820900760c1c20081cb0c86226c0ab8327041200ec18384030d8210040e090030c8613b40fa893b135e0edc08283650cbe3be43bb87e505de188430441f582ae13b4193820900760c1c20186c10802070480186430c4607d418f85970cfa18243c1c7830fc519f632183271efa26b2304c3651c7507d649a8951076e04141b2865f0cfa38ea0abc327116e47a4193820900760c1c20081c5222500ee19388b70075048e2c988048077224c304820900760c9c1288ebd00cf01ac03381f48077224c01d8157024647a48894b919026189c40e496b808e029a46dc81f10421b0c40e4629855620122ccc6270c5a24b22c6c7e70c91055e0e281568077118401d45038b2a16644b5415b863e43ea01dc15b08c6154437b8123064e18a43c0803b01224144274c81d0b1e20620adc1231d0e0f0c118820902b6101c0e286431026101c0e281cb064e0bbc31b8515102e207c27485030db21b1c49745038a0639ca2bfc8db0afd16262c4858c91b7236c2cc8fdc91b724942d088da82b70c9c44982d71d0e0c2c790815b0c1245cc080803b1722024401d81fd22e12e4601d8069003a07e404848939d0e0f0c11882092006045c08d87811e1a224c31b81c50026101c2d786fa96cb215442f859510b9292e45d88c10b2a225a456c037009a3e9a3e2c5210a3a359a281c8171006140c410457f8afe2432091ce870786400c08e87c50246044c140c4b9002e133c213412384121f140e5840702460a04231853f11590a063e281cb02460a0408e9173123700ec048428184120a04193905104121f140e584070df207f42678958850316a414041239236292c091812d1749292e5c881391a05246e5e48d1302423552456c8ad1bd604f40988d0a915b37ac6c581231a751f1610487c5080e08c43e9832705de18dc37d47c5823a3a1c1e18ed90462400c32183eb0fa620cc08b811d16ca21a422b80a50f8920ce08e891b1fd11f1665f88ad10661f1463448ada1aa34c2419cd170a2a04a46f78de91496148c41548299bce050c0988c8e8a0b1414456883309fe20a2456c5010a0622b2743c3271d0d3b6619383c11d0f3b648fc4d0781420a725a1c1c10786066a304c3270c11) (ReplayFast.packedGroup 6 0xec1a8837f0722055c1f2833d0fc61f743e38771075e08cc1da865f0b3a0cec24588f2876b00ec36084c502ae0e441c9892d02b624621d7c7dd0fce0b5c193803b07260dfc1c881570d820f9437a833d075e23844988e8d0772198435385c512550ebe3ee877105ae0c9c01d835106fe0e440ab83e50dea0cf41d787dd0fce0b5c193803b06fe0e440ab86c107ca1bd419e8e8d099e087c494892f07721714846421f8b36087a19ec9030b3a235c74684cf0ed102460ab803b07220dfc265833d23b60cf426580910dea00ec1fa8391072611f43b987eb0afe405c29f83b511c623841de88d48aff0cf4265815700760e442c1448ba02e160a23ec33d0996024437a803b07ea0e441a8853f075e0ed615b8ddc875f2b24471433b876a0cea19ec33d075e024401d83f50396146c1e980e70a7e0adc23e84630b6a38ba19ec3af0076055c1bf8393067a16744da433d875e1bd4360848b0ee21f9c081815700760e4c37a859d13e9040e01d839306a20ee4330833d21261924353810309fa2d0c49c90170b8a24fa245c48b075e00ec360815707261f3c0ad84cf0b3e2772245c3af007613140ab8393091616744f344998cc21dc43f3833d2126192424c893c89170ebc262815700760dfc24585018b3a26ba245c3af01221bd436084c502ae00ec1a8865f091627a42da86790fba1dc43f3833d2126192424c893a891700ec3608351063e188c3c18e3a875f132c37a86c1098a055c01d837f07260d44245896512d225444b383b90c460ebc2e285c712c6405c4a544cba322019a245c03b02ae0dfc1c983510915126608184fd1685122e37a86c1099e14d424c848b020604145a189370b3624ca24cc94f0b36254a245c48b12ea166c4b0448ba12619843bb87e5212225cc2cd895e81231bd401d86c1039613140ab8067071e0e441bf839306a24644267853f0122122c1108103093225144a389430996252224cc49909ff16744c644cb8996437484944998442040c27f84cb093216744c144ff931e16844c544cb8c5a165224cc7dd0ee216748498990891723bc2ce88d288fb332c5ee91231ad10246193803b071e019c763820d07220242178cbcf1bba097c6d04201878a1aea0abc06709a600ec1938ec702ae08040804281878a1bcc20442458aae2eac66b8b828443321c3048b9b170e047c5d74201841a464432682d709fe25fa0abc619007503261328ddc80d72e5c5f5812b1705019e03584cb00d6438c01d838f064e019c1f983e10202091412584c90441019e03590e30906055c01d838f07220dfc1c98351064e039c48d820100ce040426284c90966068c0e083f70191082606885010501032616f80c9041222cc43f883111560ba62808105076e0344140c1750e8e1d143d68773093217fc19e420989da22bc8c2888e81932064403881f103a205c2db86d919fe03246074067840200ec1c8838f00d6438c48d815706fe0e4c1a8832705ae091411880fb0966131426488b700ce11f405b81030a22045c1e1819f1e96102436082811032201c40f881d0c4a16dc104428185d2292c5b285b709da22ba122c03704890806100815705020bc45188ddc85e300ec1c7806b09922d92140c03b07220e3c03590e3123608045e742138db2216a0fac3c3078a1462036c435169d01ae035820100760e3c1c883270916163408089710c8607d45f5855900da0bc401d8391071e0c9c2c681010c86080403581f5170e2ebc245837f0726084c2da89268427047c08b8b9a80db0bc401d8391071e0c9c2c681010c86080403581f5145601b40ab82d707860a045ee82130eb50bc62c6820100760e441c78327020201ac0fa897109162174321896c83eb00ec1c8838f072607d42bf428180760e441bf832705e201bc009858a83eb01b4193858d020200ec1c8838f0c8625c4245806b072616d414081f5103d18263048ed716f5182609b812516f1163601d83910726072c33e858c8c0304ac5c942618efe09845db458d80760fcc245806b040216345e7827b0c01163601d81c100d601b4100838f07220dfc2c6860917d610740098851100e209408c81051735182642a8a1310b9163622e858c891708040ab803b0916072c304458d8122004c08c858c8c130e441c9867d1c0d122e035806d0402055c01d838f07220c9c080897109161824321c035012118265d98c0117de2e242448137122a23ec48546019bba09846d045958c12424432e89868aaf155c66e81331af1155e09d81411941123659192b8819300a4064406b864e18040e5810100760e4c1c8838f091a15fc30081cb0aae01b40ab806b0c86204440c85951039190e09d8141193a0994653457f90c2201c277885680d7072c01d820107220dfc19382f1002601ac08c8c870afd18ae1e183c112d50bc61c782d707c2216417886030fb625fa246c6010396155c100803b07220dfc1c983510c56206445c889d10f622ec311865f09721e5c453833f0eea1df424681331ab518ae01d8393071e01b42ab8b650402055c321862b1181190e01d838f00da155c5b2859500760e4c44b85b70c8518062ab806d00760e3c5b2803b07220e4c33e860091f7165448b4859849622da300c06d040223ec300841d1be5180601d837f02ae080403688fb1c0e09ac13288590aae0e441c983270026044c4d286011a52))) (q (q (ReplayFast.packedGroup 6 0xed40078156876b473c21e83bd08a6003c181830105ee0c1422a83b508ae1a5c5668a2f086a04ec7fc858f112911268d88716877b03fc500400f801e115c1de4443876a25621dec0ff151628046578a208137168c237879a801f2a4c545800f00be288418f861b0c1616a4545800f013615c422482d7150a2a3c529855f05c221ba1dac60b05ee450476d40ff81fe0b6618f8a9081ff03fc00f8a9304260b6207fc2d901fe084e22391fa81ff084c545805f14422a2c07f84610c160c7c30e84950c3616a42b88a5315362a14244855f11390b6616c83bd15160ed4510844300be055a221c31f07c31ed455643b5863e2a4430b8a8b0892182c23184610d3e0c7c30d83b50ae22afc16b83e11bce295c5438abd05c2157c33989a687c3118c2f58abe877b2d6c16cca9d001e0b641d783b7938a289216cc00f05b22a4a1dac31f1516296c125803724790b6653e8a8b05ba0b64182806f0602067c08d808508a62a6c615813b02b2200a1d7c45714410d960bc8e8e867f1ab419ec5351df90c7e228815a85e7131c260870285d3046c0ac42d1888611da118c7c31e6d08962908506843710f43934213801e2a4a0adc7b51525055e00f8a92820b092c01c40d1851243ca048c87106a621fa03bc04508d202245228fe71fa5019e294852d1aed012e0258327020200ee033803b064e01dc13d8ec680ef00ec0e082e90122055c0338077096612f41fb839106fe0e4c068889307260e3c1bf839107e60fdc8c880d1020a19f45e7867d06a2056c08b8d1e82b709940ad8f7b1181056e0ad86d910821684447415b90fa227c32f833f0c5a437433d410590c2084c42f40d18cfa382a03bc067232200ec1fb81c103460ba4048815707220dfc1c98351020a19f403b8e0b01a222cc46088ab10fe20c4179815a81a30894458884110f220ac4528647063e1b0c17982d1076e197c06888b51df208c410d8774844b1b6443e88a9044a056c4174077877201da082c067232200ec1fb81c103460ba4048815707220dfc1c9835109920412120cb3d15c6050457d410584820414104c81d0b422012082c10510f221f443f836509da188408b8d3c820b041441185a1105d041608283b7067a08248b3433d907e168445442e9809602440ab806700760e441bf8393064e13ec8718101099207041f183f724f6135480c927b05ae0cf4804424190ee2234447882705d220420adc3b70411012e07d8441009501de33e8813100a207c5c8881d101a38ec396815a8097019c1da804b041a080c03b421f843e237c2cf8910843f16742cd88d8820735ac3e28d6880d337641328bca80970c9c01d83b500ce0834101821f02060f94048815707220dfc1c982d7002e01a46ce81190ca2012c2c4421f80760e3c1c88642843b00b477884188207087401d83b509960244033838f07220dfc1c9891b02060f0c1e2821f002e044c11084fb09660ebc28b850517a1087e1068fa682070c9c01d8391071e0ed448d821d00ce0834265809106fe0e4c16b84090096046400b8a0b1532132427d867d020630142f98bf48207040c0998cf50be63392081cd8f0be635fa025c22109f6132403b897f0096040c10f421d864e00ec1da8067041a132c048838f07220dfc1c982d7043a12cc264824100ee282c2c5804b022608c428b88cb077a0f8444d897e877b10241e08ddf101218a440343b98556237448f42ab8dc61b74496421d8076132c0ab8391091600ec1da81e1099601640488157071e0e441c9821c848301bc3158408843b2024402881f1722207440b88070556087436c8240876b019c1938ec6867b193c56d409180ce46440484103820604840938a4e820729340998a6881230cf422f832700760e3c0e5839101220404321810306fe08841dc8116867b0c9c01d8391071e072c04881010c86040c19e8221076a0ee6824848e876b00ec1c8837f022d0cf6033864108b20cf42b543af875e04840938c9a875f340c0998c88867b019c26781570a9e161219dc6c31095087e50d8a1f023e2862081c15700760e44402881d0b42133c40840918996024410f810309de1bd401d83f50d82072c2628157071e0dfc1a8833d0b6a0ebc1da833b0a02254219dc3b90c4627a419d909313ca1dcc80b87eb077a264a1dccdb5077227a42ce8968876b04940958c9c875f0adc156896912a2252c80b91a30b8a258a19ec4ff12890cee1dc85c521261fbc846410380761314033839302060cec8c88966867700ec1a88393098a1b0410f810306fe26c437a89eb09321f3c0ab833b13cd040e01d815706fe0e4c08189b5099616744aa41038dea040c0ab803b072627d403391910b3a25da081c21f0dea00ec1f286c100ce0d441dc866102061f3c19e86a70fd61dcc84983af2322055c2678584875f087c048812b09ce072c03386410a9e3b04231845d0ad50cf60ab803b0726171c2e2833d02b6265480b89f2867b00ec1c98327117e0b5c80b8e8d1299040e3b887e702050cee18f84cf0caa189c31185a113a1087e16b832700760e441c7815707ca0cec477859d043e234a19dc3af05ae0c9c01d835107260dfc1c88157098a1b041f286f5067a11f4496893106761f3c1da88e1043f3a34267821e867719841dc87710fce0cec35388f50b8a405c495447d8cbe16d433a85990c46245a1d7c2d7064e) (ReplayFast.packedGroup 6 0x24b62fb8dd686870d0c334492b827604cc67949298efe3f52493cded028a382214fc29f0145247e0a28cd2923309f489849179ec21ac4288482ba1b220aa48ac149068a045a488c01322191d262ef85f717c10a36574806f16ed05d6146874902e9242e2a490669213152486149058a92075a481c279216d23f677f91ba91f7051496548f5a37614743ce8f031d2e0ab404c48f3828e3e9230cc5410c3123be2ef8de2820f041c8dd48e588c633c2471c12903e20ffc1f98dee91c343148dd48df91fe393a46ec3d10ba123662e586fc91af08cc7a648d584ee0534321437d81d63ec212ec25d05c219c41be40838106418a465c4311f8d22fe8b08114916f2e546c748ab8166453a3f0c77f023501f68ab807c89e712242794415a0de46ea083c7e10f3902e608e810680c300943cf879d0f421e243898417082a01840f180b8915300941b848a78a3a3b4a275c4eb0829227e8dd8d6a8e0f1c1c8dd489d8cfe3f2244dc7e90e01224e0b7846d025e40023d7c58521e90dde27087ae86e70ddc1b9886085db0c9410182ec845b0f3c116488d911a048477d488d9e12340a43fc43d222921ee1b582e290f31abc2e847eb82761faa43bc2230b9d1c2e2f685d51c6119d68f28bba8c5f007c54342e38c5e0b8c385867490df3b8c2e8485d8cc618cc7dd485983963a7a32ac02d20490bf617e912886430c8432a408d8fd21bf2017c02f011920c6182883090af0dbc4cb484d805a105a140c32f050114c629887648c8318cc32040bf886e02fa425d283140520fe2908d10811b099c046483185fa4aaa134c13704d1138e23584e28c7f04f4912441b8c7e106a18cc25d063120ae52d8eb0904b0464110482382de340a3afc3bf06460dfc20147498e921d7a304c6330cc61a621e0c3c1251d01a60348df680d7182403548098c7612523f7c01f15591fb617d8eb485c70c4c171406780ce38fc2978d788fd705b480047e780423c2a3f2c59f231d1f8e73090471ccd16d61a98dee89ff08fc27f4129825200c42da46398c7215aa1b8c23d086a0dc23eec7db21c11f1e0fc820700391f16484835306d624120d3c8e5034e23a23e1c13f14c51ed60a487ad82fa045a3cdc77f20091e5e01384331f291e56026844120151e0e35985d08eff0b7405a914e8efb05dc914477789122a223b9c5df18110c5e18b881c8e8b137c3a244f189be147c278477188ca47c23b4cced0a3e339a330c5f70be63792304c609191a3372311c4b5085904d63308623027204f409a8b868eb7122485d8f708e8f42ac7b847458a3e3eba396cdef04c63792391c4bb09011bde41a82b110991b6618386af0af11b0e14a8f3e8d4f3e5c78c46978046122421a90a68cf7361c0a38bfc88fb0cc423e46018c1218045ee467987a60aec1594661993e188c5bd8143175d192e332869e8c932dfc09b8bdc8c471924619862317c9192664f8ba880930124922464787860f0405246418dee123a31ec5490e1918de0fe915685830cac160840288030cac16084008c5b402421642f58c960bd43ca849c8c57147c28e8d368c5332440938b9a8c4f0c8c1c78402845f173411785d08c4704dc09e8b808bb300ac133808884c3098450b8bd286bf0d7c4724261942e09822a1c0371edd1406329925688fb088c23e41278bb2049c31185010c12117c58585eb161d140631181270a02150c68e86270bda34d22ffc4410aea45a22a1c13f0c4614046f386090266049c16a8d028a03140409981271a06182409f811d0a8517c645988b10db6220a2a1c2d50a8603ba280c5ff0be2140409386271a3117c62ff86270c12049c22c85f08bff189c09385fe8c4f117c30446238bb204cc0938d030282114c5ad8b0c8c333c5c83c919c8bb317640938d1508a61862212c6530ca2109230cc141024e188c2ec8d31005218642288d291a3e406c8a14625a2863a647524623824e05042ec8d310c46114469446238266049c68181410bb234c402f861988aa34ea304c141024e345a2ecc1270bb2050468b45d9827e17642f5845f1bd5176622c845f0bb249322ffc5eb1a4117c62f88d2c8bb304cc0938d030052047415483f302ae117c2ec825b086e15042ff86091e5a03f41ee4609817630c22ffc0890e2e3a5c234804522fe45b404b45d988be10dc1f985ff0bb21c242ef8d408bb334b42ec8d2e8bff17fc05d85eb1a5917fe14b82c8833f0bf417c819e8bfb0cc419984da8bf70be417e81bf021a066a2e3c323065608522e2c4df0cda3fd20f5c02703d516de31e82ee8b6b02a427084891f8a1e1c3c68e950ae63aac85745a18b421f3c32a85fb0bfa1fb22d0c7e705461a9c2ff849a8a8703ec2a145998f221c543c38e97253d16567cf8dee8b1b14bc2948d7083d314dc0f4458b8a3a137c88d4589a5ba0b2a083d10302de139405481070e4916161328d5f0b0a155412f8d450ace355c22f8d5b1fe6326a2c2c26304b635542e086911ac611542fc8d588aff21140cd4571804e3e1c86b454f85f20a92282c0570aee10a2280c43120b113fe02290d70e463a9227dc04d08823a7226ac4a5032d132e8dd8d5c898f19cc7d744998d0a187a247c32f1db5122e1e68f9a88fb0f3491a42e38c5e0dac17144678c6e4632071c0e321c9012e06b804a877b11a42338b76876b0ffc47e42d9801e2a420abc2d9001f)) (q (ReplayFast.packedGroup 6 0x1faa0b8c045011502be0b7851d14bd0186219840d004a0114040851d2376297c3cf87a100c205c40b987890e26451420b90d7090a08ec11a81e3015d022e34784370e0d00ce045819b08be18bc0f3872b099600cc0458047083237046588675217a10bc38e84271d56128c7d98dc28e57132c3178033011601bc6d68e250aba3fcc664462f80662f32265c03304bb116c6f841e788be00cc045806f03ce352c6d68bbb214a3fac79c8d0f1b8624e40b18eef1961079e019808b03ce097420c8bcc84bb022c01981e704ba097c265845b1aed132e8528feb1e7226a40b1895484bb26a45f441e780de376a019c033011617dc0378d9a8067022c019819b806a2f02019c08b00de00cc265802b033609740f3855d0862068c7fc845f1119066e824825d099600ac0f3819a8aff15fc050419b84ba132c045920d006616a400f804700de11048b484270a0a129c3178d031ad610c491f87910f161c843d08a7f0ee2375c6f286911eaa0c440cd83f10cb22364052462f808e110421384a7094217fc2d4801f00de2592265c0330116132c317806f0bee117c5ee462f9e72058c2fb806f172615746b98b7e899717dc03789a917b1079e4b08fee8067412412e81e70116117c01988cb0f221e2c39087a10bee10c4037925320fa10c4037923884bb022c037845b0bee37620f3c08b08be116c82490a500de079c12e80330862232c3c8878b0e421e843d7889f1ad109763178bae8117117c231808b1bfa4124395825d01161d2c5dd8c4d1b8600b4265907c8e971cac045855d0e962dc47f98c208e970974045874b027604dc5c2474b8e561574019825d01161d2c83e8ff31ff21c5c21791b119cd1d2e395855d04ba022c5fb84df0a4213cc5c2472b88c60974045845b17d231ac6db8e3f005641f426590491c81132e265871684bb022c12e8d588b3f110421344cb888246c2112c44122d1022e231808a83cf17dc6b2408b88be41240f3808b04ba167c265802d0e56313c1128c788e5700b485e871b0e321e2c3cf843111963142265c25d0116079c2cf8b6909962dca2cfcc371882310c1bdc03309f1079e045813d88b6315a045d04906f604f40f3859f08d210c43958dc902da46bc659808a8e5710c4016855d24023fe40998cee8b3f2ef45ff84cb806608962ae84312401079e09e837b11a2110421891a90f3e1e743c491b1247e2efa09ec37b027a116c8248df3009a11042138497094e079c09d8a791be9079e0268427092e109428284690b52007c5f6816d044a1f042f9872b0bee2fcc8698bd9051209e443c87dc827b41241bd8469027a079c22d8e371c9236e4133813902da14940158f03200216442cf8fd083cf116c5f5413d86f6013409e8441084e125c0f3813b14f2116c6dd41e788b62ee209ec37b08d204f409d802b010e419438b842f2362116c6fa413d86f614ac0268441084e125c22d8be317da04f40b691b122ca1d2c3aa879d0f66002400081b7235e19dc1b7836b0b3e079a1bdd04904ba11a42d4801f11fa0dec2658d4d006610c42fb88cb1ad21e2c2f987a11b1e11cc1fa86910a36110442544cb86f609742658ba308620b4c64c44cb86f60974019843111961e2c3d084ca91fb09744a38d4d1746353c6a3814508b6352421888fd213d251e12e837b1aaa00cc4b18947175d258e019862f128f25842ec462f80662ec427cc4311e0a232a1bdc25d08b6355a18ccfdf2401098e0b689ee84bb3f8422f804d0882109c25084a7084a17fc824896304ba0c64131837b113a13e43178dc11b8e370c4a38cb08c5f1064317494789be147c79e4419805a3fbc38d878b083118be6f28e251c4e332428f855d09be0504279cf710f6e13ca27ccbdb0bea2ff2131c2a902ae098a18cc9631f4637c2131c27912ee475a12ec04d0882109c25084a70bfe41244b18fa31bce259c4b5837b113a097418c8dc11b8e36b46e18263242d0c66824826709f215742ec871f0eb20c644a344f99bca389490b8e2684bb41245dd8bdb17ea2ff45fb825d17090dee2d48abd076e18bc27c855d06f525ae5568e19113a17d47234967809a110421384a7084a03ec1548f8502ae288c127896712d510662ae84191bfa122465e474789121d1a4bbc95f0fb525d6019855d086229443b8496388be258a4b4c96913ed25ce26f8f3c92e310c41698c1b1fca305a4b6c923062125ae02690d901f6110403d842702be093c25387db23fe0f9c2e883d1039925a613380ee92cf1f6c8ff817b0ba20f2c08d49638b52007c0268963088217fc21384a709422596330889d884a14142a48f21113a212a4b1c5a9003e013486c896321b216a400f804d1ede03ec220801300f6109c12784a723fe1f6c2e883e707960f440e6811b02bd258e13c91d712be1f6c220905492c31c6c3c588ca92bf0a541f382c892ab349c7208eef19b51dee8ee921487ab09f48ef409d9d2e027212ec14307aa19c4779877b04b9254e49d811a92a317444a7c7e9235925362939222929700ac0148cb0826304c45cc482382da208a096c127025a323a4a4c0292515251e2fa8cec928b0bf489349438a3e2ff249fc021112524f621781e892771fa42e8493984be367a49bc6ed211518de0b088050c6e202a499ca3b0b9d22f62ce88bc9087210c2c788469263332470c903d1acd24be5fc913117f9) (ReplayFast.packedGroup 6 0x18ba0f2d16f0522033c0ae8b8f21b20aa40ab802504ea1c3c0f2874d04924b7425688310a32172c356840505911d3601284f984ea13e42e0449d8b9a107c28c41e589fa009413a85c105223bdc0cb85b7019612b406a8807099620543f988191016127418a86310f561d8c0f2470f804a09d42e0815d171e066427c82490b6e200c2658de9187a208c0b38c2e89f308443e982cc8523009413a84f8819f43641548157004a09d406782911e4e05f405a85650b721c3c00b80b10efe479c233819d0d621d2c2e686690a3237bc087841f0e9a1e6e9488b8d02863012387c17d21b2045408d87e9047614541a381c90a2f1a3c16640b5a1b21c3c39580b48523033c86c82a902ae00940b085170b721e6c3588669052204443e0c4a30a310a4601282a902ae058428b85cf004a033c14890d902c20aa40ab85170f361ac4117811503160c4434785b9026a09d41668ebb065e1e96265881f103a1b5c6f7451784ea145c31180b089db13b44c28857133e0d6c4d5478f89823ae2148c29503222542067c2a902ae009406782910e0f1cac38347838be61d463a88ff91caa393c671875d88ca229a394c62f0e52441a3aac43708622d323a8cc0b17e6301457580271f291d3648988eb06de241a3a5c9c911891cae13a82f9064216dc10185c08e0f43642e780b584ea17043e980b505990a4606782a902ae00940588707004a0aa40ab80cf0e1e02c486c82910d1f09248048e8885230094154815721b2033c058868f04ea0a4233ac6750a4614747278ff9180919d633a8bff1ff23922148c2a902ae071616682c707f206f40e2829120123eac18847298f3e1e7438c8e9721e60004022808715c91c3e05890d904ea170410880b50e0f0a540bd8952816b4b743c2877c8163436413a8013003602c405a820f042e453c12492dd23fe1e0a347c0cf004a4364154815704ea145c3cd915902321fa41a3822f070e4b747f646758a5233ec6058ff31ca918be6348c67183a3fcc5b640cf804a058406785cf0c4709d42e085170b6e09247ea45cf84ea1594101819d0599145e7ff85c0819f058409a80cf0997009413a880709f2202c1ba835b103e1e144064321852a0c8223cc47908ca162c239879f0f4a1e243a88413036e35e223cc479099606da276c3d31b2a2612265c74d0ea21e2478d84131c9111e65d88ff91af5112696e820e819f45bc012827508b6033c151804d0496058423c879523d20c9c7ea844888f3009401b824b0552055c13a9153041e006c08a819f0882132a190c5d1078a0b12151caf115ca2cfc58c88d11681033e6f484ed086e04d40b08811102e153425a84c1099a133c3608815102620745c887f308f20c8406787cf0546126a27cc2950ba20f1416444ed8a4a14746b844cba1b2121414a88dc890b47648048426889340642db85c088331d7445b43718aba13ca178c9311c490b7e21a8fc484bb10d409440af81d601143944061815e018211dc7e923320d2a11ac0530c461c9a0f6c431167107ae0c386b50a2d05d621c9114804b118c012403387a2422a012c033004a367a09ec84f10a20d4c4294033804a09740128bcd027a00cc0128b2c827b04f40128fa90f221c847f78dda827b00948b78fcf18b102fe01380be813305b409c894c804b117c0198025163e00946d0802501322eda068c469008a008421988f48133009404c80d10bee116c6d540d181320084012916f01a2119428e843723763c0c3ce87a104b63a5c389929f02790346012809901a20cfc22d85f31b7d04f622d8c4a81a300946d14099804a10cc1698cac805701142198a390b263f4a012c03301322cbc04c8025005610dc11e80d1008a435c7e9870f04b63a5c39a82890b9e15dc178803321cd0346012809901a202642fb8ddc81a303448b7845b18d903467eb80431e52316a04cc099004a00ac01980d1027a13e40ba413d827a05d622d8b2a827b157421882d31ff2346c0978b090be62cc458a8f27160d034604c80d100662bb2066c44920f9026606880250066170c21b823d019a094c09e8469008a4074840808b1fa6198404c89fb09da1a44424413d886e04f423288a70bee306a09ec23d086e00cc129883d027a25c421c81ea827b17dc0158c3b20fa1c6c3c58fa908b6318a066c02501a200ac066808b09f2011409e40cd847a10dc012802b0066033402290d71fa61c3c12d8e970e6a0a242e7857721cd033606880cd02e907ae63784370a6e128c8598c3102e2058c2d385f318e505d62f9845b18de0cfc63940cd847a10dc01280d100563ea42ae8fd705a61e3c7fc81eb00121d6408e813b028a096c0f685f305be30e460e92150d22318204cc4690056026412f8f02813300ac234804520f6441c3cf879d0f421c6474b8713105a025c04c90d7019a0eec11a817483c71b5c458419b8942129c44e40d1806603448b7925082e304bc2708ab881a308f421b8025006645bc12981e3086e17dc6ec82d3197100965e7819b01a200cc21b823d22de094c0f1819b02e2009427c80d122de17dc5ec41e78a9a21020b8c0d10066066c8b7825302e1078e21c883c82e345bc2f981710a562e9492e85f717bd05c611e85f717be379429a884081a3066c22d80d1004a0dc45b540d196de05c45f68045086e3aa42f9870f17e63a5c0688f3e833700cc5704173808a))))) (q (q (q (ReplayFast.packedGroup 6 0x942e082db0c7604f643482e48247009405a808d01f2048c0af81c7037604f43c086dc827b1c0c37f84670d5e1aac48885808247009404681230d123c3436e41238b5202d404680f921b2116c12e85490e064a8439484bf124503e609a816110322514091408d804a1e5404680b5004a053c0ed8edd043e07fc0af82a303aa04342df82db04120c9429d80f902790a8e76e86ed229a0d7210fc6ef07fa08bc12b41ff920a053a083d109020d076e04680250b7e08440cdc4670799053e05a8025026a058416d881905ca3b7410483330b1e2072046c0250f2a00942e0845b21b202d404682a3029e07f40ff82fd1dba066c0af821f0606076a10fcf1105b9066e2d481d704ba087a0a7c2a3016a023401290d9029e057c0cd835f037a0fac1fe82db20120f3423384bb1222248c761435fa1b200940ea870304aa05dc25d865912460b6c188419b829e057c15180b5011a009486c850505ba119c8078427004a02d404681dd05b6066a16ec7030df606f43f4811b24520b74790414f854602d4046845b21b216a40eb81cf07d60ff412e835f08020f3425d86f31246053a200c505090909768fa825c854702d42a4808d804a17042d4813502c2206416d81230d8207840fe81ff1dba10040ed82a31e220232394c6ff0e061abc7a2470580261c12387c0250b7e1c1e7ea811a8dbb16fc10842db8b520b6c00f87ef144a282452b8a9f157919fe2c68dee8cf73ddc08d87e90476197e2e883470539191608a81191eee3b9c49d463ba2b2045410f89108c631fa48cc83de8c5f37bc3cd91128c471ba436889cc8b9f1b1436e89c68b2719ec7238e61213a33b2175c75505d6391a2c6cde70bf2375a12ec01f0fde28245388a571bce097455e43ad90720eb441d435990fa23041ac88868677212419d88468b1710b425a84288b071cb45eb457b831a25ea2b6c6530f7d0d6e2a681e711060ad442d40f981f20d6c88540f990ce0d9c43a403d807a03e229dc92d1bcd136e44386cb1115132e12a811b068e08ea256cedd0799101668385d0842b1f1c2e041db85f6076c1048214879b210c2ce859311710ed632280910c3e379c6eb86ab0bf237ba1afcf5d1e2d0d76117814f853a1742048c14f01220d641b588668627108426d42e582462062067c0cf1bcd082617e820904ad0b8e1f59259251d0a8e405880d103e203c3e2865f05c509561e883cd0ba1087e86c82c107fa3c84104ce8d10ed04c631d8ec8820f202c40c880f0c620c4c17287630fa215ec40d85771e2220743728254816b02d401281070552055c098870702bd04c601280b50b9e04c20e2cbfd1cc233b47f98e46828707145fa8143170907160a2813f19c904c623382750b82188c2db88690545037e0de82cc819f34340988bf4816b041c012827512be00940838275019e43641548157016a037c0af80b10d1e0712077c19900da38fc720851f1c8d01b67fc806d1fe61da206fc0251bce0aa40ab80ef0b72037a077c5b904ea08241af80ef10d1082686c87e907be0444117868f1fda15b206fc20901be21a2104c27506be0f7c06fc0b1022902d6012810704ea037c0678de721b20aa40ab85c1016a08443c2815f25ba0d741ff8ee30ba212b4845410782c2041a0f2c1e51ff2104c5fa8bf7208a2eb20f2cbe91c7e31ac6bb87b91c8107462aa89ff15cd06665fa894317ed041e083802504ea06642e785c0833316dc3e9912c820f04d406784cb1bcd03be0588118819f033c0af8199004a03bc14a83e70e5617443f481d081df033c434802503ca15940cc8275020e03bc1018467033a0b142c1821f0b96107c29b851081df033c01283df10d207940cc81d107fe03ba0e8c107019e21a401281e5033220ac8b790d90552055c13a845b06ba162c0e8853b0b190746012845b0aaa20ac86c82a902ae09d416282890e52146c2f98def076a3e7c33f84a9229d041e0678869004a116c0f28565033220ac8b781070406119c0ce8f0d05de3c1c0e88549041215543c1434d84060b32083c1e50aaa00940cc882b019e45bc13a845b10d2101414a83e70ba21fa41ae8de90c5e0d34083858b886e10c459f4107820e162c69184891915101606781e510d200941ef840501df09d42dc80ee889b4024217844c8b2b404421340ef81de0d7e47b88f106be239a202c0cf004a0f7c0cc81e504ea0ffc1ae8de90b7206641ff81e50aaa009441580cf22de4364154815704ea116c202859503ee081496e8f9901ae3dfa2cac869058a0a2431787290a3a0d32202c42f0a92212a1a6cb4119aa2f947498d2483cb033c0af80cf004a09d42e081e510d210120f2c1e5019e009413a85c1069a066486c82a902ae084429d858d07ce4b74256c4ad03023de22c6c35d01dd14ee361853b07fe4a8496e41e5819e009413a85c1069a06640af858d03ca0a541f385d106ba1abc077458d90d2057c202c4670b6e0a8e124911283cb033c434815f004a09d42e0834d03324364154815704224b740f2908b0ba20afc1ae81a51bdd07961ff8549254105c65aa81710a3a34f460284e5157105c669f8c0b02e239ca0ccc1992092066401281e5019e05745c7916f08b6173c26582a30b7210dc40884a3080a205c26685350f49101628d858d0b2906660f280cf22de06642aa815d171e009422d85cf1006132c61e8de902da) (q (ReplayFast.packedGroup 6 0xe8c1e383ab0476453414e423b84fa0e8c3b383ab0b821554126811d01ea08ec4e94259967610d470c424d83fe090e10a823b8dd2173c311421591061b4c45a406d80da386206cc025007609f42e090d908c60aa40ab80d904920854148868f25ba402405880b301b605648a780a107520eac333886e842b009406c8243049200ec13e85c103ee081415481570aaa436422d846307e6485408e80e10ba247fc245821501ae10bc0ea87df099a1d2c07a40e187e60e8c1e5866701c1085614a91ff2012038c21340d98552055c012803b04fa17042b290d908b60c8406c85b10c2a11ec49180e1059a0fb41fa848f037a1534100842f039601e40f3c6e30da2230a0e5c8b10b3a2102070c3f30ef50366012803b04fa066c19085c10aca155422d8463039610bc06c82cd07da0fd4247854d01c2078c08a8221077203d2070d0d90552055c0708923246a1362070d0d901c2107c96240d9804a036401d41e3a2c205620e5c505004a00ec13e83210552055c86c8ad50379070621b85231ba906f680485948247106470240fd856e0ab441b40f7916216740f340d583c622ca05ac85f0b3a20d201dc463007501e620c8d8719da1f8c723403b804a00ec01b80d5016a01e206ac04d238212fc2cf40b58a86009203cc03b026a0584220881d0b362042038c0f7009a15b401b8079084e07dc071923a8093304c1b1403b804a00ec2b280b500e2012406a83c105b605840af819d029e06f40cd87d90396046a07ac75103890356024807121b2009401d8567016a16a40b0815f034616e40e0821508ce080c091810f0efe491c33486ab06b203d406a85830dae1b9444440d582c2068c06a80fc824702d4012803b042a4064029856505de0be417d91e908ce01c40af81610396048a10bc1c50eaa1d42091c053023624cc0df8122842b070401d80b500e2057c2dc804909da043408787d90996072a0ffc7550389072e3f4835c8383009401d90d9016a0b6c038815f0b7219fc0e586ff0d5607cc3bf81c083e70bcc42541cb8a9205820e0c02521b21bfc3558fdb229d01c601d85b9004a012401d856500e2067405a853b034f069c1b9887106f2213a0d3c80b100e0dd440f419b802648c207cc807056e2012038c03b0b7200ec07c91e9004a083405a8049034e14ec0cd8135039a21a403881110c89069e05a8049034d03e605a8049007616e407c853a834f14ec0d381c106da0d8443a41c190a20d5c42941a7901a201c1aa880e829f3b74195820881f30da40e5880f06ce202a038c56502f2482c2dc9159022a1fa407c8013003601c42338203033a1d2c37e8de5011a160c46982bb11d101c6107833306561d2c37e808d0b06069c6f740498b7a00ea01ec74b038100ee038804d004a00ec02485b7007a1702024c037049a0c9c039403d809a00dc0fe8fa6807701c4026856d004a00dc01d80b50092170410b801b03e605840af803d029e19ea0f9c025042217047708fff10d213a2024c02500e200dc01d80b503fe09340f980491ede05820f9c40705c60b02024c04910d218c440782150dca1b7c0d2881d10ba207a024c02503e609341198037009203e410a8f6f026a18dc407880d06a6163210acdef0f3626720ffc025115a01c209ec80f103a1b3c410407180e202d401282db1dba082417d813d007607fc0b0815f029e1f6410a8258843f136c37286d31185085614e85d10a6e24da0ffc071016a3b7409e878503fd050e0a18de683ff01c405a802505b63b7410483250076071c75b81ff10d2203c40e880b101a1b942da41ff80e202d401282db1dba0824192813d0b7e1c147ff41db8b06072e429929510c107066f7879b0382203c40f81fd06d6202a0e3cf11124612ec28241c19bde1e6c0cdc80f103e0dbc403413d804a116c03880b505b63b74104832506620ccc17d803b1d6e078433f80910fd20d2c2e8874b0c2a181414e879b092a014c0508349021a041a07ec15f023a0bac2c985970ea103d61d6884881ab214c36d8860811b1e6c6f74071807602d4038808d01aa3d240e081cb065a0b8c7a740d5804a023403880d50376057c07a80fd01f2046c0cd891081f308ec3338347045e0e1a06ac08d00e203540e984d1079903560468071004a0b6c06a80fd01f1023605a803b00e20094046813d02be06f40e383830e1d071e3f685c1038e189c19182e2838f2444807811b0476199c1df8404827b023405a803b004a071c09e8115022e1d7c48841c784aa100c19783cc81f3436412a8311080212f4491408d816a00ec0388025011a057c07c814f038e1f242df86650e0d071e01286dd01f1053e12a817d02f2422c1178ee70ba103e60cd80f88247108c18940f9804a02340af80b5007601c4488900f01a61f640ea811b0b1608ec33385770cbd034e08680910cfd0236046803b004a16fc1088fd50f92199408c813c811b066c2d4845b04ba009405a803b00e2073412a81d721b20774488900f011a130425a84cd090218bc3a587e9076902362c58577084e121425b833680e304d40b082e4807700ec04680d300e203ec09a81611022164440c40d38076013401280371f4d00ee04680b500763af41988edd0606082201dc025016a023407c90d9024607041f583fd0fb20b6c804803b0dde0d7201dc02501f20fac0e08f49029e0854069803a829f) (ReplayFast.packedGroup 6 0x12c15481570522436413e81dd0aca06bc1f6819703821ac430f877f09521a3c31685cb058d070686c822f259214520cbc0250096436401d82a902ae037c0d7916f0522159424782a902ae08840ac881d0eca16740cb80db0d1e20120d7c0250552055c14890d904fa0b3406e820503ee4b7406d80e30a25037e86c827d03ba037c2e08ee90d2a1a1430f84a91246144c0f58ef481bf436413e81dd0aca16e406f87b523920d143bf40dfa1b2037c11785150a22095456a91d881bf0fcc35a86b101c20d3c30f8203074e12a406f8512835314140cfc425037905de770821e82e3149c28f8d7e821b207c40b86e1101d03de17580d881df14bc5ca85231b11037686c82a902ae009413e82910a2d01e68c382cc8097009401d827d00961a142dc869100f20e4c1008211045e174419582bf04ad01e6012803b04fa012c34a85b90d22032c03c908b052212b205ac6e50b1e270203cc04b21b200ec2dc86850d2a118c012827d03ba08bc05a82db0c3e01e425080b705fa3b744cd9097084e13043828480816f3f547a6823a80f302d4012803b04fa012c34a85b90d22032c22d80b7043e3794175807911060ae442d40cb8e1a196c10840b78076012c34a90d90d0a00940ee8463016a0b6c30f85b904fa032c05b82111faa3d341ce84a1084e498424040cb8076012c34a90d90d0a00940ee8463016a0b6c30f822f0d2216e422d827d0b520f547708ebd03ae047425085fd09b210bc241821f1bca17dc49791cd1c8d02d602585d1045e436401d86910b721a1434a845b08c600940ee85c305523ba414a81571d9a402422683110c3e032c25580b3084e120426084c91f5602d410f8079110622c445a88a506360ecc2d040b582ee4a840b18297004a09f42d4811d01be08cc10f80b501ea05c42c788b081af125c53c40b79dba0bf412b8e8d0446174a05ac92f1a6e33b45a98e671d2631da036c0ef0a3e14a4713404b88b6118c012803b04fa077486c85c10aaa159405a82d705ce080c0fd820d00da0dfc1c883c10096402400e80d701ba02dc1008409091e185420d80f70386162c08b85cb01fa37940cc810c81fb03f437b41998c021984664410d903e1b5c40e40f78cfa03dc081cde50bee071207bc0d501de17e46fe40ef9c5a148c71240dda1b20fd41f9848f0a9a080430a841b09b2037486792c481af4364117866911560c42036c025007609f42e080b5041a07ec10182e705ae155486c845b08c603bc07b80b70ece1c3403683a7023a056406b844d04aa1acc3f040d78a9a1e0c07a810d0be102de35586af229e402400e80b308fe25b2036c03b004a09f4231845b0b82155405a82e7040607ec10680ef01ee0b5c86c81dd0ece1c341d3811d029201b406b83cf01f237942f98259016d035e804844d0b1603d42e580f90be602de5ed8ff91c3101b62aa90d9016e0f3c07c8de50be2035c3c1806d033103e615982b70ded035e0e08258816f402435d801d0c2a1fc420d80b701ae136207bc2d721b208bc2e8848b01ee03e437f86fd099a12dc0de8427078e005c17483a681f3153438689b31bca071420c835a81ef03dc37f863d0df903de16b870d0e96039408e8621074e07141e3831122b201ac3148b130f2e34fa077c025007609f42e0834d0169036607a806b0c4218a45d08ff3192d02d6012803b04fa17042b2855521b2116c231835103ba036416d80b5029e3b7410483ab07460bec1998331023a03943b387a90cce1c0c2fd8fc302b212843ec877f12663a242408421090603bc4138897110222543fc81a9076103be231845b01de17dc0e8859b1aee1ff444381a9105d03be22d8259086e07b2072c6fd049902d6012846301b20b6c01d827d0b82155486c845b0336039407783d3078203e414080f707e21bd43559009089a453c3b584a1124618b424083110b96120c2648fab211e058c0cf81e508f202d407e81030a4a49020cfc2450826072c05a87910e2a03f41208103004e19240d781331ffa306a07bc2810aaa15342048767075204740f1819f211e03dc2e58727085e03d433a810d80ce3fe40cc40f981de0f0423180d901ca009401d827d03360b6c2e085650aaa436422d822f021a0fc418880f90df206f425384c10902453c334834503e70e04110831681f30b6c1f88311201209f40cd85c10df612c40de84a709a612048a78669068a0e04110867d221203e4665410d8a9a123c15181ff00f2072a077c46301b20394012803b04fa066c16d85c121b20eac1d18159068204341a287d9229e0d743b380ef201207cc250823b9dca12020f9c1f31fb503be78e86f1066e1284262848081cb009401d827d0336118c06c82db0b8215942aa90d908b608ec1f183ef07ee3b6c0728767075204740e4844d01ea03bc06a40e5a1b2402411785cd062203940e188591f55039612e8311201206f420f907901ca05dc15180f50c42072c69f862b1a790a8e0f380d484bb10bc0de423b804a00ec13e819b0b8215940ee83a30476097417985490dfe1c0c39187a884bb116c11d842f0076009413e83ab023a0e8c2e0855508c61d9c07a874b099a09f41d18767085e0eac2e08555023a03d410a80ef8cea03ba11dc03b004a09f41d58149074608ec350927e8477141401d802504fa0e8c23180d908b61d9c11d85d0849b1d2c10b423b84fa))) (q (q (ReplayFast.packedGroup 6 0xf492a82c72136162c214842f02e201b201ec70d091e181c2b285c104ea00f43f68eb70af2403c06f403b804a00ec326864f0e962b1c2ef8ade8077150c01d403d81aa196c22086071d0a45a201dc03b04ea096c03c81a3004a034c0fe8edd0d7a019c33f80b501220f7c22d803d05d619842c94067804a09d476e86bd03c216a4788845b044e015c2c5806681a700ec03c80e1079a09d40f080250b521c34807873708b6019c35e86b705f2181476d406784861c346f7809105d6019c26981d503ae034c1a440e18b7a00ea046c2eb00db023407a403b81c217042b280790cfe00ec32d82ed016a076a01dc5c100f2038433f85650ac2009407280b5007640dc03640e581c200946f282a101f901b676d806d05f6153a070c5c10aca15842b38079004a454416682490cb60bb4071830901c21d2c76282c881c317042aa8def05d60da407a40df885a12ec21440d983920a8a03cc46301b2117c13e85c10ace10942b6804d085e193c187830b08c615942b0802501be01e415280e500d9037e327864d07e61d2c51a8a6715760b4c56940d988be009413e85c101b203841f182a107de402492a85650ac203940fb8e85040a3a2421684290b1611fc25e861f0cd20e041a280df039d0396012925504fa17042b2848f01fa379415181c30392236c0cc8115022e1d7c0cd40e181b209f42e085650ac2159c01280e1060e0be42bc8edb054203941128edc81cb15540368fbf13020e8c08e820d016e02d410b40e184fa17042b285610ace155401286bd054201b4742865b04060eac08e822501c901b607e8de50e9601b476d821505f612dc266903081b309f42e085650ace0fcc8a880d907e617042aa82f91db6062c162919101c20e8c3a5834101ed062e17c830907e60f1c76283a70e96052407b40d984fa17042b285610ace155401280e301b23c8a071c1f704923a1496e820501c618b206cc6bd054e426c17d805708523b6c316842f0e96128406c8a290c3d060629a849e82e3079c45a86cb1161053e90692788263193c0984123886615c2081c303020501de0108076820f1b0447f409b8102026a081c30d106503e6158886481df119c48880ef0232046c0df886d0dd21b4444540ef90d2057c0d240df9f32068206ec4df005a147406dc1451f5d01e617f830f04ad019e44b886b1132220432e86c910f5012e247807880771c3424784ec804b117c0258441004a00ec033804b009a00dc13e921d0ada077421385c10d2a1a148f140d5806e02de0268fb48167048c07781710d263602058c0b118de35ec0b28d2a8163208c61f8167186101c6026856d088214148e14067804a012c01d8067006e013478f85b90ada110428281bd084e12848a786b30685019e025802505f20bec01b804d1e3e15b422080708097009401d80db123202c4025806701aa02cc20484a303e9019e012803b0162118c16d827d01b6019c02581dd01ba02dc86c85c10d2a126205bc27d0952248c12b80b681bb036c012803b04fa0b9c84b80b105f60f5475e82ff08c60b6c033804b03ba07842e086950d0a187c2548427098244ec29b822102b2041a06dc0670162012c23180db0782037429b84090dea0cf206ec025007602c416d814f0782019c025827d05ce0fbc197819b031622fc286818f06b9036e01284630b72159402580db09460cfc012803b01620b6c02580df1246095c13e8edb016a379406e80f881bf095435a851881bb248c86c83110c5a064c2e5835c81b7012c19f8463016202cc01d85b9004a09f417383ab0746436416d85670aaa019c02580db229e0d140ac40db82b244ec2618103016b02d436f86e5118102d644386d7111102ce03385370095019e058804b007600940338919016a02cc06a840907863d0a06ac32b07a902ce012803b0162019c13e891901aa02cc3308e0481ab1c340e38210816b009401d8067123202c423182db00963ccc22d827d03ba170434a86850196187c25489230a2607ac0c0831107de02cc6f280b50b1e040a05ac8870572217a059c0b30dd21b8c44340b3816a22c2033c025007602c423182db00963ccc22d827d0aaa15942dc80b301ba0f040a780df12463e7c24780db085e062c5b1829d01fa379406a8067032e3fe412085f305e1065e5bf8ba717ba09a45ed418b8442056418b40df8946012a06ec4630b72009401d82db00963ccc13e84a31246144c28882550d62447417381fb041a3e6a06dceb9254617f40088019245502ce012803b0162118c16d804b1e6602cc35a86b1229e12a4491851303020c441f7803b004a012c058846305b602cc35a8f330d62453c25489230a26060418882e7216616e413e922c816708bc28a85d120c23b9a058c02500960aa40ab846301be436401d827d03ba02c42e08ee90d2a1a1430f84a912460a4480483110f1e02cc24040b1804a012c154815708c6037c86c803b0aca16e429b829101620fd41f6848f20124a8c251878f099e248c18880db0d6214348a780b31f55036e1f690d912460c442dc8463093a174406d818b057e12048a781f3248d02c61548157004a09f416680dd04060eac058815881bf00ec02580df07ea1a447b240df804a00ec02582a902ae037c14890d904fa07740cb85c11dd21a543428ecd0c3e12a449185130622062c11081af82b213a20cbc0250076) (ReplayFast.packedGroup 6 0x117403b40ed81da46cc07b845b1cf503b68d98d930f4632a2074d16f00d9025e075883e811745bc045845d17a9022e89b8e0f14da10dc8dd875d0f3e1c6447c8c9480db062c22e81ab037e025c55185eb00da01de22d8c0c80db01b422d81a3087210dc2f98e8107fe01dc12d808b1cf644d47c48cfd00ae05047de88d72039022e3ae8cfc80ef2b742f98437004201142348f371e0624747e980770e2e147407680e9046e050474b8e7b20023a2c25183bb055e0bd44db406d88b610dc02284e71ba617cc045823d1d0239ec80e8549094642cc03640978356071404b85eb02ae01140de8471004a10dc0a2808b1c1905166e7875d1969025e0e281ab02ae17ac0de843708e20094706802108e200940228469112646ec3ae879f0f3a1c6474b8f31012e05140b18deb0386324a0dec1bd087210920e2c45d0bd611c40128bd28383070434185631ee63d842509138838710e421281490382045448a8d42838310e47748091812206a20dfc18b035611740ab85eb038211c40128b75086e11c40128a43037a31f43ae8c26837b10e4282853709463e240f5857520f2245c8d541ab88ba17ac0d581bd037e116c6cb41bf88e2009421b8ca717660084022846902823b4c3ae90010a364a246c841bd837a11a453a8471004a14ac0228439086e32944478c070a6a17cc60741ab88e206ac0df81c188b632020dfc52b08e200945ba907f0e321e7c2388025087210dc2f991bb111e320c29a8c7c837b11a453a8bd4835731140128c46834f44540d2c053094e128c2bf41a189be29620ccc4710331066e139814d123506660128df68317177c0c581978bd637da0c5c471004a37e2092c0a90062138409284f31ee235cc0d5869c82f741245e8417784ca0872084c55d1fe503c64cd83a4818f13840548f9d021213dc06280c70e660c543ba873901e105ce2ac874682e305240e941178ab2195207ed0491fc2499c22d9267004a03f43a49267022e117c07e802502e2177c710417181fa00942ef8cd11c6a3f8c71841239ce233e42188fc4822f499c2fb80fc8227247c4b78e3681fb376c01285e11c0503e6026859e81ef119453a40f58ca210aa077c0e70a4a098a072c8cd1135038e09b837081c3272c3db8fc481bf11b4010817281bb1a34425409182f60d0404840db87e20f940d440d984ca08e484240cb8bba17cc065406d81b201b45c540d9824e300c0958b9e809715548cb403b807617cc6ff403b88be118c025803b0be6177401285271cbe2fec26f8f3d19d50356016913e807700ec2f98d5881a71f2c24d40d18f620f643b74099813204e453d403b807637fc012803b0bc6383a01dc5dd019617e40128e030076034422f80251bf2034c7188dd701aa118c5f040d58ce20372069c09301a6118c1468433004e300c5f3867109e212245c540d380de11942918b35221e1e7c38c89271e61034622f802501a225d46fc40d18076118c291802501a203540698be081ab118c360802504f20fcc48182cd233610c43b8879f0f1203546018fc517150356360884d0aaa05dc2e040d182ae00947108dbd00932b541ee403b81a21794024803b1bb5034601d80cb804a380a01dc049004a00ec2f185f91c6900ee02486c10b52007c01d80cb0bc600944ba80d081a738c44b98cd081a317e46d940cb804a01242f185f91c410126231845f0091019e17087c30eae0012025c5f31be101260248067004a17745fd404980ce1b0415481570076012c6e18e5b1c8215740248de704ce36a4673404b80ce032c0248de71bfa00b402540cf8a3e19c406d40cb80ce1b041548157007638fc6db804900f2379a033c6c10552055c01d802500ce1dcc2f18bf1178602361bd8c0280cf1b0415481570076009402480670bc6394c6e8802d12d1019e2f186c1011a00b403389691b99019e29184df1e7a32dc0338cd8811b39346de8e3900f3176475688fa80930aa40ab86c10091019e13392168097051433887448093009402487d707e6087c1f982790092009403c404988b600ec024802500790126012827907e617047dc86b70e9618d4025403b88c6150c01d403d8cc200f201dc45f011a009401d80cb04fa16ec22d82a10fae019c02486411d6e0f32024c21f0c663b8434d80490cca03bc6eb40cb88b60234012803b0fae033c2aa80cb00ce087c0b887d30422425c25682fd06563a342c540679bca019c70240cb8c66032a067c661007a0712048c149022d023622f845b011a09d401d85b9255a0bac0128e050bbe304473f8e790eba3402046c03b011a19041f98383004a1f5c2f981710392070c08b80cf103a1b2c410408d84ea009401d87d7043e01e6770831d1d9901b6679812f1929019e2f38c111cfe321473c8e5901a22d9a024c2b30cf203e201dc45f007500f62ee85f51c5500ee2318543004a01e401d803d009209d475b83cd009209d401d80791d6e1fb4012803d24aa15542b38fbd011a22f419d4049804a01e401d803d0b8215542b380490c1a15b400b8067046623340368a49158e2aec0918a1480db49540b881c90386044c43488da80cf0bfc1858403061e009415382c6809317042b0803b00f200940248eb707ce038a024c02500f200ec01e925500ce1fb42e480fd1bca375c06c80490ebe069a033c03b07f20f9c80485c10ac2159c2aa802500f2)) (q (ReplayFast.packedGroup 6 0x78c05c8dcd1ce210c409241978bbe023c238802500ee37e2046c08f08c6177c238802500ee2fc45e181e3181202e404640bf88e2023c012852b0a4a39c200fc01f08e2023c0128aa6803f02fc05c801f032e177c0168471005603f40478025086217cc2ae88cb1ff21e2c08e87a1121239e482481dc80db0ffc036419788e2023c01284310bbe065a00fc0b900ee11c40158093011e00942ef8ab70be6110400f8e58832f07446e6401f803e3e1205fc08f08e2118c0128a60803f00ac23880fd048e03ec04784630b52007c0128549142224240cc8f6b1206057a05cc45f011f17dc2f58de1037a02e40158471032e13d42f580bf011e31942349049199e38cc09985251da1023e05f802b08e2065c27a808e817f065c21885eb017e36c405c802b08e2065c27a8c65209238cc092c55d063102fe05c802b08e2065c27a85eb00ee02fc0ed8b7503ea309c46a8489186a276c09241db817e17ac01581db03ee118446a88e5192607cc2a941db817e065c01581f708c2235421881970bd600ac1348d3b209243a473740bf83b600ac23884f5017d076e0ed81f38862065a0edc1db03f646a43cf878903e5076e0fd81db032d07ee015847109ea17ac0fd8c2703f6065c2f5802b08d207cc0e2878b0a4a10c455541fb8bd600ac23884f518ba065c0fb8431005617ac6f584611b960b84220807d10d507de0cb84310bd600ac0cb9049180e27f418c41f596ea118463d41f3832e17ac4cc8cb4817300ac238819709ea07cc04781f3037a07cc0158471032e13d42f580b903ee118413b88d503ea362c3218d03194e311408e80a9091241243cc8d9083ef00ac0cb85eb17660b5460084310be6303c508890902c605245c48f47173902e601592331fc217ac6f5819700ee00ac6a884410816250403e8ca7086202e20fac03522b507ce2f5802b08e203f46b6419780ee065a0f6cebb0db21c02077c02b009a01dc82484411ca6402c0778ce083d733e47f98e7083cb052c7b58114837b13ec01540b985c2268203bc471017206f403b40b9805611c403b8025017201bc05f41c5a09233da05cc02b009a10ec2138497017207140f2813b14f207aa0f2c07703ca17ac23880251abd07ae01580770bd611c4012927683cf129c3ed807081af0e7c4eb40b988ba11c403b8025246501de22c845b249a01dc2f584710bbe02e203bc1e303ca17ac03b85df1ac200ac037845b0276013421d8c811cf6035c213407788ba17ac2ef807683cb3e8c01541e3a09200aa0a2c05b0fe500ae2f5802b028907860128c5e805717dc01541db886209a20dfc18f0149051659985df028901b6839890b25060b2423e81d2805701b40158471004a23ba036d24d005700ac22f806d0bd645bc0ed406d8056118403640bf8bd63172036c02b00da06fc21980be837f00ac22f9232817f117c05d40b99c0e009470440618c9e08b2015c06122de00ac2f5846303b5018603080b90bd611c40128c5c817302e42388061004a00ac0368433008a17ac0df80bf21e60a240f08f3f03c609a46528cf683c7329c4708d9083c310cc0f08269198507862f98d98837f11c4012843303c606fc4548cb511c2373a05cc061005601b462d8471004a10cc02280b903c211a42388025004e10cc2f58d8b19e203ac83d90770a364a2205cc471004a078c2f58e6f19e222a46e588f301723e920f0c5eb03c1018603085df18bd073e0a3907480c301b401581cf00c217ac2ef84630866365c1348cfc80c3078c2f581bf0bbe2a8c2318add1cf601846e941bf804e10cc139846311e616647e28cf7037e324a0f1c04508d202fc29b92891dd507866c58ca51cdd02e605c8d3a839f00ac2f584631c0d00ae238806d0056073c219802522de02ea0e7c02b22de11c40f0806d0056009421981cf0bd62ecc1348b8883c311c4015802500da10cc0f081cf0bd6301c8dd879f0f123f145c441e1805601b40e78471004a10cc2f58b7508d2011456284a3017e2e7477581630b4e303c29492651711073e238802b004a17ac600402b80da00ac0e785df08660b4c66241dda37617cc73f41db8bbe384a0e7c5df1c1100ae0368bcf005610cc5d2826916f900ae036802b0866177c53687d902c625720e3c65918e9066650282a6805701b42ef81cf1c12317c2198d1b1ac217cc70b84690866011405f8735051200ac12d802707fe071c162819904661e24275901c83a30b4c65b41cf8bbe17ac036843318062ddc60688a91786073c5da82691715073e13a83bd004e2ddc0228433017e17cc77590f31822058c14483ff0a920b1411990d70e261e843b291bb1811066602287110e4a435c94990f280db073c03685eb033105560aa8618839f01b42ef8df883973efc1d141c98baa2f52036c06d038b17ac0e240f58ca603d20e3c1c708e5071622c81c4838f1e84389879d1d2e008494f41c588b6381a0e1c6910fbd069e21c81a6837f105488141bd804a4932036c06d030b23bc238802524e901b60368184835710e40d4418b8d320d141d041858bbe05142f58b3280af06f402b414588e2009459a40f78baa2c72036c5df00d903b609a8161103d015e21c9135094614dc7c4842500ae15e430987650a22061c35c92a320f23c92074c3f302f2061480a9079240e005c8e5408ba58e057a036c18b00da022c07485eb01da) (ReplayFast.packedGroup 6 0xbe0f9803500e201d41508279024a4124148802f01fa0ae413e836d01b100be824829104f20a84092826b13aa083407c84a7092e156c22083e1009a15b4205802f04fa03ec7c28a230fb63dac03e91cb14220a7417e8079051900be4ea820d02661a9c7808009053a00bc17e8151103101d603a82dc80fb021416a82fd00fa099c0bd407580e2102c01a80750ab2021405f826b20d101d6038803501f2129c25084970bfe4124220804d0ada0aa402f815703be098c1208f0104b201d42f4824683bf0aa40ab80f9094e12842ff8441009a15b40ef80750ab23fcc0f041df80be28740de805f2092156478c81330e3e1c5c4ff87591d2e02fc13581db06ce401c060800903dd01d6282853f1d7645e44254035806a115c038803515c2115c5e58457087e01d45c4904916b6301c5d9809908a6300203ac45700ea114c8248b5b0bda0dac5ee40758ab201342b6840b25a210fc15480ff08ee114c8248b5b094e450425c807b1446093c3ed91ff04aa17443b3811b02b2088440c403580e207cc0ee840b00ea11040158505009a00d4750414382860d0203ac0f9094e11048b485050bfe4124026856d0642077c17a82c105b60b8c01a8fe10aba079c2d78075058e12cc25f81ed05ae149c4f1848908c20aba0efc55905c2110428285ff03be0d347f0802a869b0c8401580f9094e11048b485050bfe4124026856d006a079c00e85af00ea1fc425f88d503da0bf4059855106b627b2170c461005505ee14382e112f901c6038817b166617b4594417b86be05ec1a692d116b6412424b843f1bea355c78084531be50dbe6b28e1d1e02114c70d434d86be05ec038834d19862d6c824843f08a6381c70680991abd0db600486a686d32d6c82492d1092e10fc6b68e331e02114c717434d8bda4b445ad9049092e10fc1b4834d199a3c0464e434d810a12241a68d5286d3114c6ee43638ab227fa0bdc35f06c60da40bd8457179505ee21f845716b62e940bd809916f90dae2738bdf174e2dfc324855909be1484279436988ae0d862298bce86bf01c49334099a3623e0a038c071087a469c03891d1165602641b0807123a22be424491d1016e2c743dc8b5d054714cc8c4409980e24744953407186c2026403882e50546093405bc5591fe501c627382a902ae024c01b804d049615b422090491f9617fc07c80b700e214148b4900b092e129c25c81ed01660da41af826886d309f4780829086bf02ec2818ff281330d840f99049009a15b412580370552055c2208fcb0bfe03e405b80710a0a45a480584a1094e12e407384b303da076c0f082a902ae0d9c1208279048e3b7c04c820906be0bf21b3c1bd03a204cc78c816d0a4e3b521b0c36123a20d8e22b8ae086c313ec0f9435f8d0e489a1aec8990da61b2c4dd435b8cde19cc156435985223dd4112435783ba3dd40f143558ab2156c0924353808a24fa064c265005501960648064869f176c58e434d978e1ee46ef414382ca050a118c28b0b0a08c21a4d0bd21422bf218ec13306390ce60b183392359020e041872520d90bee0108f62818f04ac06340dda5060372074c50f01d1040e17d8102868f099416e4343881a11bc04085a306850d162eb8e508687462c82b42b38bc20aca1a0c82305490cf616e805f03b90cde22a8024828705b4100401f803e050a096c01f02590c9e00f894a8647007c8fb4321803e0eda18ec01f07910c6e00f890e8633007c4144317803e426218ac01f24410c4e00f921a861f007c539430d803e29ba184c01f1cd10c1e00f8ac085fb007c6f342f5803e2fe2179c01f1b090bc600f8ac285df007c5d642ed803e2e62174c01f158d0b9600f8b5085c7007c6e242dd803e380216dc01f1cc50b5e00f8e6a858f007c6c142c1803e33a215fc01f1c510ae600f8e18856f007c71542b3803e3892158c01f17e90abe00f8e5c855b007c73042a7803e396a152c01f1b010a8e00f8b448543007c721429d803e38fa148c01f1c810a3600f8e4684fb007c6bb4279803e336a134c01f1979098e00f8ce684bb007c6754259803e3392126c01f15fd092600f8b84848f007c6764241803e328a11dc01f1c8908e600f8e64845b007c72f422b803e39b2112c01f1c4d087600f8d66842f007c6c34215803e35fa108c01f152d083600f8d268413007c6474205803e3452101c01f1a1d080600f8d3283ff007c69841fb803e34da0fbc01f161507d600f8d1c83e7007c59641e3803e376a0f0c01f1bf9077600f8df083b7007c6ff41d1803e38120dec01f1ab1066600f8c58832f007c7014185803e2a52092c01f1b6d048e00f8dc281df007c6e340bf803e367a05cc01f1b81023e00f8cb0811b007c5ed4077803e289a015cbcd003f17dc015801f00de061200fc5df003e11c40f0808e803f17dc03b85df003e11c404780250056023402690490882402c07380ef017202fc495909f0e361c743c5874f201a048a077c0770bbe007c238808f004a03ba046c5df00560134220812508e2023c012808d0055049600f8e9d0055023607e8d6e80ef17dc04784630bbe007c238808f004a01dc0158be117e209d4218808d176a41242208c0917160c64134855518061eec04782750056092c23880250f9a0844115870d0af902360158543003f007c046812511a2065a092c5df003e11c40478025032e)))) (q (q (q (ReplayFast.packedGroup 6 0x14134917b00e1001607080ff000a000c004803f040a01f4131824d06a6096203ec009000600fc07f81f31d26076a038c9d503b500fe08280fc8073056c02b4035840a0016012926700062b140048439004a0b7407f803922f60024001803f0a920ffc9418035063e1164425866b03e601140f0832701121c74755871b0e261c7c3ac80bf03b609a42ad823d09be05040028f8d00b900d618f8034807f03fc01c812522f6076c13489a303a100e6004803f063e000c22c80250a0a109401c854907fe01c4425807d083a15a4325869f0efa1aac2e887010cb247fa03ec4591e820ffc2a4831f0922124c098864b0ba21c043be8295252d00e600180ff00121164012803905fa07840ed826903a2137c01480ce80730c7c22c814900720242038c3ff0a9210e40e0884a807309c41f98ee905ce15a40c59214806b00e47b58f52800700242288003004a03e401a82bf094647842fa82d6806b03e400180350bde0cfc0e84035894647842f48de48007002422881bd02a2002407c8451004a024c05b800302e60b7404284e702ba114418d82fd004a19cc40f80710aa1000e0048451004a0b7407c8151016e05cc0bb807d02e6002418f80bd000614d40c086ad07ea3ccc37f868d006a129474140038006002422881d0817b0024228820880fb03e40a880b7010a024c00484510276139c27e80291e32056438d871d0e261d3c75580bd02c605940b58169061e0c340fb804501d6128c02e85a7102a08dc03e81fa817b0214273815902760ddc40181f71dee03ac0bf87f280e31b0c038400389c204ec296866d0e763ebc3d980031d2a4ada05bc00908a2009416e800908a205ec17e815102e604ec273808504da460438f871d0ef21d3c05e800901f2114405b865323c20ba205bc15102e6002407c845102f60bf4339813b09ce02140b08451004a0c7c40f80b70aa102f605e83390c7d05ee0a88173027603e40048451004a0c7c824817b05ca0c1c022802120fe02dc38d871d05820b5c389874f01d614b40da805d02c608cc89a801711d905ee004831f02f60bfc18581aa82f7002418f80b708a24aba0bbd04901f105ce004845102010546004845101fd02de05b91e081f303e4228800881f306f40ed80ff01f209a40b6846d02661e4c0f940f9837a049407f81db0012111479580f8824b0024080c45903c103fe004845d0055038622c800881bb151406dc0db01b9036685e87ae81a32d6c07e40b7894a00d2058c43d09b9026601282dc80e3478426a8f3a80ab3abc17a4009866e002402a82a303b9002602a8cbb0012473c02a81dc801301540388df50012015402286a71aad01c6004805503ba114c22b807080fb14b482181b901a21aa2038cbed175602bc5f540658a72462202ac0551986019402a800908ae2f4c21a82d308a6381a032c2dd00ab0154134807d001201c404c805f0ab23fcc22980648133002403880451eea10d46578fcd1aa501f6004807100fa017c1ab407d808a3dd421a8fcd00e901c6038805585460152038c055001201c4251807d158a10d47ba809903ea13840958f4702e6058c33685a71bc902662f488e30a6e3e7c0fd407d886a3db40de407185c2078202ac07100aa002403e8caf1eea32e203ec45716f901c6038800900fa026405b8caf1eea38b204cc05500fa115c5e8407d80e2002403e85ad195e019621a806480fb015422b8055001201c45e791cf015e2e9202ac26900fa01c4004805500be0d642d681e080fb09a40ed80091eea01540388009001e078c75784350f1a3aac0f0848901c201f42e282fd01620bb40fd8153013102c60a4802b03a2026613b854900d901f60b78f4680ab01c40048055054a387c153405580aa0022038c45304d201c40048f7500f201d402f822508da150475784351ff61e2408e82fa80f3011421a8fcc80eb32bc10e407188a60b8202ac027086a0df40de40358d5a174411791ff1d76196410c402f8d4e37d2004c009165601d4004803500e200bc5828b2702122d5a017c03500ea0024038802f15f2156402a826b1b522cba02acb2100f22c92017c02f00e200d40048075087a017c03e8af715ea2c041a490890e2e120c8d88b03094614cc75c895b09ae015419a810080fb002401a802f00e201d403e826b0abe36a4953407d816e2c9203ac453005d0026017803500e200246fb92d1092e102c21f807520922d6c2f6836e80eb114c968804d0ada10fc0428093055203fc23b904916b6129c8a085af0972155c009807b049e1f6c8ff82550ba21d9c08d80b102b223242c888ce801300bc968849700e210fc01a8075001241245ad836908a601f46538cf71e0233c203ecd5f00fa097c04c826f1cdd026612f8f190e3e1d642d986a680fb372c04c92be801301c401a802f00ea4b4424b843f20922d6c004845300fa17b464e407d8bda33347808cca80132d6c824855908a601f41358da9001217b46b440098bda04cc1358da91c5a1a9c00487e51d2101f62ac8ff30bda36ba03cc48902ed01d6026856d08164b4421f82a901fe11dc229807520922d6c25391410b5e12e425b801300f6093c3ed91ff04aa17443b3811b091a02140d74075887e114c23b82a901fe01342b6840b25a202142ac805f2092129c8a085af0972004c03d824f0fb647fc12a85d10ece046c64381591031) (ReplayFast.packedGroup 6 0xa603c803f000200a201fc08b0012015c02f8093007d015e0008067007e14cc00a846f0012326c09d92890f25000601f845316b6111c00180090002015c82492d119f23cac65440578002000c0048cf28003002400084550baa33c2000c4510002002422a85d5038900060008d0516b6002465584550bd2329a000cd050012015c000802d19c611bc0b69007230600ba03ec34703c5019e05b808b00fa00fc004806700be024e2288cba80fb027401f8029001201f46668c9d01be114c665407d816e00a4004809300fa33dc65380df19e211645528cde80fb00a403e80091936037c8db8cbf0e4a11643c48eaf1975019e04e8066816f115401f409d8bc2005204ac62501170024661407d8012330203cc009197d019e0048cb8807f0024134402f89be42e2014c00915f100560018cc5001300fc229802f007e000c0048067002a11445a540158006005403c803f087a3ae40218533026600a42379289200101e6033802f00060054004802900f202545a38b4900af41f402b871680f300bc01f843d00060054004808a80cf01f4017803f087a000c00a80091e321c5c03c806701862d5a033c02f00122cbc00180150266019a03cc003002a3c6438b8e951d2e00bc01f843d0012128c2998eb90086112c03c846f1f6d01e629984a325862c440c880790a21022e0148b59019a2d7a017c003007e00bc25185332586114c28883d100f310f47c484a3084a184403c92a3227a3b3c4ad402f800600ba033c48906c50026001803f08a60024704800900fa019a004d049002a002401f92d1092e10fc780808b013a04246e8408b802a00fc2288455007e10fc96884971e0200240458ff30ab2042495f408ba09200fc68283448013000c824801500fa00fc229800923a24b4424b843f013a022c780870b1ce9027601f8451002a4b4424b843f1ca63c04726408b83d6156473d407d88aa00fa004c5c3002a00fc9688497087e0254824808b00123c0404e40098012005478c87171d2e00fc8e8807d013b00fc22a803f013a176c706409da3a2377a048c5591fe62cba03cd033084d00be04a801500f20114017408b88a600fa03ec56f1bb9019e2ea8e06802b00fc228808b013a01f4033803f002a024c04880b908aa02da033c03f002a2c5c229845100ce359205cccaf0ab23fcc2298b1a816f2c745528d7c80fb00fc00a807d08aa0d3a04ec03f08a600fc22880151aae00fc824809d002a02dc6a68d4f0b5a11546a840b7807e474400a8d530bc2022a04ec03f08a200546ab809d007e005458a904908aa027401f8015016e364c6cb85ad08a6363205bc01501ee00fc00a8d0508a602dc2ea8d90816f005405b81410b5a137c1b8851f1b3102de2ea8d8a813b00547e78d57012b114401f4091802a355a045c0151ac1015e3b68e9708de024201fc003032e015c04a81f3006a022c0398489007d025604a807380e6077204ac045002a10d47e681bc8123148426f816d0342142c82f403f8f7200fa03ec46f046101ce22d82dd0baa013202bc015037900fe82481da802b00fc00a845b239e00d62ea82dc802b473c0ee8035002a10d416991cf011500fe8e7804c806b00fc8e78003002a011401a83090476017c79782b6806b473c042828b006a11bc8e7801500520afc15c80671d5e156421a85410f12452c7b1403f802a015c23791cf00e600fc0ee4073802a015c2378e8b0e4a1c6485091cf0201015e03991cf0006005418485ed056e017c03e80571fb21c9422c8719214208b202bd1cf00be01f4001823905e2015a03ec009047501ce8e78015008a00940398157012201f438b871b1d2e1e2c04a8fd902c608e42988057045a0b7c11d407da39e009403e4091a39e00542378e8b0e4a1c64850808b88be078203ed0a100f901ce039808b08be0aa48e782b2811701cc8e7802500fb117c1164073a39e009400a80450282428438b8e971d4a08fc22d901d086a08ea038c40d0135019e21a82d31bb900fe21a80291d161f9c39287190f122d8484f4015807e019c22d801503b9019e03385d5007e0b72033c03f009b000c0cb403f96b600542a382d1165500568e781f301a200542208f84802b00fc0268127002a2d6c154815700be00a4042823300e2019c039844103d20c8c24483510aba0dc47b887870f1a3a542b98eab018e0812039cb5b03c1019e03382fc80e3092c5ad82a902ae103c10182e3017201c41ff83f301de0bf401d893d025101c65ad80b9040603ec154815703e210bc0f48123126a05bc28d851f1ae6075c07785550115013607d807107e605240e682a902ae11040268f8501ea3daa038c01516b60bf415481570882013482484fb1f0a03d41198f6b14220c5c03380b90246485c077401580e210bc5ad82d505fa04fc71180fb00fa024400c801500e502465ad82d500e2024c21780bb05fa04fc711807d0a8203ec2378029012209d401b8f510f9a083c02185550aca067420b8f5305861e1c0b182890139024617e813f1c4602fa03ec24b017d01c65ad82d505fa150407d82a902ae3e1494381e914461404119807100ce048c101831713a901c6154815703c900fe038803e80cf1574133806680e32d6c2078009032d00fe2078009166900e60e482f4806b0cf40154005871248bc0ac40038012114401282dd0012000c01c803501fe)) (q (ReplayFast.packedGroup 6 0x17bc26380c701ba02e2036d0a10e3a3aac0388ff30ab2033c0364071805210f40388083013603840478f5f0a8a036c046406781be047c014914100ce046c0a090a10e361c743c58eab05be01c47e080e0812b000401480df00ca115c5ad8095066e03f4048411b812602ec8da80c481fb00a407e843505a602ec82c80c48003003c08f80650002024403e802908ae025455280fc800300a421e8457012a109404e8b5b08aa4b448e884a7081600048c485af096e004c4ac824f0fb647fc12a85d10796046c0ac8c87121a166c49240cf9312033a08fc4510051037e04e8002801f003c01440cd995e024204ec4530051022e6d38fac80cf027403380c71312022a047c08b0bde0382032c08f0baa00a422a8064813f02840518f4b0532027a048c091165611440f9409181be2ccc57c811f0122033208fc45303e5045e0bc817082034b7416640ef831e253c4bc40df88aa07ca066cae108ae07ca040c07d00be115404081bc816f139c02f8044810341240f991b303ba387c134407d88aa00a202fc05f08aa01f202fc101226e017c077808300fa2d6c0668457012a10d4080805f226e037c09180ef01062b1405b8081025e045c06f410180fa44dc084807d226e17b409180ef01c2031454f811e81df114403e405f80fa114403e812508aa44dc077805f02020252077cb5b00f9017e077805f1655049603e9137021201f4228913700fa115455280ae824744dc001845300f9047e5ad80ee80fb44dc014404d80fa013207ac05702b503ce84f8c23146d0356917903712f103260ca921080af055c22a84570192114406a805701290356523800e8193084c007c61b0c1603540078451066e15ac0648447066e17b4154830305ee03d490f811e8193280422880d5066e114c8e783af001e03242f68ab281930c0c18082f7060a10d482c8a81159a387c079405780ae03248da80f4823f0944221400f81aa0c7c545800f22de032206ad18908a20c0430b86bf023e03542a28aa881ab151c53e82d90a7a15142a3851b06020bdc15484090bca2ad456884df024603542448a6481ab2b4455a83db0c2e182c4df89bd0d8a1a6406a84631465048e30e84c310121d2a08fc4510a8a2ac456c800f0bca2b5a084c4570129027e820809f0afe0a7c08582290039041609b86968203115c01440e389be1484071408184ca020207fc65918a503f622880ae806b00d40cb403d8d8200f207dc1e1240a076a013c02703e503e614b8f29014a28fc027818d0b1103de2d49266800300044ed40f580022902077c00115e503860008c7081bf000463240cf80023112066c00115dd03260008a3c818f000461440c58002309a061c001184902f60008c148177000460d40b98002307205bc001185902be0008c56813b0004624409b800230fa04ac00116d5024e0008c1e811f000462f408d8002319a045c00118e5020e0008c628103000462a4079800230e2039c001183101c60008c6e80db000463e4067800231fa032c00118b9015e00089f8804f00a402b81970bc2009c0144057804a13d2026c08d01920bd2022c31d026e092201ec03d004a17d42f482be807f00fc1778127048100fe01f82ed023e092201fc12702420822018c847056a217a014c0010331009e03781e28047175411c400d80460032001cc5b0003000422b8001000611840f040018052000c0008360801b03ac0624003801a115c001400d808a175400640158a8a4622006c00117a61154001400b87fe1524839806d02be4b1c0e186912322072a001c0290006118c16e4003809a02042d18015004e019c20780030016048c04790270f0e0d547b8400b800600c4033804d001a0d0a001c0030015009e22e81dd009a11bc01f800b0b4609ec47982fd0ce60c6400a8081004e13843a982690f663a9a013c00b007e09ec17e88f3009a11bc040820900ae000c100401588ba10340ee400b837a0134013800b0029009e22e802704d201940fb9035041901968248269004e050c19180651a063e743a1804d08c61174163807104f9019601381430646013403282011f3a1d0c231845d05b601c41484065804e148422e8205126a0772013c26908c6019401382fd009a11bc04081db05ba015c033c45d03b90196824826908ba06f40f9903503b9015e26f840d0b46015a013c1bd007e2354013826903e602bc0ed400d891209a2005c065001611bc006806589c2168c23780830136001c3a192b680af40bc4e5403189be076a006c00d1f21009e1348029209207cc22e8008802b0b7423180288013387c0ee4003804e01940f1853700ca000c00a82050012019413440098012009c00780650a6e1224018805705fa04a4217806707f20f9c21292a280cf14dc3b28009004e003c0328537091200c402b82fd025210bc0f4812b015213842078163030e3e7439f8e950e621ecc06284f701ce19ac338850105d63c749514057825602a40a983f303a6075c0b180e70e5d00560be8147002a1eb481b8514804f002402b877700ca000c02b8009086a009a02bc2a901a201940f94027804e13fc12e4045800600045ea400980121144039403f809a17840f14029800200aa00ac3ff039d002600480011795002622b81dc800302dc004826908a600a40048cb90002008400a80450129000601480150002002458285db15f5) (ReplayFast.packedGroup 6 0x118422e814d03363da405981dd00e6102c1f6801c80330044015800122de0064031801108b2008c0ee406388be0066042806300ea00040c782a902ae01dc00c811480ef00040c78f5680eb004400b806700ee01d415680cb007101de00b8011042e177417940758022005c03380b304d20004037809120fe1c743a78eca80cf0004008806680c700440f08001002e018c0c7807505260a3c02987c122ba40fa03ac1bf0001018e000801100c6019e10880e880c70044044819703ba076c2358001002201bc04881bd02ea04ec3ec849704d2058c04b4029802e0044014822a80ab01544f086cb13b9015636286d713bd00e604782ae8053175416b40178002005c29f8461005205e40a58f808053004401481dd08b2005a014c001002e0154345868100520aa4008815700c601dc01c8a5d0c3e15d47b340638052008e000806f0046024202ac0010022005c22c81dd0a7e00a4154815700de024407f8053009601d401c824900aa0a5c2bd80eb0f2210d4052814f03521c540bf8577124612ec033806280eb00040088029002e11640ee804b00de024403a82c1086a03ac0998f190e361c4c3f2806280eb000403780cc80970004037809105520bbc03a82c68053117c00b4023995e00a200bc001012a004400b802b0022008c03e81dd00960226000801100de0244044808d20fe1c6c3c58fa9017d023600881bc811300440f0404b8002005c011808900fa00a413a82a90022055c030806f0122077404680a50312063496e82c5166e0fec17e83130132181402591d481330d2c4948161023102360008275055200440ab802505260a3c04685791d66184c963834b01324b7475d82cc813300040c49228811b0004147829300a608d421684a7011902560c781828113008c00b8011000201bc04881dd195e00aa011c0010136005c0088099087202540118a6b052e0184154815702ea14140528497094e053c75d81630cb200ac00881e10022076c000801122f601bc048802101121c7475587170eda06f426f813b0a4219dc284866b246d026604a80230022026204dc001012a008c03082a902ae03e204ac0010552055c0bc83ff0a92405494181d5242241e2011c0950022116c0de8011002e003c01c8f190e3a1d3c16e800100a601bc0488023011e14846ba8e9a812b46cc000408f8baa08b203eca6d000100a600882dc803b0004037809103ba0d540de801d086a224200ec819110a06c40d688af099e1fea00bc0011e1e004423182a902ae005c030809308ba01b400e8ebb005200041398d09020100a600081dd00de024428d853500e6018415481571d7600a41888659046a423c84d86130d7e1bf43358269086a1754179924f045901ce16382db05820abc26f810480c348340004029800201bc14983e91f1d005e000846300e60aa40ab806f00da007400b8ebb05260b2c16482731d7d00760818000802f000415481571d760c4432c80ff0e02198c00b916f0119005e000922f13860392008c01108a6115c00b401188a20004030801d08ae10f4229808f002200a48c480930d7a01f402b84550206086c43f819f0af212dc1f686070c261a643a5407d887a11dc000807d0206024c7de823480fb1154030801d08ae114c228854700f9023e000806f0122393c6578c0480fb15440b0813501da237c2ac8818803b115c00084e7002e115410d916f020615e430386130d32423c759843d22d611448c4887f097248343ec80530a8e0184037809100fa10d40478245003901f600084e7002e115410d916f020615e430386130d32423c759843d22d611448c4887f097212bc3ec920d00a6151c030806f0122023c00e82450ab201f427789ce811f139c51680ec803b0004036810300ae00a4188806f01220fb47748041003a042c08880f1010720440a2880480fb10d42ac89d8802f0004008805700da115401481030a8a01cc00b808c80e7180c3069283089e2402008c001031e115c917853312f20294333829700222832030c45308aa381c273807d010a020c008808f002f00042a2805700da115401481031e520a5c86c801706223aec07f82c901ae01ca008c0010a8a015c036805f031e48bc8f68f5912f203bc052810f071a004407f8060811f0004041854500ae01b422a802902062a84046c1c70621020e000807d09ce1154014810300de02440468083027641fc38e874f011e146c29980930d7a086c43f87d90af212dc0b186070c2606dc34c83d30e963852049d16f0001023e000808d010611540148079000201bc048916f0d7a023c1688e7d1ca214b421a81d8811f385429688b50d4a384a046c00100ae1154014810302f2151c3ea8aa11e2d01e60c78078810711546af407d88aa115c5e94079814a0a5c06a407385960b2496e828680e319c43368dea80db000402781890141019e2c3859d118d01963ec8000805b38445e28c0517e6038c5c6402980020a4c0c680a480330004064819300be05640b0818f245e47b40028f35070a004400c8448801f0b042ea825c8007014c000c09d000600a42288001001e024402f807300f2387c057400fa092000603e8029021202540008029087a037c032811f001e019c04885ff25a212840368029087a000404a806701224b4425080650bfe037c08f800f0186024c05d80c5017a137c01685210276))) (q (q (ReplayFast.packedGroup 6 0x16c045803d0d8214cc0028073044202ac40b8067065e0aaa009c0a9003a019402d808b007a0e5c1cf80130a6601cc110880f102e1b543738821103a115401f401380ca00741c5839f072e016c045803d0d8200cc22a8077002617d400b4013807a015c0238091013e00e404380590026012408c813d0c1e00c403d40ab807a14cc086408b807a114404d86c108aa022a032c01d007a115422b8064811f212415d888881131b7c362888a80ef02a4301860d0d3101be1e8806f007500ce8c980330075017e410880f0d92207a02dc27f00510126054811d104900c600c80570c9a0ccc02480a50095007600e886300621b4c4294031803a218c01886c100ce0cbc365885e803b02a401e8455003a214c37286df10be00fc430401d806200f4360808f003a019c196885f00b61b8c23a885a80b71fd441a885500b601ea018c0a9007a015c22886c100be026c00580ab10c6193c3b3806300ee022422a908b10c2041c1f783a310a60c9419486db006102ae35180ab0a8e00f2057c0a903c102b62318028800b02a402f80048157216c43186cd0daa1b1c42f88530c822182054c45f08a601fa04ac095003e2012049c5451ac5019e04980668037024c00d409b812e10d42a3809b00920cc4199809508ae047403491cd090602c204dc097003e10d421e883c812b01241988f5a80d3068c026d1cf1749012600c80488053115c16e84570135004603f84570052013404a845100d200440548e0700ae2a840528a9f198502a6229804c8023015c1328011002e0292014c02917a5029e4ab89b906560122014c5ed005102960238091013e00dc02c803881470c940fe919e814301b403a83108123011c01a4059814211f4048404180b20102024c059009102467d08090814345c4048407b80f6024204fc4470121025e04b8090806f00dc0484047808e0242002c00502c10236079801680ab178400b404589ce0112029c1a3063900fe3758608803f08fc00b401d878a006e1958066802f005c02c80530016103c00f843d01420cdc01f840b231212dc4ac401780a611540018053010e0074005840f02ae0284229801f013210f40d485750b96450423b808d0a8e12dc00b809f00aa028c31c80130036171c1ae40a3811a01542a880a302320e0c10f40a380aa0e6410f40a180a610f4040409f886a002a031d0f9233600ea005c06308a2014a000c0010016027a04ec1170001026e00580f68133086c000403d801600f2026c00b0099025e00580d0800b00140004069801601a204ac00b04c1024e3238000811f002c140408d80163792045c00b141d022652a8000810f21140004081801642fc000407f8016499a03ecf4b000101e6005839480ef425400040759eba0002039cf59000101c6053800080a30144000404f809e0002037c29b0001019e005840880cb002c142406380163762029c00b03c5012e00582508093002c12b4047808e000201fc00b04a500ee052800080730284000403581460002017c179000100a60058bc680471fdc440805b1075007e43f8000803300040288223014500460058a8c801f0a0c005c019239e00048b780010032017c1548157002202140078053241a1f64081920702c6065c0118155003e09a410281db03c21e9c7c9846b04b61cf43de802f03a2002c16e917b0002008c00c82a902ae0122011c0010032017c3ec816305fa09a4008800f025a0aa40ab83dd040a076c05490130e821c741fc80110f86252405f825b2259007e19182a709ca07fa00cc019037a024c00c8197003e000400781a6803f00642ea82dd00320aa40ab801f03ba00a401181da8053004400791170409008e00c800f040a000438e8eab002200640ee807f081a1c5c271876d08d60b3c1548157003e01bc048802102ce008c77685a5015602b40c2845f01f60784243852101a6141a011c1210115007e000801105460774899842f0e120b740009133085e008c00f855d017d007e000801100de024401084170f221c840408087003e117c10a4023800244cc2178011010a003c6d284f90aaa00fc7fc401f8022021400780b70242117c0ff401da11e0002008c011003a151c8c48010803b004400cc00f002f00040d2887e8023004404980348023118c015400f802200740158001003e0074008801905fa005c03780910042003c012802303ba012c09c80870e3a1d3c0148163031e32bc16b894d05b500a60008e8f001d008e1b28000801f000453680010022007c0ee8019062a01bc0488021003a0bf40118029001e012c07583d71c3e021c65780390e3a1d3c0d981b902c614c4892402380ca00040118011003e063c01d40238022005c0e8401f800229b422c845b0032005c2a8801105fa0074031802305ae0abc338801e80c7000400b80110a3601e405940238002004400b85d5004615340c780a5052e065a011c011002e006417e835b1d45007e000801f02c23d642a680b3124100760008f0f0022118c00c801700de0244230845d03ba007416382d7055e0b0421a807123f90076000801d023a0044787845d03ba006400b846105fa15641ad81e103a206f4134852d0eb5007600080111e1e11742318019002e11842a882fd1f4a3d6420582dd0a9a02cc1ad835513d900660008067002e0aa4008815700de0244030805300ca063c0c4801908c6) (ReplayFast.packedGroup 5 0x9240158008800f02a400c802d004e001c12c80eb0066118c0188025011a00ac0ee4007805a09a400c802d004e41fc38d87310e2600840198463006203ac01b800d000e00d201bc02d0066122422d81dc806700b403f4031815200b400c81a300a60114158402f80022f5a016c015003200bc018803308ae0a8c0548001180a28d45c680470072024402b84511c22411c2178059006e00b2019c001006200cc0568b8c806700640178031007600a40548001006500ee00080a908c600ce70f8c048063000401882a31c2100c60178019006226240008cc6806300040548e0a805f00042288dfa803700046fd40198002006400d809b08a237ec00c80970152006400d854b0062026c22883d3007600bc04e81d5022600ca01dc0a90032006c2a584550062021404d845107a601ac79887171d2a00cc0ea816322ea006400d809b0bda002a019c01900623cc438d87130042039c01981bb0072010c01ac01f00b900ce00d80190a960252018c03108ae006a018c01900d2006a015c4390101008e056802a8037006c012807e803b428438d878b05be077200dc019012e01540cb4019837a00040499188802701c414480110579000601e800108aa0042002c06700360cb403d4001800a004c00e806500b6022c01e80570d82000400c864f00c61d9c22a806f001e1aec05286050c2602d422a805b08a201e4033801b071e0cb421e8083009215ac48840198002004c045803d0d821d2c033801b065a0cec00f809f00f500060028013003a0194045803d0d8219340198073007600d4121805f09a21334261839b0002021c02380170062008c1ed8c9b007e1b2445085ab0ffd0006054803d00b60564036839b00ae11441888051003201ec0118001002e0f6c020820b193600fc36488bb1142225c2088d56807f21cc40080c1114500d6054803b00e61b0401e808b006619340028013003a019402d805700c6115403a806f001e02841888159009e00fc01a8039040e07e4245403b815201cc3268005003a019402d808b007a015c36082210076018c03780a0807700f404580730d8200cc326801300ae090c26884cd0076029403d8019009500ee054803d003a019402d808b044201b408e80730d8200cc326801300ae01dc00c80a300fa0c441d283c7007501de00b86c1011600cc0098243099a134400e806500b6008c1ed8ba50152326c0a08d5a80e70cd419986c1011600cc00980730486133403d80170112023a039c3290cae0ccc17c86c1007a001400e806500b6114403186bb08aa184c007856b201e00d42e58098807f1b041d2876700bd00ce1978066800b02a4009801d00ca)) (q (ReplayFast.packedGroup 3 0x2c00040098136002200ac0f5014a0022009c09f001100368a08008801711540044007800e214a001c00d0035000605480090002001c00c80170016007c001809b002a39dc6cc80d902761c7c38e87610e9e0a8c0098e1102c6414a00ac0150011002e05480010012001c00680190016392c72b801f00064a741518d7d1ca241fc09d85210e3e1c743b0874f036e058c00940198052006405480010012001c00e8099087a303c2a28c01009a301c290801f12ae089c053401d801a10d45f7401985460022006c4510013009c004807f004a00aa004c02304d200740574007815200b4019802508c6006401380070562) (ReplayFast.packedGroup 1 0x400180130019000e0058003005200ba001c0010006018400a400380020214001800900260014005800f0022001a000c0170bda))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26711 : (runProg 6 (evenMask 217) (s26711,get4 s26711 0) p26711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h52 h56 h72 h74 h85 h99 h102 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26711 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4750 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z923,(R (R Z5978 u21 21) u85 85),Z923,Z923⟩,⟨Z1653,Z7024,Z1653,Z1653⟩,⟨(R u57 Z2929 57),(R (R Z7609 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4849 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1143 u85 85),Z6338,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z2112 u97 97) u109 109),Z7170,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨Z3187,Z7852,Z3187,Z3187⟩⟩,⟨⟨(R Z612 u74 74),Z5133,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1383 91),(R Z6758 u74 74),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2389,(R Z7292 u74 74),Z2389,Z2389⟩,(R Z3315 u120 120)⟩,⟨⟨Z757,Z5443,Z757,Z757⟩,⟨Z1529,(R Z6906 u74 74),Z1529,Z1529⟩,⟨(R u52 Z2651 52),Z7463,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4767 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z964 91),(R (R Z6050 u21 21) u85 85),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u99 Z1801 99),(R Z7045 u74 74),(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨Z2946,Z7650,Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R (R Z4874 u8 8) u72 72),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R Z1197 u85 85),(R (R Z6440 u21 21) u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 (R u99 Z2198 99) 108),(R Z7192 u74 74),(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,Z3210⟩,⟨⟨Z673,Z5176,Z673,Z673⟩,⟨(R u27 Z1404 27),Z6794,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2439,Z7340,Z2439,Z2439⟩,Z3380⟩,⟨⟨Z776,Z5611,Z776,Z776⟩,⟨Z1547,Z6931,Z1547,Z1547⟩,⟨(R u52 Z2667 52),(R (R Z7495 u21 21) u85 85),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3691⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z4792 u8 8) u72 72),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1010,Z6158,Z1010,Z1010⟩,⟨(R u108 (R u99 Z1853 99) 108),Z7076,(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨(R u121 Z2981 121),Z7743,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z475,(R (R Z4901 u8 8) u72 72),Z475,Z475⟩,⟨Z1238,Z6620,Z1238,Z1238⟩,⟨(R u108 Z2260 108),(R (R (R Z7222 u21 21) u74 74) u85 85),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3264⟩,⟨⟨Z689,Z5312,Z689,Z689⟩,⟨Z1476,Z6833,Z1476,Z1476⟩,⟨(R u108 Z2474 108),Z7395,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3446⟩,⟨⟨Z809,Z5732,Z809,Z809⟩,⟨(R u91 Z1584 91),Z6956,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2801 u117 117) u120 120),Z7540,(R (R Z2801 u117 117) u120 120),(R (R Z2801 u117 117) u120 120)⟩,Z3757⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4811 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1108,(R Z6223 u74 74),Z1108,Z1108⟩,⟨(R u102 (R u101 Z1940 101) 102),(R (R Z7106 u21 21) u85 85),(R u102 (R u101 Z1940 101) 102),(R u102 (R u101 Z1940 101) 102)⟩,⟨(R u57 Z3118 57),Z7807,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u91 Z557 91),Z5086,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1324,(R (R Z6718 u21 21) u85 85),Z1324,Z1324⟩,⟨(R u37 Z2285 37),(R Z7255 u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3280⟩,⟨⟨(R Z723 u74 74),Z5381,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1508,Z6877,Z1508,Z1508⟩,⟨Z2574,(R (R Z7421 u21 21) u85 85),Z2574,Z2574⟩,Z3550⟩,⟨⟨Z883,Z5788,Z883,Z883⟩,⟨Z1634,Z6980,Z1634,Z1634⟩,⟨(R u56 (R u52 Z2866 52) 56),(R (R Z7575 u21 21) u85 85),(R u56 (R u52 Z2866 52) 56),(R u56 (R u52 Z2866 52) 56)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4754 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z927,Z5998,Z927,Z927⟩,⟨Z1657,Z7029,Z1657,Z1657⟩,⟨(R u121 Z2933 121),(R (R Z7621 u21 21) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4857 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1148,Z6382,Z1148,Z1148⟩,⟨Z2135,(R (R (R Z7175 u21 21) u74 74) u85 85),Z2135,Z2135⟩,Z3195⟩,⟨⟨Z643,Z5146,Z643,Z643⟩,⟨(R u91 Z1388 91),(R (R Z6766 u21 21) u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2405,Z7301,Z2405,Z2405⟩,Z3322⟩,⟨⟨Z761,Z5462,Z761,Z761⟩,⟨Z1534,(R Z6914 u74 74),Z1534,Z1534⟩,⟨(R u52 Z2655 52),Z7474,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4776 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z973 91),Z6078,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),(R Z7052 u74 74),(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨(R u57 Z2950 57),Z7664,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4880 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1201,(R (R Z6446 u21 21) u85 85),Z1201,Z1201⟩,⟨(R u99 Z2207 99),(R Z7200 u74 74),(R u99 Z2207 99),(R u99 Z2207 99)⟩,Z3234⟩,⟨⟨Z677,Z5184,Z677,Z677⟩,⟨(R u91 Z1424 91),(R (R Z6806 u21 21) u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2449,Z7356,Z2449,Z2449⟩,Z3386⟩,⟨⟨Z783,Z5656,Z783,Z783⟩,⟨Z1551,Z6935,Z1551,Z1551⟩,⟨Z2753,(R (R Z7500 u21 21) u85 85),Z2753,Z2753⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4797 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1026,Z6168,Z1026,Z1026⟩,⟨(R u37 Z1879 37),Z7081,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7754,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z485,Z5063,Z485,Z485⟩,⟨(R (R Z1251 u72 72) u120 120),Z6654,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u108 Z2264 108),(R Z7230 u74 74),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3268⟩,⟨⟨Z700,Z5326,Z700,Z700⟩,⟨(R Z1494 u85 85),Z6843,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2480 108),Z7401,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3465⟩,⟨⟨Z819,Z5750,Z819,Z819⟩,⟨(R u91 Z1591 91),(R (R Z6960 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2821,Z7552,Z2821,Z2821⟩,Z3833⟩⟩,⟨⟨⟨Z176,(R (R Z4827 u8 8) u72 72),Z176,Z176⟩,⟨Z1113,Z6236,Z1113,Z1113⟩,⟨(R u37 Z1962 37),Z7122,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R (R Z3155 u109 109) u117 117),Z7815,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨Z567,Z5091,Z567,Z567⟩,⟨Z1351,Z6729,Z1351,Z1351⟩,⟨Z2341,(R Z7269 u74 74),Z2341,Z2341⟩,(R u56 Z3284 56)⟩,⟨⟨Z729,Z5389,Z729,Z729⟩,⟨Z1512,Z6887,Z1512,Z1512⟩,⟨Z2587,Z7428,Z2587,Z2587⟩,Z3574⟩,⟨⟨Z905,Z5815,Z905,Z905⟩,⟨Z1641,Z6993,Z1641,Z1641⟩,⟨(R u56 (R u52 Z2870 52) 56),(R (R Z7583 u21 21) u85 85),(R u56 (R u52 Z2870 52) 56),(R u56 (R u52 Z2870 52) 56)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4758 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z931,Z6020,Z931,Z931⟩,⟨Z1726,Z7036,Z1726,Z1726⟩,⟨(R u121 Z2938 121),(R (R Z7626 u21 21) u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4862 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1181,(R (R Z6410 u21 21) u85 85),Z1181,Z1181⟩,⟨(R u108 Z2145 108),(R Z7182 u74 74),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3199⟩,⟨⟨Z656,Z5154,Z656,Z656⟩,⟨(R u91 Z1393 91),Z6777,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2429 u103 103) u109 109),Z7317,(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3352⟩,⟨⟨Z766,Z5507,Z766,Z766⟩,⟨Z1538,(R (R Z6919 u21 21) u85 85),Z1538,Z1538⟩,⟨(R u56 (R u52 Z2659 52) 56),Z7480,(R u56 (R u52 Z2659 52) 56),(R u56 (R u52 Z2659 52) 56)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4782 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z982 91),Z6092,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u52 Z1830 52),Z7058,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u57 Z2955 57),Z7676,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4886 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u56 Z1208 56),Z6550,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u108 Z2252 108),(R Z7207 u74 74),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3251⟩,⟨⟨Z681,Z5192,Z681,Z681⟩,⟨(R u91 Z1428 91),(R (R Z6813 u21 21) u85 85),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2462 108),Z7371,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3415⟩,⟨⟨Z793,Z5678,Z793,Z793⟩,⟨(R u27 Z1559 27),Z6941,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2762,Z7509,Z2762,Z2762⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4801 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1037 u116 116),(R (R (R Z6181 u21 21) u74 74) u85 85),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u102 (R u101 Z1932 101) 102),Z7090,(R u102 (R u101 Z1932 101) 102),(R u102 (R u101 Z1932 101) 102)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7760,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u27 Z531 27),Z5072,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6666,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2268 108),(R Z7236 u74 74),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u56 Z3272 56)⟩,⟨⟨Z707,Z5354,Z707,Z707⟩,⟨Z1500,Z6860,Z1500,Z1500⟩,⟨(R u121 Z2529 121),Z7408,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3475⟩,⟨⟨Z826,Z5759,Z826,Z826⟩,⟨(R u91 Z1598 91),(R (R Z6966 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R (R Z2856 u103 103) u117 117) u120 120),Z7559,(R (R (R Z2856 u103 103) u117 117) u120 120),(R (R (R Z2856 u103 103) u117 117) u120 120)⟩,Z3859⟩⟩,⟨⟨⟨Z187,(R (R Z4836 u8 8) u72 72),Z187,Z187⟩,⟨Z1132,Z6262,Z1132,Z1132⟩,⟨Z2011,Z7134,Z2011,Z2011⟩,⟨Z3174,Z7835,Z3174,Z3174⟩⟩,⟨⟨(R Z590 u44 44),Z5100,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1357 u74 74),Z6737,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2350 u38 38),(R Z7280 u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3296⟩,⟨⟨Z742,Z5409,Z742,Z742⟩,⟨Z1516,Z6893,Z1516,Z1516⟩,⟨Z2592,Z7438,Z2592,Z2592⟩,Z3589⟩,⟨⟨Z909,Z5854,Z909,Z909⟩,⟨Z1645,Z6999,Z1645,Z1645⟩,⟨(R u56 Z2875 56),(R (R Z7589 u21 21) u85 85),(R u56 Z2875 56),(R u56 Z2875 56)⟩,(R (R Z3983 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4762 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,(R Z6036 u74 74),Z935,Z935⟩,⟨(R Z1737 u38 38),(R (R (R Z7040 u21 21) u74 74) u85 85),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2942 121),Z7644,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4867 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1193,(R (R Z6425 u21 21) u85 85),Z1193,Z1193⟩,⟨(R Z2193 u44 44),(R Z7188 u74 74),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3205⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5163,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u27 Z1399 27),Z6782,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2434 u103 103) u109 109),(R (R Z7329 u21 21) u85 85),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3373⟩,⟨⟨Z772,Z5591,Z772,Z772⟩,⟨Z1542,Z6924,Z1542,Z1542⟩,⟨(R u52 Z2663 52),Z7487,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4787 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u52 Z1002 52),(R (R Z6118 u21 21) u85 85),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u108 (R u99 Z1846 99) 108),(R (R Z7069 u21 21) u85 85),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨(R u121 Z2977 121),Z7695,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z463,(R (R Z4891 u8 8) u72 72),Z463,Z463⟩,⟨(R u56 Z1216 56),Z6566,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u108 Z2256 108),(R (R (R Z7215 u21 21) u74 74) u85 85),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3259⟩,⟨⟨Z685,Z5233,Z685,Z685⟩,⟨Z1447,Z6819,Z1447,Z1447⟩,⟨Z2470,Z7383,Z2470,Z2470⟩,Z3434⟩,⟨⟨(R Z803 u8 8),Z5710,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1566 27),Z6949,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u102 Z2796 102),Z7525,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3749⟩⟩,⟨⟨⟨Z141,(R (R Z4805 u8 8) u72 72),Z141,Z141⟩,⟨(R Z1041 u116 116),(R Z6210 u74 74),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u102 (R u101 Z1936 101) 102),(R (R Z7099 u21 21) u85 85),(R u102 (R u101 Z1936 101) 102),(R u102 (R u101 Z1936 101) 102)⟩,⟨(R u108 Z3097 108),Z7768,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u91 Z548 91),Z5078,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6686,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2272 108),(R Z7246 u74 74),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3276⟩,⟨⟨(R Z719 u74 74),Z5376,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1504,Z6872,Z1504,Z1504⟩,⟨(R u52 Z2553 52),(R (R Z7415 u21 21) u85 85),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3495⟩,⟨⟨(R Z852 u21 21),Z5777,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1625,Z6972,Z1625,Z1625⟩,⟨(R u56 Z2862 56),(R (R Z7568 u21 21) u85 85),(R u56 Z2862 56),(R u56 Z2862 56)⟩,Z3866⟩⟩,⟨⟨⟨Z191,(R (R Z4842 u8 8) u72 72),Z191,Z191⟩,⟨Z1136,Z6282,Z1136,Z1136⟩,⟨(R u57 Z2067 57),Z7158,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3182,Z7842,Z3182,Z3182⟩⟩,⟨⟨Z608,Z5116,Z608,Z608⟩,⟨(R u91 Z1379 91),(R (R (R Z6751 u21 21) u74 74) u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2355 u38 38),(R Z7285 u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3309⟩,⟨⟨Z752,Z5431,Z752,Z752⟩,⟨Z1520,(R Z6901 u74 74),Z1520,Z1520⟩,⟨(R Z2642 u116 116),Z7447,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3603⟩,⟨⟨Z914,Z5958,Z914,Z914⟩,⟨Z1649,Z7013,Z1649,Z1649⟩,⟨(R u56 Z2879 56),(R (R Z7595 u21 21) u85 85),(R u56 Z2879 56),(R u56 Z2879 56)⟩,(R (R Z4741 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4751 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z924,(R (R Z5980 u21 21) u85 85),Z924,Z924⟩,⟨Z1654,Z7025,Z1654,Z1654⟩,⟨(R u121 Z2930 121),(R (R Z7610 u21 21) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4852 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1144 u85 85),Z6340,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2117,Z7171,Z2117,Z2117⟩,Z3188⟩,⟨⟨Z618,Z5135,Z618,Z618⟩,⟨(R u91 Z1384 91),(R Z6759 u74 74),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2392,(R (R Z7294 u21 21) u85 85),Z2392,Z2392⟩,(R Z3316 u120 120)⟩,⟨⟨Z758,Z5451,Z758,Z758⟩,⟨Z1530,(R Z6907 u74 74),Z1530,Z1530⟩,⟨(R u56 (R u52 Z2652 52) 56),Z7465,(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4768 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z967 91),(R (R Z6052 u21 21) u85 85),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u99 Z1811 99),(R Z7047 u74 74),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u57 Z2947 57),Z7651,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R (R Z4875 u8 8) u72 72),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R Z1198 u85 85),(R (R Z6441 u21 21) u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 (R u99 Z2201 99) 108),(R Z7194 u74 74),(R u108 (R u99 Z2201 99) 108),(R u108 (R u99 Z2201 99) 108)⟩,Z3211⟩,⟨⟨Z674,Z5177,Z674,Z674⟩,⟨(R u91 Z1421 91),Z6798,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2443,Z7343,Z2443,Z2443⟩,Z3382⟩,⟨⟨Z777,Z5619,Z777,Z777⟩,⟨Z1548,Z6932,Z1548,Z1548⟩,⟨(R u37 Z2703 37),(R (R Z7496 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3692⟩⟩,⟨⟨⟨Z88,(R (R Z4793 u8 8) u72 72),Z88,Z88⟩,⟨Z1016,Z6160,Z1016,Z1016⟩,⟨(R u108 Z1855 108),Z7077,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z2982 121),Z7745,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z480,(R (R Z4902 u8 8) u72 72),Z480,Z480⟩,⟨(R Z1248 u72 72),Z6622,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2261 108),(R (R (R Z7224 u21 21) u74 74) u85 85),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3265⟩,⟨⟨Z690,Z5315,Z690,Z690⟩,⟨Z1477,Z6836,Z1477,Z1477⟩,⟨Z2477,Z7397,Z2477,Z2477⟩,Z3449⟩,⟨⟨Z813,Z5735,Z813,Z813⟩,⟨(R u91 Z1585 91),Z6957,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2806,Z7541,Z2806,Z2806⟩,Z3763⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4812 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1109,(R Z6224 u74 74),Z1109,Z1109⟩,⟨(R u102 (R u101 Z1941 101) 102),Z7108,(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,⟨(R u121 Z3132 121),Z7809,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z558 91),Z5087,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1329,Z6719,Z1329,Z1329⟩,⟨(R u37 Z2290 37),(R Z7256 u74 74),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u56 Z3281 56)⟩,⟨⟨Z724,Z5385,Z724,Z724⟩,⟨Z1509,Z6881,Z1509,Z1509⟩,⟨Z2577,(R (R Z7422 u21 21) u85 85),Z2577,Z2577⟩,Z3564⟩,⟨⟨Z887,Z5796,Z887,Z887⟩,⟨Z1635,Z6982,Z1635,Z1635⟩,⟨(R u56 Z2867 56),(R (R Z7576 u21 21) u85 85),(R u56 Z2867 56),(R u56 Z2867 56)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4755 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z928,Z6006,Z928,Z928⟩,⟨Z1658,Z7030,Z1658,Z1658⟩,⟨(R u121 Z2934 121),(R (R Z7622 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4858 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1158,(R (R Z6402 u21 21) u85 85),Z1158,Z1158⟩,⟨(R Z2138 u44 44),(R Z7177 u74 74),(R Z2138 u44 44),(R Z2138 u44 44)⟩,Z3196⟩,⟨⟨Z645,Z5148,Z645,Z645⟩,⟨(R u91 Z1389 91),Z6771,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2406,Z7304,Z2406,Z2406⟩,Z3339⟩,⟨⟨Z763,Z5471,Z763,Z763⟩,⟨Z1535,(R Z6915 u74 74),Z1535,Z1535⟩,⟨(R u52 Z2656 52),Z7476,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4777 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z977 91),Z6080,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R Z7055 u21 21) u85 85),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u57 Z2951 57),Z7665,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4881 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1202,Z6524,Z1202,Z1202⟩,⟨(R u99 Z2211 99),(R Z7201 u74 74),(R u99 Z2211 99),(R u99 Z2211 99)⟩,Z3239⟩,⟨⟨Z678,Z5185,Z678,Z678⟩,⟨(R u91 Z1425 91),(R (R Z6808 u21 21) u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2450,Z7357,Z2450,Z2450⟩,Z3390⟩,⟨⟨Z784,Z5661,Z784,Z784⟩,⟨Z1552,Z6936,Z1552,Z1552⟩,⟨(R u56 Z2755 56),Z7502,(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4798 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1027,(R Z6170 u74 74),Z1027,Z1027⟩,⟨(R u37 Z1881 37),Z7085,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7756,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z512,Z5065,Z512,Z512⟩,⟨(R (R Z1252 u72 72) u120 120),Z6656,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u108 Z2265 108),(R Z7232 u74 74),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u56 Z3269 56)⟩,⟨⟨Z701,Z5331,Z701,Z701⟩,⟨(R Z1495 u85 85),Z6846,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2481,Z7403,Z2481,Z2481⟩,Z3469⟩,⟨⟨Z822,Z5751,Z822,Z822⟩,⟨(R u91 Z1592 91),(R (R Z6961 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2850,Z7554,Z2850,Z2850⟩,Z3835⟩⟩,⟨⟨⟨Z181,(R (R Z4828 u8 8) u72 72),Z181,Z181⟩,⟨Z1114,(R (R Z6242 u21 21) u85 85),Z1114,Z1114⟩,⟨(R u37 Z1972 37),Z7129,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z3158,Z7816,Z3158,Z3158⟩⟩,⟨⟨Z576,Z5092,Z576,Z576⟩,⟨(R Z1354 u74 74),Z6730,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2342,(R Z7270 u74 74),Z2342,Z2342⟩,Z3291⟩,⟨⟨Z732,Z5400,Z732,Z732⟩,⟨Z1513,(R (R Z6888 u21 21) u85 85),Z1513,Z1513⟩,⟨(R Z2588 u116 116),Z7429,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3575⟩,⟨⟨Z906,Z5816,Z906,Z906⟩,⟨Z1642,Z6995,Z1642,Z1642⟩,⟨(R u56 (R u52 Z2871 52) 56),(R (R Z7585 u21 21) u85 85),(R u56 (R u52 Z2871 52) 56),(R u56 (R u52 Z2871 52) 56)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4759 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z932,Z6026,Z932,Z932⟩,⟨(R Z1733 u38 38),(R Z7037 u74 74),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u121 Z2939 121),(R (R Z7630 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z300,(R (R Z4863 u8 8) u72 72),Z300,Z300⟩,⟨Z1182,(R (R Z6418 u21 21) u85 85),Z1182,Z1182⟩,⟨(R u108 Z2157 108),(R Z7185 u74 74),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3200⟩,⟨⟨(R Z665 u69 69),Z5155,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1395 27),Z6778,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2430 u103 103) u109 109),(R (R Z7321 u21 21) u85 85),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3353⟩,⟨⟨Z768,Z5556,Z768,Z768⟩,⟨Z1539,Z6920,Z1539,Z1539⟩,⟨(R u56 (R u52 Z2660 52) 56),Z7481,(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4783 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z989,Z6094,Z989,Z989⟩,⟨Z1831,Z7062,Z1831,Z1831⟩,⟨(R u121 Z2973 121),Z7679,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4887 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u56 Z1210 56),Z6558,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u108 Z2253 108),(R Z7209 u74 74),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3252⟩,⟨⟨Z682,Z5198,Z682,Z682⟩,⟨(R u91 Z1429 91),(R (R Z6815 u21 21) u85 85),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2466 108),Z7372,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3417⟩,⟨⟨(R Z798 u8 8),Z5691,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1560 27),Z6943,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u56 Z2764 56),Z7510,(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3742⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z4802 u8 8) u72 72),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R Z1038 u116 116),(R (R (R Z6182 u21 21) u74 74) u85 85),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u102 (R u101 Z1933 101) 102),Z7092,(R u102 (R u101 Z1933 101) 102),(R u102 (R u101 Z1933 101) 102)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7761,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z541 91),Z5073,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6672,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2269 108),(R Z7238 u74 74),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u56 Z3273 56)⟩,⟨⟨Z711,Z5360,Z711,Z711⟩,⟨Z1501,Z6862,Z1501,Z1501⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z7411 u21 21) u85 85),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3477⟩,⟨⟨(R Z827 u72 72),Z5772,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1606,(R (R Z6968 u21 21) u85 85),Z1606,Z1606⟩,⟨(R (R Z2858 u103 103) u117 117),Z7564,(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩,Z3860⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4837 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1133,Z6263,Z1133,Z1133⟩,⟨(R (R Z2033 u8 8) u38 38),Z7136,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z3178,Z7836,Z3178,Z3178⟩⟩,⟨⟨Z596,Z5112,Z596,Z596⟩,⟨(R u27 Z1363 27),Z6745,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2351 u38 38),(R Z7281 u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3297⟩,⟨⟨Z744,Z5415,Z744,Z744⟩,⟨Z1517,Z6896,Z1517,Z1517⟩,⟨(R Z2593 u116 116),Z7439,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3591⟩,⟨⟨Z910,Z5866,Z910,Z910⟩,⟨Z1646,Z7000,Z1646,Z1646⟩,⟨(R u56 (R u52 Z2876 52) 56),(R (R Z7591 u21 21) u85 85),(R u56 (R u52 Z2876 52) 56),(R u56 (R u52 Z2876 52) 56)⟩,(R (R Z4733 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4763 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z936,Z6038,Z936,Z936⟩,⟨(R u102 Z1755 102),(R Z7041 u74 74),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u121 Z2943 121),Z7646,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z4869 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1194,(R (R Z6426 u21 21) u85 85),Z1194,Z1194⟩,⟨(R (R Z2194 u35 35) u44 44),(R (R (R Z7189 u21 21) u74 74) u85 85),(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,Z3207⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5165,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u27 Z1401 27),Z6787,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2435,(R (R Z7331 u21 21) u85 85),Z2435,Z2435⟩,Z3375⟩,⟨⟨Z773,Z5596,Z773,Z773⟩,⟨Z1543,Z6926,Z1543,Z1543⟩,⟨(R u56 (R u52 Z2664 52) 56),(R (R Z7489 u21 21) u85 85),(R u56 (R u52 Z2664 52) 56),(R u56 (R u52 Z2664 52) 56)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4788 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1003,Z6126,Z1003,Z1003⟩,⟨(R u99 Z1848 99),Z7070,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u121 Z2978 121),Z7696,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z466,(R (R Z4892 u8 8) u72 72),Z466,Z466⟩,⟨(R u56 Z1219 56),Z6568,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u108 Z2257 108),(R (R (R Z7217 u21 21) u74 74) u85 85),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3260⟩,⟨⟨Z686,Z5282,Z686,Z686⟩,⟨(R Z1469 u21 21),Z6821,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2471,Z7385,Z2471,Z2471⟩,Z3441⟩,⟨⟨Z804,Z5714,Z804,Z804⟩,⟨(R u27 Z1570 27),Z6951,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2797,Z7526,Z2797,Z2797⟩,Z3750⟩⟩,⟨⟨⟨Z161,(R (R Z4806 u8 8) u72 72),Z161,Z161⟩,⟨Z1095,(R Z6214 u74 74),Z1095,Z1095⟩,⟨(R u102 (R u101 Z1937 101) 102),(R (R Z7101 u21 21) u85 85),(R u102 (R u101 Z1937 101) 102),(R u102 (R u101 Z1937 101) 102)⟩,⟨(R Z3100 u116 116),Z7803,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u91 Z550 91),Z5082,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6688,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2274 108),(R Z7249 u74 74),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3277⟩,⟨⟨(R Z720 u74 74),Z5377,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1505,Z6873,Z1505,Z1505⟩,⟨(R u52 Z2554 52),(R (R Z7417 u21 21) u85 85),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3512⟩,⟨⟨(R u65 Z859 65),Z5780,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1626,Z6974,Z1626,Z1626⟩,⟨(R u56 Z2863 56),(R (R Z7570 u21 21) u85 85),(R u56 Z2863 56),(R u56 Z2863 56)⟩,Z3868⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4843 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1138,Z6284,Z1138,Z1138⟩,⟨(R u121 Z2093 121),Z7160,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3183,Z7846,Z3183,Z3183⟩⟩,⟨⟨(R u108 Z609 108),Z5125,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1380 91),(R Z6752 u74 74),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2378 u109 109),(R Z7286 u74 74),(R Z2378 u109 109),(R Z2378 u109 109)⟩,(R Z3311 u120 120)⟩,⟨⟨Z753,Z5432,Z753,Z753⟩,⟨Z1524,(R Z6902 u74 74),Z1524,Z1524⟩,⟨(R u56 (R u52 Z2648 52) 56),Z7448,(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩,Z3604⟩,⟨⟨Z918,(R Z5962 u74 74),Z918,Z918⟩,⟨Z1650,Z7014,Z1650,Z1650⟩,⟨(R u57 Z2915 57),(R (R Z7596 u21 21) u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩,(R (R Z4745 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4752 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z925,Z5986,Z925,Z925⟩,⟨Z1655,Z7026,Z1655,Z1655⟩,⟨(R u121 Z2931 121),(R (R Z7611 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z247,(R (R Z4853 u8 8) u72 72),Z247,Z247⟩,⟨(R Z1145 u85 85),(R (R Z6350 u21 21) u85 85),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2122,Z7172,Z2122,Z2122⟩,Z3193⟩,⟨⟨Z621,Z5136,Z621,Z621⟩,⟨(R u91 Z1385 91),(R Z6761 u74 74),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2401,Z7296,Z2401,Z2401⟩,Z3317⟩,⟨⟨Z759,Z5452,Z759,Z759⟩,⟨Z1532,(R Z6909 u74 74),Z1532,Z1532⟩,⟨(R u56 (R u52 Z2653 52) 56),Z7466,(R u56 (R u52 Z2653 52) 56),(R u56 (R u52 Z2653 52) 56)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4769 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z970 91),Z6070,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),(R Z7048 u74 74),(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨(R u57 Z2948 57),Z7661,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R (R Z4876 u8 8) u72 72),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1199,(R (R Z6442 u21 21) u85 85),Z1199,Z1199⟩,⟨(R u108 Z2203 108),(R Z7196 u74 74),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3219⟩,⟨⟨Z675,Z5180,Z675,Z675⟩,⟨(R u91 Z1422 91),Z6800,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2444,Z7347,Z2444,Z2444⟩,Z3384⟩,⟨⟨Z778,Z5636,Z778,Z778⟩,⟨Z1549,(R (R Z6933 u21 21) u85 85),Z1549,Z1549⟩,⟨(R u37 Z2712 37),(R (R Z7498 u21 21) u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4794 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1018,Z6162,Z1018,Z1018⟩,⟨(R u108 Z1859 108),Z7079,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2998,Z7746,Z2998,Z2998⟩⟩,⟨⟨Z481,(R (R Z4903 u8 8) u72 72),Z481,Z481⟩,⟨(R Z1249 u120 120),Z6626,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2262 108),(R (R (R Z7225 u21 21) u74 74) u85 85),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u56 Z3266 56)⟩,⟨⟨Z691,Z5318,Z691,Z691⟩,⟨Z1483,Z6840,Z1483,Z1483⟩,⟨(R u108 Z2478 108),(R (R Z7398 u21 21) u85 85),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3462⟩,⟨⟨Z815,Z5736,Z815,Z815⟩,⟨(R u91 Z1586 91),Z6958,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u56 Z2811 56),Z7543,(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3823⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4815 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1111,(R Z6226 u74 74),Z1111,Z1111⟩,⟨(R u37 Z1960 37),Z7115,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z3138 121),Z7810,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z560,Z5089,Z560,Z560⟩,⟨Z1331,Z6720,Z1331,Z1331⟩,⟨(R u37 Z2291 37),(R Z7266 u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u56 Z3282 56)⟩,⟨⟨Z726,Z5387,Z726,Z726⟩,⟨Z1510,Z6882,Z1510,Z1510⟩,⟨Z2585,Z7424,Z2585,Z2585⟩,Z3570⟩,⟨⟨Z901,Z5808,Z901,Z901⟩,⟨Z1636,Z6986,Z1636,Z1636⟩,⟨(R u56 Z2868 56),(R (R Z7577 u21 21) u85 85),(R u56 Z2868 56),(R u56 Z2868 56)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4756 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z929,Z6010,Z929,Z929⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7034,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2935 121),(R (R Z7624 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4860 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1170 u21 21),(R (R Z6404 u21 21) u85 85),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z2140 u44 44),(R Z7178 u74 74),(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3197⟩,⟨⟨Z647,Z5151,Z647,Z647⟩,⟨(R u91 Z1390 91),Z6773,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2418,(R (R Z7307 u21 21) u85 85),Z2418,Z2418⟩,Z3341⟩,⟨⟨Z764,Z5478,Z764,Z764⟩,⟨Z1536,(R Z6916 u74 74),Z1536,Z1536⟩,⟨(R u52 Z2657 52),Z7477,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4778 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z979 91),Z6082,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z7056,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨(R u57 Z2952 57),Z7673,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4882 u8 8) u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u56 Z1205 56),Z6538,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u99 Z2214 99),(R (R (R Z7202 u21 21) u74 74) u85 85),(R u99 Z2214 99),(R u99 Z2214 99)⟩,Z3245⟩,⟨⟨Z679,Z5190,Z679,Z679⟩,⟨(R u91 Z1426 91),(R (R Z6810 u21 21) u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2451,Z7359,Z2451,Z2451⟩,Z3403⟩,⟨⟨Z789,Z5674,Z789,Z789⟩,⟨(R u27 Z1554 27),Z6938,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2758,Z7504,Z2758,Z2758⟩,Z3719⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z4799 u8 8) u72 72),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1029,(R Z6172 u74 74),Z1029,Z1029⟩,⟨(R u37 Z1885 37),Z7087,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7757,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u27 Z518 27),Z5066,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1253 u72 72) u120 120),Z6662,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u108 Z2266 108),(R Z7233 u74 74),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3270⟩,⟨⟨Z705,Z5338,Z705,Z705⟩,⟨(R Z1498 u85 85),Z6847,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2485,Z7405,Z2485,Z2485⟩,Z3470⟩,⟨⟨(R Z824 u72 72),Z5752,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1596 91),(R (R Z6963 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R (R Z2853 u103 103) u117 117) u120 120),Z7555,(R (R (R Z2853 u103 103) u117 117) u120 120),(R (R (R Z2853 u103 103) u117 117) u120 120)⟩,Z3854⟩⟩,⟨⟨⟨Z182,(R (R Z4831 u8 8) u72 72),Z182,Z182⟩,⟨Z1115,Z6254,Z1115,Z1115⟩,⟨(R u37 Z1973 37),Z7131,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z3172,Z7817,Z3172,Z3172⟩⟩,⟨⟨Z579,Z5095,Z579,Z579⟩,⟨Z1355,(R (R Z6735 u21 21) u85 85),Z1355,Z1355⟩,⟨Z2345,(R Z7271 u74 74),Z2345,Z2345⟩,Z3293⟩,⟨⟨Z733,Z5403,Z733,Z733⟩,⟨Z1514,Z6890,Z1514,Z1514⟩,⟨(R Z2590 u116 116),Z7431,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3578⟩,⟨⟨Z907,Z5841,Z907,Z907⟩,⟨Z1643,Z6996,Z1643,Z1643⟩,⟨(R u56 (R u52 Z2872 52) 56),(R (R Z7586 u21 21) u85 85),(R u56 (R u52 Z2872 52) 56),(R u56 (R u52 Z2872 52) 56)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4760 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z933,Z6028,Z933,Z933⟩,⟨(R Z1734 u38 38),(R Z7038 u74 74),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2940 121),(R (R Z7631 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4865 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1183,(R (R Z6419 u21 21) u85 85),Z1183,Z1183⟩,⟨(R Z2168 u74 74),(R Z7186 u74 74),(R Z2168 u74 74),(R Z2168 u74 74)⟩,Z3202⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5159,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u27 Z1397 27),(R (R Z6780 u21 21) u85 85),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2432 u103 103) u109 109),(R (R Z7324 u21 21) u85 85),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3359⟩,⟨⟨Z770,Z5584,Z770,Z770⟩,⟨Z1540,Z6921,Z1540,Z1540⟩,⟨(R u52 Z2661 52),Z7482,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4784 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z992,Z6100,Z992,Z992⟩,⟨(R u52 Z1834 52),Z7065,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u121 Z2974 121),Z7680,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4888 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1212,Z6562,Z1212,Z1212⟩,⟨(R u108 Z2254 108),(R Z7212 u74 74),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3257⟩,⟨⟨Z683,Z5199,Z683,Z683⟩,⟨(R u91 Z1430 91),(R (R Z6816 u21 21) u85 85),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2467 108),Z7374,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3420⟩,⟨⟨(R Z799 u8 8),Z5705,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1564 27),Z6944,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u56 Z2768 56),Z7519,(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z3743⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z4803 u8 8) u72 72),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R Z1039 u116 116),(R Z6194 u74 74),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u102 (R u101 Z1934 101) 102),(R (R Z7095 u21 21) u85 85),(R u102 (R u101 Z1934 101) 102),(R u102 (R u101 Z1934 101) 102)⟩,⟨(R Z3075 u44 44),Z7762,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u91 Z544 91),Z5074,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6678,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2270 108),(R Z7242 u74 74),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3274⟩,⟨⟨Z713,Z5361,Z713,Z713⟩,⟨Z1502,Z6869,Z1502,Z1502⟩,⟨Z2541,(R (R Z7412 u21 21) u85 85),Z2541,Z2541⟩,Z3488⟩,⟨⟨(R Z828 u72 72),Z5774,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1621,(R (R Z6969 u21 21) u85 85),Z1621,Z1621⟩,⟨(R u56 (R u52 Z2860 52) 56),Z7565,(R u56 (R u52 Z2860 52) 56),(R u56 (R u52 Z2860 52) 56)⟩,Z3861⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4838 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1134,Z6270,Z1134,Z1134⟩,⟨(R u102 Z2048 102),Z7149,(R u102 Z2048 102),(R u102 Z2048 102)⟩,⟨Z3180,Z7840,Z3180,Z3180⟩⟩,⟨⟨(R u108 Z598 108),Z5113,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1377 27),(R Z6749 u74 74),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2353 u38 38),(R Z7282 u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3300⟩,⟨⟨Z747,Z5416,Z747,Z747⟩,⟨Z1518,Z6898,Z1518,Z1518⟩,⟨(R u99 Z2632 99),Z7441,(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3593⟩,⟨⟨Z911,Z5872,Z911,Z911⟩,⟨Z1647,Z7010,Z1647,Z1647⟩,⟨(R u56 (R u52 Z2877 52) 56),(R (R Z7592 u21 21) u85 85),(R u56 (R u52 Z2877 52) 56),(R u56 (R u52 Z2877 52) 56)⟩,(R (R Z4736 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4765 u8 8) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u27 Z941 27),Z6040,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1762 u97 97),(R Z7042 u74 74),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u121 Z2944 121),Z7647,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z326,(R (R Z4870 u8 8) u72 72),Z326,Z326⟩,⟨(R Z1195 u85 85),(R (R Z6430 u21 21) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2195 u35 35) u44 44),(R Z7190 u74 74),(R (R Z2195 u35 35) u44 44),(R (R Z2195 u35 35) u44 44)⟩,Z3208⟩,⟨⟨Z671,Z5171,Z671,Z671⟩,⟨(R u27 Z1402 27),Z6790,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2437,Z7335,Z2437,Z2437⟩,Z3376⟩,⟨⟨Z774,Z5601,Z774,Z774⟩,⟨Z1545,Z6929,Z1545,Z1545⟩,⟨(R u56 (R u52 Z2665 52) 56),(R (R Z7490 u21 21) u85 85),(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4789 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u52 Z1005 52),Z6130,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u108 (R u99 Z1849 99) 108),Z7071,(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,⟨(R u121 Z2979 121),Z7720,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z471,(R (R Z4895 u8 8) u72 72),Z471,Z471⟩,⟨(R Z1222 u8 8),Z6606,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2258 108),(R (R (R Z7219 u21 21) u74 74) u85 85),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3262⟩,⟨⟨Z687,Z5283,Z687,Z687⟩,⟨Z1470,Z6823,Z1470,Z1470⟩,⟨(R u108 Z2472 108),Z7387,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3443⟩,⟨⟨Z806,Z5723,Z806,Z806⟩,⟨(R u27 Z1571 27),Z6953,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u102 Z2798 102),Z7529,(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3752⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4807 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1106,(R Z6221 u74 74),Z1106,Z1106⟩,⟨(R u102 (R u101 Z1938 101) 102),(R (R Z7104 u21 21) u85 85),(R u102 (R u101 Z1938 101) 102),(R u102 (R u101 Z1938 101) 102)⟩,⟨(R u57 Z3106 57),Z7805,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u91 Z554 91),Z5083,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6703,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2275 108),(R Z7251 u74 74),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u56 Z3278 56)⟩,⟨⟨Z721,Z5379,Z721,Z721⟩,⟨Z1506,Z6875,Z1506,Z1506⟩,⟨(R u52 Z2557 52),(R (R Z7418 u21 21) u85 85),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3527⟩,⟨⟨(R u65 Z866 65),Z5786,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1629,Z6976,Z1629,Z1629⟩,⟨(R u56 (R u52 Z2864 52) 56),(R (R Z7572 u21 21) u85 85),(R u56 (R u52 Z2864 52) 56),(R u56 (R u52 Z2864 52) 56)⟩,Z3873⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4846 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1139,(R (R Z6298 u21 21) u85 85),Z1139,Z1139⟩,⟨(R u121 Z2100 121),Z7164,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z3184,Z7847,Z3184,Z3184⟩⟩,⟨⟨(R u108 Z610 108),Z5127,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1381 91),(R Z6754 u74 74),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2382,(R Z7290 u74 74),Z2382,Z2382⟩,(R Z3312 u120 120)⟩,⟨⟨Z754,Z5437,Z754,Z754⟩,⟨Z1526,(R (R (R Z6904 u21 21) u74 74) u85 85),Z1526,Z1526⟩,⟨(R u52 Z2649 52),Z7450,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3613⟩,⟨⟨Z920,Z5966,Z920,Z920⟩,⟨Z1651,Z7015,Z1651,Z1651⟩,⟨(R u57 Z2917 57),(R (R Z7606 u21 21) u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R Z4748 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4753 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z926,Z5990,Z926,Z926⟩,⟨Z1656,Z7028,Z1656,Z1656⟩,⟨(R u121 Z2932 121),(R (R Z7620 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4856 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1146 u85 85),Z6370,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2134,(R Z7173 u74 74),Z2134,Z2134⟩,Z3194⟩,⟨⟨Z640,Z5138,Z640,Z640⟩,⟨(R u91 Z1387 91),(R Z6763 u74 74),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2404,Z7299,Z2404,Z2404⟩,Z3319⟩,⟨⟨Z760,Z5453,Z760,Z760⟩,⟨Z1533,(R Z6911 u74 74),Z1533,Z1533⟩,⟨(R u56 (R u52 Z2654 52) 56),Z7467,(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4774 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z971 91),Z6072,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),(R Z7050 u74 74),(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨(R u57 Z2949 57),Z7662,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z4877 u8 8) u72 72),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R Z1200 u85 85),(R (R Z6444 u21 21) u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 (R u99 Z2205 99) 108),(R Z7199 u74 74),(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,Z3233⟩,⟨⟨Z676,Z5181,Z676,Z676⟩,⟨(R u91 Z1423 91),Z6803,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2445,Z7354,Z2445,Z2445⟩,Z3385⟩,⟨⟨Z781,Z5641,Z781,Z781⟩,⟨Z1550,Z6934,Z1550,Z1550⟩,⟨(R u37 Z2714 37),(R (R Z7499 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4796 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1021,Z6166,Z1021,Z1021⟩,⟨(R u108 Z1862 108),Z7080,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7747,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z484,Z5048,Z484,Z484⟩,⟨(R (R Z1250 u72 72) u120 120),Z6628,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u108 Z2263 108),(R (R (R Z7226 u21 21) u74 74) u85 85),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3267⟩,⟨⟨Z699,Z5325,Z699,Z699⟩,⟨Z1489,Z6842,Z1489,Z1489⟩,⟨(R u108 Z2479 108),Z7400,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3463⟩,⟨⟨Z816,Z5737,Z816,Z816⟩,⟨(R u91 Z1590 91),(R (R Z6959 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u56 Z2815 56),Z7545,(R u56 Z2815 56),(R u56 Z2815 56)⟩,Z3830⟩⟩,⟨⟨⟨Z175,(R (R Z4826 u8 8) u72 72),Z175,Z175⟩,⟨Z1112,(R Z6232 u74 74),Z1112,Z1112⟩,⟨(R u37 Z1961 37),Z7118,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z3144 121),Z7811,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z565,Z5090,Z565,Z565⟩,⟨Z1344,Z6723,Z1344,Z1344⟩,⟨Z2329,(R Z7267 u74 74),Z2329,Z2329⟩,Z3283⟩,⟨⟨Z728,Z5388,Z728,Z728⟩,⟨Z1511,Z6883,Z1511,Z1511⟩,⟨Z2586,Z7426,Z2586,Z2586⟩,Z3572⟩,⟨⟨Z904,Z5814,Z904,Z904⟩,⟨Z1640,Z6990,Z1640,Z1640⟩,⟨(R u56 Z2869 56),(R (R Z7580 u21 21) u85 85),(R u56 Z2869 56),(R u56 Z2869 56)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4757 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z930,Z6018,Z930,Z930⟩,⟨Z1712,Z7035,Z1712,Z1712⟩,⟨(R u121 Z2936 121),(R (R Z7625 u21 21) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z290,(R (R Z4861 u8 8) u72 72),Z290,Z290⟩,⟨Z1180,(R (R Z6406 u21 21) u85 85),Z1180,Z1180⟩,⟨(R u108 Z2144 108),(R Z7180 u74 74),(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3198⟩,⟨⟨Z650,Z5152,Z650,Z650⟩,⟨(R u91 Z1391 91),Z6776,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2427,Z7312,Z2427,Z2427⟩,Z3351⟩,⟨⟨Z765,Z5506,Z765,Z765⟩,⟨Z1537,Z6917,Z1537,Z1537⟩,⟨(R u56 (R u52 Z2658 52) 56),Z7478,(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4781 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z980 91),Z6090,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1818,Z7057,Z1818,Z1818⟩,⟨(R u57 Z2953 57),Z7675,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z429,(R (R Z4883 u8 8) u72 72),Z429,Z429⟩,⟨Z1206,Z6546,Z1206,Z1206⟩,⟨(R u108 Z2250 108),(R Z7205 u74 74),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3246⟩,⟨⟨Z680,Z5191,Z680,Z680⟩,⟨(R u91 Z1427 91),(R (R Z6812 u21 21) u85 85),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2455,Z7360,Z2455,Z2455⟩,Z3412⟩,⟨⟨Z790,Z5677,Z790,Z790⟩,⟨(R u27 Z1558 27),Z6940,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2760,Z7506,Z2760,Z2760⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4800 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1032,(R Z6176 u74 74),Z1032,Z1032⟩,⟨(R (R u37 Z1888 37) u38 38),Z7089,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7758,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u27 Z522 27),Z5067,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6664,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2267 108),(R Z7235 u74 74),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3271⟩,⟨⟨Z706,Z5353,Z706,Z706⟩,⟨(R Z1499 u85 85),Z6857,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2516 121),Z7406,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3472⟩,⟨⟨(R Z825 u72 72),Z5755,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1597 91),(R (R Z6965 u21 21) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R (R Z2855 u103 103) u117 117) u120 120),Z7558,(R (R (R Z2855 u103 103) u117 117) u120 120),(R (R (R Z2855 u103 103) u117 117) u120 120)⟩,Z3858⟩⟩,⟨⟨⟨Z183,(R (R Z4832 u8 8) u72 72),Z183,Z183⟩,⟨(R Z1117 u21 21),Z6261,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u37 Z1974 37),Z7132,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z3173,Z7834,Z3173,Z3173⟩⟩,⟨⟨(R Z588 u44 44),Z5099,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1356 u74 74),Z6736,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2348,(R Z7278 u74 74),Z2348,Z2348⟩,Z3294⟩,⟨⟨Z739,Z5405,Z739,Z739⟩,⟨Z1515,Z6891,Z1515,Z1515⟩,⟨(R Z2591 u116 116),Z7432,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3579⟩,⟨⟨Z908,Z5851,Z908,Z908⟩,⟨Z1644,Z6998,Z1644,Z1644⟩,⟨(R u56 Z2874 56),(R (R Z7587 u21 21) u85 85),(R u56 Z2874 56),(R u56 Z2874 56)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4761 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z934,(R Z6034 u74 74),Z934,Z934⟩,⟨(R Z1735 u38 38),(R Z7039 u74 74),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2941 121),(R (R Z7632 u21 21) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4866 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1184,(R (R Z6420 u21 21) u85 85),Z1184,Z1184⟩,⟨Z2170,(R Z7187 u74 74),Z2170,Z2170⟩,Z3203⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5162,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u27 Z1398 27),Z6781,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2433 u103 103),(R (R Z7326 u21 21) u85 85),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3372⟩,⟨⟨Z771,Z5587,Z771,Z771⟩,⟨Z1541,Z6922,Z1541,Z1541⟩,⟨(R u52 Z2662 52),Z7486,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4785 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u52 Z999 52),(R Z6102 u74 74),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u52 Z1837 52),Z7068,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u121 Z2976 121),Z7691,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4889 u8 8) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u56 Z1214 56),Z6564,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u108 Z2255 108),(R Z7213 u74 74),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3258⟩,⟨⟨Z684,Z5205,Z684,Z684⟩,⟨Z1446,(R (R Z6817 u21 21) u85 85),Z1446,Z1446⟩,⟨(R u108 Z2468 108),Z7376,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3432⟩,⟨⟨(R Z801 u8 8),Z5709,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1565 27),(R (R Z6946 u21 21) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2771,Z7523,Z2771,Z2771⟩,Z3746⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z4804 u8 8) u72 72),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z1040 u116 116),(R Z6202 u74 74),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u102 (R u101 Z1935 101) 102),(R (R Z7097 u21 21) u85 85),(R u102 (R u101 Z1935 101) 102),(R u102 (R u101 Z1935 101) 102)⟩,⟨(R u108 Z3094 108),Z7767,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u91 Z546 91),Z5076,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6682,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2271 108),(R Z7245 u74 74),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u56 Z3275 56)⟩,⟨⟨(R Z718 u74 74),Z5375,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1503,Z6871,Z1503,Z1503⟩,⟨(R u52 Z2544 52),(R (R Z7413 u21 21) u85 85),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3491⟩,⟨⟨(R Z829 u72 72),Z5776,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1622,(R (R Z6970 u21 21) u85 85),Z1622,Z1622⟩,⟨(R u56 Z2861 56),(R (R Z7567 u21 21) u85 85),(R u56 Z2861 56),(R u56 Z2861 56)⟩,Z3862⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4839 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1135,Z6276,Z1135,Z1135⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),Z7151,(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,⟨Z3181,Z7841,Z3181,Z3181⟩⟩,⟨⟨(R u108 Z600 108),Z5115,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1378 91),(R Z6750 u74 74),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2354 u38 38),(R Z7284 u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3303⟩,⟨⟨Z751,Z5417,Z751,Z751⟩,⟨Z1519,Z6899,Z1519,Z1519⟩,⟨(R u99 Z2639 99),Z7445,(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3596⟩,⟨⟨Z913,Z5954,Z913,Z913⟩,⟨Z1648,Z7011,Z1648,Z1648⟩,⟨(R u56 (R u52 Z2878 52) 56),(R (R Z7594 u21 21) u85 85),(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩,(R (R Z4740 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4766 u8 8) u72 72),Z35,Z35⟩,⟨(R u27 Z947 27),Z6044,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u99 Z1799 99),(R Z7043 u74 74),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u121 Z2945 121),Z7649,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z343,(R (R Z4873 u8 8) u72 72),Z343,Z343⟩,⟨(R Z1196 u85 85),(R (R Z6438 u21 21) u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2197 108),(R Z7191 u74 74),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3209⟩,⟨⟨Z672,Z5175,Z672,Z672⟩,⟨(R u27 Z1403 27),(R (R Z6793 u21 21) u85 85),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2438,Z7337,Z2438,Z2438⟩,Z3378⟩,⟨⟨Z775,Z5606,Z775,Z775⟩,⟨Z1546,Z6930,Z1546,Z1546⟩,⟨(R u56 (R u52 Z2666 52) 56),(R (R Z7493 u21 21) u85 85),(R u56 (R u52 Z2666 52) 56),(R u56 (R u52 Z2666 52) 56)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4791 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u52 Z1008 52),Z6146,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u99 Z1851 99),Z7072,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u121 Z2980 121),Z7742,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z472,(R (R Z4896 u8 8) u72 72),Z472,Z472⟩,⟨Z1232,Z6618,Z1232,Z1232⟩,⟨(R u108 Z2259 108),(R (R (R Z7221 u21 21) u74 74) u85 85),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3263⟩,⟨⟨Z688,Z5305,Z688,Z688⟩,⟨(R Z1472 u21 21),Z6829,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R u108 Z2473 108),Z7391,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3445⟩,⟨⟨Z807,Z5724,Z807,Z807⟩,⟨(R u91 Z1580 91),Z6954,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u102 Z2799 102),Z7530,(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3756⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4810 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1107,(R Z6222 u74 74),Z1107,Z1107⟩,⟨(R u102 (R u101 Z1939 101) 102),(R (R Z7105 u21 21) u85 85),(R u102 (R u101 Z1939 101) 102),(R u102 (R u101 Z1939 101) 102)⟩,⟨(R u57 Z3112 57),Z7806,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z555 91),Z5085,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1307,Z6712,Z1307,Z1307⟩,⟨(R u37 Z2278 37),(R Z7254 u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u56 Z3279 56)⟩,⟨⟨(R Z722 u74 74),Z5380,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1507,Z6876,Z1507,Z1507⟩,⟨Z2560,(R (R Z7420 u21 21) u85 85),Z2560,Z2560⟩,Z3542⟩,⟨⟨(R Z878 u85 85),Z5787,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1631,Z6977,Z1631,Z1631⟩,⟨(R u56 (R u52 Z2865 52) 56),(R (R Z7573 u21 21) u85 85),(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩,Z3874⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4847 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1141,(R (R Z6300 u21 21) u85 85),Z1141,Z1141⟩,⟨(R u121 Z2106 121),Z7166,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3186,Z7848,Z3186,Z3186⟩⟩,⟨⟨(R u108 Z611 108),Z5128,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1382 91),(R Z6756 u74 74),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2388,(R Z7291 u74 74),Z2388,Z2388⟩,(R Z3314 u120 120)⟩,⟨⟨Z755,Z5441,Z755,Z755⟩,⟨Z1527,(R Z6905 u74 74),Z1527,Z1527⟩,⟨(R u52 Z2650 52),Z7462,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3614⟩,⟨⟨Z921,Z5974,Z921,Z921⟩,⟨Z1652,Z7022,Z1652,Z1652⟩,⟨(R u57 Z2924 57),(R (R Z7607 u21 21) u85 85),(R u57 Z2924 57),(R u57 Z2924 57)⟩,(R (R Z4749 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26711 ok26711)
