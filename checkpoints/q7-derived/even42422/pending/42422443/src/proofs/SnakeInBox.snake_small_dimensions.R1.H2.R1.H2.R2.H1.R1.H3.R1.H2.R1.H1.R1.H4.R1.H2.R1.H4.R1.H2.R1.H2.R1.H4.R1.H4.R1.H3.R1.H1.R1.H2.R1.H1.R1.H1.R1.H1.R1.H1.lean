import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s37420 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023841393) (lf 7969786163542802956324) (lf 57349)) (node (lf 55528894308389) (lf 878294296783290396) (lf 55528894308389) (lf 55528894308389)) (node (lf 1153027620231053472) (lf 139648446742556) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1859683) (lf 1116998268758130752) (lf 1859683) (lf 1859683))) (node (node (lf 110512261243017) (lf 3227925) (lf 1622086) (lf 110512261243017)) (node (lf 128104447385737) (lf 878297596391964716) (lf 128104447385737) (lf 128104447385737)) (node (lf 15034097864) (lf 136352864600136) (lf 15034097864) (lf 15034097864)) (node (lf 108807456308923179341512744) (lf 8117360100739585015816) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5838675991) (lf 3539285) (lf 9445705857616602398800) (lf 5838675991)) (node (lf 96218744414351) (lf 954868683447631936) (lf 96218744414351) (lf 96218744414351)) (node (lf 66526426767385) (lf 6346436651858344083484) (lf 66526426767385) (lf 66526426767385)) (node (lf 70926084202601) (lf 114358605185036) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 120957017759884) (lf 13087522846) (lf 120957017759884) (lf 120957017759884)) (node (lf 8120639541) (lf 1117015862219309152) (lf 8120639541) (lf 8120639541)) (node (lf 123710025195735) (lf 1144000075715706908) (lf 123710025195735) (lf 123710025195735)) (node (lf 136905641238745) (lf 8560081965106489327636) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1335435) (lf 70926621089857) (lf 140748495257636) (lf 1335435)) (node (lf 125905424130181) (lf 1026927927893983260) (lf 125905424130181) (lf 125905424130181)) (node (lf 1035945575462789314) (lf 109962437656616) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 130307766132963) (lf 9372081013107238862932) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 94567463469188) (lf 3326241) (lf 129757942218856) (lf 94567463469188)) (node (lf 129204361732267) (lf 954858787842981934) (lf 129204361732267) (lf 129204361732267)) (node (lf 12544200349672429731860) (lf 15301738596) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16040960235) (lf 7969885227341442498568) (lf 16040960235) (lf 16040960235))) (node (node (lf 31338296188937) (lf 3490145) (lf 9445777922907221852254) (lf 31338296188937)) (node (lf 35737416622121) (lf 1144019867797536832) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709622493337) (lf 8486276978811053899804) (lf 123709622493337) (lf 123709622493337)) (node (lf 111225898279995991999184976) (lf 8560280119092047478796) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 122608365592719) (lf 14228676692) (lf 122608365592719) (lf 122608365592719)) (node (lf 16711622809) (lf 126456924340326) (lf 16711622809) (lf 16711622809)) (node (lf 53332690051161) (lf 7822284270745919422504) (lf 53332690051161) (lf 53332690051161)) (node (lf 16980599019) (lf 8191246162823429537812) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 10000375941) (lf 1157564759124213952) (lf 108863060230186) (lf 10000375941)) (node (lf 11745435815) (lf 954870333990141982) (lf 11745435815) (lf 11745435815)) (node (lf 119311039013063) (lf 126455380754476) (lf 119311039013063) (lf 119311039013063)) (node (lf 128108608643271) (lf 1144050653250650224) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 188435) (lf 3211569) (lf 140751448047696) (lf 188435)) (node (lf 59926672416781) (lf 878307492533633076) (lf 59926672416781) (lf 59926672416781)) (node (lf 52232775721031) (lf 6198817661073102192664) (lf 52232775721031) (lf 52232775721031)) (node (lf 68726792429613) (lf 8117206980551277395980) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 101715631349897) (lf 3441009) (lf 101715631349897) (lf 101715631349897)) (node (lf 864788446912544936) (lf 1144024265844047944) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16846135515) (lf 9297996768450533867548) (lf 16846135515) (lf 16846135515)) (node (lf 2056403) (lf 120955809267726) (lf 2056403) (lf 2056403))) (node (node (lf 53330676293657) (lf 17047249022) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228341791) (lf 1144052853146370172) (lf 4228341791) (lf 4228341791)) (node (lf 53332287299617) (lf 1035920280788975656) (lf 53332287299617) (lf 53332287299617)) (node (lf 139105067180253) (lf 90170691190816) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13355901063) (lf 3293449) (lf 129754184122416) (lf 13355901063)) (node (lf 89464347826477860678582308) (lf 878307491728326696) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1925315) (lf 136351925076026) (lf 1925315) (lf 1925315)) (node (lf 66528037642343) (lf 8117233999950018412552) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 117108525670547) (lf 3522881) (lf 129757942218856) (lf 117108525670547)) (node (lf 1062944631225090188) (lf 1144013270727770164) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287348821) (lf 8265105198911463276568) (lf 53332287348821) (lf 53332287348821)) (node (lf 1648379043718676526) (lf 93467883945996) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 2214830093) (lf 3391869) (lf 2214830093) (lf 2214830093)) (node (lf 134152566636692) (lf 1008923973604081750) (lf 134152566636692) (lf 134152566636692)) (node (lf 139103322218653) (lf 9150548916650155622428) (lf 139103322218653) (lf 139103322218653)) (node (lf 16712114389) (lf 8707583860102396117012) (lf 16712114389) (lf 16712114389))) (node (node (lf 864779649745649816) (lf 963853892469833752) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 35738356162593) (lf 86871887822876) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345490593) (lf 1026915280557473836) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358985967) (lf 120957017227296) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 286727) (lf 70927023808609) (lf 108862657576996) (lf 286727)) (node (lf 88255274414894044026257412) (lf 878297595318222876) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 116558836432926) (lf 1728707) (lf 1728707)) (node (lf 15369789603) (lf 1008916275210747976) (lf 15369789603) (lf 15369789603))) (node (node (lf 7379454317793297612932) (lf 3490073) (lf 1818718) (lf 7379454317793297612932)) (node (lf 128105521160329) (lf 1008913530458210348) (lf 128105521160329) (lf 128105521160329)) (node (lf 1728595) (lf 136353669906516) (lf 1728595) (lf 1728595)) (node (lf 136904835915977) (lf 120955406614536) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10268893319) (lf 3539287) (lf 9445732879214366670928) (lf 10268893319)) (node (lf 131403384971407) (lf 1008911878976176192) (lf 131403384971407) (lf 131403384971407)) (node (lf 123709622509781) (lf 7822176177757792567324) (lf 123709622509781) (lf 123709622509781)) (node (lf 70926084202545) (lf 127552744914956) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 2214846479) (lf 13087637548) (lf 2214846479) (lf 2214846479)) (node (lf 3825541145) (lf 1144037459983581280) (lf 3825541145) (lf 3825541145)) (node (lf 123710025162911) (lf 7822176178857304195102) (lf 123710025162911) (lf 123710025162911)) (node (lf 141303956185273) (lf 120956211920916) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1597603) (lf 141304359002337) (lf 9445705833427346587684) (lf 1597603)) (node (lf 125906229436549) (lf 1116978478823964700) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035945575395639430) (lf 126455112319016) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130307766132901) (lf 9150621006130030886998) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1215997190170861574) (lf 3309861) (lf 120959567364166) (lf 1215997190170861574)) (node (lf 8633913991695816810634) (lf 1008913530592428078) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 121510599237843) (lf 16643981424) (lf 121510599237843) (lf 121510599237843)) (node (lf 16040943843) (lf 8560226073697495678984) (lf 16040943843) (lf 16040943843))) (node (node (lf 84628054252200188107210760) (lf 3457381) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 62125695672361) (lf 963880280748900424) (lf 62125695672361) (lf 62125695672361)) (node (lf 136904298930377) (lf 9371720694350722990108) (lf 136904298930377) (lf 136904298930377)) (node (lf 111225898279994892218925104) (lf 8117234003248553295886) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 999903581619609742) (lf 15033983072) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8254873643) (lf 1144040758518464614) (lf 8254873643) (lf 8254873643)) (node (lf 53332690018385) (lf 9150449844055423057960) (lf 53332690018385) (lf 53332690018385)) (node (lf 17114816731) (lf 8117540251321749930004) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1105927) (lf 3195139) (lf 122057199960106) (lf 1105927)) (node (lf 15503515811) (lf 1035914785042776094) (lf 15503515811) (lf 15503515811)) (node (lf 119310502125705) (lf 102266258800686) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407143526599) (lf 76974940848136) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 115458788458643) (lf 3391797) (lf 129756868477016) (lf 115458788458643)) (node (lf 130304007577771) (lf 1008905281906409524) (lf 130304007577771) (lf 130304007577771)) (node (lf 122610110882003) (lf 7822194189957278826520) (lf 122610110882003) (lf 122610110882003)) (node (lf 139104127590573) (lf 7305577262904345001996) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6789122479188201341064) (lf 3359091) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105564995944616) (lf 1008922877850550356) (lf 105564995944616) (lf 105564995944616)) (node (lf 1810525) (lf 8412616103305648078876) (lf 1810525) (lf 1810525)) (node (lf 8389599349) (lf 122055320911886) (lf 8389599349) (lf 8389599349))) (node (node (lf 10625756967207516225560) (lf 878294296514854936) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8523341855) (lf 92369177608216) (lf 8523341855) (lf 8523341855)) (node (lf 106390194929471084095537184) (lf 1116985074618597416) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 139104664527069) (lf 96767761055776) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 40134926082057) (lf 3244301) (lf 120958090969136) (lf 40134926082057)) (node (lf 89464347826477860678565896) (lf 963862688562855976) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128657491771530) (lf 116561118134336) (lf 128657491771530) (lf 128657491771530)) (node (lf 66527500754985) (lf 8781316786604770230280) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 99516071190661) (lf 3227975) (lf 140753327095916) (lf 99516071190661)) (node (lf 61026184060971) (lf 954865384912748602) (lf 61026184060971) (lf 61026184060971)) (node (lf 66526963769431) (lf 1026904285441196056) (lf 66526963769431) (lf 66526963769431)) (node (lf 140203773485287) (lf 96766418878476) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 6241361933) (lf 3359103) (lf 6241361933) (lf 6241361933)) (node (lf 1396149973103722518) (lf 117657073221718) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1135030266232520860) (lf 9150593952646429409308) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980549813) (lf 7969732111551181389844) (lf 16980549813) (lf 16980549813))) (node (node (lf 2885984291) (lf 1035911486507892760) (lf 2885984291) (lf 2885984291)) (node (lf 11806492703664705568816) (lf 98966515908636) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 141302345474257) (lf 1144008871808729132) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358887615) (lf 130852622024736) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1204357) (lf 70927023611969) (lf 108862657576996) (lf 1204357)) (node (lf 99517413499043) (lf 900805696709787676) (lf 99517413499043) (lf 99517413499043)) (node (lf 47833655336967) (lf 136350046027806) (lf 47833655336967) (lf 47833655336967)) (node (lf 8634112179769926238370) (lf 1035937872975020104) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1171595) (lf 3244315) (lf 2097280) (lf 1171595)) (node (lf 8560118005452542083208) (lf 107213927350316) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14295916691) (lf 136353804124246) (lf 14295916691) (lf 14295916691)) (node (lf 136904835899561) (lf 118756383326216) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10671546503) (lf 3244381) (lf 8781641089758406606936) (lf 10671546503)) (node (lf 8781505959783715651750) (lf 1035933476740448320) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709622509769) (lf 756690506821730332) (lf 123709622509769) (lf 123709622509769)) (node (lf 62129722695729) (lf 8117459182130410602508) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6375596055) (lf 13087703092) (lf 6375596055) (lf 6375596055)) (node (lf 12416622761) (lf 125357412712548) (lf 12416622761) (lf 12416622761)) (node (lf 140202699612319) (lf 900806794409476126) (lf 140202699612319) (lf 140202699612319)) (node (lf 1153058410180837560) (lf 114359142055956) (lf 1153058410180837560) (lf 1153058410180837560)))) (node (node (node (lf 1409359877) (lf 141304358772929) (lf 96768432144426) (lf 1409359877)) (node (lf 8412526037914533249156) (lf 1144000076588236828) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120453641) (lf 139649252048936) (lf 44535120453641) (lf 44535120453641)) (node (lf 1099005867797004452) (lf 1035953266137808996) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1215997190170861574) (lf 3457321) (lf 130855172161606) (lf 1215997190170861574)) (node (lf 26941055131685) (lf 107214061568046) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510599237781) (lf 139654620758136) (lf 121510599237781) (lf 121510599237781)) (node (lf 16846250155) (lf 8781641045777941495816) (lf 16846250155) (lf 16846250155))) (node (node (lf 88520954929289) (lf 3424615) (lf 88520954929289) (lf 88520954929289)) (node (lf 11216124826914795126824) (lf 1026930679290298440) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 9150593986187843240136) (lf 8412499009715336232988) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 1007715) (lf 90169483231246) (lf 1007715) (lf 1007715))) (node (node (lf 18144022470681) (lf 15436636262) (lf 18144022470681) (lf 18144022470681)) (node (lf 16778748074) (lf 138547794247792) (lf 16778748074) (lf 16778748074)) (node (lf 53332689952801) (lf 900812291967615016) (lf 53332689952801) (lf 53332689952801)) (node (lf 2072701) (lf 9445705824631253565460) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 140748897910826) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 1116999920575774750) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107132035209) (lf 11677859886) (lf 128107132035209) (lf 128107132035209)) (node (lf 1044962122311188646) (lf 9445363544462503018504) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 46731190542357) (lf 3359031) (lf 127558113624156) (lf 46731190542357)) (node (lf 97318390243469) (lf 1035926879670681652) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976631495) (lf 7379508360984463310872) (lf 122609976631495) (lf 122609976631495)) (node (lf 1135037413930598572) (lf 87970325725196) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7969822190145161576584) (lf 3424633) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1387172460663054356) (lf 116557561593940) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 68725718556701) (lf 7896161312436369653788) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389566565) (lf 140747018862606) (lf 8389566565) (lf 8389566565))) (node (node (lf 123705863954589) (lf 878297595049787416) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114341567) (lf 109961363914776) (lf 17114341567) (lf 17114341567)) (node (lf 123710025212113) (lf 900814490990870572) (lf 123710025212113) (lf 123710025212113)) (node (lf 1153060609606910172) (lf 118757993938976) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 79791760605869319544422404) (lf 3162383) (lf 130853695766576) (lf 79791760605869319544422404)) (node (lf 97318121824393) (lf 1035935127954047016) (lf 97318121824393) (lf 97318121824393)) (node (lf 893021) (lf 126456722931776) (lf 893021) (lf 893021)) (node (lf 62129454227497) (lf 90169080578056) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 6641530511650192507012) (lf 3178833) (lf 8191345269503022563398) (lf 6641530511650192507012)) (node (lf 105015240155307) (lf 102263910432826) (lf 105015240155307) (lf 105015240155307)) (node (lf 66526963769429) (lf 7822131141761518780444) (lf 66526963769429) (lf 66526963769429)) (node (lf 139654017663206) (lf 1146892) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 51129237020685) (lf 3473791) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564839) (lf 1135024763170685014) (lf 1564839) (lf 1564839)) (node (lf 69825498701911) (lf 1026906484464451612) (lf 69825498701911) (lf 69825498701911)) (node (lf 9298276040562678857908) (lf 8707601874500905631764) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 11476983971) (lf 1116976279800709144) (lf 11476983971) (lf 11476983971)) (node (lf 141300197744801) (lf 116558702215196) (lf 141300197744801) (lf 141300197744801)) (node (lf 123709622460577) (lf 1008901981559586862) (lf 123709622460577) (lf 123709622460577)) (node (lf 140203773386943) (lf 8707836068278599090208) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1204359) (lf 70926889525345) (lf 122056797306916) (lf 1204359)) (node (lf 95119098552453) (lf 963856091493089308) (lf 95119098552453) (lf 95119098552453)) (node (lf 1468229559387742214) (lf 95668786282536) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 107598678076773038304280612) (lf 9150593983432754987092) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1206988891270258692) (lf 3178785) (lf 127557845188696) (lf 1206988891270258692)) (node (lf 32438747504683) (lf 1144021519279570988) (lf 32438747504683) (lf 32438747504683)) (node (lf 8043744303020015894674) (lf 136354475212896) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1117020816129425576) (lf 129751499767816) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1253401) (lf 3277151) (lf 9445804941206451241048) (lf 1253401)) (node (lf 8781505959233624260750) (lf 1116998270033264704) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441666201) (lf 6862963500321660567580) (lf 119311441666201) (lf 119311441666201)) (node (lf 70926084153425) (lf 8117540246923703418892) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 105014166282383) (lf 13087801408) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953526425) (lf 1135032463510175844) (lf 12953526425) (lf 12953526425)) (node (lf 1144037465621479582) (lf 9371954882630858309662) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 8523849851) (lf 127553281785876) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 2483200005) (lf 141303956119745) (lf 118758665027626) (lf 2483200005)) (node (lf 3154452519) (lf 878300893987373086) (lf 3154452519) (lf 3154452519)) (node (lf 57730333810761) (lf 116559775957036) (lf 57730333810761) (lf 57730333810761)) (node (lf 61029942616135) (lf 1117018059967430756) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 95667109314694) (lf 3260715) (lf 122059750096976) (lf 95667109314694)) (node (lf 59926403964965) (lf 1144009972192886830) (lf 59926403964965) (lf 59926403964965)) (node (lf 1098997070630109332) (lf 7084252369413516525592) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 62129722662957) (lf 6493893502061884063756) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 101715631349909) (lf 3260783) (lf 101715631349909) (lf 101715631349909)) (node (lf 97318524526761) (lf 109964249923656) (lf 97318524526761) (lf 97318524526761)) (node (lf 9150593986187843141784) (lf 8264979100320919928860) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2056437) (lf 7969786151448175050766) (lf 2056437) (lf 2056437))) (node (node (lf 53328528793625) (lf 16644595832) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592303) (lf 1135043454868357240) (lf 4362592303) (lf 4362592303)) (node (lf 53332555800609) (lf 8486466136592473571368) (lf 53332555800609) (lf 53332555800609)) (node (lf 14020102025499227619420) (lf 8560289130689348747284) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 13355786375) (lf 3178761) (lf 8560262121186212380714) (lf 13355786375)) (node (lf 26940786647049) (lf 878296496611885096) (lf 26940786647049) (lf 26940786647049)) (node (lf 1044949476249747592) (lf 116560715481146) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129454243941) (lf 6051198663690790535176) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 83418980732527781374738436) (lf 3350935) (lf 127558247841886) (lf 83418980732527781374738436)) (node (lf 792728653582860428) (lf 1116991672963498036) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 972895731106496662) (lf 900803495874592792) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 62129856897071) (lf 8191075021639542636556) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 155033153011730) (lf 3539321) (lf 155033153011730) (lf 155033153011730)) (node (lf 101167217803412) (lf 1135023663659057236) (lf 101167217803412) (lf 101167217803412)) (node (lf 123709890977949) (lf 9150539909450900865052) (lf 123709890977949) (lf 123709890977949)) (node (lf 7852564533) (lf 87970862596116) (lf 7852564533) (lf 7852564533))) (node (node (lf 106113677893785) (lf 878307490654584856) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819226783) (lf 10201464856) (lf 12819226783) (lf 12819226783)) (node (lf 141302345490649) (lf 9150548925446248644652) (lf 141302345490649) (lf 141302345490649)) (node (lf 70927023726687) (lf 130852622024736) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 110511187370119) (lf 3293455) (lf 8560262124484747264048) (lf 110511187370119)) (node (lf 97318121808009) (lf 1116999921246863400) (lf 97318121808009) (lf 97318121808009)) (node (lf 7584096337) (lf 139650862661696) (lf 7584096337) (lf 7584096337)) (node (lf 66528037642313) (lf 6494019600652427411464) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7822230220957683957892) (lf 3293521) (lf 8707908146763358076998) (lf 7822230220957683957892)) (node (lf 131403519221927) (lf 1144016569262653498) (lf 131403519221927) (lf 131403519221927)) (node (lf 66526426865689) (lf 711654510547943452) (lf 66526426865689) (lf 66526426865689)) (node (lf 62129856946281) (lf 127552744914956) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 121506572181645) (lf 13087473688) (lf 121506572181645) (lf 121506572181645)) (node (lf 1515577) (lf 1026943873429831776) (lf 1515577) (lf 1515577)) (node (lf 1576329145255452758) (lf 1035913683719208988) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 13872528070710125199416) (lf 8560054943508725055508) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 24741763391523) (lf 1143997877564981272) (lf 24741763391523) (lf 24741763391523)) (node (lf 141300197630113) (lf 126454307012636) (lf 141300197630113) (lf 141300197630113)) (node (lf 9445746397716005191840) (lf 9298113881832055013440) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1153061708313116862) (lf 93469494558756) (lf 1153061708313116862) (lf 1153061708313116862)))))) (node (node (node (node (node (lf 155653) (lf 70927023841377) (lf 8117360116132747804708) (lf 155653)) (node (lf 55528894341157) (lf 774704907143184412) (lf 55528894341157) (lf 55528894341157)) (node (lf 9445602264933327044768) (lf 92369580261406) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6913040483) (lf 1144019866925006912) (lf 6913040483) (lf 6913040483))) (node (node (lf 756688309476966532) (lf 3375385) (lf 1704016) (lf 756688309476966532)) (node (lf 101716705222793) (lf 878307491996762156) (lf 101716705222793) (lf 101716705222793)) (node (lf 1712328) (lf 123159530176596) (lf 1712328) (lf 1712328)) (node (lf 136904835916005) (lf 1114120) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5838725143) (lf 3359063) (lf 8191345275000580702288) (lf 5838725143)) (node (lf 131403384971431) (lf 954870336271843392) (lf 131403384971431) (lf 131403384971431)) (node (lf 103971162662587912732344344) (lf 6862945485923151052828) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 62129856913489) (lf 118756651761676) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 120956816359564) (lf 11275427880) (lf 120956816359564) (lf 120956816359564)) (node (lf 4362543145) (lf 1117015865977405536) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862875) (lf 9298275991627431346204) (lf 140202833862875) (lf 140202833862875)) (node (lf 136905641238713) (lf 1212436) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1597579) (lf 70926620958785) (lf 8117459195324550135844) (lf 1597579)) (node (lf 99517413499013) (lf 1035935127148740636) (lf 99517413499013) (lf 99517413499013)) (node (lf 963880284776317062) (lf 116559507521576) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108474425509) (lf 1008923971792142422) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 94568470126730) (lf 3178789) (lf 130857453863016) (lf 94568470126730)) (node (lf 129204361715875) (lf 954870335063883822) (lf 129204361715875) (lf 129204361715875)) (node (lf 102762974726248130400632852) (lf 136354743648356) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 15906726115) (lf 8191246156226359771144) (lf 15906726115) (lf 15906726115))) (node (node (lf 48930482233353) (lf 3514795) (lf 9445804944504986124382) (lf 48930482233353)) (node (lf 62125695688745) (lf 1144021520621748288) (lf 62125695688745) (lf 62125695688745)) (node (lf 136903762026697) (lf 774704905331245084) (lf 136903762026697) (lf 136903762026697)) (node (lf 111225898279995991999184944) (lf 8781650055176219508748) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 855771900802154638) (lf 14362435670) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 9150449853405299277976) (lf 1117019160754192486) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332690051153) (lf 7896071247040891846696) (lf 53332690051153) (lf 53332690051153)) (node (lf 16980599003) (lf 7969930269934786052116) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 11074117765) (lf 1157564758855778496) (lf 114360618450986) (lf 11074117765)) (node (lf 11342766215) (lf 963857191004717086) (lf 11342766215) (lf 11342766215)) (node (lf 128107132035271) (lf 11543642156) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407277777095) (lf 1144052852273938544) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 679955) (lf 3244337) (lf 120960775323736) (lf 679955)) (node (lf 59926403915789) (lf 900818890849321012) (lf 59926403915789) (lf 59926403915789)) (node (lf 48934106488855) (lf 8264852997332330070040) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104127639781) (lf 5903624713299868942348) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 119307817394313) (lf 3457393) (lf 119307817394313) (lf 119307817394313)) (node (lf 97318457409704) (lf 963886877818667092) (lf 97318457409704) (lf 97318457409704)) (node (lf 14967070931) (lf 9371783744745506291740) (lf 14967070931) (lf 14967070931)) (node (lf 1859795) (lf 114358739402766) (lf 1859795) (lf 1859795))) (node (node (lf 10625756950164884652056) (lf 702645114081869848) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523341883) (lf 1144052856904466556) (lf 8523341883) (lf 8523341883)) (node (lf 70925010280481) (lf 9150620980841263448104) (lf 70925010280481) (lf 70925010280481)) (node (lf 141304224719085) (lf 7969732118148251156512) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13356032135) (lf 3326217) (lf 108863462883376) (lf 13356032135)) (node (lf 89464347790445215167578120) (lf 900812293779554344) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1925339) (lf 138550948364346) (lf 1925339) (lf 1925339)) (node (lf 62129454243913) (lf 8191020976244990836744) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 86321931657349) (lf 3547567) (lf 130857453863016) (lf 86321931657349)) (node (lf 1062946280693858444) (lf 1144021519816441908) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48934106603593) (lf 963853890657894424) (lf 48934106603593) (lf 48934106603593)) (node (lf 1648386740367253550) (lf 93467883945996) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 6241394717) (lf 3416479) (lf 6241394717) (lf 6241394717)) (node (lf 466983) (lf 1026938372113596502) (lf 466983) (lf 466983)) (node (lf 139103053717661) (lf 9371909845535072895004) (lf 139103053717661) (lf 139103053717661)) (node (lf 16712114357) (lf 8781370836397368541204) (lf 16712114357) (lf 16712114357))) (node (node (lf 1008894837821505688) (lf 1008889888743620632) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 70922862583841) (lf 92369446043676) (lf 70922862583841) (lf 70922862583841)) (node (lf 123709890961617) (lf 9150611975841031946284) (lf 123709890961617) (lf 123709890961617)) (node (lf 141304358985951) (lf 122056528871456) (lf 141304358985951) (lf 141304358985951))))) (node (node (node (node (lf 1161947396767268868) (lf 70927023808577) (lf 118758262374436) (lf 1161947396767268868)) (node (lf 95119098552483) (lf 810733704162213916) (lf 95119098552483) (lf 95119098552483)) (node (lf 1859779) (lf 117658348077086) (lf 1859779) (lf 1859779)) (node (lf 15772475619) (lf 8486529204579442917448) (lf 15772475619) (lf 15772475619))) (node (node (lf 900812294652502150) (lf 3522841) (lf 1900648) (lf 900812294652502150)) (node (lf 6789194545579406164104) (lf 1026927928967725100) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5839167571) (lf 138552693194836) (lf 5839167571) (lf 5839167571)) (node (lf 136904835915945) (lf 127552476479496) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14429659287) (lf 3178841) (lf 8191345279398627213400) (lf 14429659287)) (node (lf 131403384938639) (lf 1008913531800387648) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441764553) (lf 8264898035527627112476) (lf 119311441764553) (lf 119311441764553)) (node (lf 62129856716849) (lf 129751768203276) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6375612447) (lf 11678081070) (lf 6375612447) (lf 6375612447)) (node (lf 8120639529) (lf 1144037463741677664) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862815) (lf 8412471989217083588638) (lf 140202833862815) (lf 140202833862815)) (node (lf 136904835801273) (lf 122055723565076) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 7158066364012550996100) (lf 141304359002305) (lf 8560280132286187012132) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 1116999920441557020) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 11275206696) (lf 1646665) (lf 1646665)) (node (lf 134706081079461) (lf 1135024762163953750) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 148436083138566) (lf 3375401) (lf 122059079008326) (lf 148436083138566)) (node (lf 8633913990596238000266) (lf 1026927929101942830) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311307530389) (lf 16912449648) (lf 119311307530389) (lf 119311307530389)) (node (lf 16846282987) (lf 8560262102494514708488) (lf 16846282987) (lf 16846282987))) (node (node (lf 84628054252200188107194376) (lf 3539301) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 62126769446957) (lf 1008916277022687304) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709622395033) (lf 7379481341585722294300) (lf 123709622395033) (lf 123709622395033)) (node (lf 1007733) (lf 8559955861018387841038) (lf 1007733) (lf 1007733))) (node (node (lf 8191210140627843072142) (lf 15301959780) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1414197357364863018) (lf 1144040762276560998) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 70925010329689) (lf 8265042157312772997160) (lf 70925010329689) (lf 70925010329689)) (node (lf 17114816699) (lf 8560262109091584475156) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1006706695) (lf 3227907) (lf 127554758180906) (lf 1006706695)) (node (lf 11745419399) (lf 86870747643934) (lf 11745419399) (lf 11745419399)) (node (lf 128106595147913) (lf 105564793733166) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407143297191) (lf 7305541231908302716936) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1220629) (lf 3473717) (lf 130856380121176) (lf 1220629)) (node (lf 95119232770189) (lf 1008913530995081268) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610110881991) (lf 7895981166252251250712) (lf 122610110881991) (lf 122610110881991)) (node (lf 138554371817700) (lf 8117234002149041668108) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 7969714099905612644488) (lf 3252619) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1482805) (lf 1026937272601968724) (lf 1482805) (lf 1482805)) (node (lf 68725987057749) (lf 8486403079600620503068) (lf 68725987057749) (lf 68725987057749)) (node (lf 8121131109) (lf 127552879132686) (lf 8121131109) (lf 8121131109))) (node (node (lf 10625756967207516209176) (lf 774702708119928856) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575611) (lf 94568200896536) (lf 12953575611) (lf 12953575611)) (node (lf 106390194929471083827036192) (lf 1144006672785473576) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 9445872513900345131228) (lf 7969786161343779700768) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 9740061028098481635332) (lf 3260685) (lf 122057602613296) (lf 9740061028098481635332)) (node (lf 97318121824421) (lf 1008898684836642856) (lf 97318121824421) (lf 97318121824421)) (node (lf 761937) (lf 117660629778496) (lf 761937) (lf 761937)) (node (lf 57731273269289) (lf 87970057289736) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 117110136316053) (lf 3260743) (lf 140753461313646) (lf 117110136316053)) (node (lf 61026184060943) (lf 954870335869190202) (lf 61026184060943) (lf 61026184060943)) (node (lf 53332287348761) (lf 1143997876692451352) (lf 53332287348761) (lf 53332287348761)) (node (lf 131407411994799) (lf 7969786150348663422988) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 18143888187405) (lf 3383707) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564857) (lf 117660831318102) (lf 1564857) (lf 1564857)) (node (lf 1135028616763703452) (lf 9298167905236374257692) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16443547861) (lf 8117306064141126238228) (lf 16443547861) (lf 16443547861))) (node (node (lf 11208532131) (lf 1035935126880305176) (lf 11208532131) (lf 11208532131)) (node (lf 96718788228421268019740704) (lf 102265050841116) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 123709890896033) (lf 9372062976718496792620) (lf 123709890896033) (lf 123709890896033)) (node (lf 141304358756543) (lf 140748226822176) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 1335429) (lf 70926889590897) (lf 114360215797796) (lf 1335429)) (node (lf 125905692565667) (lf 900827138327379996) (lf 125905692565667) (lf 125905692565667)) (node (lf 1468229559387750471) (lf 138549069316126) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1876069) (lf 1117002666804641864) (lf 1876069) (lf 1876069))) (node (node (lf 1400971) (lf 3277083) (lf 120959567364166) (lf 1400971)) (node (lf 8560118009301034123400) (lf 1116987274916986924) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14698602707) (lf 139652339056726) (lf 14698602707) (lf 14698602707)) (node (lf 128108474212521) (lf 120955406614536) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14429708439) (lf 3162463) (lf 9445723876413158424664) (lf 14429708439)) (node (lf 8781442908838841073806) (lf 1035935129564659776) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 136904298930391) (lf 9150341751067296202780) (lf 136904298930391) (lf 136904298930391)) (node (lf 70926084186193) (lf 8191246158425383026700) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 6375596047) (lf 12483387450) (lf 6375596047) (lf 6375596047)) (node (lf 12416622745) (lf 1117018061242564708) (lf 12416622745) (lf 12416622745)) (node (lf 140202699579551) (lf 9150539910550412492830) (lf 140202699579551) (lf 140202699579551)) (node (lf 1121530463204868280) (lf 118757188632596) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 2483101701) (lf 141304224751841) (lf 96768432144426) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 756691608145297438) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745223) (lf 95669054717996) (lf 57730333745223) (lf 57730333745223)) (node (lf 1099008066820260004) (lf 9150621013826612281444) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 96217938911367) (lf 3162411) (lf 140750776959046) (lf 96217938911367)) (node (lf 26941055131661) (lf 1116988374428614702) (lf 26941055131661) (lf 26941055131661)) (node (lf 134705007206549) (lf 139654889193596) (lf 134705007206549) (lf 134705007206549)) (node (lf 9224444023324234498218) (lf 9445732839631948070920) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 119307817394327) (lf 3309929) (lf 119307817394327) (lf 119307817394327)) (node (lf 11216124835161333678124) (lf 1035937874786959432) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8265118743802991411352) (lf 9297942725255005323292) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 1007699) (lf 93468018163726) (lf 1007699) (lf 1007699))) (node (node (lf 35736342749213) (lf 1138800) (lf 35736342749213) (lf 35736342749213)) (node (lf 137451705688234) (lf 138551552344176) (lf 137451705688234) (lf 137451705688234)) (node (lf 70925010329633) (lf 9150485872852442087464) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889492573) (lf 8191345242015231868948) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 8117459198623085019178) (lf 9597689991)) (node (lf 1384489) (lf 1134993976845107230) (lf 1384489) (lf 1384489)) (node (lf 128107668906121) (lf 136351119769646) (lf 128107668906121) (lf 128107668906121)) (node (lf 1071984270166769830) (lf 5460875831733246869512) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 46732801155093) (lf 3522871) (lf 129757136912476) (lf 46732801155093)) (node (lf 130304007577765) (lf 1035935128759353396) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609976533143) (lf 9150395792063801491480) (lf 122609976533143) (lf 122609976533143)) (node (lf 138554371768492) (lf 87970325725196) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 7969822190145161560200) (lf 3449251) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363716797751741415444) (lf 116561319690324) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 12839492374438441811996) (lf 8265096193911231774748) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8389566549) (lf 8560181040999756775438) (lf 8389566549) (lf 8389566549))) (node (node (lf 106113677910169) (lf 810731505138958360) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819325103) (lf 116558433779736) (lf 12819325103) (lf 12819325103)) (node (lf 141302345490653) (lf 9150485875051465343020) (lf 141302345490653) (lf 141302345490653)) (node (lf 1139548161054703836) (lf 120957017227296) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 9740205152083657170950) (lf 3211535) (lf 140749300564016) (lf 9740205152083657170950)) (node (lf 128104984289447) (lf 92368305782824) (lf 128104984289447) (lf 128104984289447)) (node (lf 761869) (lf 12885819456) (lf 761869) (lf 761869)) (node (lf 66527500738633) (lf 8117306057544056471560) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7822122132367603810436) (lf 3211601) (lf 9445723866517553774662) (lf 7822122132367603810436)) (node (lf 97318524510351) (lf 107214866874426) (lf 97318524510351) (lf 97318524510351)) (node (lf 53332287332377) (lf 7895918118056491204636) (lf 53332287332377) (lf 53332287332377)) (node (lf 131407344877742) (lf 108861046964236) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 88521223348365) (lf 3506559) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564823) (lf 1135024766928781398) (lf 1564823) (lf 1564823)) (node (lf 53332690001951) (lf 9150611967044938924060) (lf 53332690001951) (lf 53332690001951)) (node (lf 2039929) (lf 93468420816916) (lf 2039929) (lf 2039929))) (node (node (lf 15235113123) (lf 1116999920173121560) (lf 15235113123) (lf 15235113123)) (node (lf 106115288670369) (lf 117658213859356) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345441441) (lf 9150593962542034059310) (lf 141302345441441) (lf 141302345441441)) (node (lf 1153061709118554334) (lf 8781623044573571514400) (lf 1153061709118554334) (lf 1153061709118554334))))) (node (node (node (node (lf 1335431) (lf 70926889525313) (lf 127554355527716) (lf 1335431)) (node (lf 125905692598437) (lf 963877533110681628) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023060679) (lf 98967321215016) (lf 127008023060679) (lf 127008023060679)) (node (lf 13134568226422340206628) (lf 1026937270790029396) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 95118293049477) (lf 3211553) (lf 129756868477016) (lf 95118293049477)) (node (lf 1342097980676988962) (lf 878300895061114926) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 1744981) (lf 138553498501216) (lf 1744981) (lf 1744981)) (node (lf 1049465172316979368) (lf 130851011411976) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 18143619751945) (lf 3318163) (lf 9445732885811436437596) (lf 18143619751945)) (node (lf 1450033) (lf 1116999922857476160) (lf 1450033) (lf 1450033)) (node (lf 136903762043033) (lf 7379472334386467536924) (lf 136903762043033) (lf 136903762043033)) (node (lf 70926084153393) (lf 8781623033578455236620) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 122606352326799) (lf 13422911560) (lf 122606352326799) (lf 122606352326799)) (node (lf 16711688377) (lf 1144039659006836836) (lf 16711688377) (lf 16711688377)) (node (lf 1144037465621446814) (lf 1134993975838375966) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 8389615675) (lf 129752305074196) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 9463472261) (lf 1157564759124410592) (lf 120957688315946) (lf 9463472261)) (node (lf 6912548903) (lf 864777999202385950) (lf 6912548903) (lf 6912548903)) (node (lf 48933703852041) (lf 117659287601196) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029808136231) (lf 1117019159479058534) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95668115988618) (lf 3309867) (lf 127557308317776) (lf 95668115988618)) (node (lf 59926403964941) (lf 1144021519413788718) (lf 59926403964941) (lf 59926403964941)) (node (lf 1098999269653364884) (lf 7379400274593406222360) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389533805) (lf 78074720927756) (lf 8389533805) (lf 8389533805))) (node (node (lf 119307817394325) (lf 3285391) (lf 119307817394325) (lf 119307817394325)) (node (lf 106114751783085) (lf 1117002668079775816) (lf 106114751783085) (lf 106114751783085)) (node (lf 9150593986187708924056) (lf 8412553052910864777244) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 2007267) (lf 8191147080333092323342) (lf 2007267) (lf 2007267))) (node (node (lf 53330676293663) (lf 16912572540) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592287) (lf 1135043458626453624) (lf 4362592287) (lf 4362592287)) (node (lf 70925010313297) (lf 8486529186987256873000) (lf 70925010313297) (lf 70925010313297)) (node (lf 14020088513050675347548) (lf 8781650059574266019860) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 10134610055) (lf 3211529) (lf 8781650071668893925418) (lf 10134610055)) (node (lf 57727649128485) (lf 810740301231980584) (lf 57727649128485) (lf 57727649128485)) (node (lf 1044953874296258696) (lf 123157785346106) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 66527500755045) (lf 6493920521460625080328) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 86321931657363) (lf 3375425) (lf 129757271130206) (lf 86321931657363)) (node (lf 1062946280693907620) (lf 1116999922052169780) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 999917878962077846) (lf 7896161310237346398232) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 69826572574767) (lf 90169349013516) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 155035032076316) (lf 3187075) (lf 155035032076316) (lf 155035032076316)) (node (lf 134152768102564) (lf 1135023667417153620) (lf 134152768102564) (lf 134152768102564)) (node (lf 139103053766869) (lf 9298113862040845713436) (lf 139103053766869) (lf 139103053766869)) (node (lf 7852433461) (lf 7969714097152671875092) (lf 7852433461) (lf 7852433461))) (node (node (lf 123705863938201) (lf 900803497686532120) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114325167) (lf 136349643374616) (lf 17114325167) (lf 17114325167)) (node (lf 123710025179297) (lf 8486511174787770613804) (lf 123710025179297) (lf 123710025179297)) (node (lf 14093889002893577404478) (lf 108862389141536) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 92919001325701) (lf 3326223) (lf 8781623053369664536624) (lf 92919001325701)) (node (lf 128104984289445) (lf 1135014319756378152) (lf 128104984289445) (lf 128104984289445)) (node (lf 62128917192777) (lf 125357748158536) (lf 62128917192777) (lf 62128917192777)) (node (lf 66528037642281) (lf 93467615510536) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7822230220957885309060) (lf 3342673) (lf 9445777909713082318918) (lf 7822230220957885309060)) (node (lf 105015240155279) (lf 1144021520219095098) (lf 105015240155279) (lf 105015240155279)) (node (lf 66526963769417) (lf 9150296715071022415900) (lf 66526963769417) (lf 66526963769417)) (node (lf 70926084202605) (lf 129751768203276) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 87971467526284) (lf 10470121500) (lf 87971467526284) (lf 87971467526284)) (node (lf 4362543157) (lf 1035951068926492768) (lf 4362543157) (lf 4362543157)) (node (lf 1576312652513853470) (lf 9150620974244193681436) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 13872528070710125068344) (lf 96766955749396) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 29140078370853) (lf 1144021517937393688) (lf 29140078370853) (lf 29140078370853)) (node (lf 869299194036617376) (lf 10469900316) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9445746397716005126304) (lf 9371900858127027437632) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1148555359906676926) (lf 93469494558756) (lf 1148555359906676926) (lf 1148555359906676926)))))) (node (node (node (node (node (lf 286725) (lf 70927023841345) (lf 8707655926492527198244) (lf 286725)) (node (lf 88253503491431971867082756) (lf 878296495806578716) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1153027619828400288) (lf 95668115193886) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15504023779) (lf 9298276011418640646208) (lf 15504023779) (lf 15504023779))) (node (node (lf 900803497552822404) (lf 3408153) (lf 1769560) (lf 900803497552822404)) (node (lf 128105521225897) (lf 900827139401121836) (lf 128105521225897) (lf 128105521225897)) (node (lf 1835217) (lf 126458065109076) (lf 1835217) (lf 1835217)) (node (lf 128108608659657) (lf 108860778528776) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10268893331) (lf 3408215) (lf 8560280156475442823248) (lf 10268893331)) (node (lf 105015105904783) (lf 963875882702389312) (lf 105015105904783) (lf 105015105904783)) (node (lf 103972048137830297584074776) (lf 7084306414808068325404) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 62129856913457) (lf 120955675049996) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 990879889489035404) (lf 13087604776) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362543129) (lf 1135030260728823904) (lf 4362543129) (lf 4362543129)) (node (lf 123710025195679) (lf 9372062967922403770396) (lf 123710025195679) (lf 123710025195679)) (node (lf 136905641107641) (lf 108861583835156) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1335443) (lf 70926084087873) (lf 8117504231320823922724) (lf 1335443)) (node (lf 125906229502117) (lf 85771236016156) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035937878814244998) (lf 123156577386536) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130307497681061) (lf 9150593984532266614870) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 774704907278172292) (lf 3195173) (lf 114362497499206) (lf 774704907278172292)) (node (lf 6862972516324592599178) (lf 963865987097739310) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12544308436063486623764) (lf 15435956326) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16846266603) (lf 8560181037701221892104) (lf 16846266603) (lf 16846266603))) (node (node (lf 84628054252200188107210772) (lf 3375461) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 62126769446959) (lf 954873081494143048) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311307448473) (lf 9150359765465805717532) (lf 119311307448473) (lf 119311307448473)) (node (lf 111225344864161882050265136) (lf 5903624714399380570126) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 999887088878010510) (lf 14362894422) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1531963) (lf 1117019164512288870) (lf 1531963) (lf 1531963)) (node (lf 70925010329693) (lf 8412580081105698816040) (lf 70925010329693) (lf 70925010329693)) (node (lf 16980598971) (lf 8191291198819703324692) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11074183301) (lf 1157563659344150720) (lf 118758665027626) (lf 11074183301)) (node (lf 15503532199) (lf 1008893187278503966) (lf 15503532199) (lf 15503532199)) (node (lf 114912455614601) (lf 136350985551916) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407277777063) (lf 5460866824533992112136) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10134659219) (lf 3309873) (lf 122060286967896) (lf 10134659219)) (node (lf 97318390292645) (lf 954862086377865268) (lf 97318390292645) (lf 97318390292645)) (node (lf 12617996333166656897046) (lf 711652311524687896) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 130307900350637) (lf 81373255860236) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 119309428072601) (lf 3482023) (lf 119309428072601) (lf 119309428072601)) (node (lf 105564995961004) (lf 963886881576763476) (lf 105564995961004) (lf 105564995961004)) (node (lf 16846151899) (lf 8265006121918684200988) (lf 16846151899) (lf 16846151899)) (node (lf 137455329886418) (lf 118756785979406) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 87046201075363972919820312) (lf 878287699444989976) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 4228243487) (lf 85772107743256) (lf 4228243487) (lf 4228243487)) (node (lf 70925010214945) (lf 9298194933431208296488) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224719069) (lf 93469226123296) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 7305658333200028598407) (lf 3178765) (lf 114361021104176) (lf 7305658333200028598407)) (node (lf 89464347826474012186542088) (lf 954855489308098600) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1794187) (lf 139650460008506) (lf 1794187) (lf 1794187)) (node (lf 62129454243881) (lf 8559955857719852957704) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 99516339658901) (lf 3162439) (lf 140753058660456) (lf 99516339658901)) (node (lf 1433647) (lf 864793392365174842) (lf 1433647) (lf 1433647)) (node (lf 66526426882133) (lf 9150548914451132366872) (lf 66526426882133) (lf 66526426882133)) (node (lf 13503584177088541540398) (lf 7969759128750899150860) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1946329101) (lf 3441021) (lf 1946329101) (lf 1946329101)) (node (lf 516135) (lf 1035945571368353878) (lf 516135) (lf 516135)) (node (lf 1135030266232520916) (lf 8412724189696705167388) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980549861) (lf 90169885884436) (lf 16980549861) (lf 16980549861))) (node (node (lf 1008911880453079192) (lf 1008913529116033048) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 70922862469153) (lf 94568469331996) (lf 70922862469153) (lf 70922862469153)) (node (lf 141302345474265) (lf 9150620983040286703660) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304358985919) (lf 127554087092256) (lf 141304358985919) (lf 141304358985919))))) (node (node (node (node (lf 1106053) (lf 70927023743073) (lf 120957285662756) (lf 1106053)) (node (lf 99517145063587) (lf 878300893853155356) (lf 99517145063587) (lf 99517145063587)) (node (lf 1630279) (lf 123155906297886) (lf 1630279) (lf 1630279)) (node (lf 15504007331) (lf 1026930673720262728) (lf 15504007331) (lf 15504007331))) (node (node (lf 900812294652502148) (lf 3162395) (lf 1933420) (lf 900812294652502148)) (node (lf 8560118009301034123428) (lf 1035935128222482476) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14430150867) (lf 123159664394326) (lf 14430150867) (lf 14430150867)) (node (lf 128108608430249) (lf 108860778528776) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10671546515) (lf 3227993) (lf 8560280160873489334360) (lf 10671546515)) (node (lf 131404458745999) (lf 1026926277485690944) (lf 131404458745999) (lf 131404458745999)) (node (lf 136903762043093) (lf 8412471988117571960860) (lf 136903762043093) (lf 136903762043093)) (node (lf 70926084186217) (lf 130851279847436) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 18144022421519) (lf 13087653934) (lf 18144022421519) (lf 18144022421519)) (node (lf 8120639513) (lf 1035953271707844708) (lf 8120639513) (lf 8120639513)) (node (lf 140202699612375) (lf 8265006123018195828766) (lf 140202699612375) (lf 140202699612375)) (node (lf 1153058410180968664) (lf 127553281785876) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 1089541) (lf 141304358969569) (lf 8707863092075386617892) (lf 1089541)) (node (lf 8412526040113757855906) (lf 1134992877333479452) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933703852103) (lf 136350717116456) (lf 48933703852103) (lf 48933703852103)) (node (lf 1099008067021611234) (lf 1026943867859796064) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 148437156880390) (lf 3408169) (lf 127556637229126) (lf 148437156880390)) (node (lf 8633913991695749628042) (lf 1035923581135798318) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510330785941) (lf 17046683760) (lf 121510330785941) (lf 121510330785941)) (node (lf 16040943787) (lf 8191345235418162102280) (lf 16040943787) (lf 16040943787))) (node (node (lf 88520954929301) (lf 3359079) (lf 88520954929301) (lf 88520954929301)) (node (lf 62126769446953) (lf 1008916280780783688) (lf 62126769446953) (lf 62126769446953)) (node (lf 136904298930329) (lf 7822203199355556839452) (lf 136904298930329) (lf 136904298930329)) (node (lf 958563) (lf 8781316789903305113614) (lf 958563) (lf 958563))) (node (node (lf 999903581552427150) (lf 15302418532) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12752216234) (lf 136348770959472) (lf 12752216234) (lf 12752216234)) (node (lf 53332690018337) (lf 8412616109902717845544) (lf 53332690018337) (lf 53332690018337)) (node (lf 16846119099) (lf 8707836061681529323540) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 129753781469226) (lf 4764803079)) (node (lf 15503581351) (lf 107212987826206) (lf 15503581351) (lf 15503581351)) (node (lf 128107668971721) (lf 116559910174766) (lf 128107668971721) (lf 128107668971721)) (node (lf 1071984270166999238) (lf 8190984947447971807240) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 15944596496403) (lf 3506485) (lf 140751984918616) (lf 15944596496403)) (node (lf 130303739125925) (lf 1026919680415924276) (lf 130303739125925) (lf 130303739125925)) (node (lf 122610110881943) (lf 774702706307989528) (lf 122610110881943) (lf 122610110881943)) (node (lf 130307833233580) (lf 8191020978444014092300) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7969822190145161576596) (lf 3375481) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339638464533) (lf 1035944471856726100) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332555767837) (lf 900805694897848348) (lf 53332555767837) (lf 53332555767837)) (node (lf 8121131093) (lf 129751902421006) (lf 8121131093) (lf 8121131093))) (node (node (lf 88521357631641) (lf 878296495538143256) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575599) (lf 95667712540696) (lf 12953575599) (lf 12953575599)) (node (lf 106390194929469984315408416) (lf 783720900679024684) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (node (lf 1153060609606975724) (lf 1310752) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 9740205143286557491204) (lf 3293453) (lf 127555160834096) (lf 9740205143286557491204)) (node (lf 92919941079177) (lf 1008913530189774888) (lf 92919941079177) (lf 92919941079177)) (node (lf 893009) (lf 123158187999296) (lf 893009) (lf 893009)) (node (lf 66528037642341) (lf 87970057289736) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 99516339626117) (lf 3293511) (lf 7969930297422576746566) (lf 99516339626117)) (node (lf 61026049810447) (lf 963872584167505978) (lf 61026049810447) (lf 61026049810447)) (node (lf 66526426882073) (lf 6862900449926877265948) (lf 66526426882073) (lf 66526426882073)) (node (lf 140203773485231) (lf 8117360102938608271372) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 51129505521685) (lf 3408255) (lf 51129505521685) (lf 51129505521685)) (node (lf 1515687) (lf 1117010364661170262) (lf 1515687) (lf 1515687)) (node (lf 1135030266232471708) (lf 9371954881531346681884) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16443547829) (lf 8191093040436098662420) (lf 16443547829) (lf 16443547829))) (node (node (lf 11476967587) (lf 83572212760600) (lf 11476967587) (lf 11476967587)) (node (lf 106115691323553) (lf 105563585773596) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345474209) (lf 8265006131814288850990) (lf 141302345474209) (lf 141302345474209)) (node (lf 140204578824415) (lf 8560181050895361425440) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 1597573) (lf 70926889590881) (lf 118758262374436) (lf 1597573)) (node (lf 125906229436579) (lf 954848892238331932) (lf 125906229436579) (lf 125906229436579)) (node (lf 1468220762355195910) (lf 139648580960286) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 59930430971941) (lf 8265105231896812109908) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1155085) (lf 3293467) (lf 127556637229126) (lf 1155085)) (node (lf 8560118009301034107016) (lf 1116999921515298860) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14430134419) (lf 126458870415456) (lf 14430134419) (lf 14430134419)) (node (lf 136904835670185) (lf 122054918258696) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14429642887) (lf 3211615) (lf 9445732883612413182040) (lf 14429642887)) (node (lf 8781505959783715651726) (lf 105562445316160) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709622509721) (lf 9297915703657241051164) (lf 123709622509721) (lf 123709622509721)) (node (lf 70926084186161) (lf 9445624755439914237964) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 88521357582479) (lf 13087752250) (lf 88521357582479) (lf 88521357582479)) (node (lf 16711622837) (lf 1117018065000661092) (lf 16711622837) (lf 16711622837)) (node (lf 1144037465621479638) (lf 8486511167091189219358) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1153058409375531192) (lf 120956211920916) (lf 1153058409375531192) (lf 1153058409375531192)))) (node (node (node (lf 1409392645) (lf 141304224751809) (lf 7969786166841337839658) (lf 1409392645)) (node (lf 8412526040113757855876) (lf 783713205909569566) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 48933166964745) (lf 98967589650476) (lf 48933166964745) (lf 48933166964745)) (node (lf 1099008067021611172) (lf 9298194966416557129828) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 783713206178758790) (lf 3195179) (lf 118761215164496) (lf 783713206178758790)) (node (lf 59926672416811) (lf 1116999921649516590) (lf 59926672416811) (lf 59926672416811)) (node (lf 1098999269854716114) (lf 5829873772398985314328) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1941613) (lf 5460875833932270125068) (lf 1941613) (lf 1941613))) (node (node (lf 119307280507017) (lf 3162479) (lf 119307280507017) (lf 119307280507017)) (node (lf 11216124835161333678120) (lf 1035937878545055816) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 9150593986187843240088) (lf 7379508363183486566428) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 811091) (lf 7305676343195658960910) (lf 811091) (lf 811091))) (node (node (lf 53328528793629) (lf 1597552) (lf 53328528793629) (lf 53328528793629)) (node (lf 1564735) (lf 139647305891952) (lf 1564735) (lf 1564735)) (node (lf 53332555800657) (lf 9371846801737359360040) (lf 53332555800657) (lf 53332555800657)) (node (lf 114852675792889672658419804) (lf 8560280123490093989908) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 8781541985277836836906) (lf 10134560903)) (node (lf 26940786663433) (lf 1144001176099864606) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044953874766045382) (lf 105565196386356) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1071983720075411622) (lf 78074452492296) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 46732801187861) (lf 3359035) (lf 130856648556636) (lf 46732801187861)) (node (lf 130304007577741) (lf 98965375549492) (lf 130304007577741) (lf 130304007577741)) (node (lf 999917878962176198) (lf 8265006119719660945432) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1957999) (lf 7969714092754625363980) (lf 1957999) (lf 1957999))) (node (node (lf 3959676957) (lf 3473785) (lf 3959676957) (lf 3959676957)) (node (lf 101716973625493) (lf 1117009265149542484) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709890978005) (lf 8412670146501176623132) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389566517) (lf 8781541969884674048014) (lf 8389566517) (lf 8389566517))) (node (node (lf 123705863954585) (lf 837753102903230488) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819325087) (lf 125354526933016) (lf 12819325087) (lf 12819325087)) (node (lf 123710025212065) (lf 7896161321232462676012) (lf 123710025212065) (lf 123710025212065)) (node (lf 1153060609204256988) (lf 122056528871456) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 9740205152083657170948) (lf 3244303) (lf 8117504237917893689392) (lf 9740205152083657170948)) (node (lf 128104447402121) (lf 107213658914856) (lf 128104447402121) (lf 128104447402121)) (node (lf 892941) (lf 136352327729216) (lf 892941) (lf 892941)) (node (lf 66527500738601) (lf 8560027915313891016712) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7822230220957885309074) (lf 3244369) (lf 8560289158177139441734) (lf 7822230220957885309074)) (node (lf 131403519221931) (lf 1116994971498381370) (lf 131403519221931) (lf 131403519221931)) (node (lf 66526426865737) (lf 8264852999531353325596) (lf 66526426865737) (lf 66526426865737)) (node (lf 139654017663150) (lf 118756651761676) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 121506840682645) (lf 3539327) (lf 121506840682645) (lf 121506840682645)) (node (lf 1368215) (lf 1144031962425442390) (lf 1368215) (lf 1368215)) (node (lf 69825498701855) (lf 9298185919634883772444) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926621024345) (lf 93468420816916) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1017906985415508131) (lf 1134990678310223896) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 141300197695665) (lf 123155772080156) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345375905) (lf 9150539925943575281722) (lf 141302345375905) (lf 141302345375905)) (node (lf 1153061709118554302) (lf 8707854082677108604960) (lf 1153061709118554302) (lf 1153061709118554302))))) (node (node (node (node (lf 1597575) (lf 70926889394241) (lf 129753378816036) (lf 1597575)) (node (lf 99517145063557) (lf 1008892087766876188) (lf 99517145063557) (lf 99517145063557)) (node (lf 127007083520135) (lf 102265856147496) (lf 127007083520135) (lf 127007083520135)) (node (lf 13134604255219359170596) (lf 1135023662652325972) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 774704907278172292) (lf 3244321) (lf 140751984918616) (lf 774704907278172292)) (node (lf 96218878664867) (lf 864786795295408174) (lf 96218878664867) (lf 96218878664867)) (node (lf 51133264076821) (lf 139653010145376) (lf 51133264076821) (lf 51133264076821)) (node (lf 1117020816129196200) (lf 140746616209416) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 48930482233365) (lf 3342687) (lf 9445777921807710224476) (lf 48930482233365)) (node (lf 26941189365801) (lf 1135012668542779456) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709622493385) (lf 7822194192156302082076) (lf 123709622493385) (lf 123709622493385)) (node (lf 62129454063665) (lf 9445705820233207054348) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 122608365609119) (lf 13423370312) (lf 122608365609119) (lf 122608365609119)) (node (lf 12416524441) (lf 1144039662764933220) (lf 12416524441) (lf 12416524441)) (node (lf 1144036915530088606) (lf 1144001175227334686) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 8523833403) (lf 130851816718356) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 10000343173) (lf 1157564759124410560) (lf 127554758180906) (lf 10000343173)) (node (lf 6912598055) (lf 900806796221415454) (lf 6912598055) (lf 6912598055)) (node (lf 57729796874249) (lf 123156845821996) (lf 57729796874249) (lf 57729796874249)) (node (lf 13208364209916567371814) (lf 1144040757645934694) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 783713206178758790) (lf 3326251) (lf 129756331606096) (lf 783713206178758790)) (node (lf 26941055082509) (lf 878304193998700596) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098999269854716052) (lf 7822122132363240767512) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 68727060930605) (lf 78074720927756) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 101715094446217) (lf 3309935) (lf 101715094446217) (lf 101715094446217)) (node (lf 106114751783081) (lf 1135017066589290568) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967087323) (lf 837755300114546716) (lf 14967087323) (lf 14967087323)) (node (lf 2007251) (lf 1163278) (lf 2007251) (lf 2007251))) (node (node (lf 35736342732825) (lf 16913031292) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523358271) (lf 1144050654123114616) (lf 8523358271) (lf 8523358271)) (node (lf 70925010313249) (lf 1026913081534218280) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224768237) (lf 8781713109969049321492) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 11208351879) (lf 3227913) (lf 1441840) (lf 11208351879)) (node (lf 57727112224777) (lf 878300894658461736) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044953874766045320) (lf 126456320278586) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 57731273498697) (lf 81372987424776) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 99516071190675) (lf 3408193) (lf 130856782774366) (lf 99516071190675)) (node (lf 8707655931444491223180) (lf 1135006071473012788) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 999917328870719638) (lf 8265096191712208519192) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 69826438291503) (lf 90169349013516) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1286173) (lf 3219847) (lf 1286173) (lf 1286173)) (node (lf 134152768102548) (lf 1144030862913814612) (lf 134152768102548) (lf 134152768102548)) (node (lf 139103322218709) (lf 9371900838335818137628) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980582645) (lf 8117288049742616723476) (lf 16980582645) (lf 16980582645))) (node (node (lf 123708011454621) (lf 954846693215076376) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325151) (lf 138548666662936) (lf 17114325151) (lf 17114325151)) (node (lf 141302345490641) (lf 1008900882047959084) (lf 141302345490641) (lf 141302345490641)) (node (lf 14093889002893577273406) (lf 114359947362336) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 110511187370117) (lf 3178773) (lf 8560280138883256778800) (lf 110511187370117)) (node (lf 101716168319113) (lf 1144006673658003496) (lf 101716168319113) (lf 101716168319113)) (node (lf 1513271053890756680) (lf 126457259802696) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129453998121) (lf 96766150443016) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1237015) (lf 3391829) (lf 8117540284307098763344) (lf 1237015)) (node (lf 131404458762415) (lf 900825487919087680) (lf 131404458762415) (lf 131404458762415)) (node (lf 53332287234073) (lf 9297870667660967264284) (lf 53332287234073) (lf 53332287234073)) (node (lf 62129856946257) (lf 130851279847436) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 990879889489035404) (lf 13087506460) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 3825639465) (lf 123154631360608) (lf 3825639465) (lf 3825639465)) (node (lf 1576329145255452702) (lf 1116978477548830748) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 13872496542763149099064) (lf 7674638249566820237332) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 24741763391493) (lf 711654512359882780) (lf 24741763391493) (lf 24741763391493)) (node (lf 1153027620231119024) (lf 136349911810076) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9445746397715736690848) (lf 1008911877164236864) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 2105473) (lf 96768029491236) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 155655) (lf 70927023808625) (lf 1343524) (lf 155655)) (node (lf 88255274378863047984037892) (lf 783712106397941788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 105563719991326) (lf 1630403) (lf 1630403)) (node (lf 15772459235) (lf 7896161336625625464904) (lf 15772459235) (lf 15772459235))) (node (node (lf 900812293645844612) (lf 3473689) (lf 1802332) (lf 900812293645844612)) (node (lf 128104984289417) (lf 1008900883859898412) (lf 128104984289417) (lf 128104984289417)) (node (lf 15034097864) (lf 14227996756) (lf 15034097864) (lf 15034097864)) (node (lf 128108608659625) (lf 118756383326216) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10671562903) (lf 3490135) (lf 9445723872015111913552) (lf 10671562903)) (node (lf 131404458746027) (lf 963877535526600768) (lf 131404458746027) (lf 131404458746027)) (node (lf 103972048137830297449857048) (lf 7379454319987958022172) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 70926084202577) (lf 122055186694156) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1302559) (lf 11543863340) (lf 1302559) (lf 1302559)) (node (lf 8120705081) (lf 1135030264486920288) (lf 8120705081) (lf 8120705081)) (node (lf 140202833862871) (lf 9372080982320913285148) (lf 140202833862871) (lf 140202833862871)) (node (lf 141303956185305) (lf 118757188632596) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1597587) (lf 141304359002361) (lf 8117540260117842952228) (lf 1597587)) (node (lf 125905692565637) (lf 107212853608476) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466154191170060422) (lf 125355600674856) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134706081112293) (lf 1035945569556414550) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 1171471) (lf 3227941) (lf 118760544075846) (lf 1171471)) (node (lf 8633859947400709554314) (lf 1008901983371526190) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12544308438262711230484) (lf 136354877866086) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 15906726059) (lf 7969930263337716285448) (lf 15906726059) (lf 15906726059))) (node (node (lf 84628054252196339615170568) (lf 3391845) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35737416605737) (lf 954873085252239432) (lf 35737416605737) (lf 35737416605737)) (node (lf 136903762026649) (lf 9297933718055750565916) (lf 136903762026649) (lf 136903762026649)) (node (lf 111225898279995991730552880) (lf 81373390077966) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 999903581619609750) (lf 15033524320) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4228341803) (lf 1135033563021803622) (lf 4228341803) (lf 4228341803)) (node (lf 53332690051105) (lf 864783494948585512) (lf 53332690051105) (lf 53332690051105)) (node (lf 17114816747) (lf 8560226080294565445652) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 738671712145571973) (lf 3162371) (lf 120957688315946) (lf 738671712145571973)) (node (lf 11745419427) (lf 1008913529518686238) (lf 11745419427) (lf 11745419427)) (node (lf 128107668906183) (lf 138550008840236) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108608413863) (lf 76974940848136) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14161191059) (lf 3375413) (lf 127557845188696) (lf 14161191059)) (node (lf 97318390292621) (lf 963869285632622644) (lf 97318390292621) (lf 97318390292621)) (node (lf 12617969311018801217558) (lf 7084306412609045069848) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 139104127639725) (lf 81373255860236) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 119309428007049) (lf 3539313) (lf 119309428007049) (lf 119309428007049)) (node (lf 105564995961000) (lf 1008922874092453972) (lf 105564995961000) (lf 105564995961000)) (node (lf 1126021967399051474) (lf 7822320292945868685340) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2007157) (lf 120955809267726) (lf 2007157) (lf 2007157))) (node (node (lf 10625756967207516225564) (lf 756688309610414104) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523341871) (lf 86871619387416) (lf 8523341871) (lf 8523341871)) (node (lf 106390194929471084095537232) (lf 9371981909726180720680) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 141304224653533) (lf 93469226123296) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1122313) (lf 3195149) (lf 118759067680816) (lf 1122313)) (node (lf 89464347826477860678582280) (lf 954870334661230632) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1925259) (lf 109964048269376) (lf 1925259) (lf 1925259)) (node (lf 66527500755017) (lf 8707529810309797806088) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 117108525703317) (lf 3211591) (lf 130857722298476) (lf 117108525703317)) (node (lf 26941189349391) (lf 900822189384204346) (lf 26941189349391) (lf 26941189349391)) (node (lf 48934106603545) (lf 9150593950447406153752) (lf 48934106603545) (lf 48934106603545)) (node (lf 1648386740300070958) (lf 96766418878476) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 6241361941) (lf 3539325) (lf 6241361941) (lf 6241361941)) (node (lf 319511) (lf 1035945575126450262) (lf 319511) (lf 319511)) (node (lf 1008927827197329564) (lf 1008892085954936860) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16980549845) (lf 90169885884436) (lf 16980549845) (lf 16980549845))) (node (node (lf 1008911880453062808) (lf 1026904287253135384) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 11806208975238511067168) (lf 95667980976156) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 123709890961569) (lf 1116987273641852972) (lf 123709890961569) (lf 123709890961569)) (node (lf 141304358887647) (lf 129753110380576) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1138821) (lf 70927023743041) (lf 129753378816036) (lf 1138821)) (node (lf 125905424130211) (lf 864776899690758172) (lf 125905424130211) (lf 125905424130211)) (node (lf 56630687899719) (lf 10604118046) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772442787) (lf 9150611991234194735176) (lf 15772442787) (lf 15772442787))) (node (node (lf 1155211) (lf 3195163) (lf 1949806) (lf 1155211)) (node (lf 8560081976655523119240) (lf 94567329038380) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14698586323) (lf 126458199326806) (lf 14698586323) (lf 14698586323)) (node (lf 136904835899593) (lf 114358336749576) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14429642899) (lf 3277145) (lf 8707854113463434182744) (lf 14429642899)) (node (lf 7010555477762724118670) (lf 1026927930309902400) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441764505) (lf 8486258964412544385052) (lf 119311441764505) (lf 119311441764505)) (node (lf 62129722695761) (lf 140746884644876) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 52229017165839) (lf 12080734260) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953526453) (lf 125353654616164) (lf 12953526453) (lf 12953526453)) (node (lf 122610245099679) (lf 864777997390446622) (lf 122610245099679) (lf 122610245099679)) (node (lf 1153058410180968632) (lf 108861583835156) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 872488965) (lf 141304358969537) (lf 9445795905419894161444) (lf 872488965)) (node (lf 8412490009117514285188) (lf 1135014318951071772) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874311) (lf 138549740404776) (lf 57729796874311) (lf 57729796874311)) (node (lf 1062977070778040484) (lf 1035951067114553440) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 148437157003279) (lf 3424553) (lf 129755660517446) (lf 148437157003279)) (node (lf 1417261) (lf 95666840666158) (lf 1417261) (lf 1417261)) (node (lf 134705007239381) (lf 138555109113976) (lf 134705007239381) (lf 134705007239381)) (node (lf 15772442795) (lf 8560280116893024223240) (lf 15772442795) (lf 15772442795))) (node (node (lf 84122774184073) (lf 3408231) (lf 84122774184073) (lf 84122774184073)) (node (lf 91882494649641645491191848) (lf 1026930675532202056) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 136903761928345) (lf 8264925057125391384604) (lf 136903761928345) (lf 136903761928345)) (node (lf 958547) (lf 87970459942926) (lf 958547) (lf 958547))) (node (node (lf 1318945) (lf 15436177510) (lf 1318945) (lf 1318945)) (node (lf 16778772667) (lf 136352529055856) (lf 16778772667) (lf 16778772667)) (node (lf 70925010329681) (lf 8486403086197690269736) (lf 70925010329681) (lf 70925010329681)) (node (lf 9372081034554964132026) (lf 8781623037976501747732) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 4764852231) (lf 3416479) (lf 130853293113386) (lf 4764852231)) (node (lf 15503515783) (lf 1116979578335592478) (lf 15503515783) (lf 15503515783)) (node (lf 119311039013001) (lf 123156980039726) (lf 119311039013001) (lf 119311039013001)) (node (lf 1071984270166999206) (lf 8559919828922833928200) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 29139004497941) (lf 3522869) (lf 122060555403356) (lf 29139004497941)) (node (lf 130303739125901) (lf 1026927929504596020) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311441649815) (lf 9150359763266782461976) (lf 119311441649815) (lf 119311441649815)) (node (lf 138554371817644) (lf 8781316788803793485836) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 7969822186296669536392) (lf 3408249) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1387172460663054372) (lf 1035944475614822484) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 68725987057693) (lf 9298059818845317169180) (lf 68725987057693) (lf 68725987057693)) (node (lf 8121131061) (lf 130851414065166) (lf 8121131061) (lf 8121131061))) (node (node (lf 106113677910173) (lf 783709907374686232) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575583) (lf 105563317338136) (lf 12953575583) (lf 12953575583)) (node (lf 123710025212121) (lf 8412616112101741101100) (lf 123710025212121) (lf 123710025212121)) (node (lf 1153060609606975708) (lf 108862389141536) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 9740205152082650513412) (lf 3326221) (lf 129754184122416) (lf 9740205152082650513412)) (node (lf 128104447402149) (lf 1026927928699289640) (lf 128104447402149) (lf 128104447402149)) (node (lf 663565) (lf 125357211287616) (lf 663565) (lf 663565)) (node (lf 62129454227529) (lf 90169080578056) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 117110136348821) (lf 3342663) (lf 8117540278809540624454) (lf 117110136348821)) (node (lf 97318524510375) (lf 1008908580441292858) (lf 97318524510375) (lf 97318524510375)) (node (lf 53332287332425) (lf 7084261378811794538524) (lf 53332287332425) (lf 53332287332425)) (node (lf 140203773452463) (lf 8781442889593360089100) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 51129505521677) (lf 3441023) (lf 51129505521677) (lf 51129505521677)) (node (lf 1515671) (lf 1117010368419266646) (lf 1515671) (lf 1515671)) (node (lf 1826911) (lf 8486529180390187106332) (lf 1826911) (lf 1826911)) (node (lf 16443416757) (lf 8560027921910960783380) (lf 16443416757) (lf 16443416757))) (node (node (lf 15235063971) (lf 107212585173016) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744817) (lf 109961632350236) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345441489) (lf 864786793483468846) (lf 141302345441489) (lf 141302345441489)) (node (lf 140204578824383) (lf 8117540257918819696672) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1138823) (lf 70926889590849) (lf 120957285662756) (lf 1138823)) (node (lf 99517413531813) (lf 954870333855924252) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468229558448218118) (lf 94569274638376) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 13134604257418583777378) (lf 9150548947436481200212) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 3020136461) (lf 3326235) (lf 120960775323736) (lf 3020136461)) (node (lf 1400875) (lf 1135014320024813612) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 15033303136) (lf 14698569875) (lf 14698569875)) (node (lf 1117020816129425608) (lf 127552476479496) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7895918115861830975622) (lf 3244383) (lf 8707908156658962727000) (lf 7895918115861830975622)) (node (lf 8781505959783715618958) (lf 107215269527616) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 136903762043081) (lf 6420241642551826022428) (lf 136903762043081) (lf 136903762043081)) (node (lf 62129722499121) (lf 9445669791436188024844) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 122606352326807) (lf 12886040640) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953526441) (lf 1135032459752079460) (lf 12953526441) (lf 12953526441)) (node (lf 1008928926708973726) (lf 1008893185466564638) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 2056315) (lf 122055723565076) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483134469) (lf 141304224555201) (lf 1392682) (lf 2483134469)) (node (lf 1368103) (lf 810734803673841694) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 105564659515436) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 9371981942711529554020) (lf 1892455) (lf 1892455))) (node (node (lf 86871016292486) (lf 3244331) (lf 120960238452816) (lf 86871016292486)) (node (lf 24741897609229) (lf 1135014320159031342) (lf 24741897609229) (lf 24741897609229)) (node (lf 990910679573217428) (lf 6346382606463792283672) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 68727060930661) (lf 5903597691702104670220) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 88520954912905) (lf 3211631) (lf 88520954912905) (lf 88520954912905)) (node (lf 11216124835161333661736) (lf 109960491827272) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 9150562459341049888920) (lf 7822257242551085383708) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1666398940121808978) (lf 96766553096206) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 35736342749209) (lf 16644137080) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592315) (lf 139651063988336) (lf 4362592315) (lf 4362592315)) (node (lf 70925010313305) (lf 9150539916047970631720) (lf 70925010313305) (lf 70925010313305)) (node (lf 14020102025499227619436) (lf 8781641052375011262484) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 11208302727) (lf 3383707) (lf 8117504234619358806058) (lf 11208302727)) (node (lf 57727112241161) (lf 1144021518340046878) (lf 57727112241161) (lf 57727112241161)) (node (lf 972891882211819656) (lf 12080513076) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1908841) (lf 5903624711100845686792) (lf 1908841) (lf 1908841))) (node (node (lf 83417800140907063963435012) (lf 3522875) (lf 140752253354076) (lf 83417800140907063963435012)) (node (lf 130303739076749) (lf 107214464221236) (lf 130303739076749) (lf 130303739076749)) (node (lf 999917878962176150) (lf 8265042148516679974936) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 69826572574823) (lf 8117288045344570212364) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3959676947) (lf 3506553) (lf 3959676947) (lf 3959676947)) (node (lf 134702322458773) (lf 1117009268907638868) (lf 134702322458773) (lf 134702322458773)) (node (lf 139103322218715) (lf 954848890426392604) (lf 139103322218715) (lf 139103322218715)) (node (lf 7852564565) (lf 6493974571253223391252) (lf 7852564565) (lf 7852564565))) (node (node (lf 123708011454623) (lf 864774700667502616) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325179) (lf 126454038577176) (lf 17114325179) (lf 17114325179)) (node (lf 123710025179345) (lf 9150539918246993887276) (lf 123710025179345) (lf 123710025179345)) (node (lf 2089087) (lf 127554087092256) (lf 2089087) (lf 2089087)))) (node (node (node (lf 92919001325703) (lf 3260687) (lf 8117540266714912718896) (lf 92919001325703)) (node (lf 101716705222821) (lf 1116985075893731368) (lf 101716705222821) (lf 101716705222821)) (node (lf 1712209) (lf 138551351017536) (lf 1712209) (lf 1712209)) (node (lf 57731139051561) (lf 8707601867903835865096) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 7822230218758660702340) (lf 3260753) (lf 9445732873716808532038) (lf 7822230218758660702340)) (node (lf 97318524477583) (lf 1116999922454822970) (lf 97318524477583) (lf 97318524477583)) (node (lf 48933972287513) (lf 8412426952121298173980) (lf 48933972287513) (lf 48933972287513)) (node (lf 139654017630382) (lf 120955675049996) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 121506840682637) (lf 10201686040) (lf 121506840682637) (lf 121506840682637)) (node (lf 104465954029718) (lf 1026943869671735392) (lf 104465954029718) (lf 104465954029718)) (node (lf 69825364418591) (lf 9371972895929856196636) (lf 69825364418591) (lf 69825364418591)) (node (lf 13872528070710125199448) (lf 8117333085738890510356) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 1351717) (lf 1135014318682636312) (lf 1351717) (lf 1351717)) (node (lf 141300197695649) (lf 125354795368476) (lf 141300197695649) (lf 141300197695649)) (node (lf 9445746397716005191888) (lf 954868681635692608) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 1153061709118423230) (lf 9445795903220870905888) (lf 1153061709118423230) (lf 1153061709118423230))))) (node (node (node (node (lf 1204363) (lf 70926621089889) (lf 130852890460196) (lf 1204363)) (node (lf 125906229469349) (lf 1008913529384468508) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023044231) (lf 105564391079976) (lf 127008023044231) (lf 127008023044231)) (node (lf 13134604257418583777316) (lf 1144030862041284692) (lf 13134604257418583777316) (lf 13134604257418583777316))) (node (node (lf 85771370446980) (lf 3277089) (lf 127558113624156) (lf 85771370446980)) (node (lf 102816082665643) (lf 900815592314437678) (lf 102816082665643) (lf 102816082665643)) (node (lf 12544308438262711230546) (lf 126459138850916) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1117020815994978472) (lf 7674737322161552801800) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 48929945329673) (lf 3440993) (lf 8707908159957497610334) (lf 48929945329673)) (node (lf 62125695688749) (lf 1135014321366990912) (lf 62125695688749) (lf 62125695688749)) (node (lf 136904298930389) (lf 8412490002516081475612) (lf 136904298930389) (lf 136904298930389)) (node (lf 70926083956785) (lf 8191345237617185357836) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 122606218043535) (lf 14228217940) (lf 122606218043535) (lf 122606218043535)) (node (lf 16711622825) (lf 126453166243942) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 7822257249148155150376) (lf 1843297) (lf 1843297)) (node (lf 17114833147) (lf 140747421515796) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 11074084997) (lf 9482770506747171569856) (lf 129753781469226) (lf 11074084997)) (node (lf 11342766243) (lf 954849991749959710) (lf 11342766243) (lf 11342766243)) (node (lf 57730333745161) (lf 125355869110316) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407277777123) (lf 1135043453861691504) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 172051) (lf 3178801) (lf 130855843250256) (lf 172051)) (node (lf 59926672416805) (lf 864790093830291508) (lf 59926672416805) (lf 59926672416805)) (node (lf 1761367) (lf 8264843990133075312664) (lf 1761367) (lf 1761367)) (node (lf 8389501029) (lf 7969633027961332547596) (lf 8389501029) (lf 8389501029))) (node (node (lf 119307280490633) (lf 3342703) (lf 119307280490633) (lf 119307280490633)) (node (lf 106114751766697) (lf 1135017070347386952) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832853203) (lf 9150422815860589019164) (lf 14832853203) (lf 14832853203)) (node (lf 2056419) (lf 118756785979406) (lf 2056419) (lf 2056419))) (node (node (lf 53330676293661) (lf 17046790270) (lf 53330676293661) (lf 53330676293661)) (node (lf 4228341807) (lf 1144050657881211000) (lf 4228341807) (lf 4228341807)) (node (lf 70925010280529) (lf 9150611973642008690728) (lf 70925010280529) (lf 70925010280529)) (node (lf 141304224768221) (lf 90170691190816) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 13355835527) (lf 3260681) (lf 118759067680816) (lf 13355835527)) (node (lf 57727649128457) (lf 864783496760524840) (lf 57727649128457) (lf 57727649128457)) (node (lf 1794243) (lf 12483166266) (lf 1794243) (lf 1794243)) (node (lf 57731273498665) (lf 7674512142180183867400) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 99516339626131) (lf 3440961) (lf 140752387571806) (lf 99516339626131)) (node (lf 1062946280693907596) (lf 1135014320561684532) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1777753) (lf 9150539907251877609496) (lf 1777753) (lf 1777753)) (node (lf 1648386740367253606) (lf 6494019602851450667020) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 2214830101) (lf 3375485) (lf 2214830101) (lf 2214830101)) (node (lf 1098979476296204436) (lf 1144030866671910996) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123709890928797) (lf 8265105201110486532124) (lf 123709890928797) (lf 123709890928797)) (node (lf 16712114405) (lf 8191075026037589147668) (lf 16712114405) (lf 16712114405))) (node (node (lf 123708011454617) (lf 954870333587488792) (lf 123708011454617) (lf 123708011454617)) (node (lf 1581121) (lf 139648178307096) (lf 1581121) (lf 1581121)) (node (lf 123710025113761) (lf 8486529189186280128556) (lf 123710025113761) (lf 123710025113761)) (node (lf 14093889002892771967038) (lf 118757993938976) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 110512261111941) (lf 3195157) (lf 8781641067768174051376) (lf 110512261111941)) (node (lf 128105521160357) (lf 1144021519011135528) (lf 128105521160357) (lf 128105521160357)) (node (lf 15034097864) (lf 13422690376) (lf 15034097864) (lf 15034097864)) (node (lf 66527500509225) (lf 7969786148149640167432) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 2080579607) (lf 3490133) (lf 8191327260602071187536) (lf 2080579607)) (node (lf 131403519221903) (lf 900827140743299136) (lf 131403519221903) (lf 131403519221903)) (node (lf 66526963769369) (lf 9371657643955939688476) (lf 66526963769369) (lf 66526963769369)) (node (lf 62129856946225) (lf 108861046964236) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 120957017759892) (lf 10604339230) (lf 120957017759892) (lf 120957017759892)) (node (lf 3825639449) (lf 123158389456992) (lf 3825639449) (lf 3825639449)) (node (lf 12913288357932668993566) (lf 1134992876326748188) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 13872528070709319761976) (lf 7969786154746709934100) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 55528357437477) (lf 756690508633669660) (lf 55528357437477) (lf 55528357437477)) (node (lf 1153027620231119008) (lf 138548935098396) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9445746396616225063072) (lf 9150620994035402981440) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 70927023841401) (lf 96768029491236) (lf 70927023841401) (lf 70927023841401)))))))
set_option maxRecDepth 524288 in
private def p37420 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eac5a04bb987420e6c00b800f160a275c28b80d301122bf44e5c0690cd6399231ac75b07421e141cd8379076e0da44688857118e0d441a780d303ee07ec10089e11396279c28991d50d9218d257cc75d0f1d065e0cb8982928725144a1485187a21e7c266c8870fed065e4d98197136e13344cb880f137d1336266852d137e20344d344cda39613323c5ca3114aa055457c44cd811e25dc4df880d1002269c4dd851f0a52266c034838903ba15840c04389933e25dc00f800f12f603cc8f380d10bb6075c729897e832f0e241e88197136e1e2c1fe4197899a39e44288389136626dc1e8878b0d121a3c2918517134e20641ff83d108ce119400f8017032e0cec3668bb9039e165c08b91f6977311942b387d11375065e2338021002e1bcc12887f9032e0dda266ce7910a20e248f089b31772269c40c84cd0f3e26ea266c78b23960f443fb87f5239a474c23386f3002e008c49983fd05f20ddc2668977133601a474f89af081e268a0cbc01f002e13340cb51cd87a21fdc3fa87810f1618fc32291cd07fd474e23d899aa39b007c00b874506ee13240cbc197022d2ee65c085390a761a7434f88190ed612343028bb90f3e1d128e5c017001e472a73cc38910a20f444d989b70a36221c3fb879f134e20644dd4b7b96c22dec2078b2a910f119404880230042005c007859719be074c0d14851a3e6005c00791cb071221441e889b70f160ffa428c5db03ae07744db801f001e147c29480f312ee266c4cf897f12f601a40688e52871326cc8eb81af23d2176c8f983890a52144458c89f116da0cb440d838302022ee43cf87f7076a0f6c559823906d2234442b88db07cd0e264d991d723e247a48f985db0bce195c26f8e790f02147c28991d310a20e2457e881b23da2cf2428d1cd13ae206c8f689f487130c6c0d791f91036275c5808b050712040424581291106221c42b8851120622c42638267081e08e45888a9d0dde398e1ed87f89ca7024472981931cc547de1ed87f905f20dda73cc093163227c434f8b3b065a206c0348bb90f3e1d943fb87cb07b60f5c3648ab315ea0d0454982991cf147ce29689b6a3e3005c0078453028602228f4d1f113650c564f18b7715922cac1008314a3af26cc8f891f31366475c8fb878b0f0214b428991e9132e206c2e791f9a3da26ea8fbc3db13662c6440d8bb90f3e1fd43fb86ef0b9e1a648fac76523d947ce4d9834723e2475e4db91d38a5a475c294899713360cb48e98e7ca3e3265c41289a6a3df47bc4128819163947be584881b170947b63cf87cea3d72c644128b80a3d3024400f801707b61fe40d482f9022e0dda8f3c0d11cad47968f18ec302c63b2a8f1c16902c23d7272bc08f1cae058472251e1889a120a8efc81d16f947764298888a3b7164c0d651d98f561d128ebc017001e473a8eac9e313ea20744eb51d380d225da1dfc3bf053247463cd83aaa39f114c04351cd80d2266a8e5c453011122ae496896b1155472623a8e98a38f25ac48151c58f3e1fd218ac0691ce10c4e18983710629470e35391bea38305d40f351bf812607b4153515d83d609423eac48d09711f463ea87390fa10ec63d283b09b53042c24684d69b471d7c6724a778ece1f4a535ca6b14ee13c45324da186d2457446d462f8492183432744059b52368c2728da082a718bc39d86348297054c1b7814a880310141b58400a37b0e7c3b087929c7f0dac1b882909c03380471f88051c8146ee3b5862ca37320c48dbc3d10fed46d61ce8292a367010c8ca51b182e646be0478041013d06760a8819d06ed46b61fa83ef06ed24ce2658422909b213449940a1811e0b5c02180a0a3570dc41fe51a9808205e404f51a787361e52212c407084946961cf8794897b2ef45c08811163112de25b873d0979339e39c874109690a561228652851f0a3c1b6829499cb0e7c3c94cdf820e04142cb84650055337666e8cdf19ca138467351a387421e52670c3a10f25337666d8ce109ca337266dc4e909e2336a8d0c0910171467e126919d8c0a193a8cdc75f0f19466604880b70172021c042811307b20e748a35197886e45ca8cac08f0141464e4ad88b2a3230e3c1ff518f85a202828c6c1892317013c055518988e6444a8c3c03304ba01ba45dc84d1175461635084689153246c45451838a861d128c0c6a10d9945fe8a6829a916b257445a517d809602b28bdc04f22f30bac0565177815a45368a688b4a2eb008400982c7014145ce026806ea2e30ba414d516f8eba1e428b6c02100260b3c050516b8036004c8b4c287010d459e043808522cb0e7414651638732100a472c95b11c94586452895d10b5457e1b488c722bb25ac468515b84f2021a8acc04f015945261ee879f2291455e16986cca2ab256c438515382620dda8a8c95b1119453e447914d92ba21ca453c94b114d24864918920a297122c26251498b1620a43fb40e381b6038c0155147848a0dda8a2c3d704431eac1d7420f841e08840155143873207640a65141877606ec1f5513f8dde44f612686549b8744ec71d86711b8544ee32c865f1b9144e632c865d1c2544de122864ea26b1464896513389aa1374085853aa2630914346841b0ca144be32c86030c3144b608584d6a2570a141398376a2530184214512786f60fa2892c6030c79086610582190055334e1bd838519a5) (ReplayFast.packedGroup 6 0x8041a788c9109e22143ad8b2b0a5e03dc8ea810101a63dbc092812707c6095a39bc3bb06fa137c40e8aa5172e080439b91d50a5e2cf43adc67720351cde08080d303820d4c59481248a67258c44243bb88ca15945808b09161a2c74100854b202d0ea64c1837d06960c5425f819708ca024400f800f09be0dac1b7839b0f0a0e841dd85290a4603dc29983a916022c244eb875b01a6040439b8ae512922c84573879f0fee15bc2cb914b0346240c0d7885711060492573cb010eb62c2423280930aca2c742a58fb51eee0e9c12b4949897e11943eb85710786165412b8fb88e6f024c1d987a50f562c744018b20875312fc011801f08ca1264007834b01ee0dbc1b58b3302022b9c5a3848b0eb6034c1d4873f0e6e2bbc3d291d9170a20145c447378eb60df404883b704ae0d4479588c710ae240c8a5856f032606b452243a986fa024c1d9874515de18041db825706a23de446383a910ae252439b4ae786fa20945a881010eb6034c8e64a499206452a4eac48508b114ce18a84bf00460eec291852907420e6c4c1837d032e005c26f853308522b9c599836d06d60df4049810116ca2d1c4ea8a49154a20440948b5d11061e7c42b83b311a22ba41db836896cb04043ad80d32396049a573cb011612275c245875b01a604040938883110a215c427890311fa452c2d284a28a670eec291852907421e141cd898306fa0d2c18a81970042003c26f853304622b9c58089d7161a1d6c06981010402049c1a98b29947e2212573c01f001e0d2c07b8b3302022b9c5a38b7d16ee034c33882011edd2b9e1be81c1104a04a45a88b8f110a1d6c0698201109e23241a945338042003c30286310c5a08ac36491ef1762477c58a43bb87420e6c18a84bf1306065c0118017001e022421183bb0a3e14cc573806915da01a400b802308460db45944b618c0a1942594cb290cfa3a5a594c34b0042003c5cf86510c0a08c45c7820116c12bb6335840f1d492b9e57e8b2b104a2cda299cb3313ad0eee18a84bf002e003c1d080890736260c1a58197003e03dc29983bb12ed28fe4b188c88c6b0dbc1b580910346176c0d643bb804612fc00b842306da0dac1be84df020218d45928b0100d2275452481291106215c4688369077a0edc1dd8b5d15d228fc2c58ac78f561fda524c36f06d602440d781b7034628fa4eac23b04722d3455086530dde2d444078b5c8c6b034c573899a84af0df412e825722be0d4a28bc85711a20da218ac983032e007c00b800f062a1e3c1d083950a2e147c289852901ee2d0c56389e1165202245b14517832e0c543c7839b0c6a145c4ea4635832e0c543c7863507420e6c4c18017001e0224524850d13a922be4a988ae94931e3c1ca83a1003e003c07b8a4915922d1c4f18b63165529263c783a10a660e541cd836f06d602445248aed157e274c40880ff15c2476c51b4aed801e007c3c78395074203dc1cd8aed1602275c57e8b6381a62b9a576c00f003e1e3c1ca83a101ee0dbc1b58091104a20445b280ff15da28fc8ed8b5c925b25ac4964aed81fe034c5768ae716812bb63cf87f70b26292a524c01f001e03dc232809123aa159407f8a49154a034c5768b1d14a620440d6859317812bb640e854b15da2bf2552cb59103a2c02524cadd103a2afa18ac983032e119400b800f0ebe1d743b08763062a2b145638acd15ba145c289851b01122b0c564856513a601a433b854b1d5d0c560108763001e1d7c11887610eba260c0cb8465003e005c52485170a26146c044856501ee0c545528b4b93ba2d2c592820100d22d8633b8e74954b2a9410089e7172e2cbc069854b15db01a47304aa5954a279c4fa89db0a9619dc8154aa581a63dac72c854b00d22cf2524c75d13062dc45248b6110322da2524c75f16c608043b08b4300421d8c0078231003e005c296852901ee27840448b2901a601a472c4635873618d4286851f13ab2c145b0882516d118d64ea839b0c6a2d0c5808513168e20945a849d5872a0e6c55f8ac70a262b244e5c82515a918d61cd836d06d6260c0cb80930122272c4ea8b0515da18d411c8aa506321bbc5b4880f16e927560cb898316ca034c00f800f072a0e8407b839b002e145c04489d515fa01a4732867d1629275600780170742145c0448513032e260c4e58b6501a61d6c00f839501ee0de41b7836d06d6024401184df17721cfc3288933035a47345958e531489272e4e5801f001e0e541d080f706de0dac04889d5035a29225dcc51316ca034c3ad837909be2ee48e68b8923a7203c5be51cd838204948e5c88906a2214c4664bb986d6024c1d9800f002e0e8428b80890a260e543c28983032e00843fa87f70dde13243a2860504620c544128af1155e08e431a4b6587420e6c4eb89e10a262cce4f1882513d9272e00f800f072a0e8407b839b06d6024c11d8bb90c6a272c576c36b01262bb41d987ab0f4a2dd44028b709493005c00789e916ca2924069851701122ccc729c0691ca5275600f800f072a0e8407b801713aa27a45b280d30a2e02245998ae780d239724eac01f001e0e541d080f707360dac049823b177218d457389cb8a26272c4ea91d51cf31e941d949cb81a6272a573c36f06d61194049809115da0ecc3d585950b3a176c0d149cb87420dac0498017001e145c289808913962cac57388110766)) (q (ReplayFast.packedGroup 6 0x60242ac855119d296e1c5838114b5234654e899687930f2407e85150a561484468819694871e7c3f948d189be268c4688982946f06cc4cb48d19336267c1c5848b0e9a19fc4684949811e3d7c0c581611d9923463be894f109e23f4252488992c623f21e4c3c912f52216507882114490f261e4808f0c6b057c0b28ed28793023c2f3816706fb059478242578196057c4a440fd91a203f44df41299696049a07ec19701fa1ffc4dd40fd92ee2ca45dc812b11a2065c26f838d01fa04a45b1837d035e075c4c7874f130625ec4df897f019e0f2407f8257024a2d2c3be437d977204a45b18b29025602444bd837d0b9e06944c780cf176a25fa1becb29177204ac4bd812916c60df47308ec486fb2ee40948b6301fa2ca4095851d1ede01a45618e61142104ae2b081dd205504a607e8bb911a22ca40cb801f001e04a40ee80f30a3a2cdc0348982825303f44688b29032e007c0078fb501e614747b78069166d03f60cb838d17722ca400f800f09be0df40958fb501fa032c07880f3024e0e3c28483ff079e290a07ecb291772137c0cb838d06fa04ac7da809116c604a409380fd01fe18d40d489fc8c6b024400b800f1396395c2e78089034a1444521412996522ee426f8197071a0df40958fb5025218d41c4c3cf07fd04a61c684df12f6033c51b80ff036204a2095c1af03ba075c0958129019603fc5b189fd019e28da1bec197071a2ee44688b29002e003c26f88851112213c42988fd12ae0df424d874d0efa29f453981dd01060e22539c49b003e003c7da80f316c629ca53ec8070cf629f2539c74d09be29cc5a88ad51eee152406985110946122c5b44bb583623d7a5a8c49b1d8a3984512437d97722ca45a8837d176a3ed62b0902a976b007c00b800f01e628545b18ac5019e020c72b437d96a23dbc444885312ae065c1c68bb911a22ca43b98017001e137c3b3855d0a3a02248158bb5100e19ec518877d06fa1d3c34f8ae1071e0d6c31487d0976b2ed4284851d09be3ed2815c08f03013ed6444885312ae220c42b8903071a02447bb8b690efa040439784c50ade15dc0d28a4a9edf23440cb8a7d100e29ca5a8c98316522ee40eb88d1032e3dbc5ae880716a13dbe444885312ae220c42b8903071a137c28e850914863ddc3be872f1ef22ed45b48f6f14953de640389be966f2d044038b369eef19ec33f8b369edf15dc2624e53811e03440c18a0e9773265c468819714bf202c4df49dd811e007c007818101e523465948197003e003c729879f11a2179c2e785610aba3a948dc80f31ede27745078b0113ae271e0d889c693bb007c00780f3104227b45128b51036e271e0688f5e91a3065c5948e53011e137c46885db153a27744e38a5f07a22ee41ff8181071e27fc7308a5a93bb065c5948e5309be23442ed858b0ade161c54e89b313ba3dbc4eb8bb9011e05f450781b11292272a4eec67b0f3e27745218f7693bb1e7c1e8808f17720ffc0c087cf071e270c3b389d3139603544ee4f779c9e0e2c26f83d10f3e023c5dc83ff03021f3c1c787470efa253442b89031d8a398450a914b14313b165628ec514152a7641089b291a31e7c8dc87f7076a0f741ed8f6f153a23444eb882113d92a7652f882114e5234607f838d173e3ddc410867b153a2c3411c88d09eef2abc5c782390cea23463a588d09edf28ec4108a4a9ebf024479281931ebd23461b4877d11a23dae4b5894c96670e2c5994f5d9376205c4cb48b1928a22c2795cb5910262d42762c0d113953a96048858b034939d604983b38f560eca730c0cf1395394e72981969487040407f8a429ca726ec40989b29c9f1d9c3e74b899642208c5c44bc191be25464a989509773007c007879f0f9e1d9c3b480f69763119c5da8bb10fa21e7c3668b9f8eca1f3a5cbc3d116cb269c40f880917692d8e3b48b1c969747744ab4b299652065a59ec80910162c221ddc09307752bbe5778b0910422df2594cb29134d2cce1338b2f8efa2cae458894512a92ca640f89b2963b0e3c1ae4aef903e2bb64118b1495d328fc4a74ae787ba068a0d4c3cf034506960d28373035125260b3894895bb023c0be8a2901aa272a566ca2915b2023c00f800f13e203c40678ec5154b05a47c44a498ed21f3a4fac90907ce279e42a88e09397023c8f24949811e3b5c0b28f5c8e6f181431643bb87960eb21bec08f1c9e05a475743158aba1f3a0cbc9b7032e0df418a898307761cda3adc79f0f991cde1d48ac90e6e1e3c1cd89cb157d1cde3ae8add10322b521ddc3a9097e008c00b800f0a5a14a4044842313a62b0c0348aed15a213341dd8acc899b1d7c5b0836d0f1d0eee33b8e9687531d8c1ca878e86fb260c0cb8021003e005c007834b07521e3c3af876104620df4296852901ee02245a583bb13ce2d8c59743bb84021d6c1f189da86fb00841a5800f032e0ea43c7875f04621d843ae89830e6e0df45ac881916a10df60cb8983062a0ea43c787470ebe1d743b080210696003c118873707761ce41be8b9710322e3a1bec4650aca12fc26f82010eb60df42978b3d10062d041e884cc86fb08041be834b003e003c07b894913ea20644f649498202034c1a98f6b118e169442b8a488e6f003c1a5801f168e2ddc100875b165614bc07b89e307c7034c7b343bb801e0df41a5801f09be0eec39b8b4716ee) (q (ReplayFast.packedGroup 6 0x2b0c5928a11147a276c06981d71ec6058476744898046005c25f8429001e04ac00f842b0d2e14b40798b6309122ab45688b4d13d21b6c263c0d31f390f9e19e8312862b0f9c42880fd08ce008c00b84c7062a28ec8a48b21100e2c6434a868b0a262bf42118b110de22c14244c40f0dae42c218ac4c707ce214407e846708ca008c010801f002e061c18a8b190d2a1a2c289869115fa108c5888b051612103c590859d0aee42aa18ac4c707ce214407e880716421e7c2448767062912263cf865709be2c042448b05020614dc2b785cf14ca0e045248abe909f18843a2453796021224582848b0046007c23284990e9a1dcc32b808f09be214c58a868d0ed214dc55f83810efa253c42788fd093e12942a480cb01aa283c0ed817c89131d343cf865709be14542c389d70fee290c429838d06e6190c3be84dd129e122442788fd093e12942a480cb1ca5131e1f3885101fa007c00784df11ba2c644038b210f3e452451d89f50e761d1c3b387690eca2c0455f8b0d070219b43be894d10ae240c54787f710a60dc4328840d098e2c1428a89d701ee034c7cc44c78206122c2634a8f8ade161c52d8b0493eb452451d8a3315ca47b42b08155141d271e574835087cf214407e84df10422bc43cf8a3307ce237457a83b7151e1474295851116aa27c45b683850202122c46487f710a60dc41ee83db149e2acc0db89c7064a1cec328840d13ea131a464c08f0b9e176c4ee88c8938f23744f88b55003e003c8f685e70ac228a407989c6951f0f9c46e879f151e179c2ed87f707ba293c3e78b3b01221d945c9866f1e96064c86c4a8f94662bd47528a4f1f6a055451448dd873e2be2255c017084a024459d8ba316da293c331840f1fda06247a943e78f3e11940478023003e0f9c3b286910d0e214c2e785db0b0e1f2c3108745093212ac464c19716810f9e3cf808f07ce14a428e852b0d1a2d544f888530b9e176c59489dd02fa1da456e8ec490a71e7c2338a8e87cf119c23280230042007c00b8b090d160f9c499864314850f9e5198af5076e1e7c59b873b0e7a1d1c3b38769227e2b64559832510a60f9c2f385611d4a28a47e681b3149d214e2c387f706e613721f3c37b16aa023c26f8b6d0a6e122c59e88c9119a213c42988dd11fe0f9c24f84a5035e05b40658b4182fa28a259ec37b011e0d4406a8a2903b6060259bc79f062a1e7c23280910046007c59487f7162a0f7424c8a4f0a2a27c40db87cf0bce3cbc0c98fe29653173c3e74b158f3e290c31f874496131e7c30886970eba147c28984990e892bc6407882110a203f4233801709be2ef41cf875d0f1e1a54345852d0a3e144c5778657168210943788ba913f22d745ba8b9b0c061d5c245840f0202131c85889030df6215c492861695df1a443c74aed889a11fa56ac44f09012b262658596958b12a43a24a93879e100a53ec13b01e127b60a1808493c7090418c49cb8e821f3a428c0fd10a20e443b4835b043e085c23386cd14fa1f32428c0fd08ce11940118021003e21444e589e3073e1d743c7868b0f3e27b424c84c9151f1fdc5218a8787b61bca4e5c9b7152603f44e5839710a200840078b65151e0f441fe833f04662a1a549c0fd13960e5c4288021001e2eb45b283d107fa0cfc5438a930465272e4e58b7d15da2eb24e5d1eb1396207c5844a8790a2024c1d880fd150e2a4c4db8a8f8eca03f4233846516ca272c40f879f16122a3c3e74a938f6203f4233846516fa2eb4404882316ca2ec458a879f151f159c1cb83d10fea0ff41ff833d03b21bcc29d8535048a1a1c20d8b60950f2a1c549881f10462a3c58a8397172e0ff2549c4670d9a2b645c98a93158a2eb2547ca870126272c40f8ad515e22e3c58a8a8f04060cf47fc8299155d2a1e23386cd15922df45bb8a87158b080c54ec6b9201d272e410882316f912f64e584bc90a31d9c42885630f9e29f63cf89e294e72d9453949e3934e26fc40689b290a31d9c07e84670046008442889e30f3e1f3c25489b713db0e7c3c7868b0d2218443a249e381fa119400f800f13c612f41cf85230a4e14343c780f10b2a1a2c54e89ed23a62c224f1c0fd08ca008c00b839714fa29cc29185270a1a1e3c21185950d162a744f68ac9143a278c5bd80cf1f092a7600b802308462b845188b75168227e45d480cf081e3e124f6c80d13da2da456a8a25019e15c47c54a7d803e003c078852714e72e045de880d1759214600f800f15de29cc078850f10a129ce539879f16c929ce3b38aef01260ec43e68b6501fa0e5c2338023002e0f443fb87f507fa0cf419f86f30d9a09143438b61126614945398a7d103e269a53ec093155e27b45788a25151e0a640678f7294e72b2440f8ad494d3153406a8f8894cb1d348a5877d1ed6240a531c3d107fd296e081914a93972cf45c448cf95c203545ae485190a22d9207ec0fd16510f261e8825787320ffa0cbc257139503f607e81970792076c467808f02f528ce1eb8e74919f076c04888cf034a1454295852109be032c072813f14661d343a78ac49467296c5398a6514c629a4519848b020629f44278905129e452c263877d086e062c7364a7d811e23f42518549030129ce52d8a73011e06042a4856114fa122c25188fd109e253c7bb877c94fb2dc44098b6894e7023c0c085611e55233e0ed808f0b9e) (ReplayFast.packedGroup 6 0x1664566859481fb039c4dd88d1035e0c54481846701fa1bd425e40fd932e06fc26f8315035e234457a896b01fa41cc0488465034a165408981a307aa0ed42b786570f0e26fc4c989b70f3a0e1c3ee877f12d33dac4b444bd835e024446881a508ca0c544b58595037e132c08981a306e2194c0d788d1062a240c4df898b135e1b7483841bf862a06bc4688af512d603f40d7809108ca06942ca811303460f541da856f15ea269c4cb89bf132606fc0e0879d12f625dc3ee814d12ea279c4c740fd8ffa12f407e916e92d7039c4dd896b11a206bc04881a50b12240c57a831508ce27844f4907310661bd44db89771346262c2768ae493d31ff48b7885092d706bc04888d1034a039c4dd896b13c3176407e907292d70c544df88d1035e024408381a307aa264c3ce80e713760ed40d2856f15ea05344f090730fba174c4b48af112d625ec46d898e93c31ff458688509207024c0488a3691a30c544688903132e41cc073846513d22b442ce89bf101627844db89bb0a2a2c324f4ca5514a6202c07e8a4f161a2782481c8d120e60c54232859915a2291451d881114a9234618a8465161206bc0478ad9119e174c0c043159622039c0d789e91d4a23444d989bb1052240c18a907291a306bc4f48ea501ce234441485dd15a2294a468c0e7137641cc07e8b0d11a226da588c9e9035e3a944f08996920706bc48185fe961b0e848b74ae5812602445724b098b322b62572d0351e720bb483d4acd81220f3c08981a293e3110c23f40e781ce2b3424249e993e2265a073cacd134e27a40738b0d12ed039e56c89e9159a269c3d8846501ce221c2878565133e152c834488788ca221c1e8859481cf2b6458489e9159a06bc0738ae495b306bc04881a515b12c360d781b912fe2bd4582c3cf07f5039e1cc8b0501ce0532584cacd0f6211944bd856915e12c160118021001e005c0858cde95cb2b344d387b108ca15944cf854b20ee170483a49e9959a02440d789a70f6211944cb881d13e227a40e081bf20e620fc0d28af512ee25ec2ca81070a362b940a64acd960a2b344cb4b05960a06bc2004b05959a2c144cb4af1811e2bc2582cb05035e023c4bf8ad10ba606041dd897b02aa264a582cacd035e119c04980911d4a06942c48b050bb226fc4d18997079e20e40d189b3136e0dd4083830f12ee262c37a84ed0db641ea582c1af159a2ab44cb4af581222b761b7836b03452ab60488aac959b06bc5669073100a2b7475289be95bb2b744bf4acd8ffa2b7456681af011e02444bf8ea5034a176457a8977037a06044bd4af5835e0244047810703460dac0a68ae512f62bc60b081631dd92b96048810703460ed40d2856f137e263c3cc87dd11b62b864b5896895bb2b341ef81af011e061c0c088ce959b2b342e99073103626ca566cacd15b325fc568c0910316062479d4acd835e024475281a50ba641cc40289be9587064c0ac4abf86e6100a55cc1dd0801263e048810701ca068c4c783cf224e265a556c3cf08060dbc0d14a8f8d2a469252fc113091a136251bc3d9061e283e1ba81a293f323a44a5887493eb02ac003815892cf3a944bf48e191c2238c4b349f1835e008c010800f002e02444f481a50b260f740d18cdf134e07044bb49e992fe06ec4d349e192fe06dc4bb49db827e02124ebc0d306a123564b588d493a70f6418749038ac2233e4bd8a3712fd2326048808f1db2064c75b485781260ec2428c99714be26da3c5c2450ca112ae10f86cc81fb26cc42880fd0a3e1d9c2ae91ed120512262ae81978ece12ea07ec0fd062a0e5c42881970f3e0f441f3d1b90bb60ffa0cbc0fd062a0e5c428812b08ce024c011801f002e003c1f388dd032e1da45b1885307620d6c07982170a5614540ef86cd084610041ff87cd04d60f3c39f86510f16201c25541978256215c048801f001e03e40cb85e70b9e06942448807119e252452a4489812206945aa8ad9149e03544a44197803e003c09580f910ae065c0ef8acd03ae077c2f885db003e003c09580f908ce137c4038b5d0912233c52a87190e3623247be833d0de90f9e07e83e70d22240e7bc89b690af28a44038a3090a71d941cb821f06b50f9e32b80fd062a0e5c428812b003e003c26f83e7100e28c424481df10a603e43b4835b04f61002429c08f16c6233c263cf5902c23b1a244cb5d0e9a28c400f800f01e627e45b1838d01a22b844e3877c87cf04ac23384650126024400f800f098e061c48186f110a60f9c0798b6310ae1a54289859d13a623245ae8b2509122d0a4e9c4670de204ac5088a3109122862464c9d3129206bc2f889d7032623224ebcfbb0e0e3e924e9c0d101aa274a464c091011e3c9475a85e702d23ca242bc01f001e03cc0488bbd16aa28a44f888c910ae034479681931f75240e007812b0122007c3458b551452240c07989f1119203447cb81931e4d240e5de818708ca023c28a81df16da16742bb85379e0e05847f144c78122131c3458a4f03ae0f3c0d281a3020e2322263c00f0256119c0498091003e1bc41f3885301e62d8c29b8ab913f22b845ae8ba90db2131a29bc12b10a6215c29b842b0d2e144c244801f001e03cc4f08a19168603447ce48578db61b5c55648538a5a14ac34b45378256024400f800f01e62d8c29b8529149e23240eb81a48a6f007c00780f3011e)))) (q (q (ReplayFast.packedGroup 6 0x218c47751578d42455a924c1930155491e48a857aa48b014c0e68199032a2bb404152438f861d12920c7c70d95441e1699106a43f0b9c91c887310ce22d490f8098912b225445d829aa47f0e441ae523d8f3e1fea91dc3d70f561fea427c627109d48e61739158a46f209c3e7523585da45f2919c05f05e64682918c0b700b60dda883c03f04f20d0c83a834905f2441c8a9c14122a548be31486cca45b07b4155522b87a60eba914c57b244f2464475522591ca2162168c04305a20272911c2810105124624880c8a4430164042521f800a0a6a90ec7e70b293ade2f98eb6a43702fc0b38158a4331eb41ea521786ee485608681110055484e8aa80aaa423224c43b80aaa41f02fc0ac520d90e602aa905c5690ad6179c25c520983d20a6a903c2c71f6910863218420a40b132c210520387260d6a900c85911ca10528ffc00d016d47f681a8082a3f7012c8bc51f988c61bc28ccc1ef233147ce2f98538a3e31d0426c51ef85da0a6a8f5c1eb0055235e46b8974a3d3107401551e78c72105a8f2c4170dc2478e48d88eca3bf00fc13c80829e5b04dc79651dd85fe46828edc6430de5475e02580aaa20f441c04151d5825a04e41bb51d38c8a1a628ccc6230c7e18428c7c2ff017544ee02f80bca27319141284b378d5a2d3459b82a8a24f064c56180070155336e321842495db09c4141837694cb017c05b419d820e06724b1c053233125862728a6492bb17bc576495b81262c224a5c16523c52516047918e927713fc66d49238cb644ea471c65b227123661db91268d5f024c35748d791c6235a445c8e3111522f646c88bc912f236444b487b91b221ea005c95d001522964ae88a4920f248c48348ff924623fa494c945125124d64b18960924f258c493490f9276243a425c94b109524364a5890c91d3252c474484792b6211a489c95b126921264ad891280172124005484b9096002a423c847001544a604881a494ab0f1c52a4acd892a2b32577c39f15dd133634184cc8557024c15542a581260a92214c407085110862038420817b024405e4da9880e44a2669c38719a50aa604982a8855b024c15642a781260a9a24cc4090931028e04780a2813b023c04e4427880e109a211c4070845184620586108177024405d40b7812202da04fc08f013d143e2878da8a3870b348e14da38d22368a8d4c08f2351473637191cb8afa457e49c8919927624628a5c22b0eda2c72720c7d91c813e2e2a08f8a816b04dc79c828304e22bc405a81e0927b0bdc1bb491b923624f2884c7d90dc502d6578809107da0cf41bb805b0169441e1f99034a0f70114117503580aa40d283ac3ed05fa0d1a81ac05706ed2d360498b4c9683023c5a0502b8062047c03648ab915609827f6c08f02ee00ec04f486380da023646c88628117022c006808c9f771d943e64fb581261ab417a82a69ebf17a42424235809a3d7a116c235002608b205cc09100ba0c2c05c4fa5891e151a7c5c53f0e89234e229808485130a241bb436986d2238c4694eb78f0e14ea447c95d111d227e75b889e9efb1a7c34e86050ca93de67bc8ed102c63bda7bcc16102d23f4a5b4c2c116d1219e4ae88669eef086c1474f6f87ca31ca7b5c40908d13d7e091843500d93d7684387b321212da615782bf056a3b6c5b48ee09ea714f42b34f3b8f521fda182c30506ed3ce60298f2d807a020a795c7e9061a1bd21eac3d5075d3ca6091806c9e4b31e4636880918e9254e04782cb03da0aaa498c95312613bb613e813d01053b662ec8cde9d9b1ab437a4ec5803608ba75bc93b10bd3ad60838af49d4b097c091807290ff16b409181c290bb257443f407592962174039c075000201ca73ac37307f5398619b885d1296230a440c94b1101247e4a8891e9caf07b411846af88161abc2344e538d621abc3a2488d911a256c44c4cdf8f0e20ea5dec0532341263e29e898e9773014c01d80869143236445048fd8d561aa43a245338a6623f25dac1750acd1fc63f8859897631f9c37a40a5811e010c16580a4975b102c3a24ba38d5a2e8a5d4c6ad08d12e8e16591be973707b41154b9787320fea5c9c5f509092e3e09b808497130b2c8d94b7d8bba1212437c8d910dd2dee00d91a096ef24ec44f48b39166256c45f4b7581222d0c00680b696e314f43f385d30b312da618486ad237d2d963b387cc96a3023c5a84b5d81222d4602980b6969b1ab41564b4381222d060bb809e967b00bc03748939276224a59bc1ed05c52ca676985c11e052c9630a9014964307b41174b1587e20fdc1bb48c592362312588cb11162a16a42da911a962b2c4488385a122112c462d585bf0b6e440a584c6a708d12bd60438085073a0532578c19503320dda572c23b22492b661ce815095a3118c2cb4acd821e135a563c3d7158d2ab63d287cc94ab1e6440086db0fb5294e0728a4f87260d72522c0ab146f01b4438c87112b621624f4c09113c30dbc1b581ac93473d744db498f8baa15a24bbc3d5075925ae1e883fc91a314a454744bd90d201bc18ac94b10b904ae0aa897e81fb0c3c12686f081cf039c4dd80fd035e100409580fd035e20ac0df8ad88257039c4dd812b01fa06bc41b8aad12fd04ae07e81af15a204ac4bd81b515e2269c2e9840082572b4407e80e7025606bc0df89bb10561002095c0fd01ce04ac4dd41bf88ca) (ReplayFast.packedGroup 6 0x4ebc747843721494ebe217843d1d19384e9d78e129cef097c12d8e76a7730b0415f8edaa5fb1d3c97e53b792a225029dac6691af14ca699490baa767012c037514f80c21092876c04501e13a8623a8ec69d3f385c8464e259c4a3a7c21984371d4d3a7e71290ed087e3a7a712c42f087a10e47504e1986664c7c8ac4e1788da420a70ad27f1587453c5614cdd99ba24ec275ce1509d6139c70c4e159c2e13cc712493b89f224ec2768e14a7631a145b05317808a4c5c07953afa75e4ec433e866f1b7d4ec69d78dc90cee38e29d7c6790cfe19cc6de53ad8c7e3e2a9d5d0350111384e9d593ad1c1a19d470953ad8ce219ec70753ab9b6236cc3368daca75311d487053a7830e165a9d2c05f12654e8e01d8084a743013c20b4ba981262ea2972c2eb25c9044608881070109459604280870482459275ac085010e3ad412092d0a73f00ec976539d8fb215f2437c86f127d4e6e1ce8290a73313049cbc04f08294e562228480a59f130496753938fb235b296fc04d082921f608d815f017e036443e915525bd4e461298b3ca71f1124044851b08454e363fc87f306d61ce43c8538b8d2a148c67253898e961dda9c3c24d0c9d1406034867f0a022cca9c2c02b048e0dda3d0c7a10f4611a29c1c3a10a3605429c0c3c70fb54dfe32d9124a6fb003400d8232861b0c349bdc19901754de6225805919b54dde0bb8566a6eb210c420875d19c94dce2f58484a6e31d3c3be536f87960eba9b6c05f23414dae3cc87daa6d31d4c1c289d6a6cf0164211851501090ec63b487a5075e0ec41b583d323860d6a9b2c4f10ef54d8e3b48a52a6c31a84367535f8f3e1fda77bc53d08d12d36235846f1ded1a0631c8680909b48645a646818d022134476535d8f4a0aaa9adc2f1075d4d661ee87faa6af126493953558bca4caa4a2c04312892b46568859507ba1fd29a9c8b111954d4629e8596a69f118c36648ada25e249c456534d88c6159a9a5c77917820fa29a4c5d324394d1e020817901394a560189294a68b12a42579274a68742349a0c177251505160a2813306ed484e9098858a4e71b4c36687a124e54cfe13d82d306914cf62378ef2a677420c99cc46f1de14cde3e385ed0ad24cd623186caa6671d0c359533183d2002a997c87b11f5483605f920c811b023447d532d8a7a16527b9c7e70b353d967b982b71ec94cae3e38564a65311bc77c532783d2081a992c46f21054c8e018831525294c8619880af263f455445f531d8ba615a298dc15d235d4c6635086f4a6131db49845317818a0dda98ad2d30672041c79c48d3827e234a900c43524014c4e49e9311833e02da987c01901ed4c363028744a61721ec94d5309844a0d6a96dc12325b54c1e3f386f0a60b2d441ec8bbca60706845a8530185d602ba4b1c059084a258c21152ff80b2101c2248932a5fb0e043bc52fb85da4562908c189009e02fc90852f990e6223c0ac52f78a7a132c97b84690c1610a297bc4cb25e6193c21452f58ad2159c3b387a10e891ba629e84cb0b9e10a43748594a5e7101c22389328f5702fc95d43d78f560f5c3fa52f187be0d1a8bbc2ed22ee47ba977c9350f6d4bb616a91949b4336841f4489f913e070a975c18f0b4e4a9a974c2c7232945fe17681e9057245fc8ac52e7809a00c421b91e7244a4a52972c189015e1b8448d8878a5c700c4025929525c321648aa929ca48f223c9234eb59d6a021296fc18923ad4b7695180aea5b7012c95452d991d22242906c04f0312002c90652d380a624f457692d2a5af173c2b252d586ee4b4e09e8f388513044c26d427584ea0a22968c147026a0dda967c161031615ec48a8917111e23a40ac8007082924f605b893d23414b36185830d06ed4b2e2569274a59307b4166822ea58f04fc22a51df80a6477a182c301060924f61ec893ca58b00fc029915aa587125426c5201846a01342609200a58314f42b252bf842a00aa95ec36b034d4aee0c5815895cb17942b248ab847622ac572490589161314251888912090ece1eb83b2a57306240ac92b7911a070a95ac189242348440ac52b3827a40d2958c01b04614abe1769267255b453405752ab880e4612954c18f0b5a4a9e94d92a583864a8e5bb8876a543018c1bb529f82962f1294ec18901554a6e0c780aaa53307b4162822ea52f1f24259856aa4b7496c3a2406d8246012c0365295823601b2949c24106214a4617380aca51f00ec04f528d85ae010c04e528b85aa028a944c88111214a1e3e3916ea50b1d8c1ca8790a44700fc9115283898249da940c2ef054d49fe0c980aea4fb03c43b780f287ab1e941ea527b83362d7293cc5ed0ad149de31c8412a4eb1a94939c6a30e8939063ba8e40a4e303c4079876f06b549be0f98630a4db08ac117862b06b949ae3e386cea4d3105c17286370de5499e15b91ee922323a44885265898210528f7c1e923dd498e00f80f2a4c33e2c3a286a508d1466604886a10c5246628edc6a123b5497e8fd925d90e201aa92dc0c7093141ee83d835ca4b3105c07dc9f922b103d607d801101e946668cc9250a4af15041d752558d4e0b24153524d8c56189492652538d8611a28c7d18f05fe02e40cc819515e244ac1f98346925f24bc4938618a4a31b2c7b5c7c90f823e2c7b58744a49f189c310924d9f1615a42b387c11589492e0b2920e90c7)) (q (ReplayFast.packedGroup 6 0x1b342558769043e0e3c3c989830cf626da255c46709560d22428c76f01de2c72095c12b2955079e0b081691fdd04ae09581611fa104ae428876f02ba3afc048812b03ce07842ae85d50bda27843c889a3213904ae4288b85095a057475f846708ca003c049801f071e04ac2b4927113160abc81c82bb21361f04a1d86cc9317003c75f801f071e11942b4927103c60f3c3b7808f0126261c4c583fd0f8e0b7a4c5c4670042003c00b801f07f20b4c19d87910f9a1e7c4df86f5136e3ad44c589b30db6202488c412b8776075c0954b8590a21dbc75f8b1d170a057404881e703c215742ea85ed13c21e440b289a31f6121460ae8ebf08ca003c00f80f30ad61da45b18851170b05840b28f5a90a30574232856b0ace007c00780f3012207842ea85ed229227843c8816510a23ec25a3cb59170a15445a34ebfa942529c0728ebf12f53b5645782609d7f05a476a8ebf294e039407584651e36159c2b588571fa20754095c12b13253c6e23790fc9dcb1da41ad4ed5a9620584a504ebfa94a529c07280eb011e00840078017003e3afca588ee51daa52bc0ea8f19133e153475a4ee5a9623afca5294a701ca03ac0b48ee5295e425a772c091034a52b47f74ebfa94a024408381af0346529c07283d907ba03ac0d294ad1d7e05844bd4ebf88ce023c04980911dca3afc78c8163140e0bb437a8f1aa95b11942e88566a94b023c77a94ad294e039404894a51e7d52b67e8808f295a3bd2a58d4a701ca25eaa56d4a701d60394a5794a701ca52b2a57c4650bd6159aa56c97b295705a484b54a9862a01aaa53d4a1294e05947c354a7a93e25eaa52c161294706244fe549f811e527aa50c08f1de9527e0bd81db293e060a90fc2b3243d527e072846507260d749b1876f0ac92d66a4f854d0a9e2d62a4fca150a9628b2a4ec40708124fea75ac9a9134e00aa4b5c39b105e25aa088c3d9010a021c0888eb5027a09041bb549b8802312a4edc03d13b552668bd804f13f2479aa4bc44f285902ae055857aa92b21ec48e531f815e4c7c199549388a64382a48d1ef2099523e0f49170a91b09bc323915ca91745142cd40c1818203fc0ac548988e6434aa43c123087e01caa42d1fb05d651faa41c04316815206173929128ff4c7c198547d8e8a23f42058ef6a8f74a8c8eb545f8086027a9d2c4072749483ea2f90d296eb057c907419b83362dd2a3cc39306b151de2f78480853707a415b86e1117a0a6aa1cc05f2871481690290da8dc71b8c056547589964cb2a39c059010d51c602791e6a8df014c94781cd017951b60209194a8d712746265469893a140aa33c461005551962608c8ca8c70bfc9b6530b858e4c2aa30c76314a5517e23590bca8bb14b48d14ec5801a3b12371c87912361b8aa2dc01b0c5e1092476c8ed12361b7a94cc03f253124fe37088bd917a24faa2cc44528af016421254558c0a1932a29c5f1090102ae48e887b015551462398f0aa89f4894038544d8312056aa25c00d2329512601d9194a88f21dc48c857ca88b013421b9197244a479aa21c053050609c457880bca88311ac86952dd83124b740e3543f84da07ac115543d818a04bc07b543b8c5618943a251cd816e46840c382e5239950e647c88f1123621242be8579030e12fc05e842905ca18dc372543783a22992a1ac2ed146d0f061e08368a5d300ec97454338e3a11f2916c2cd245950c631482d7230149a6027915511ca49a4056530b85e6465400691a091df4e64027930b11dd50be21a804d098248a420a542d8bae12029b3c44f00764d9c9ca542b80a62ef45a893051d694e9e4729155009e4e5c05584bf274d50a62f1847ea84f178ca12c4410901105e0268416a8471744240542187ca170c0e542a583da0a92a0fc50909ad507631486d2a8370214211810b15e950662ee847ea82f170421d812327ff4ffc23e541583362992995c53d0ba64caa253c53d12b51286253872f0941504e1c0877aa3e71e1c8f952a180c24a82a08c7d90dbd1fc63f88654a81f4a8c0e34025804a004c07b540d965e098272bc2df1cae0b8aa05c48b094550261e781a706de0ffaa03d0c91d3210ec85e5405811a11f2a01c71f08f950062038468a7ff023403953fd80be108a9fdc10b09b14fe61b9836b02a14fde0269264a7eb14ac0a553f3924e253a9f8cbfd17e213945f952b1801a4ac29f7c2a108d14fb65fe84f117e94fae02280f727d3009411853e7a562020a987c03d261e020a9f2c11d17a54f8e5e28be901a62fc29f0c19323ad4f7e0bb80a2a7bb14b458653db8b164f661ee87f8a7af137c26b8cdca42707ac22f8465007e015c015503185a64d826e9c04b242601ba6e8cdd11b9e19b46e94ee7a0623b9a9eac2c31ff30aec7fc53d3887610d485253d1a14e10c485a5031857640c2850ce1721414f3e21a90aca79b0424082802a946f012c51b80aca2a3309c33d8ca0860f451437a430386060c1c1bb5127a2a2455489348f7912623da732c25b04b239929e5c6211f154f2693f8e1510e6000c43380989c97012c0278e4a83e707cc7c553b988ea418623790bc9ffb19242144efb9df641849dc82c31ff9418683082bd201d3bee77393b91df54f1e086802aa78b486415553c38f8a1dac2b640a9809602a29e0c6b721414ef69de846d277f11bc78553bda17a4eee23a8f00a75f) (q (ReplayFast.packedGroup 6 0x56769b6824d29e927b601f89ecab37047c0b380d8ab33031c25a559785b64f7aacac35501e9564e2128a650c8e06640ca827522a6022aac8c1ed0559563e41591c4ab1b03ac1ae87690ad9562e3a087fa95e30244203936d14ca06645789385049a54be5668428828300fc0a0952eab130f341fe55878d0a10a27d1c12302363e8aac2cc73195a51f61e887f88f8b1efc3e2947cab071c1c66c5581831615f2abfc5650a1a20eaabec64b085155ee3c386988dd3101c37455798992487298ec53d26392c8602182cb164155de0bc856a8dd31ba477b492f8c0624bc31e5575888e1092ab9c37306ea0c42ab8c2e918a155be1f285c5039155b601d82db232955ae01e812f018a03caab4c27d04da0dda776c3092341067e0cf8eecaacf1304aa95565820e0ddaab1c02b018a0c12ab0c12f018a045aaafc2b924115576184936c9ddb54640d3419f807e014c0cf8eecaab7170423e45938b2620faaaac03f04fa5552776ceed06ed55661848bbcaaaf169c2bd48a9917622a4993832324113b663f38ed8aaab0d541155553831615eaa7aca6529ea4db2489c6e1122622fa95fc05300be116a114c229257d55461168b630691553e13b83550459553689e84430c9d552e64f8ca10cc2328a988c05b2621552620384591339551e23186ceaa8b017449e5543891a12d2aa0c2fb033202f29e3d3c7011554fe1f98285069154f609b8f38aa771a9c16486ccaa734f1c9b6953785f6546496953c7a6da0bec532805305064f1c03f84250846044c8a353c785060a1c9b682fb05ee299420394c700a6258ca9184290c5e4f1a963c053007a3ce49638086a83f1234a0f55358d96118c2b25533a3be051c9895531827e3ce4141931380a64c4aa97c27d010554b60298b8ea49f179c927552b855648ac15345078eea141aa94c015005208aaa93c76d06b5549639c873f0c6148c65789230aa47044c1bb552186860d141cb8290aa3f1b3431887650d9d547635382ab245a49ba71ec6390e021f6471e53c780a60244576807f278d546e2288482aa3304bc79c55178fb232b2a52c10702994ad60b192b4a573058c95c534b865a4d2a7adc2ed1eb502261698088a2d311448b44ae987022ba2a26c16328992d1e0ae8b46a7a7204ca5253d1a7a64f429e7c43f279d21f6018887c9277046449d53658e9a4d92917c2d3245d45ae228916aa98b0f3ca6254bb89c252eaa5cc659297150f601e943ca87f00fca1f4ebf87863afa9b8c38126e14e0e0859382a45b1a9c91653dd90664f72577c75f15dd32ce6588c79102e32ca423c84710b201ba83dd07b0459545602c844522b54e3e221848281130a1c01f8629045a455c11781eb03de1b4c3e3938f003602229c7c44b08a6195494286988113022434d869f074219549c7916eaa27177c2425511888a120aa87c3e50665530e01f82810c5211fc044869f0ba217a4a6183a10e7a1e42a86c2810115542e4258874aa1316949ce55078fee1bd2499c40712652a1e54386f0a13700fc84d55058c0a1a1c89b550380760272a80c43b205553fe2f4847ea9fb10c420b52d78a7a4b5a42ec0071136217406c54fb8b5a13042bd54f98ba212125c7c03d171d456e01f915a91a700f402988d2a9ef2d745de94f587b20c42a79c629045d27b602989eca9e3050c22a54ef8c7238c2a76c5c129d704740e154e9817e38561758e14a83700ec02c844526ce506aa73c2cf0139539606e802aa9c7155c23454e18d4e1b32a6fc4cb088e1082a6ec04b25354bce02f92f2a9b711a45d6c4091759536622084828f57057c3d54cd181aa3342a6bc6ad0551535637986f707ba1aaca69c58b0fed53463eb86f0a99f1a9c15340ab831e169c05554cd891a1352a65c42f23cd532621b91e6a98f014c8ee52a7831e4a9aa62c1d304ad530e28a912ca8270a7c1e98e7891af0f0c3ce83ab11ae1f6a574d41315d24bf28ffd1ff013d47ae203806323d51bb637684688f731e6c3dc54c18ea21e6c3dbc6b70f6d52fe3ac8350a96b1d44a5a54bd811e3de2a5dc57314b503ae3b780eb149d527e072949ea97308f436c9124837f11940df81d30b3152de1c58778a96b1b043cd87b6a9670e2c33d877ea96312c41ae49e187862782a57d1c712bd03f62338093012203f418954ad8be21212a55c1010249529e46a91d0918f2354463534b870619ec3a7882126954e2e3b0938aa94b1d2433d8778a9431d541a854138e9e0d3a956c38f1dc945f641a839b22dd4466072817aa13b1d3ca09509b84f208ba82fc7990fb940e657087daa017058c96e4fb1926a253a7add2ad23dd02a604780a91e053cfe1ed935e9e3727fc33d8a289d7f1e743ee4b8587221db410f835e93c31e742ba87dc9317110c66d48658ec62192442c39506b921961ca879290af0e543b1835a89570b4c3674209910a28a20abc7f70de102a60488f3f0152024c81c412b88ce023c0498391042e0b841ad876d0ed21b2a054cebf025612ac4c380a9042e003c00b80831d0e00bc04c886522aa45f4173905f05a611d484d40a98126023c09584ab130e0b8416c8ebf0696119c0078017201607a401b809910da21944549155040a0824129861301063a1c365804b0ed2215c423835b1326055c1c780a905ca0d1a255c2b720160acc82f82bb21360abc233922f2132119c91786cf1366) (ReplayFast.packedGroup 6 0xd60e28bbd05e60b940a380351fca3f1c31c82b7264e1c047f584731ebe3f8201ac1c5177a0bdca638147081a194c01a8b5d030e0bec17982e50586024444b805126222bb4b28863901ae1214a7c8585129605f45118d211a1e35e423486c50ce235ba06bd4f92911014644b96510c720c6c241842b00a2411499384730e02430c7af90cc80a318e449f9209264e22dc45c88b50e0222044748b77126e49dc8f388a70dce130c00380511f2e05ac06b493fa396412244bd04b218e0adc90488b9123211cc86894f929f64362282c5b11ff107160e28ef0869b554c44b891c838b11bc809846f0a0a014c8d082b705e6410a06cc08306da529206bc11d01ae03641a684e1038a0ef46d048a788664a0a282c5051dba11bc8094505806a051c0298ddb282248cc9b6846f1d8e3c247698ee32caa1c0c0f488b7127e229c4868637084a10a42158449097e3c0c2e0811d0a0a196c3348206a823376c0a3805328223c2477f87030c72468449fc2e5127e5952a08c46f1bb54c9e49f92089bb73f747c88ddb246629949b69043030e0b9490488b911262dd26edc147058642f401a80531bb646828e5c4c129f6489c93b4ff98fb2472ca084ddba176429431c8f01298e0b9417982f72086194c90488b7116a229c474893708e61b8437390b70e0243047fc92771bb6590c85c4ddb8fae13042b890b50bca58f419d8dda9ff319bc33e93269bc3482431c893e858737845de82f305863fe476e42c385864f1e15c8ee29bc31ad40a38153278e2ef419c965b2cba1be430a8de0a78f4f1c9ddc46d27754f1e0a394c7177a2d7417b82fb2c5a53bc22293c6ac5b113cb1654ef828e596c35a81532cc2597ca638bbd05ee194cb2e86150df238c4a778ce90c7204747ed566188ea3c0ab2fcb5d294a0e840a38bbd2cb6531c17b86530d6a054cb2e86150df236f471886691c71597623a8f08a9df3e647c7861529dd596e23a8edca8df11d47784e17a2a60bdca374147828e4e7c70b908cacb317042da8fe09c2f051c029803b22d2385ab2bc10b09b5595617282f324123b8ab29c2c3200d594680382b7206d051e778846f2ca104d60a3813512795946a8d9082ac9f4ce47804035806a3b1c01c8edc806b00dc01a8f66ac9b2ef45ae944905f64c52b25c6390df21b82b24c03b28860ce48ca52d182fe17440d34e2985ee0bec9684e2785e649526dccdb91c4e19ec714551f88161184a8f56478e024422b22c88f122a15f2b21c7c702f64c72a8cc483089e54645ae5551ac520b4c96284552aa24db2b20c6cf0da61a8c318563f96ba2ef417d94f92b721214b1d803d1e720a0c19c92712c82157c07b5519a3be09e416981072c6a0d22a6dc7c10f921b1ca6d49cb8e7a272a209c4c108254b56a8c92d4aaa309e4b1f955123be0bdc22a8a65020e5812a1ec28309625904a1e8aecac83549c77286d2ac7f477c17d82f72a3204f41bb563d8bca1f1c420563b820e069ab1cc12f0109381e2608e06a78f4f1c9fe9459020e193c3a184d70b121202b1bc58909ad587e2d8961eac331cec35953d5ac32420a2dbd3d50b6d58d61cc814ca2971dac25a87430c6140fe0259294a01f09e401f81ed22964a622dbd03f056e403a283c5b70a0d58ce29e8ac884ef09dc1358376ac630164222842295ab178c56a562f86ea0db40a6562da5a2022ab15d193241158a61699550ac4f4e141258376aaa309ec3149551283958761b6961cac4b01642228b8ea6bb4d74a955203803e003c07c920301e5588ea00845aac431b4c366918106920d0c351917d227a1a62b0fc5c52229574e2e895d2ac3b0dac18c561b8eba1f3ab0cd0910b8a16bc7ea525ba52e15ac3e0925aac2f118c2b5561585ca4822b09c3cd07fd584622694289ea717447a9416982d23fd2b07d34f26ad58362258422ac1704bc8fe539d83264e72b04c18f23154ace01e80872566022ab03c3a10a5a0532b02c34306920f348d68256ac074a143c8875f046158061bb95fb068e57fe1e886f4abf70be4afd55fd889e456a963d539258d51ce2229472abf70bf41bb55f9858a0d0aafbd1590db24e82afac25d264d57ce24184850bc6116aaf8d16f0f221d842b555ef888653faaf6c44d285957aead08230abd317bc24255e782462912766c2f51d9957964199284abc7041c0a44f258fae3c944058811193153c604194f1010d578647292deabbf151c23455dd890612142f8845aa81b0e2ca0655db8c8610848a786f1150e135c3a087f6884f016421355d98e821f2a94cc2792531575e27c877c948b012c52255d5858a0aaaae9c53d274d514e2269452aba3106c66e55cf8c8e1a62ae3c7610a4e338266dc64319b6453cae3912aab9b17d424355cb88a2121aae4c44b28e5470609b91c099b7190c66d869d229e018c3c483772b8f0bf43f486f6ab8b092c9c24ac5895e2b12ae1c7870d3d570601e811180a62ef40888b5ca583174496055bfaac2135439e848d06b650f2578c053028200fc93d8af0aacf16b4ab355bd88c6126447e55bb8892258aadcc0c5034d56de2f384b10ad956d60ba856cab670f940e555b1881607bc01555af8b660f940e4550f8e2a543a7b9c5d91ee556b61268652ab57137429852bb82c24aeaad4c7650c65569e4b487daab4b1ac415355a3824a14cca0555a1871e0ddaacfc5c508f9))))) (q (q (q (ReplayFast.packedGroup 6 0x41c08480b68b4743f488985a3220144563ff8c76a1fb16942d790fca1ff2c4488a90ff0b76442ab21c6a30c2158fe1ba836d029d124608680e1092158f6389909094bf14f490e8a5f16e158e63859179265e11f2b16d1a107b202da1d5c79d075558ae2c18468ac431f1c9b055fd82e64a3aae0cf9b093a4322001c04b03124ad40018a4490ff062c43f55b38b7a56caadfc495021e0322ac6c5e3090955863b08790aaa730ac60f8325183155461e8954187961ebaa9ec05f084954e60ba813b096203d2a9bd14d241154d6169827b0c5208b2a99d32f25f554c63508ef6aa330a3404154ef887600c408f8a369853198433d8c28a9db10f48c354c9a2e20ba4459c8b30661531e08d8bc8a89f1fec41d4d458a7a15aa66ac51d096906e60af94ec836333540dc81b11a89335666a81b51971510e01c920ca8830bfc35086f2a87b14ac0a654118a5605429e5c0f3072603e29ddc62724c14cce13d82d30c525074116869f0f92221298ace9108723a5a44fc43d0876431a039c89f00e54c4e44c81c2a5e3211442087890fd60dda96cc4d70e824cca969c11309ad4b46305864ea59f189c9e551e7852a5154317822e828f4cec8f3804125da46a405a933b23ce010497691a9028d23b631c8ff90e021f6447652c784a64bc2943d41d0c521a7caa79286a58b09ec3149620a3cf479c7e6528388d63f8293bc46b1d25492e2359086a3cf420c01a91e7248b10c474151e7a676479c98580351d063e0c026929510b600c480380bf0017002c0f49036a3cf251499d51df87265632568c5cf09922b428e5c46f1da542962f287c72a6a4d1436550a18f8e1b4a7fcc04d299138be0c596450f5538a62e2870708f9385e3838e9c9bb713049fb87d911d636e648c8578914758ac4514d6f806635ba6d0c473216d35be12e94449a4311c47f0493f88e2421a49ec437009a0974a2791e691a711d445bc4711e09229e23890b6912f0e2c130489588e2430a440c4711f291c0e23890168dcf4c2c81b4505911e1eaa141c49d17a5067e01a8e82826b11c47494089881a4f3c2198e96806b00d404494c7026a439c9cf813188de3c3201ac1350262022401a94c721ce42fc5de85052a3104d60448035298e251423a8f0c81130224098c03523be04c40298141127902263738035128a067c01a8089026a11dc8ef8f0b2aa238a45de419f88da04d60448035026a25147694135811204d401a86e70506067caa890bc833f00d44a295191e1504d604480350dce067c09a9515128a3bfa373c5051779067e0448035033e2ef45ae894505ca061c7848ec70c721be43708937069b223c5ba4283806a014cafe8134833f00d401f805322d204d64a28f00811311bc044803504f204d45de8b5d2a2a0bdc17d819f2a3211d48574135806a4b1485295390892554423a90bc811311cc23a8135081a00d4044865705062ef428295190699141601a82792a6d0d3606b90da850700d496284552a6642e209ac47508e600d48ef8053011204d432b856f081a00d413c91df258a595c22a8bbd16ba0a0c17b82fb069a4322044c03504f202245de8b5d2a360bdc17d90e1069b067ca8c4089a17642f404490b685071034a638657177a0bdc329803523be2d74083863904f2014c260893d074236e20f2c34d0f5500d601a94c7211d02d62369440806b00d4b2680b4828f42dc23890bc816b00d405a8147006a54e484040b58a0a00f4a9c80532a8204dc5c7953d016a2bb41419443248a0cf4adf95610a220792282d31126260dac9694147806a00f402986e71da6051c5de8b5d22d2570417d818725a63c24215844f26223c0c8e58f06828f1b9c76980352a72531c0a388d32a624b1c7848f07052a3c042d8818b0e0618e42828f0f08d63c142f28e2e8dcf00d401e953900a6531c3738bbd16ba45a4ae082f305ee0bec0c392d3262a194c215844f262211d423984850b3e225444090db2c7e433a44ad0c71fca4b3c86c48818c72310444082b71f82472c80a48819f8e472c82246e7806a014c9dd846f08e642f485b814711a64b1c8d082fb067250f214dc91929f5051e02991a1007a54e402982f705f64b541438aed08aa58e201ac053006a55040a3803b2c92385c041414780a600d4aa0933b177a2d7417282f305ee061c0ca915315da022c222814720223e3c77f904103d20adc44a924a828f014c01a954126762ef417b8b5d032a2bb4b16927b22a6022c2228289298e051c329818705e60b9414d8f091e063c1c31c84c1191d0a6e23988810c72225c453829b0dce3dd2453d373202d225e3809373090a17d486b4881a6e64342373d0452092229c96c924a89874cf485241c588de3b7201ac14700a6531c01a939f007607142618bbd16ba5124a0d811105ee0ce4808901d02a6406c2278653010618e437c8dc1294a0e8471886751c75130e0e28035273e40740e2846d2025071601a803b00a607145de8b5d28924a3c17d8339090a020c08392d0838b071401a82c3a73e42320e2c147006a071430a86f9273e054c65041c5a73e428201acef1038a2d740c38147006a406c7e084830856113c2229015202211cc80b94f92396406201ac1c5177a0bcc1728147006a0b0c241844520820adc90488b5126e11cc8548f5f29f242ccb2390aa858754448564035838a00d4028c44f0905) (ReplayFast.packedGroup 6 0x3ac0ef81d32d8a56d409b813b01ba03a41e583bb2db242244318e891d0e56842d091eb2d7a5194742486383be074cb6296d9211203acada813b01ba03a408c802f2dba39e484b9093086a013443193f6adb34dbc8a287ad0b3139e6b6c80eb03be5b14ada8357027607641c983cb2bea0eecad096d5049639e4b68854b0a9e2fc2b6cc39301d6077cb6295b506ae07641e595f52dbe5b641258bf519061544b688e799cf21e948e187d2adc3017405b56df87965682b6ec3cb07765b6e8f595a0adb303740748eb4ab6b56d4b6bc7a526dd16d62da8c25189e0c8c64b56d581ba03a407594e51d6a2684a4e897d134a13842a69096ada75b445fa854b17e15b465ff8c8b0a9a326ab67c05d01795b3623a8f04ad97094489c864b29e15b2620d84d8ad8f25344ab91c71242296c6068be10a9a1722b62c39306ba5b0e39c936ead8310a44ea56bfa11a0b0477856bd877603a406e91eb09ba1d049b7563f87260d740a4876d213557d60f58376845308a4a934aed87260ddc576963f048608fca72c0e929c93bd612195f49da33b4409d8ef487571e7446a8ae107560ba49c0559b80621274acd53a3a70e10a269ac1930b4234d2989c14300b211249d151278312449c9894427897e18dc213485d831e4aa442e94eaad7711d484656b9950e4d7ab5bc6a7059a07b49aed35d0d9d5ad635080b905fe51049d880bb0dea45243655259809e49623c6c78d23361d7436554d7831e4c0217ac2f529ad5ace10b9684a95713b4a5556b18ed618c2afac23f005554ae3028630a65b1d2c3368778878f1b6c40383c70ef225a43ef52ef9aaa13d46b951858f4e1fca573c241062d2b2604891849267173c29e84cb12662b24996806115cd136e53280b700b6136a801c39b2be13abe2b087d08e9f1d3c97e92ef129d3a063d6952a9ce73a0480195f51ce53a06740907d04b23aba740c25b04ba3a02b57c61521a15ab62f79424ad57181c31687390d655aa6203845aad4f423430a8702964b2c9486356a1ad423f92b49c6712d25182630481f4abbf1d0c39f8546a37346e4242460f805207d43a1873f0c1e577a6dfc6651b7d5a96b5296a71b7a196c6e056a78cea19a47185687ad0e1de2b52c67b0cc219b46dd56a3a76e1de2b50cfe70c2a3f02b4fc04123524bb4b4d569d8d161e2ab4dc93f21195a6636b9698a79f1b5489e441fa18e4f3c74b4115959a00ac20f811509b55a663ed8727128625c2306c2490c1a07d2b4bc6d921c55a5633b96938402406aa9bc37106d60a2a948d291056254dab48c1931ba55a3e1768df0ad1b1bd4378824d0ca15a2e1d4853aa48f00bc9004d358982491c90d4cd1831e53aa65dccbb01a2334265dccbb01a634d2257c4af25ad5a264988940ad0f4edc39348e190360fa447094c0ad0b0e4477254b1a50a0e54a5856838cda4e22b40c39106ed48f61ed923cacff1a148ce53c7842e215a76dc51b19c1271e3a789c725f92f061f48bc125f92c46405880f1b91168e2b78b110b4516de84685b7278e3b6a423c04d0862211a8b9c03304b245ca98ad3152cfb0964afac25f20354c567458e6f84b639ba95bc18b256d378e3eb8de2913f227c98a554d839e2c1249dc24d2a9913ae49d84eaa6ef17549bb548f8562523aaeac6252be90eae1e183aa9b4311bc6d055b783da5752abac1752b6d507602f9574a7a70b4ca0e52c387164f4a087c10f2585530e22894c2a85700eca1552f588c64bd2b3dc7a708d159e69ed8e63017559de2eb8484aceb21d412f8074a7ef10d49fb56738866526249ec033127959c608d93d891530ac445453778a7a4dda4edc44913b5496637a86f105ca18dc92c54698b4251a2b37c0b9061a48c295bc7ab0b62057c08d92b6acdb11c48464c898eea3222b35c5dd211159a62f89424ac9711049d256438066096403753bb8c424eeaafac1ef0c92590aaf3c44719b54f1604782cf0d4e465423480132789532616b86cc840f0afc10351618e0a5322710c6f1150e3cea70fc3e5212138766738e4e9bf7113ca3b407180e24584afa484d81223bb4356830900360074234884d017537e601795e6869b0d344394df79bee37e46fd881b1c4137e6400880f1bf137de70e8df7100a387aabfc32d182d311e6218c470d6e30fa8f1d1e321c243a438d906ea3c7478c836870d20e5478e38a871121c946eea3891e32c9544b62d09115832648a2702d1bb0ed61d0c25a4e019e0a12747634de39c0a38046f191149c0b201c40788011c09390e3a1912c9bc7208440588171c85377e19e83972b11373e6ef8dcf0cce378aa3fd47f015953ae2d694eaa5d705b497553d9831e2912912c435009a4fdc912902aa4f316cc3ec8c0d27b23272932c6eb049a4b42913d265244e53ea446c18b037222343d5521d8f8e49e23e2c42d11dd13262e9853d243a1f9c26487c52afd599e8ca80132a554c362a1854508c61f9c9b086cd0de21f0c986566594ca12042c493fcacc716142425661805e0262b2fc05301795976124860d0ca1558e04881ed2ac548a62609229272d3f560c384bf0b3615cc7ea565b8a5a4a12b2ac5190216106c0a892c30ca201e403e8249005559361cd875f2c9320e43c8564783be095c20083cd06854d4e40b8ae884cb0d3c9a98264ac8b417415e9006a203127484350fd9b0235f44048d668213)) (q (ReplayFast.packedGroup 6 0x427a6a5c0971a2739e484f4d1187260d6c04b8ca584f6422a33ec39306b60fbc13b839307de0d74959839306ba0374529867d06b603a48d691eb012e054465282252b8651dc5f78d0f9d2e42b421890ba994b07ac1a1822f049625f4114467d87260d6c529829185a23de204bc0eb0726195c148809710ca1d8c1d4852f0a5a0d7452983ef07f246b441a856d04ee0b446528f790cc7198c6a68d07142619947128d4a8cc7198c5138d111c4a19ac6bc46638cfa198c5008e251a1d3296a5e8a25142219f44ff4c918c961a840da86f4990332046488d0f0cc23442648c67b276932066898d7d0cca35ea63fc13b026e1172629c59b1abd126603c8a7284d712643d78744836b0f44ad0409798a60a441358343036a08948a8809698f70374ad894e5080e1942629c09704d63114471867b185319a465248e3985230aa04bc26b012e31144718dbe988b0f3412695a091c7025c13586570726238c6168ca91677199465348e3abf6467a04bc3ad18c2238c04b8c448cef0fb47bc4097812e0a6462940978cee025c5fe4a7383be504204bc3ad052219dc47182a505a2025c77048e384d606d414886570726084411282d313562e547098dbf1c72238c71294e5083a194432986a92c01238e1c9908d0e1a1c3c848908307f20524227814c8cef06d4529876d194509ae0da8291043e09ac651466f83b203940a4426b852209e4135821f041a06d43378ca1072605244d586570cf226b463d94e5083a29ca337c291043e06d4aa5426b8522087c0da839307da451caa541b5852219dc13581b507da5a020dac67705220834135821d04f20e4c0a4815101ba0394471866f0a561464b4083cf07a22cec5fe8c99192230440da8fd49677101c32d866d136647a4652466f8cde19cc3368c7e8cdf32043378ca891c70e4c19e865714e6238c8a382950f160f4435486f494e70e4c0a8852b13a919de33b8a730c260a446e38211067636fc63e8b3b29ca389403c841d2b4201941e780ba98fb184c78c8f1096772cec1c9835d0e76195c3098dc71b7e053433b8149089219441b88a7318f9371e59d82911b8e004c022963e9b8f0a44309822f03d62cecb024b6d9f16159a33bc67716d931f614883930422088c6df95a1049e38945aa802a97030e4c0a7915303d6426a33bc6770ce630b25b6cc810cea30825aac35d0e7a032259dc2910c2636fc1f695a1049a0d0c111824f03d6384c0ef8a730cae0e4c2428b3516aa0d7439e873b0c9a03248f54a738c260a4432b80eb0726005c007802108ca527c17a822f05a60cec7098dbf16760d745b187390ad652f40ef83ed07f21214ad08a7316ab192cb6584589677527c23384650522195c075839306ae2cd4a5e85670ad620dc12b87cd06e21cfcb00864e966b077c535c13b026e248e242845c85230e4ca938857124636fc49180eb255a0a44a3c80e508ca15ac1c995271356119c1ad873910ae0cf43798a6b166a077c1fc8a738fea29cc8484b35a97a25ea535c6571c7e0204471492381d64ab4148947901ca11942b583932a4e26ac233835b0e761cf442b865712460cf48a395ff226d248e07280eb05ea52f40ef813b015229ac33a867717022d5459d84e12d922db217aca290cea27fa148c39306b61ceca3c92ad10ae549c32b83ad166a56848d683d11b9e0abc14889230ca2193c20382f50c1a539420e8e129247248c63e8e331c6a38dc6e2c7ff212131f67688ca2924742444918ca70cea37143ff8dc685230e4c1ad873b28f2215ca938657052247c4040866791c631f43338e310cf238ca333c6670cc638e263ece0f1c16198470648e391c631f433786731c75373e1e8839306b61cec42b952728f2195c9b7833f052202046e891f11b9e238c3398de4a3e30e4c1488077226e1944766840723e14dbea3c83d107260d6c39d88572a4e195c6df86510c9e101c7098ecd083a47c630694e4966b0e4ca3c80e501ba03a495688572a4e0eb40758b351dea38946df51059a7234fc4048d429da319a46134e2584923b4259ac02908be11842b59105067a0cfc36591af055a5a9c2db8a8a9663101c32b81df0276121422d8e251662238c59a51059b7e09342308029055a3c863658dc29e3319d43368a749e2329e45d786711729370e8d782e106850eb61c983ad2d860d6a6dfd6a51b8638e46df8e329de70e4c20392a129c93b4612794e49d7701748d04e7988e63c22723d10508de3c82708c5510a9e320a6e0c8970e92391a6ddc7510d6e1b744974daf9b5e370432e8db09b5f197c33b8e109b5b36bc6d686650cfa382a6d6cdaf1b5a198c6dd4daf8cb219c43378dae9c8f2cac3bb486387160f1a1ddca1b1402285c5178a2b0ea6139459943ad87960eb4431839307960eec1fd95f5058a0bbcad2936e90c70e4c1e583768777077c0e996c501d2037409d83bb10c5357e67f908887770f2c1dd96db1cf1218e1c983cb06ee357c43180eb03be074cb6295b5026e04ec06e80e903b206bc1c983cb2bea0eec8f5936f075a029475d95a5060a092ca728e471e323c446b18f1e9d77029414f96cf1c8e3b0478c8f111e3e064c2608c0a9c8f42247688ebb1c8e3bcc743c435225939e6a4591f126dd358e26089a49abf5b141e596bd2b4133fe67f8d631abe15dc6b64d638aea15cc6b14cff99ea33cc2b88cfe90c7) (q (ReplayFast.packedGroup 6 0xe4c483897314122e041e68b2e97030df4ad04a0984f6020410696a929c925ce03c8ec502a20fb413b490781521dcc0fb80dd01d20c6c1c9833f0676084433e802b00f2054448383ed2b41241e06e80e923d6389434c845a8cfb2824500867d142d051603e835701d212841c981450f76219434786950f221a241fc91ad02a207ac1be8079120b0cec12847bb9afa04ac5fe414580fa35f409584a10a5614640a281b50f760f3c62947bbab42051609583ad1afa12842978d3f145628a40758d590a3235842958d690276032c1b881eb04ae53943fe805d035233ec08194bb0ae6241c4b98ebf1b0a20ac6c187530a96241203ecd7d0256128404b831b075a03ac1c9947906ba2d8c0fb87470ec61db403e8a730292053c1f681d307f2137c28c814504ee08dc6a68b811b36360c67d8d611a4a35cc6b48d3f0d821e6ca5d854b295e1eea6cdd40d1a2a342c40a90909703354c6ac8d091ab620546e04a07942a28a44ff867d140d01f61c9835d0e7a03243b68763094235f45b194790256025c18d80eb00ce020403e80791b360fb40a18b8122a60cec108823722ba5b241dd802b142a28a450c84e50151366e0a68453211535f60ec80e502f62514a3c466f872619ba6a6c1f7063631fe19d8b2e95db0e4cad08aed2b8a0d0a095c0970256422a33bc15d23be05c2311c39323be077ca1e437d83d608ba148c45f0acd04ae1c9867718fe1db41ae95270c4608541be812b02ba03ac1488f8b06860f34ad0824b29ca2eb42b3856b0f7e591a148c677072631fca9382150eda0d741be812b02ba12841a183cd1de60a440ef81370276353233bc37d02ba1284075839304f65a14143947914e603a42b6809d0cee44aa63fc37d09420e4c63f86990ec6215c297907b250a35ee0f591ac98ff38d41bec15d094203ac1c9833f06fa077c1f69309168e35ec9b991df0ada31fc09d813722fa115cae795a09af70e4c984837d03be0fb41fc833f02e204ec09b9285134e128404b8ef92b421a643238d4d890a115a4d3c473210d0df60ae80eb06fa2d1c7bc89a70ad52d1e16891af28f1269e22f837d067e04ac0ae84a1012e03ac1c9856d0a7a14ac5398499029a4a3ca7280dd1af608448b5822910ae17f44d3869886fb05741c98ee505a20844111837d05a608945b18769025603ac7bc8567269a117c3d18f8b0f9a18444d3ce2523590df65b1812b0942025c1c9852b14e6126441b94e5298a095c22f949d07a216746bd91690bf904ae0ae84a1012e03ac1c98091002e003c0478465134e04ac1be81df0a5629cc0d494bd1af645a42b587691dca4f7441b822505a6095c2fe86990f9a0f442ce87412d910df64d38465011e057407583930ace3de41fc837d1dca0b4c3e8437d811e1194075815d0ace3de44d384850256119c010800f002e024c04b8b4706fa3534723437d811e0df47c44d4d87da0cec2508393027604dc22b8d4d2a4e3c826a6c225291a57aa4d3c465011e057407589a70ad63de40ef8b47210d269e1c980eb0942119c232808f1dca2d8c4d38a73106e0204b2349a782ba159c7bc83f90fa212149178c7e933713d451444a18942266c24189b31a9a269c23d90829a9b025c25080eb293e25ec232808f0726077ca5e8d7b0ad63b949ee8e369a972fbc5f884f517f92cbe5f18bf117ce2ff433ec239112e0e2c3a68b2e82e3421c77881711f0514deb298ef08943025c1d680eb072614dc3a387690ec61db433e9479019603946a585490ada077c8d48d9b1c1e35f46a68d571afe13d42508889129e1ddc3fe87ff04ae0f446c04e2b9f621ed2707ce0f067e1a7c8454e0f8da6423462386b917ed366e2b681df1af61a7c6bc833f050e0f3c1e883ef0da60544a1485cf0a2a420c7078d9b2c7a42326cdc6d3211a42248488e391b3615dc7154e398ffe379c3608e389c1f3054632c15518c9373e44f90ba9af344ac34f4d4b8a6e1db433e947901d203943b187691a961a7c19f912b0da602741e883ef0cee383a6a5c67d28f203948d78d4a9a23434478481711f3119f629b8763012e38dc845453787260d6c29b835d02760fe49428e3714a60b440ef8487012e4ca229bc39306b619f46888d7902a2373c71b93830a5a14da71bc27b0d3e1a741128e348a6f0e4c1ad80eb14a64d342b682d104f60544a1485310f0e531412b87cd06e20f441e685412c02165471b853727aa323664e8c8d0aee303271bccff17f630045f386db21b9373e04b908a9af30e4c1ae867d14a60d6c04b80eb21160e4c09f8dcf04f235e434e8e35988a0d0a6e7c79122fa20e42b64d7984f20894959869f07de1e42688c39306ba0eb433e80dd14a60d6c07582d31af234440a84d7b9df205847eb4d799af24d3c2b3851526ad35e63128f8b249a145492d4d1187260d6c91682d3006a09e41a1915b079a092c12b9621063119f61c9835b0cfa095c1e68d111af2373c6bd4e338c521a7a6bdca5304ae0e4c1ae835b05a219dc09f928507a2383a6bcc67d1a22095c1e6839306b635e46bd869f044a0d0a707c7d121223794705cf5d211937966bf8d83100e361a6e8d0fd1ba220644008d6c9ba3360c40f8d6a9af7294c33e825707260f446bd867702a253149c1852d18a5373e16983429b8f56f437a4d7b8726294c168835a9af30e4c529835b05a2352a6afcfd702c6) (ReplayFast.packedGroup 6 0x117c50d84a10422465250dc05900f256aa4f0c7d3235229ca483c38b26c91f4e14895a1079e0ed433e81b5075a03ac1c98a1b0ed24d8c77281f7251a1f443e987fd106e20d43cb8b81176a241c5aa8cf11a5a35746ac8d571a12278411c838b064619ec76a896e976b35b46978d531ad2359c685874d0db6569c33d94b696ab286c9b183931dca4a343e88835106e568414883cf0cfa06d45aa4b81a6c60e4c77280432d660272483cced1a86241c69f8d3d0aea1f744b789512d0652cc69d821f1a052d561c98ee526c6010c04e93092d662ff43a6886397ce30045048bfb17c62fdc336886294370a440da807d01d6286c20081df03b22d545b6cbf109be4a149f64b55880207640758bf1080207640ef8b5517fe4a145fa854b15da444a5aac13b14e52bb640a88031b09286e58a8a1b15d92d1e8418e830862420250dca1b235d2cd66b58cfd0aea361a597cbf717fa19d45f14aed962a286c539d45f28f1286e072817e94132fd45f085751801281e6b48d391ada28063bb896992d23afa482cd691aca19d46854291872603ac1d6807d036a19f414881df080220dc48295a112e605742f2928f27f124160ae8f792c2e1bd4500908d120a0aa4ac882e29403490498486ce920b1ad416f8a008523057433e81b500fa0eb40758393052210044828f790ada4d343e38ee52b221bd416f908d140341744ff8a01140e3f640b08efc940f1bfc1748dcc94033b840b08fc493ff0b0415a8ee084d70d5c06e80e929ca56c422f8461293a09aa4b9d08702c63f32482d31b00fa0a4420081b516c62412491c09f02e124161c9835d0ec620ea148c29102ba477ca3c945f02e115360ae8e112da10a461d6807d036a19f4ad083cf07e20a4409d928501d624140df859b293a248c2a6897313aa1e8452449d582aa318a4b9d091102a05546304923a50a326464e85990a8a29246e28c9a920b04ec844890518b6055460649058a9a15d4632454d9812304460a84f10a9a20248894887991a221c60a857118150a460ae80eb072615b43b48ee5052207bc5b6429181d602ec09d813705222ed2443c5730aea324a148c39302ba03ac2b68ee50ed20a449a6928508ca1e8c29f8f8b29ca1f34a1d861100ca107432082931c26422a33ec3cd2b41168e05b830e89c30e4ca3c835b29ca1cec0fa44a1872653940159479007e05221ddc3cf034d09261e6824b2b4107c61c980dd16a906a62d190fe828b33fc86c412b9452241405440978ffe35b203ec393028a0d6c39e807d01d6549c956885701ba03a46be812b0942025c18d83ad03520fe48d6823709c20544033808100f207c484595c90d324fec62282490776370ca7284670d9507c604982ef03e2519c15644e1872605141ad81a9235a0fbc39c807d255a215c250852b0a3204fc41d84e10cfa1fec3dd91b908b11eee031957c8cfb01f41c9814506b61cec0d483ef235a13849568857094214ac41d87e70a32221c33e813f0f763bcc4ea47bb80365b0233ec2491de61932270c1a9028a4ab442b84a10a5620ec28c84df07260d6c8d683ef0e72549c03e8d7d168e04ac04b831b075a03ac895957b188a092432287fb110e38942308a21145619f450086cb055a07fc1708a04835301f40a292ad10ae35f409584a1298a06a429585190276095c1e88dd112e506a6a628393028a0d6c39e807d01d64ab442b80e91afa04ac250809703521eec270892307da4fe404090e508a257249fd89730bfa35142ff4923825635f40a28857255a06a425087bb09c253141c9835b0e7a01f4a9380dd01d2095cad081df026e25cca4e96c9226a06fc4918ef50d3125ce67f859b21bd1eee1c9814506b61ce403e952710ae12841e881b50fea095c59a912b23a513866f288130ffe36020d4c14510ae1eea0a2c12b1afa051426f84e1250a25cc0d48bfc92e735f409580eb17e106a60a284f1035204ac6be8bf4920f34dc69f84f11a7106a60a2839301d604ac6be807d06ae06a425081df14e61264040897b12e65392270c39301d604ac6be807d06ae05140d484df03ee037407484a1012e0c6c1fc815100ce020403c84e1120e20dc4b9802b13fe2894516838b25862cac1344973842207acb02490780fa0514270839301d604ac6be83570352128426f83f902a201e45048905942a13c450e44e1894203a426f839307f205440408079120a03ac0958d7d09c12416432868f235a1a240f5890506f913861c98357035228a450441a989be285ca4e8a1b09ca13845159649143d05160fb807d1afa04ac2508097063603ac0a289070a5604fc24281a9080e19f413d84588353281ca62807d120e04ec0d4809112e628266bd94e4940f25cc075831b012e04ac6be81f7028a329433e8a0700fa03740748d7d02560e4c1e6897b2709281e075831b012e04ac6be81f7028a128403e890712e6329433e85190a561dcc50394e503d606d46294973812e32940a2877303ee35f40958097063603ac4b98c7f1d8925ce03e890702760e4c9848973049658124b9c0eb012e04ac6be81f7028a1dcc18d8b2e920f05140fb807d01ba03a46be812b0942025c18d80eb072602a448382152612087c33e802b00f205441f680a901ba03a4576467d9402285c33e874d188a503411d8a22920f02a40a2877303ee01f40748d7d0256128404b831b01d6)))) (q (q (ReplayFast.packedGroup 6 0xff43fe8237075a317c33d871706461c2c3da8c490e62311431e8c5c827f04ac1c9807d00ee0dc41fd81df00f20ff43fe81d3027e15443a987b912ca25440aa8c03181a241c608413f872601f403b837107f6074c6098079075a2752095c0eb19160e4c03e807706e20fec0ec81df01d615b46418079072601f403b837107f6074c1d680eb0256364c0aa8df4825701e42a7839300fa01dc1b883fd07f6074c1d680eb025604fc33a867b20ba097c744813706ba1db470d413f8ffa153c3a494b7129e24d43dc8c58825736240aa8d9e80f30e4c03e807706e20fec0ec80eb17e20e4c03e807706e20fec0ec81df01d604fc3d8856d025601e41fe87fd03a606bc1d6866f17ea06a45fe854b09e21ddc4a78957126a24842e68beb17f62f843cd847b0ae61ed45f78bf30e2e146483b41a98f6219bc3fe81af0a962ff42788777028b247c2e4413f825601e403e8077075a0e4c1b883fb03a60ff40ec81df01d62ffc4158bf507561fc2095c079072601f403b837107fa0fec0ec8237075a03ac3b1885712d620d41ae81f703d603a409b813b10ca04ac0a28ef304d6092409f89e117fe2fec5f38c0117ee36ec5fc413f8d3657349848629013a04fc9e88e7d2d7e2f920a2c371002e03f48ae412b827607ac12785b480f30e4c03e807706e20fec32b80790ec6219409d835c80f301e41c9807d00ee0dc41fd81d9165d01e632b839300fa01dc1b883fb03b2077c075876d06ba04dc09d8865025601e2072c4d90a86166204bc91f0b9501e632b88650cc63204b548e2480ef06d4ad083cf0522039425080790cae01dc3b183a91db620e4629407780f2039425081f1052201f403b8096827f341c6958d1b063a417203bc65707260a348da807b00ee020410f820d027e05143398a2b145200aa0a2ca21135600aa09fca11142600aa04bc07901ca1284148867d072604fc3b680972a4d04fe14880e5094201e4640813f0cae19f40da807d075a0e4c70982f5035251e41ad81450e7612643278651080e324459b84e083530a4407284a100f20bd47098c810cae56841e7867d036a0e4c18f835d0c461cec327865108361bd4231859d035214ac62941a9829a053c0ef83f1007e51cc0d48904863f04fc03c865703e219f40da807d075a03ac1c9814503be14ac24c831e85eb0bd44d5431f86ae03a41c9826b2b6200a431796551b8d051641d8a6b080104fe075807d05220394250807907263b945b181450cfa1da404b831f01d2195c10691b500ee020409f8667025631ea18fc67d2b420a4407284a100f21da41c98ee500fa051404b83b5079e06d44318bfc812f195c10f8c8116c218143278c910e6d01e61c9807d00f21da45b1831f012e0ed607284a1052203ac1d5cbf10e9a2ff218fc8350fa5064636d9380812f01f403c8145012e039425082912b420f3c0da83ad01d62fd45048beb076a2fc20a2c1df106e100204bc29101ca12845fe407981d60eb40da95a1079e0a4407284a107260c7c984819100f2025c69d8cf71aee35546b98d650aea19bc4af409780f2064407284a1052256841e781b5075a03ac3a58145220a180457680971ad10516075829101ca128403c874b075605123a5c74b0eae35621d5c0eb075a06d4ad083cf05220394250819100f20eac3f8cbeb14122fc45fe83b592be30021d5c4df1aa61d5c5048a06828b01e40da819100fa05141d583b48c03361c3008d5a876b039425080eb032215b414895a1072605341f88b6d0769180659a8d6b12be360a1dad1891e39051607284a101d615b414895a1072605441f881452da6444a1d5c137107610020a2c0e5094203ac14895a1072605441f88b6c80f306441c9831f2612039425082912b420f3c33e81b500fa0eb4075876310ae0d741118211042e1f4c58a814510ca0544ae480792cae33fc1d54079879e06fc2cd826b27f601e43a184930fe21a6a1d5c56d075643c488583b50b6b25ec13543b580f2121c5f7842d22050eae1d5826b00f2121c83590b90b6a43121d5cb59143905163c3851b0b3605120c8c31f01ca128414895a1079e19f40da807d075a077c20087fd10722f9c1c980eb076a4c241d5860119ee35dc6aa8d711ae62954337896f032225446868777042e4bbca9b80811a9118063008bfa832308e41c594b7129a2b8428b819120bd18061c980eb076a4c241d580eb18021adc3a886db14aa25b44b78971124e24c44a8894329721c8c1918bfd17e24e2427286170c022fcc5f18bf92262352a1d5cd411b0e34cc6ad8d751afe360c3ce87570db61f6c4b78951271252dc26f84f51a2a05440408d4e863f039425082910cfa06d403e83ad07560c7a4afc4f1101228021d5c61320ba286c5298d271a52346468b8d250ffe0eac4af94c11a45294e36982a5a0ba423477d82a513fd286e82e861310ae0a945f289ff0da642323e9c40102761e4218fc0e509420a4433e81b500fa0eb482e8a1b10ae0a9418f821f14a61f4c68b431f9a62347c18f8d7094374174075839317ee549c10f82a51436294e4ff908d0c523be4159903c9437349c68e8d291a32345c6928d010ea61ffc1d5894d296d2786297868f10c91f4e68083231a4519be3a687531b0512860ec911881cb07c403e80eb011e1f4c4f081d926c6294c072866f08021cf43b19479228600fc2f292d715ca) (q (ReplayFast.packedGroup 6 0x231c31a410182020e3427681290ef52afe1b78abe99fb0164b0645098b3a166428484d892173294a9245038a0657844854cf78e821f0490540ef8aca03bc2b44ced81ea56640784cbb830203d2653cf0508d63c02652c6291e11327623990ce993711cc86a4c9988e63a4a649c47321ad324638c9072954b059455245118a2210a2647cb6d16c21bc2646c47321a1322e2398ec6990736847804c818a8a50ea63fd07116123d3a63dc46f1e1d31967cc81651976351a631c46f218130f66318c3d101a207c6f54c639bce37a44048ddc98c355fc6214c339886305c1918c3298bf421c62ec4731de1316e1b88651150d316642b80f698a721948de80f6989318c4169862c988b36bc7068dbd0cd638c2127c059049e1942539c2cf23291ed616c86a70d951cc61ce8a7289471e7c3ae88270f990d664a789351112255449487fd0d6e19b442287b5071e1cc4251861901960d62614c5631c9d0d660fb8358982b0e049964c1387be0cb4aa94c0b8d0a5152604c76b0aaa300624784b497ff042c083859c8a670f3c1e680ba894b1d34aeb41278916049c29984a497f70f3419e8402933f0cf44cf45cb869e172c8974bf990360cb41f44bf5822658da5cbc1d9172d2fce1cb833f07f5080e336820315d12fbe1dc83e897d70e3c1fd47278db252e4b44872692ef0a7c4bb48838a7a15a2397c38d10120404a5584ed1106222c8e38959098a1cbc3bd4be7a54210a25dac01f001e03c231ac37f2941131e31a84c696974dc45a58124970b0e3c1fe4b81825a01da582cadd16092db6378824d0de92d96a92935896b35974328840b00552d5635086f0966b434cb57901696631ef4365472d8f8e0b4c85286cf2a8e18ac93a84a926a9187e15e82b11dc5186e30d872d0c3d2cbe5de824129ed2c86238906896130b9c175904e95db1194564490788be241a499d3a512652b96250909094e709043394905920a585a535d21d259e4cda483c4650d9506ae1b7836b03550d4606a835088cb14fc23293ba85970b2c0f689071641294e1c783970461271e1c089c6943b1db407c4a1b8f7a1f0c5d646838d061bc2509c2cf0d4e023c18494cf0552006c01480bd24322c22443c2b1110d1f4e12c80330fa528263d08b64940f0dc41b582928b6716cc9ce4a038b1e4b4a11ec23d0dba4492500c6a10f19278616a809c93ab02fcacd49bfa56e422239ad38f0e691c3eaf28e3285871c7438782c320b91ee615f82590f7126ae249858d0a8d267e1cb82410515232e12088cb052525c69f08193017e4be24b6c46f1fb9056e439888f02b525962a18468923f58b41884907a47e08ca482c463252e4b2a471d62d034d232e1b58316916718e4443c2e9264d221616794ce90c721c405648539166523a3f8c2cf28911f4e02593b310e245e23dcc6ff29091ebe9e6814c8eaf45d490346f7834e0f7437b86f50c1619423a9c48509060bfc9b696b48e9710e423e473788ba4ff239ac2d325891cce5f18bfb065a2fb236dc0452ac517de27381010bfa17dc0d785492b451b46413935e8cfb0e6c41c85c88cef0f6490b467387b25592337c755069d149e3b083a10a4e1e42331c7610a1a1e42327c5450b29128e39587330945188e01e80848c3b20ac1fe43ad87420eb2300c76311090d7e3b1839506bd173641a83fc8b9724a446545c98ec2147c3c841278202139c09345b5a30a290c36745738082539a250c5ab0941154636582d30c61153e2ae84b48a9b02fc95c45178856120a270c8290d95128621a8dda893351ec0e14467994e323c2768bd6883f1f6471743c5a4ce453491a43b5809e532a1d6c52d0f210eaea4788bb10f245ea1aec2eb28fd0c7e30a8c2685eb012ca3f4291878a03fc28b426f8b7616f47ee426d91c630b2135cc29195109267cd8f0b02d63f9a121c9ff1dcd08fe3d78bac843b59040a9420d88a2054a0e9c6cf0c6506fe3b68632836b1bcc3fa412b929604ac765815f1dad06a60b181671eb105a69d78d0e8257058c0b38ec281d305840b440e5879e0f34b2f40dd92aa253c49488890c3a1cd424f40a988ca15aa03ec54d2da501e678281611fc101de1d6807d072601dc1b883fb03be076403c824101ca02a45c29479042e087404e867703e2037407486d1054903a623384611de903765018a051de902a6075856d047e090c07480dd027604ac0d4802b01523ad44db84f1133d06a601196d48257215c137886481cb01dc03c8245047e090c1c9807d06e20ff47728b63105620d4429826d04de087406e837107f604ec0e981df0352101c2428b31083e552203cc39300fa01dc07580791dca2d8c07480dd20ba0dc41fd813b03a607640f583fd106a20ac3fe81df035e04ac09f81a9254206d484480e50b3506d62b79657110d06a675a802b037e26fc4bf8575211104fe4da898d06462612095c371049603f475a9385293a26844dc8985134a221c27896c7120d01e603c839300fa01dc1b883fb03a60eb4075812b0ec6215c4b5835d027604fc0d481eb06e2092c07e826a835306a40aa8c0518060c8c60741a9983a317c1918c48827f01f482e412b875a04ac09f8c63075a318403c83ad183a0e4c03e807706e20fec0ef83ad18b601f41c9807706e20ff41fd81af0aa21d4c3fe84f1120e25344a78957125a24d449085cd20ba0e4c03e807706e2) (ReplayFast.packedGroup 6 0x161c26a41b5836a195c0b4909108c2102c20389b50e361c0483882990f1a1e3c1b6839b0f0a19445d686f116261e7c40d8ba6853342444da8657036a102c20382991a7634e46ab866b0f1631f45388b0e8cd72e943368b8c8533195c0b49091136a1c6c38090710cbe06d4205840705320db41cb86511a2a2e9232fc4610816101c62d429982d20ff20dac65f0cd629e4848865f0cd619a431b816908c206d438d86610dba2c6c543839707f906d632b865f0cd619a431b816917222ebc58b83970532424423086cf1766086c3ff9525051a2edc1b8824103690a663648a912a3e1d942308407175a355c6ef96b70f4a323c5db8ab105322bca335c6570f1e2ad41cd8b170cca298232fc6572122118455b83a90f1a1e3c55a878515f2197c3358665103629bc3648a7a8cd7197c5c88a750d9219ac5d98b39103a14a45bf465f8cb2197c53a4ab794e229e632d8659175d29c61ef909114f229c255ac39f0f1d29c632b8409175e34ec5ca8a711a7129e61ef8657212210243b98821101634ec5c88bb714e31b2469449cd8f3e2eb2337c37b0cdd242e8ca96451de11b7620390710c72418a334cd1b1309176e3af863087cf14bc0414169939a05a4203840b0c9a118401183e70d9a494436582d50bb6344c3348b910cb6197c5d788dd14e919a632c8a710cc223745ca45db88c227340b483e70d9a0b54365802308164944203864d17422e346898a710cda23745d243e788c242444e6816907ce1b3ca8f84092876355cb5b89cd212205a41f3951f0cd2118436787c10bb519a6014801507522bbc11545db88c242444e6816907ce1b3c3d284070816193469f85db1a721b743348bbf0cc2422a334c8070cd22bdc19e829915691b765d28807175519a640386d714f2199487145dba12227340b483e71a7e118436787a5080e102c3268015175e2e845db8af310162c5c14c8ab1067a29d48ca8669134e242a14cc2990dba413a1f3c407081619341648c490d921d7c69d8d59067e35241f3855114e22ebc5d0866914e91546871904b05da3d2a1f3cab1156a204c55b4169939a424423084071a2e0f9c6ae8d5b191e355c2a886cf102a34ec39c876d0ed60b548db83d107fe3c24a8985db03ba077c67f845501ea05a46324d5b939a345c1f384610816008c36692511ab535764e68d1707ce1184848840b0046101c1b686510de61bc46ac8d571ed61b346add0d105aa39e26acc4610d9e0cec69d455188c2102c5d6879f0aa21b3a68bc4610816101c1d4878d0f1e0db41cf87850ca22eb457c86f10f3e154257cc40b081254a431892728f1f118457c878f0cff1d7c36543e788c20f9c31b86f30de2345c33286610cb22e5433f8a789a2f0f9c31b84610de21bcc5d7865b0cd22e4453a867f8672355c9b043e788c22734848840b080e0f9c33f8ba10f16194463e836d06e22db46ac8b908cff0f9c4e684612122102c2038d170f16194463e836d06e22db433f8b951ab3355c2558d3b2a4a46dca8983fe9a2f11843788d1726c2355c8c0467fa122204c33d8a6f1aae29ea1f3c407212227341f3871908c219fc6ac8d57191d3566205846100463dac36682d5190519fe84889cd1a620f9e23090910816101c5d78ba10f16194463e8a7506da0dc45b68b910cfe2ce422a8d572062205469d952507cd355e230840b00463dac8fa4d55810e05a26a9c40f215927364e6801525da3bc24e6c9cd2649353e23084090d9a34fc3cf884e84df09bc85b85c51fc1353622f8527075a15926a5c46108be0e6caa883fe9a7734ec5d98baf102e2c5a6a4c01d0676468240ac81517062e1c4098b7e9a8f28bc51388131455205640a8bb3103e2eea40ac819102a2eba596cb2d167e206459c4d45a7a23a34748842d1d1d34b66968a269a8734e45db880b175d3506565881115c5273600a92ed139934fe54c8a91100e2a524e6c9cd1de134f634484829a7334f44078821177d34ae695880f10362f0a695cbb7100a2eca4e6c9b508c248bc00e801522d2273422f80231a5634e269ecb23100e2c6a69ccd39090534ee69d8b1f10262c6a69dc82110362eea69cc4610d961a3c6994d3790422e0a699d0911a6326e440989bc9a5f0e6c1ff4d2d9a5a204c40d8a2b03ba2c6a696ca2f177607744108b1e9a57536c4d34a85a6be41d43468a86950711cc8234a5988e63f824e6d09108c2102c014840900461b343678627109e3dac3d2879f055659445488a991a56203c406880715062a2454a868f2c9a1a441d68a850be229644e680691cd934ae0d7846100520aac8439037200e05bc15b8181140934a6a8f879f28752fee3c589b089ff0e5c5fd44e989be102420389b909fe13a44bc93fb1349349e0148015003a009c75a4d258ed6268268dc6691371167600e91a08a2b117c2cc859d0a2a5272687d15511ca57da538c6570816346c53886710cf62e346878ba49a47020cb544d1f805e28da68dc40b0cc2199432c8a791a1e29ba68cc6610cca29e268bc4610de62e9419c8d158cf629c2687c75f1891343612286549a1726c436b89c09a131da41184d078c520b62681c76d1321340600a809e93bf12744ef4cff88c2102c00a801d080e53c4883878b0de60ce4a8f4cf788be1ce467b48c783d20964423477b880e18d60b4954884471d9431642118422088c0154129a3a2))) (q (ReplayFast.packedGroup 6 0xaea2ffc46107130f34aff426fa12234c420080bd21220e6c137851507120bf41ff43898736118453186f484df09bc1cd82692c221e44ab08739258246dc1c484830d12342c847438988c234f4378426f84d209bc1c4839b08c2120c3448a8707fd0e261c4839b04d2352c2ff8781175917fe05e9091002a009cab080f70bfe3f9c8698f9b219204744ef45ff8df643548658f9d1fd21ecc08e89f684df09a4848826f1a4e17fc3c08d4b1759145628a87130df642fa28ad0bd0e0e439a1c4c39b080209a484883890a2a193c137877d170e20045318b8a8c9f005400e9169029614b4297847e8a2b0e24293845f0aca581c1b982568713149c1cd840104d2117c00a801d0c9e159429683ff07124fe41e891690a2a17f2327c65f0c9d1e1635b8a8a8efb14b42ff465f88025a7c0c0464fa122193c00a80270cbe03e42938d308cbf100468082692122117c00a801d1a66131c2938a2f0ad6206450f852d029645a42ff464f9a0202f4848845f002a009c0788d33098e28bc50689c51032287c33e856b142e034c7ca87b31f3518d6230802907fa562431a82de8c3705c42f384c68a43005401380f10a4203e22a8c48506a714a424142f982e225f2134c0bd212211842058029002a0074203864f136a186c242848304d21e2c6ef833f11a246843799195054e0aec5408a95151a19842a84269a12202f44da861b090a193c00a801d080e0be487086fb21c6197c134835304ae0cec04191952be6234a17cd091017a26d430d84850c9e102c203870d0e02439c32f826906a60ffc17c839b0ca234644d84269802a0074134464f817a478c4da463587960ab21a9c4610816101c32f86f306a60ffa30dc61b0e1a1c4c85d461ba1c21c6485e42bba11a3bc415d90368b3b29ec59f8b992d2a2b7a1b1cb910d822eca05ec0bd0f090d4e1b6865084d3120c2f881df1a4506d6a788634832f0f34188416988d6405a05ec461017a1b2c313819704d205a45d6839b08c2117c4b5954107f9065e23080bd0d96189c314826902d210240da884f21222054200835b03be065a0dac26902d20e641c78bad032f424440a8015004e100455c80f1013e33dc0b88d2c817b02f41298169212200540cb8363036a242c6a741b5832e02f432781b5065226220dac2690736193c05e816915220c74ac48ab0832f09a405e825302d24244230840b0052101c36486dd032e45f41cd896b07fa56241e5859d0dea0ab432a8af90d362ac455d8529101a2aa20cbc16904d21b7405e82530d9206d435a909108c2102c01480150046101c34c89250caa4c641e69589170a0de41cc8a531ed625b40cb8b9d1722201c5ca4197881208043ac861b202e24ac4938855129e0d4c065877d032e25824b6cad715b6201c571496196ae2d4c4038b5e8efb034c24e877d13e5249605e82530d9209a4327816908c2102c00a8023004e101c1e8879f227e2e141fe835107323dac72780f712c20c8c5c88ad713de24945a94961802a009c07b8aab15362744551892584020f8a286d4491ce10d8e014801529e509a6286899884c709a41b182628c9f05a482e463d9a761a3c59c461792da3b4a289c767096914360b480bd20ba0cb44da448988e63ba21b3d05d1d0609648034351805200543148230817b05a4848878514de0d9c05e875d09120d4428f850d175a1e7c32785130a9f153c53645138d162d54847905d21121c243ec8bb686a3185c632835114ce1a543458b53164e2d3c412840f1692144c5a246178eba2eb43cf861714fe203c53a4617a78e29e21a8cc650eba0d4434a868b175a1e7c5aa908f20ba1c245db8b39174220442078b7f0a262daa1a8c015004e29742a78a6d27ba0d444e4454f904a29d2244ca6f017a1d74230840b002a1024011802722de4a14586839f13923dac52e84b514ce0d4607b810381a63e0a05ec36714de2ad43c281b50d6a4244230840b0812101c2a780bd227e0f6c36686990d2e4d7cb59856f06a20e1c411882116fe45242c38a4d16d6040c4b08b530ece157466a43518ade10245ca8baf174a2b6c412860306f61d645c186172292161c492892b14a22dbc8e38855297e032c31e835109122d5a1a8c0cb01a60d444f98a2b0102076c0a5463d89be147452d8b56817b0d9c05e8d432121153e1b380bd2122350c6ab8a6e86cf29bc05e8785212211842048a6106ce29e45d5879f109e1b321b3c0bd14c229bc3c29091080e2c5c1b38d3916461a541cf868b101a2bfc8b78b5516262c2c36b85132162103c5834367817a29bc53096b315821b245878759162e2ad40da86b52122102c203913f07b61e7c58991c526be180c36a8617124a249c496894f0c7a0d8c1b3854f16361d745d6454f8ade102440f93711616137c2c38b0712c22c0c3b3854e94df02f43c2909114de2c2469d4c65880e4202537c0bd14de42425d5cd39162d2e361ee91c49613118434886ca95f331fc57c8b0905da40ca57ccf3305d23cda579d069208e0b9c7a34ab5817a05a455a4ab7a0ba0f947e64ab5933226d44c6832520b902f64c2839702d202f41fe4a7988c21a4436640bd82d211842058029003a101c1b883cd07a20f3c1e580bd055a4c6432a89b51a1631fc4c64a71a12226d44dc8807138129be53a8a61103629ea3c7d21f20951e160da908a8dbb0db48d542998a26) (q (ReplayFast.packedGroup 6 0x1584093c51b170503be33e80698b6e148c4be80bd212201a42b084a309e220944078b8a80d3090c1f181f70b6e148c13480bd2122102c0148015080e03bc11889bd0ebe133440d862d1a9a2e8456b89ef14ea195c31e823b06f61d54034826481df42442db8d2b04860f8c291897d017a118422f840b08121d8c942860128c24764a5884df019605d40779577156e0a6429495b705760ea411289bd10362e444f78b5314ea2dac59c8751070a01a409343a9952e206c548424387c616dc29180bd2122118422f840b0052102412985151a56122c9e38763075218048ec94b104f655dc121448ba12216dc12985151a562bbc1f181f70a4615244be89bd1036207456b8b7f17221d64337855f053223444668b5316d62ce447f848b09c6127a1f1c3e310ae0f8c2db852312fa02f484889b9102e26f484885610ed21d6c20743e384d242441f18d3b07c616dc291897d2122158428d8d3716fd146e4128823175d103e2078b8b10162e0a207c82310222efa1f1c3e3081e145605e84a312fa148c2b085b7212211842a7839f22de13c446e868b2c221bc428a44f1976e20445bf440f87c625f4291856109e216dc05e909109463504100900687c713c430985b70a4625f405e9091081e2b7c296851b14f61674100901d080e29ec10090110c26102c00e8d2b17661a6c4128713227e2e1c80991a10abe0f8c2f585d11e6204647e09019009e4a9a28dc52d167e1d642db837b0a4615244be90910e1a157c5ad8d2b05322dcc24584e3093e240442a851b1a9a275c4fb470da1221afe5c38825176514b6291845f0a5a29ec468938b0ac914b62db837b017a4244100901d0a5a406c3448bb3174e0cb437d88aa8a5b42443868bb2881f13c42db80bd2122103c40d8ad704021afc80e440f89e21d442db9091103a206c291854912fa101c6958ad716fe29d414c855f11a22dac5a98b390916138c24f890110aa4da44f7852d28ba103c85344f18b6e148c4be80bd21221df4205856109e256a45bc8823172913c62788b791022128c5ce477d935a02f4278867d937242442db8663902e26f2327c809164516de13489988a5f1a541184523817a382c291440f91a21a2c59c840f17410a6620484070531148e1c089bc8a3702f42788b99002a009c3b08b5b0a3627dc1f18c5901a63e6c30a8f990f021a547c984f7167d146e3b08b5b0816101c29187810a5e146c3c58b3f16e62e9c32e8d528a470e7c20484070f2a4fec547868b16e62cfc5d384e3081e429a1f1c9f7002a009c5ad8c5907c513c6205875f0c650e0605e87d084df22047cd4269a122117c137826903ba0e041e884f10a46179c2ea900326be351a291c4f104de09a40ee80bd0fa2382c51744f184de09a40eb8381228a26540aa8980870309bc13481dd017a117c1c087d10bce400c538438184de09a40ee8027002a027c0ef80bd21220e047058bb3145e2f0c0b8880701e619f45dd438183ba117c2b5867d1a622ebc5db87ff176509a6848852304d2193c2db838109e22dfc5db856310062eca2dbc2690c9e02f484887d11c162ecc5c3880d178513c61378523039e117c134864f0b3207640ba860107022dfc52689ef16a62b5c5db80d30aea3e5a1c0c26904de148c0ba860102ee193c24280bd212216dc28a426984de148c0ec81cf035e09a432b80bd212220543e881750ac62d8c278877d17062b2c4f28a4716920e0407f84f90cc51df640f89b889e32dfc52689ef175e2d4c56b80ff070213c4331c0d31695193e1378523090a073c05e909108be0e6c251864f0a2a51f45d985971c16198c2b2464f84de25ac05e84a307360f4429181d9039e09a422f864f0cc6159470589bc8c9f117c014801d004e165c08b91f706ee44ac89c452384de09a48488015003a009c203877d090a193c1c78b8124e203cc93e9223175a1f343cf88152ac2148c5a38b2c8f9b09a484880bd090a26d428a85ff0c9e0e3c1fe80270efa09bc5c0801524e209ec8d884610052101c37886f51216133419d822e8c9f424405e8485136a14543be826f2362005401380f101f2193c1cc85270ece1f343cf890b817a42442ff890b07f91df622f877d017a1f442b3876704d2102425c961104de00545a0933a9217118437a8ecd06760aec61e45b788c21bd46ef86f10bfe02f48488029002a101c1cd84cd07fa08c4766833b0b6e2a244068a988efb424422f80150ad2027c3be8171144d1df622f856902e228bc40c8a1e84870aac4c482430cbf41bc82682b31e15193e8488015004e03c407c81df0a4e2052137c9b5080202f4230802904de193c3be865f067e0cec2428eaf2dae0ab468080bd2122118417087b30f9a1e7c37a908f0df642323d9c029002a1d94684465f817a1f441348461081600a420387b30cbe0a9c1558fb5067a44f43d28fbb0d311ece8488d3f0f660f442e8935e8efb193c137855122f9193e05e90910a2a17fc6979091017a14542ff846104de10041348029002a0074013840707fe1f4412b836f050a193c19d80830dea4d7c3cf87cd0eca35e422b85cf1372207c75a464f8802424405e85150bfe095c1379191005200547da877d1d5e193c3d9ca89103e2a523bec015004e340407882bb098e2812137c26f071e424405e877d0a2a17fc1ff477d84de34cc2a892848cbf0054157864fa32a) (ReplayFast.packedGroup 6 0x8e603487fd0816101c1b28239047614044c689b1138244f436a936a84c74b0c4ac89e712aa250c33d8749071601a43fe8477090a120cb4387290bba1b5435b89ad0d0a342c418923b133214b44ca425180d21ff418d82510cae26d4131829108ee12142418839105a1a244cc89c10a4e26c2148c40708ae35144ce42638cae261400a801d00ce021c3478689135a26c43a886b704c608044c881f710ad098e456826284a3005400e840704a21dec22a808684a321944c889850052005400e8407136a120c22d808319c21d7c4d682312d2507ee12881fb052226e2132c015003a09920fdc9bd04a207ec26f8069130a0c6c3b98749136a211441e867b0bde14043bd8067166507ee26f8985052226e40fd867b13690a4600a801d0aa21dec132c3e7010d07ee03483f50ffa261418d8749296e25344aa8ae1116207ec19d89b5131a08e452a8b331382019c41884850ef507ee4c28029002a101c4c481fb2036225c117823704762d844d84251937a01a43fe89850636102c20386570f0e26d44dc92c3129a2554570894304a2099441e89c114aa263419d89890d7a1c8c36a913d1a1507ee0fb81fb03fe2644a9389ac84cb261403489b50f0e26e4961895913ce253c51f840b0812101c4188999068e14b489f89950d3a1a648ec852b0a3a1db44bc89a126d22642128c9bd130a01a44da878713724b0c3a4865709be0c6c0148015003a009c75a884510760fd428c897904ca2674280940d03ee094434289ad040226441ad876f1342152c1ac4251937a01a43c38845107626e43a484df0636261432b8501281a14944c6801d234214644bc83ef07f20fd44da92c3129a0e2c0148251052214d44c0452583ee2614230840b080e0cec89f89890d9e1a640fd8d030c6514062058407047208ec4c6913f136109964dc8985063610ac28082650472263228cc9bd00d21e1c42283f907ea00a40138015003a3ad44c289b513724b0c4a78889129a471c3a485670a32267423d92c312aa250c32b831b0b39146626f85250a3226844d2854b2976502c4c080cb2bc5167603487fd0d761ca22b5c40b0e8e1d443a48633172914d63c3883b081610242039523034a14d476c87e30caa1d143b586988acf005400e91ce84cf0e2c133454f86ea0db40a8426784ce2cac961452d87060edc5fc45278f320ef4b4c4523890a120c2f7845a8a4357a422c451f831e48a228dc40b0bb50e1629f838481bb0f4406e45158d4a2cc2278c035165d138e2048964899b0f4430e44a5872a1732251c3011d7507c628e8c08820b04140f8449f8b9e58ca245c4931405103e1e8958e87531ba497b43858e822b421c0c5d314bd0a66162900e84d3102c203969c84cb102c00a801d080e44fc34e84831aa908fe1e0895882ab349c0ee897c824f16240d340ef871e0f2c1ff40dd88c2117c1e5823e81ab201c4008bba817b0f74a694069817a01a40ae8015013e033e7c181651de102f605e80d500d2057400a802702a902f605e80cf0fa203543b1806902ba117c00a80270c0252c4079965b0acd033e84880cf1a56033c134909116462c7c40180dd1615033e134909101de033c58f812701ba2c2c40c8b16824f0354034815d002a009c093815581f2149c078412784d203bc0678b1f01aa01a40ae80bd02aa382a077c0d50eba2732067c06902ba0054077802701aa033c29380f908be15ac14c40cf824e01a40ae80d501de005401380f102aa02f4848881b1eba3e6c56b80cf13dd055622f84090ad215ac3b0851f0971049e034815d01de005401380f113ee2b7c0678f8281df424406e86bf103620745bf40dd81aa0e54034815d002a009cb2d85c901e6180206ac9b901de29c409380dd01aa1da44e6412781de198c84840ef84d2424469d8269163629c44e6876901dd03760aa80ee81a3195c0349091024e03bc3b489cd02aa0374405840f04ca05c430d83a90aba27ec5af84f901a23e4a132c15d1a0103763b489cd00d2057413480bd2122005459188091616099404e96b314c21f441b08a4f071615242ae81f7044a27645818b0f09f212943a680dc84cb09a48488769139a2c8c4048b0b00d2102420381710c36131c1d4855d0bd617544ec8b0309aa0e343a680d10bee2c1a0aac0bd070a01a413490910fa226643b489cd004e057400a880b081e2bec2ae80f3072605541ad826514ad03be034815d04d2424400a8027070203e43b3848b0aba03bc5858809139a2c8a245c06902ba005401380f90ece09a405e9091081212d43e585210f3e103c3278b0a870309a405e80d515821f44848826900d2122c5918809161615741c0448b8f3e2eb43b3838187c62c0a06ad0910812208c405882101aa1d9c25d855d16fd035605e80d50fa10a660ae801512450356034815d08be159c7c18299229245141c08155157a0354575438194720354520429996be0354571412780d205741349091002a009c58d8127070215745ab829915b603e41f1c0d51f050a66848806904d22c6c093855d16ae02f41c28299075227cc0688f8287531da4527429982ba0054013829901e50e163b48aac85330e4c3b4812702ba2bdc1ad815514a209960ea8ab71f9a0b44121c1611de103be411882116fd01a603485b70a4625f4134909101de34ec41088230ac22dfa077c0690b6e148c4be909101de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d147bb876b00ce149c161908a86f3101c205913f05b20d8e14b89b5137226c433082f980d21ff41b1899884e7037412081d3030a0e5c146899f00d2118484686cb0d260f3400a801d010a0fbc22f83fb172e2e3c90e82f8830b01a43fe840b080e07dc0c28263043e26d44dc899115d2195c3308bfa84cf090400e87310b4508e63c38290830b1184365908c81a726f403480dd0482074c2308407090657a41e1852101a6116c32b86930d2a1b2c0c2839d051608e48464185936a26f406e824109060f0c29080692bd2101c069845b0cae1a4c34a8185047207dc133821704e61d4403487fd06f22c4c58d8ac1225e4fcc60a43798ea2334c1bc8ba50b962b6a1bcc75100d21ff43bc935312aa2b4c494912e847307dc0fd82170a321adc1394185936a120c03495e9080e034c22d86951372037412081d301a60a2c1bc89bd090601a4af4840708b61a5423086930d9615ac290883d07b6195c7af84850bba11dc3fe877912aa250c0c28ce70ff61b5411c8720830b253c49a80dd0482074c069828b072226f424180692bd2101c22d869508c21a4c365856b0ffa102c20487710e8a1e5c3db89ac81a714842038409090a26f403485dd2bd2135406e824109060f0c7af84770ffa074c033845101020614146836b06f20e7c1c8883d0a36148c106952522961ad43fd86d50a4e26e406996a30e41034e3308b6715a62d3c06989ea8a4f2ebc5b589ef15ae034c5a9452381ba09040e9848308a20614146839f078612144de80692bd2177423086cb0a4e08862918221175d149e293852b935a1adc4da4527880e102426a90f9223e358c88b42218a462e8432d8b90830b120c06e8241078601a424281d308c2061429386f1105a0882293d4f7062508860fb848308a2148406e8241078626f42308221042e086c3658526844326f40348f5f090a17d42308015232a1b3c0c082211ef2289a110d08d1ef21af45024185890602042288521090a26f403495e901ba09041e18f5f0bea11840148b89030a20f41ed852b04420aaa295c1f7042e086c16685278a4e14665d08b17175e2e4428c8ad68a4f148c9e082728a4719ac32c8661172906160fb8015004e098c4328ce518a61d1c0958185138a288c5068a2714420dfc35b85ca8a43121403480dd0bea074c1cb85208787102c203852281ab03541e184798f3a0efead392fc86b315dc84440dd88c20d6437a83b903a626f44e0898d136a26c4034880114aa25bc4988951297226b4131883d107626e43a486610ef24bf41c6899112f21db40ef80dd17d5098e348826286b30efc1e880690fd611e441689bd06b2266223cc3bf081610241e880690fca1d143f489bd0a5626321dfc9bd00d2149c418882f00d21ff400e8029002a009c4c689b51d6a26e427487490a5a0ee41df89b10ade1f8c3308777129a255c4968921297226b423c80690ffa102c20485c70e8a152c692452d8e9226d403487fd08c2102c20386d50de6091432886570d1a1a1c3bb899d135a255423d86b712861c821dfc74900d21ff420587fb24761ce44ca83b913621b643308777129a255449688d5128652e44d683bf1312086ca9286330d261ad44ce847b0e410ee620584071a190d664c689b5064a0ee403487fd08c2102c20389b90e920e1c29686f3048a194432b868d0d0e1de49db83588a5b0e1c3a480690ffa48ec4ca88e107d226b446f950512a226c433087788a5726644da832500d2074c22f8029002a007401388451d6a09a43b089b10aca268436c854b20fd149e4c68999136a0c94292c1d320b9148e34686508203117c204840709aa1364089859881a7034c0804521879a0fea28ec409080e044c26e451b8eaa1d2456d45198cb64d4a280c24123410fd618983d324590fbe00a8b97013d0f9e3b6863086f700a400a801d004e266475a81c112f10d8e4dc8995070e1de41db94a712990cfe0348409080e044c26c84dd0bb2164a139cb99161e2e549a98ace84cf01a43fe89bd136226e44d6899913121d241c386c10c061de49f9861884c71184205851b0ebe086c367862c84a3101c290845a83f707ec54b8785152107ee1b186bd0d722e620e9c1fb0636102c4de80690ffa26d4128865704f609cc14382630522137c3c389b90e921ddc4aa89591286279c133835903a61ad435e863313121db419f8339132226644c6837b17dd074e12881fb063626f40348273050e098c148878709be1ff432b89b90e921ddc4aa894304ce0d6434389b1133a09ec4da846108161ca4391847b0daa342c36c89a9131a176419c83db0ff61ce40e943598cae26d403487fd0816101c4d686970d6e195436a872284cf07ec1288287137a098c14884df00d21ff432b878713721d243bb894f126a25544a1894d125a26d418d86930d1a26b44d886b729721c8c4c686d51a160ce419e8989108a52d42ec923b1329098e32b8069136a1ff418d847709061a4c34a868d135a26e44d886b70e4e1ca44c68941067a25444cc838726590946034840704a2148c3bd4251880e102c0fd878b136226d413c82510cc219644dc851b135909460fd840708161e2c4de89b508c2094419c89890d9e1af48704251936226d4230898d0de65a5a11cc6b7135907ee18d8985137a07ec12889b9136a101c961867b129a2b8411c826700ce0a44241826308b5) (ReplayFast.packedGroup 6 0x34c41487fd0046098c08083b9028a27044c886d5076e11e206ac2632d660402068c01501a620a40758769081610243a287a5024a1e5c3fe840701a2253457089c103221f6c9e7898c81a3034c3b4840b08121d143df80eb070e1ff43bc877f0e9a137c67389a0812f157404b4027802a034c41480268053005406988290cae009e09f89b0803b1e7c3ae9236802b008c069840b0812055418d899901fe1d740689091104e12144da89c1077a1d1450d87970f4a26540da8991072a0d6c00e8349002a03544d6401d84f609e43bd40158812034c07f875d01a24244205831b090a286c41389c1004626644da87450f2e0ef43d28995036a26441ca835b03ee00a40138015003a3ad406e87dd12ea279c4b788af130a0d1c1c1867122820fac130898106f608dc33940ff8052009c00a801d1d6a008c4cc831b01a626e44119091037e26443b480fe837f008c4cc89b9070e208c27480d3213a25644f3914111b226041ea8994836b2364841908d11b61bf481c415581a2424424280d320ba420c4da8717143642320a2c0d3132a26d4a098325131904961de83b715f5034606889a88203262419589b481ff273442140eb80462662068c023133220944da40978812144a011c15501a2034c0148015003a009c4d08125035e008c0758b63071e13344bc80cb138203fc25283fd13721ff441b838d136a3ad406e84e90e5e2694080850b133a19e423d80970efd03fe0aa80d300460e3c26689c101a2268422f8409080e0dcc1e78509130213741ac89a48047049406980d113421d9c07f8155002a027c230840b0052008c00e8027037e157475a814503a60dac1e683cb1ed618d41528988828b00a40138015003a034c06889a101fe1d9c09281bf0aba3ad42a48991035e1ff44158835138213a406e81450369074e06980d113421d9c0aa909107fa0e6c4e689b9101227020dfc0150812009c25d8a7d0969049606980d113421d9c07f897d02aa005404f840b081204942004155802a03fc04f80d101a6102c204806907f226844be8767024b1d143df8f7881ff01a407f80d3106e26a207fc12501fe034c0aa85630301061641583c8824b034c2048125235205544288767096a137c0df96d7030a27020dfc82b23d906164da880d132203744ca89690369055606889a0824b034406989a10ece061207fc1cf03b206bc069815d01a210244d0815512f226044da88510ece158c25a818501fe264426f80cb06fe04944458959036a1ff44068c290f3e27020dac0d32122427441a89b8830b10242b184ba827f102c20382670c99034603480d104a6034c2058029002a102400e8027105620dc41a89b513823ad44dc867b07161d3406e83c712be26344ca87a52826262450d87450eca1da43d989ad05f22a7206ec0dd04e50346069840b0052005400e8027130a034420783b9136226d468580690ffa20dc41a84851d6a26e4274874d0cc21ddc4a6892d15c204fc4d68765030a1a4c50d862c830b034c0148027002a007441b8eb5081e342c4ce847b217d04fe1dc89b101a6103c4e0801d047a4dfc4c68365067a0f3457387df01ba02da068c985072e126c069846108be00a400a8409003a009c20389b50bfe04fc13386f104d21a344dc8483133a034427a88371d6a11ec85a91470a6214ec5ff9132827f034c415806881bb15bc2b8851d1349035611281be81a7074c82e80d3130a26f406a80d304c60e3c23089b50652262498486cb0a56423206ac0d3130a03744dc838b0a4a26f428d8991036a195c03487fd296e253c51f834f03ee26d41948989027e098c0e98185132a1e6c3a786ff0e2e035484189c1106212120c2c0690ffa061414f89c105b61e6435a874e83f7077c8b141b580d208e40698263002a00740fd8083073206d40e983fb079a04fa0dac015003a101c5c981b48473074c83689b5047203744dc423981a619ec4c241fb84a2120c3bd40dd83f60374069826504c601a441c848504721dea06ec0d303f609943af840b08121d1406e95250c5a07dc14840dd83f601a406982650d1e1e1c06e42658ebe005400e8087010609943478ce0852307ec14884830aa21a3cb5442918ef6034c0e983511ffd07ee0fd80d30052005411884610d96074c14882c320090a4606982f883f7034c01480150462118436581d304c60e6c4b58069107207ec72b809f2a9a0a4417cc985132208044d6429188c21b2c14882c38a5626f2148c45f0b3200740148015004e40b44e08eb504e715d44c041fb88c21b2c0fd908c84cf118400a8023003a009c2038b6d16b21bc2131c985136a0cb44cc40dd89060a42069c9bd01a6037413180d304ce26f2131c21b0a55037606986b5137a01a406e824103a6102c00a840704c6267c145839f0ad620f489f8273232a0b6c0c2836284e726f40e980d30d6a09ca131c0d30d6a26f40e9826304e70b8c133426381a61ad44de80dd03a6005400e919505b60a5c14f827304c6054c349856b0cae021417c83cd07dd09ce4de852b01a5099e4da86bd131106fe20581be81a7118484686cb0d9e034c1c8930881a70374230908d0d9e01a413986cb04c620f40698185853e0eca069c0d32106074c4de8461211a1b2c131851b04e60374034883d07b61b3c0c287fd0482102c00a8409003a0de453985a32526099c19f87e1109e)) (q (ReplayFast.packedGroup 6 0x39f473d8e5d0e160ac408e8ccc8a173f34218852d006614d4900850b21b914d69a3851310b622d48658531a08a523c833452da68e052c7e6852b8ba611dc22b90850b82048c66b4513809a10c40ec92951efd12a67e684770a260b5420084a90a4a0fac2fe852718da1704b0f45279c3e4172292cf45085a3cdc7a7870b2ab623cc45a948f1e6512a62548e8287d700ec04793032352014c5de831125260db412383eb0105148e0a3851ba73e3952289c4a928923a0a254cfcd09520b5428944a980ce4d1c0a5804d08623f3423b84a908ae051c7938f4f1ea23d1408e95828a0704745e844a9a68e12a2257cb51177a4c14ab981a688cb023c1ca441f900a32b21c2c6c712090cde80a90211ece140ca8040e59f9a039419b83850d4e0b3c9354411809a10c40ec92951f010e167e68411076e0e141db87f108220b3c9a38fcd1d363a5474e841f1cb9104616793471f9a10c402683b708ca12bc28d84110a31146e026843120e638a447a8315252a3dea1c2c5c50b621fc47594337859e4d1c353926b1ece407c81087f11ce210c4026850881cb3f348038385066e1f1c2f285230a3616c486c87871e92039474a451b8a42423c2f285251e9641b428d842b20963a5c174803b00a64594627451b8e16146c23e45238a423f34218804d0a46149c2d8850ba0d6142c82445278a42149428c906c8a4b14842f287c70f0e211441d90a507a218841fd836d0caa0c4464b8c950db2313a291c0330a4241c4b218861062a23d429185b121b9148e23e90a50c2622a482745218bca1f1c16a95470d9e4d142b240e588a651244228bb901ca2fca19bc3851f9a11dc19b939f08ca051c72a446585aa4d1c23b8431009a11940a38f27252a0c5447a8e291ea111969a38f9d256e437219bc3851f9a144c19b84118b8a16c486f4337a11e0cdc8398e7d20da41ac8198401156e46a422981e918ce10447bd43378e16146c23e842b21220f942908465232622d445f8937066e3d2457c9108866f2ee4a248253055e0cda290ce951cf61476174948f117a442228dc8f3116a1196a4784651cf51466b21870b2809144e218804d235212a2257d071095e43ac23cc4792c8512be2e285b122450e161c2806921150e161c287c9095d0e1629e808f07060e1493a450b8e160992254c4a920e63dec8388509a52a140e0468e28895312a42e290908953590c18a88f528064242034c5cf0f8e4cac3c3883b095201a4852441180721042274c27525a913767a6803520dd044601d81111e9913363598382894f10c425344bd823a3362253c5c1046a129c23e432585aa0c92253cd0f10b11296019920089370964a0b447b8d4e0b3c3664479811a500a208c7ab017e07944488411109511a68c1838288cb1fc481b948f211d118616486ce84e7013c139445f88e63fd2108c3a90a8d005600a8210881f0054929440b802a2822204c01529c5101e00a921487f3005433b43ef802a589a1f5c0150f5d0fa600a8ef487af0054a724229802a08a21e7c0151591045600a8114879700549e243c9802a58aa1e3c0152a610f0e00a86da877f00549dd43bd802a49821dcc0150dd90ede00a84a6876700545d443a9802a1e821cac0151ded0e3600a9384870f00541d4420f802a083a1c1c01508d1038e00a80e28433005410c402b802a00aa139c2ed23c901de03b91fc83e700543508ac904e611949a7873b0c7e18440f982d886ff0bb46f0437b9eb23f8c05f8379958649221b2c3d9141e0c5a1b1ce8105550d6600a930500a600ec5a880b9011e0284a9881a706de042419e951886a30054a24808f0a7a4fbc5de434fa2da221219fc6a726b90cf600a86a11592023ca98827308ca18fc36592412d722d52192d44b23b90be6a20863f04e50b0e08f8f58855b0f44415935e854b14f49a44291805e3b4a139c0150d420244576925084d31cf42a342678f7a490a03bc12f00ed099617482590562214a131c4350b42130424e811f0a05098635382ac84a3090419c828a837700544ad41b38e32567a0d8c1b1037606dc0d98cbe847b419c834849d1ef508e62b7818f24f108de99794d6844312fcb18421f802a0f5ca988ac68407005479d967b0fed0766218917283a7328433a8ca8837f005404985d108d21abc97a41b588ea41ba0c8c44127f9055615391bf24dd05160488093062504fe23590d4824b11bc7814101805e12f4b3040ff88d6411a075c46b20d1037623890c881ab11ac86140978982025a069c46b215103467f285b121b102ae23590d0812f013c05540698fc6213a014c36f1ce9009e7f8811b1f59008e38886ff21450056034801501a61ff4419882901d6009c014838701a21da401180d513820ef404b83e881ab18dc20586570cd2088410f8630812f236c57088df12a203ac1de8029070e009c06980150ffa1de43bf872b0e9a137c3ed86d7012e2d4a011c0d101d6034c01180d481a300540698829138200a4013863701d6005406988290ffa0ef40688101028a1e744da89911a1619841df40d1932203ac1de8029070e009c3fe89b50cc22f02014c01501a620cc4dc4027802a034c41989b9136a00a401389b101a20374075801501a620a44e08991130a0ef49a540dd81a2037400a80d310521ff423083b90d0e1bd407f8991135a080c4c440ff8672417206ec0eb002a) (q (ReplayFast.packedGroup 6 0xa9e18d845920360a3c61082591d1500e69258177007201bea7382cf00260cfa01cc1d9017e492c7f6806f1e6600e4798406f854e076405f924b1fda0c6c02782f9247221cc43a83150a5639c4018836700dd0be67fd904f1cf61c2c17c42a783b2492c0bb8fed011e0a9c7998f31017e3fb401cc039118e3952153c3c7054e406c7fd923922aa40644788a6b0a124082153c04f017e00e428680392092149473d41d9a49605dc28181d9251a3e6a0ecc5031f36492c15393df1fda140c16785351ece3dd472e81d910b622d4a478f9c8a6b0cf47c642a78a063c9c9258fed0a0614d42a582a71cce3dc43e98fbc854f1a9c153454b8a061ab41538f9a8a4b0964b4842a7a49605dc7f6850329ce0b3c00982a705ca14948ac4535a4963fb42818f752472149643a83150a490d368c68189069909ce31c82728a6323dca19452d9ce2185474c452b80724cc2292cf6703b23972291c03b0a4305fc04f451b8d4e0b3c9ae451388b230821bcc04f06f1143691c81e92a15142e22c8db08a1316bca01450582f20104a738e7a8a0746a492544dd806207a412c80bf108d132616786a722da4d7225ec25d1ba512a638e8c2a894f565498b44318c6e5342208c46b1e8d0df62a2838285f31f4c1328f32855311ac83f422f814208b6236908c843f1c2c38f90ea83df08bc116837d03de180432a869883fb1514355838283e70be40f940e5aa764b3c0dd40699de2002e925806908da07f40058fcd01ca42143e2908881cb07f40058fcd01ca422c10f8431094a0aa418d8411067a146a154c431094a0aa42548f4c88633d2419e90da843f43247a2833d218d07f623681fd011e0e5435683c71f9a087c82681e92352510c7cd442d831229120fec46d0016087c04783c71f9a10c418d81fd0823137474c41fd9f9a46a4208842d08ee019c091814b03f910c6208808f072a1ab41e3843108af55b474c4431885a170404783c7009a00cc11a885911ca4b7c25f843108f241ba218c2a5011e0f1c8744411811e0f1c864421f811e0f1c80e41118d424902005c46d1f9a04448d4800b1f36407410f841121b5087e01c853d076641340f4920c8017023c1e38457211610c402784a72c1221cc43b888f16ee087c005939f0f56397210fc7c70bca087a005c18f0b623e0c00580cd80763a0a005c0390a4e071c0e4815d019a539c00544a7811e0f1c8444431806610c425393d902363e0a253c431011e0f1c9718f9688af40647b38411ac120cde2828872843f429466f8621259e1f8456293548223087c0888337064a146a088ce992926044219bc2a91e960d6474b42a9867a3cf210fcfcd23520aa4846808f078e0c9410f4333a56e3d22154c04d08623f3407291a9055241bc7cd964310b2239496f84bf2c86217c5bb811b011e0ccc95b90da8667173c9a884c9030e55bc87442a99f9a0aa4208885911ca53f431b808f078e1a8486c85b10de21f5c7178f988553023c1e3833d043f3d2495b8f2681cb406c80e833d1e6101a62368069211902368bb904c80d3492c0728fcd00d2423c046821f05aa4e7c9a3814b08ee3a4422b8e5d0b8210b43e2811d1d2a335c66c85d31c2d087e02790850b8210b4b1c905c811b3f3423b80670862087c16a934702960aa4019808d00ce115c199408d886201b404684a68667013c7c99295023621646878cd885530b549a3843100ce013c23b9015066e115c2e087c50246335c2e99018843f10c40338fcd08ee46a40a5821f0fa6115c7bd850320cd087e21884bd1f9907f622b8bd080d3039410f900700d207e69cf8e8280d3422c7e6908f011e01a415482cf268e3a0ca81815d0a4e07e483985c5231a0624a0741f98e160bac8bd8879118a0ccc19a8f8303fa07e490642a9a11e013c053831315f2456443c891b055101a63e385e500d21e1c42290a510760f44ac583be85530aa42e28707221210042938ded0b9e4222154d05120e60ac48bb421f81ca3f3421885090066142c290850d0a261a9c16a93470862013c0478f83252a046c42c831527b2291451b88e51a1e23d40c382e5272e38a423e82a9097e437c2cf821f0b35144e16a9347006610c402785131f3e3dd4a998e288a274a5408d8315286a23d471490508a1b0b549a392e31f39142e218850b0fa64172285c04f014e41c4b21885922aa4564172834f15f11426218804f203e12f416a8521268e40842848f66897b013c7ff917b235221d49918f66895312a416d90c91d3246a41a88f9b111a436a254d4491d3103968468fcd01ca12a435382cf097a49ac7e684770a1614342e0842d059e4d1c3f8814b1cba115c1db811d0bfa335a286c7f11d21142e16793471f9a11dc0338431009a052c28585c10246115c66b83b70bf9142e7e690cd1e8a171423c930b20cd12f69a3926b203e143480a842d009a0cda254c0e51f9a401c254850b05aa144c842842d097a14941f584ae897b3a6c16a8fcd2352052c23b8e7d1cba115c38584bc8a2712a428582d5055e3f34218804d0066144c2e082352402216c42c8315116a239447a94fd08fa148c28c86d9241240ca291c0671f9a46a40a580670a564372289c2d5219646a4289885b116a14c2285d44908ee142c291850b268e052c7e68477086200cc29692010a56051c7a4452d828e3d12285d34702963f342858e911d36) (ReplayFast.packedGroup 6 0x18e264808f25561a8414785750d960ea42c980630ac610741928c21087a422a1dac0ab01aa4cec04792ab00be13a414784a9076a505420843b5811e4aac02f84e90d4215d41da86cb269e026c1d485470e7a123c1b0820106b2308c1f18c1a84032fa45fb820117c513a63218b5508521ea44d544a9a67601048d880d501560ed4208c411095112ee3668b9f2a8d12a6147830b0802307c55b909088234cec04792ab01561a843f38b550c9211a43e186cb0ebe20ec2ec85810e6d0ed6509805f011e4aac35085750c4215421acd67d20b90bd615782cf08d63d1c8348af305e90c96b3e825d20d90c2e2358e7282e7184c1da907c81ab02ac93b80332676023c35082d52556551c1d486cd0eca1f3c25d83250a8e124c247817323b6190caf38cdb05ca0bf45aa842b0d1e15942088a3709d603520b9d33b011e4aac35082d52a8e0ea436687650f9e12ec2ba40e187ba4d7a057d67d095102ae84180af00a600d404885c70156179c01d8359251e2d445de87f1260a13a41e7850b02e60c2c80d90090c9a180496a848b0c664b34398839f072e3ff42c2859103ea4dd4015861301c2337481390011f8616dc81445e7838a02ae05785c7267200d427483590a1646c4a2482af2506193c31a80aa89d32ef4185803506b2142c98287f10076014c04892d509d24c442f34635977a0b9401d871d04b60cc446288f90c6a11ac84995bb2185193e01a835901d518d638e84392ab518ce47180b68ae70b649b040af815e420a0acc89b1132223c8aa89f4815f3cf431a9339011e4de4319924b078e06947e6908b011e0f1c9cf805902b210ac21184bf20ba42240c485b10c9e079448e887b015e3e0c17381790ae640da0acc08f078e00ec32c81890cb623cc478888f22aa4a74057800705ce05640ae94e7206d196e38e847d2ab616c486284491b2119669cf905c8c9f063c2d8857a8bff17fc1bb464d80b2276a31fc60d085118f62dc811d0a9918d62e390808c674cec7f6924b2105188635094010aea1b2c3de85938b26151c24987ba8c3f420c99d8fed0c3b171c069461ba672320a30cc75f0f25180e301900c8c271c746484611891610a2304c5c70985180e15e905c8c03014cb16836f02120a348fe451f8b72147a1f6c2fd07da0d1225dc6a1261a0e0a1f4c3e90519123624684ba8bff00f4b05415b8312056c8c645f78c12183434c45e78d420e0c2c987a30f521b2c34386f086b33fb41ac45db8802301a2e6d3c30a7e12e2258d4950af50a6e0c7829b10ed07ce8cc81f28277179caba9539027612c43e3968a8b971a2466e446983fa11a2285d5590a160f3a25ec0330979171e00590828b8b10cc47745b787ca16f46fe45a185ce0ac4a3f4575aa4a15d22cec37506da015c064838c8b27151c3078497005515de24983828aeb577c2a3873d0c6115c63f687e10bf1031e06385468ad71e7c41487ce8acf260c4d9832d132d1596414935e8ac71bcc543830e8aa31b2c134c3a904d21f3a2a5cdad188914d6944921a84d709ac33d8b3a8a634c5482e452b81423bc2292c181094d14666479525085e1fda289cc2b184e19b4616450d8ece0ea43e7450b8122014c5de8b5100764a3c185817f24f6065430785098056140e24b80c889bb38047814459861e1bca22bcee90c3e3b72217c37116c22a1a1dac71f22390df648f91a085670acc81d43798e3e43921b3c4b325950cfe2008c7285f30b34a70401180224fa2153c6a506f90a5624984d483b30a545eb419b9c4e0bcc5bd409da99a135429f8564801711bc0058ef080d31a845d8400b88da492c005842f081a025404e8fed00d2066c28181d883df1c2c84741d9a11600ec140908d05ae18a40f7419b801610bc9258095081a02747f68069045a50c4845409da48a002a01cc70720e1002e236908d0336002c16a939f013a00e40d7924b011e11dc0ec82a7028e023c9cf82d503b20be49738f4e85f3023c9cf82d503b23952153d39f2496023c19283c7066639520ecc15f017e4634971837910ea455447488f1076a06cc74d83c72c423aca0cdc00b007206bc28184770336051c793419b813a002c16a80392496140c8c6887522aa23a447883b503663e74b1090908017002c82e409d8072027420681af012a2514034409d807206bc206809500d2002c050906e80733f34005924b26864172005c46d054e027401c806708ee0c6c206800b04be195c1478512813b492c01c809d03360764153c0a1211907662068fcd00160a9c79e82f9067e07641a890da867f1fc41db8e9485f316c429887aa854f0c6c79e8457206e1034005831b1d0651241ac82af200e1c74459908e8337027401c924b0336140c0508f9a8337140c72e803b1e4e066c5398f9a83375124157840d00161c7418d85031eea0b6c1ac8f6711663e7204ec0391f9a46340c48873111e2dd42818f82807311b401c871d249605dc7f6819b03b2010c0528b43013a0abc74c804d04be4134a408f4c83b31c7432b831b08ee10341478e770a15066e23b924b1fda00e432b840d08b205dc18d928d051e066c01c924b02ee11dc7f68657081a116418d8657251a0a3c7378c208337097c6104039a49605dc01c928d211900e684681d9249605dc7f68477081a00e40cd93df059e0a9c19e8e83200e013426e904f209229ac28c85af20a1)))) (q (q (ReplayFast.packedGroup 6 0x20a05fd083013a3fb4069409da64a3ba409d932502663a7c03182750c363c3c7868f071e0629ac2f687c70e1616a40ae81751d8e02fc0e781e31dfe130404e8e22839f385475e413ba64a3ba499281331d3e018c13a81431e1e3c347838f031e1216a421c83d10c3617b43e3813b1c12033c22a8d6714ca196c0e7814716ca21021e8cf03087216a475e943305d623c48aa927e84eb4c9478041e380a6112cac941438e161c74871413b8bda04dca968f3902ea470422a921d266e078c1f883f7091654145f341338b22182422480591d3e018c09d813302862e3c22941438f0e050c2f987c707a209d4045413b8c123a7c9928ee90892018c65387c7027619847868f071d8e3af406794e88c3b1874964466188924db44f6953d233e051a246c46f0cc1114e2f981430f0e114c75b848d0e721d9c1e8944e83cb13040f24671807656ea337d06d0872419a336c1230cd73f2c73f811b1efd19a6385871d21ce4de487046638236048c7c9457986ea135c3dd40b5816a483a218c4310af102d605a88a689373f1c7fd849b20890f4642283d1107519860058efe8cb729940ca803f2b762bc2326c11f1ec117ee02f94f52b3a54bc8f545098a120e0a103c25b0c2a081a26dc28909b514d629a89d48a1f2b3428780f88b5f21c4815450f8a1e03c2223c11d1f463a9a099c4470266133c8f945a18c6e244a0d5c03b0896258a0a3c7b50da501a6844908300d2051c18d80b10ffa100438f8f6e828f051c04780690e3e0c6c05887fd00c606ac3ec833f08022adc701433fa30a1fcc3d48382835702c40318fe8828f02c4034831b0e3e472c1f287fd067d01a633085a108de02c43fe80630bf61f640348fc90cb610042938e0327b6062c6c7406980c602c42d7846f0b4217ec3ec86610ffa06ac32d81470bfa01a4976800d239901a63ec85af1dfe0664034847d0c6e10ac36f93fd127212fc6dc41ab80c602c423785a10bf61f6433087fd1de24e7c16a93470b6a193479e8e831f06063c08d8d9d19d606acaf1464da73e16bc797864d1cd919862d0846f0162018c38385fb9e1a3fa4838939f05aa3a6c9a392b71f39168605887fd0bf6168432dc5af192d16860318707027d02c684480b12105066638385af0fb250e2058c0b10ffa018c2d087f91cc6066489d864f80164202069c00b01a51686327853980c6423a058d0830162422223cc31318a102c699c8479249602c479e8fed0e0e1f64741851385d6012c37140b18162417223cd3390a7202c403185131e9e018c838901f0e3e3fb40bb85af1d36012c12c84790b4210f421d904f21c6432c927847a8a27018c09f40b180c64cec9a0939f0992196c28990b91e8642fc747904300960bb4058465ba6761ff403182d50b6a4224847864f8e0e545a058c193273a5254058464da7c252549ce453b9b4e2c446e5453981424cea134c2690705123629d848d0a7118d600c960e8647002c8314321aaa60c846098322864331cc1908c508c431a9c16686ce8c3b470c2ecc3f515cd0cf62ec957882b7058c0ad41f3867a07ca0dfc53d037d184e0b091268c1f111c499436388c60d8a300c0210c1d0b2e02182ca8b8f0dd4aa245118ace41ca191c323189506b620381ac89871cec39f87ce88d31a84047846880c7018c05085c70a22130a29cc1430a71179e23990a88b771eb42dbc4970e8916962398f148a231444047933a8b27268c848451180c61444aea86a11ed650042a0853f28761b2a2c8cc7b21810ed61c483b48acb42449af83d88aa315447a481891fc515460c9818b1e5d13a6274855110362084657455198ea204c63b45438a86320228dc3c720d9144e85b85a521710c76aa98c33063a0ca4628451180c6028430d450b932e261c19589b2883f31cc20f8caa87b30f642858821101e32c2285cca9101632b2275c2f5212113a66558ca9102e31ca25dc3c71a2112a6adf802a88230f7410143e3a1223c9465943d998e631d44038c78878f144c0e9c1d30cf619c465143b596da0c3c37a4379938628a42768a1886c30f741ec86f486833c6c5124325996a33c427c8cfa85eb378c65940ab85fa4c641e8834080c7420c2e390812676023c03183c7255614fc0558173077e0442055c0ab05ea3a0a185c2b1206d0bd699d806301560bd4147908b015e417217ac08f25560f1c35082d526c258847b586491c41018e03181688403046c02592ea82e71a843218e2080c7018c30e406980be1444a9e4063815649dc99d808f0d42018c0fe806901ab0b3cb33406981aa0ed4031933b011e4aac05586a1040201a4192828f113e1174185878d1b6636c40b990910b76201c6d583c91b6901a6350808f2556150c0fe80690fce1bc45b68649061e1d141e687c30cfe20f2100d33b011e4aac35080d5076a018c0fe80ab29be132c3dd820109760c2c17a861306f241b2100c06913a63dca031c3b501aa4cec04792ab0d42018c8ed864309d2092c00d851b0ac5018e20883e30d420ed406a933b011e4aac05585750d964d3c1d482690a8e1f0c249848f06c2018c147800d0136108c100845d06b217cc6118c1b14d23092208c3e3076a035499d808f255602ac350817f00c60034274828f0aea1b2c13487c306c225cc10043e3876a035499d80ab0082018e04792ab0d4213240318325a3b6190c274824b0ac5) (q (ReplayFast.packedGroup 6 0x4d1c0468f7a85ef20dc1a4426586a20faa06cc053016e06848d0929301b20c4210fc189264107be811817720a507162d8802d29ae063c175887910ee246c48c86e1084e15ea0bbc25b02ed02be3179281233900b6236800b015e3a34057800b215e002c057847700c642c40f781c5015e00b4005821f0142404210fc70b0016099482086a7059e4d1c7c7846521564f7c95b8fcc83df02bc24641c5815e034a0ccd265070505de0f482b122c102be0578e82828755cc319413f827e048c08f8f62827f3ebc08d8ff2815f423405780a1267104c686285b11fbd04160918bd8815f0bdc057822d020a11dc031901f005a1c2c18d813a820b00b4082831b08ee018c57c8f4f209e012c9484105805a096438582651e660c2ca4240af85ee00b418d8105051e0e14803802d08ee018c18d828f026202bc8714131805a11dc031814306360a3c13280af2095041617b847702623a7c016831b08ee018c082959d28390416803802d027e07bc23b806304b2087c21d81c5020a11dc03181ef043e10ec1329049093616a40bb847d14d60664828421fa08a099486541c5805a096423b806301fe09948658105820a07149ff41ef88ee018c0f741c5823e048c7ce91b11fd104fe23b8063014e00b418d941525e604fc24d81c5202a3f0421d812308d61704aad901711f6119419988a103fe40847b383e502be072a0e2c25904ca0d3ca0b8fe8827f11dc031831b0e16087c17d813e82630bdc9df802d08ee018c09881c50e1609942378ee285ef0bdc1164385815e438217bd33905ee00b4925847700c60edc16786a724d6423c23b8063043e3cf484490910fb2144a17bc2f726710e0618d967d051e30aa1bdd2cf24a10d3e7a792f321950cf63218421229e135a199c06305f71f1c232931d26561a8c17d86d3077e5ac217dc05f0122026c9b68a6529ea58b4988849106da0e3217bc3cb14c90b461ef8344858f3a240b18e6a854b1f1c18341ff82f20e149a341cf82362f520dcc2fb26f5068e0bb898f26ee1d9c29e808f072a102c47e81a3067a0e020d9c05f14ca18cc089863f080d068e04783950d5205dc9bb85d5131e4bd420584d1054903460ae8527039500b682e802d1d0502360c481b8805b11dc0168063011a11b40e7408d88ee00b4031933908d6518c2368f4d21a60234870843d01a23e6c01893431fce046c81f8a4527b20c540c390db11ea2dc40d990e881a305e48d882d11fce40740c484bc811b11dc03194631e9a190c8d48f9b26863f9c23b92e3256e10ac902940680e7046c0918f68805b193c99c802d011e11ac02f936d05ee421c8d4846d268601cc1c38fcd137e3e0a039c945200e29940c391a92686052c23b8fcd210a3e0c8468663087617040af92b705aa2f440399089179611740ff83bf17a900b6327933908d600b42369087211e023423c81a30aa2034479383331e5d034602591d710e621d443b888f062a2ddc48c82c705a205741bd83f1023640fc1a781c3085610f499980d087e33e6c7cb872d0b663e7a163cfcd058e406495b8f66858f012ca7682c721b24adc7cc42c7937e0b1a1a7c7ab21b50b1e7cd8f970b6216ccac08f9f0fae1f1c2f28cde811b4d049ef8f3d128a0abc163804b011a40720d1c08f099614f424f83f10c1e0e0c56e83dd17ce068c1ba92d0805b4ce4235846d069e3cf423c802d210a11e424c803108a63d6416886630b8205740acc18902b1126621d84790932198c216449988763f9c7ac8fe9023e50d45228fc7076e1542016c47726822d049ef90e72192501c7cd802d058e047ca1a904c88f301040bc89e121190d3e7a390d521a6430c21d84791f2a00c4a77811f286a0b941a7904688f346c44b98fe12cb21186091845583121262229c03300623d9a1dfc05f01220efc268958727f9108e1b3817a87e3173ca3a43d18cda19ac08f8f5682b305640e143078d4e1182013c027024619320cec0f32796153c0ce42e99c7e278a165c05f099e132c31942c185aa4bb4051804102fd0aa602980910fe24c0c5de928f0a460c449498f39048e038a13ac03f2ad2020a133c2c12119041686e85a9219500460828010824b27fc32f40b5a4fa300407940b18f762b348f5409d8e721cfc31682ca8073049413380b500c60274058927b25fe09d47f685d5076e419401c831308de3bbc75c8eeb1dbe16fcb47427584ce02d404e80b125fe0494031861b2bfa08f425b9065190e1c1c154412584ce02d4031809d016249ec97f90830e3e09d47f685d5076e0c4c57c8df10b7e049213ac09d21061c7c05a80b124f6018c30d84c90275099e133832320ca099e133908300163fb499e4267816a018c04e80b124f6420c38f800b0c3613241898c5104ce3d541748f3484cf0bac173905483c7468c94291a523364f9a0e7c00b215d04ee57c8478813b073c04e907326763fb4841813b2bfa12dc86b8f9f219a1274643870b0e2e19a403190ea839f027499d9083262604ee00590b2813b4cec05a8063013a49ec264831321063fb430f813b01d62be40a18c50816b4cec7f680b48277178409d41758846516c254413b889633f4a2b84d309a219043238b1504ce4bc2099c433237502fe3568307166d027674f8063013a4a3c01d8fed0992420c05f813308d603ac86a870b2ae2411a099c05906262994a7a81cd0482) (ReplayFast.packedGroup 6 0x11be0348c6288c3047c21d444988ea3f9a1ebc4751f35002e1a78ef1063e002cb4f900707ae048c21d905c87af0c7c74143bf82be0efa005c00b035e052c1eb443b8066012c12c925e877f048c97183bf10f90f5e0d794f9034a0f5c0918551178d0f5e72e811d043f06245e3400ba352002c1f88207043e21f40af83bf89de1152005c44900160f5a1d6c123023a396218fc0092a3605a2099c1af034a154484686ff181d00260048f3d211604cc842894520ba11bc741421f87e24b8c10341338086023c36a894502d202845c4848d211604cc8429673210104ce833821f20de04cc831421f8daa2be2082c04b10c640fa03ac5ad224d002679e8105043e002480d80751d5641e402582590f7200cc8fd911710e621d445a8315291e01ac82c811b059e4d1c7d54075a0da11dc74b40098012118480a906704b605dc7489045009600cc8fd82cf10ea4d1c18a866300d500261478009075a0c7c12d807502ee06bc73d8505076e052c72e8e95023a063c0d28cc0863f12bc73e4009875a0c7c00480751d310c7e1d68153051e39f4837825d063d0eb67ff8e7100eb048cb3e91fb087e01d210fc105011e1b5401d83ad02d251242468a73055e087c80d906d077e21cc0c49300877f22d4a47904a843f087c1df9014875b00ec082808f0daa0eb4a24848d055e10ec84c8461a02a419c004908c8877422c1df821fa0ba0bac382825b043d0efe7ff967320210eb607f838503560024213427b831e535c95194ea820b041479e939f05aa09ec051815d090a167c84284611d0509ee9cf82d5070a0fac9a3820700660eb40c483be820b3cf413d9085035e5a7c0a5843b02a65a7c84581051d3212be09180330859041637c8615020a397408e8ce8885b10fc216443bad3e406c738843f25c63d9a1dfc449087e29121d6c3bf0876373c971427ba10a4ba40b4951104f60eb480d904b215a45fc87043ada11a04cc840427b85da40da02bc27b007e54548b5845122d2543424380570bba3df4b018783075912a677f88ef1e0d127e4328da317350916222805928b258c40d786d50ba2134412280e7093e0bac55384ef09fa13ec55089cf2b8e2aca24ac62f0056045424a8244893f1b54073814505d62a7a122c5d10a7a18bc1c192d10c160db41b8824525ea4eac071962e86f73bfc2198f088513338c1448cc486470c8c784435d81261a9c1bd81ba8013096c38282bf001200041ae449b8e0a4b92004c25b05d61c1415f8008893317444414491807a58c4a2c8059088a51cc31194231c8644da246d63128b21114a2d9423022911f6164953b0d4e0c1ca9287c902aa4d6ca8e4479886651c21bfc6f905720dfa23bc04b23f6048c019825924b90bbe0f682c52aaa57e417882ef0bfd11be21f91fb024659d203ac07510e911b62198287a8e227e497d408d9ea6220c3b387d501190156243969f00760a1c8b48055011511ae243805580ae0154b038f7c88bb3c0c22bce49086a3bfa225ce4d086a3c4a046c08d0b2d111e77f92251e0d002e00584468893002c7d1443d80163c5a21dc00b1f4d10e60058724884f002c85e4425801642e21f8c00b1f210fae00590b487af002c72f43cb801642fa1dfc00b1d510e1e0059056870b002c8094351801640921a7d08706670bec7e643239e0610fc724430b809616bc8fd42fba6e605a2103c00b1d1d00261ae83310012081c46042e98e0239020bac08f00760164222817484cb2514945848505aa13240ee823786920ba41a2422f801642da116c00b1fb906ae005906482d3002c84140ff801642ea069c00b208502365c68594805b4304005c46f005a05a40058ef10356193a005c0d308de03fc116802d011a05a40058ef1045e1fc433882fb038b40440bb9040811b00b404680351dd219c4191408d811a08b40168f37273e3af207fc46f01fe08bc0e240ff81fe00b411681c50fe2401c84581ff82ee40da0e2cb4d038a08bc77841c581fe0c6c0058477005a00e411680631de2023c01d816904ca1fc40d9908082d3023479e41318fe212ba07fc38520b903ae04981ed07ae2e6a046c46f045a14ac069846f01d608b4046870b0cb200b2075c08d0e160c2c774408d811a034e11684770a7102360468385066600b482e80d30c9e11240e2908881a700b497f864e811b02340b4838501d604c4069802d00b207fc22584250c6e221c07f41ff88d643440bb9046826300b411687f1169a023623783850666029c01690070c9e023422581ff046e04c423b822d00c604ea098c131045a06bc23b86a7059e49ac2a881a50802149c2fe8d8c826306bc2e08130846f3ba40e28f0683ff00b402c844b045a0e14053847700c614f41db8af919fa109426984d10c6e183411b808f00760e0c01581ff019108de22b834e811b422c1df864f070e08b411b835108fa23cc45a808d055e0b3c8f79036811b06bc053855101190d4621584390cde0714862408d91e223ec8aa88a1260202348334237835e3ba41a882371e0d0efe1c380a708ee08b403183b706262be40d783bf0802149c6f743bf8ba6313a1c3c1af045a17040989067218e0edc0bb9044870b11bc185c02d061608b21a8cb290e963c0a199c46f06663f321a7c477045a018c76e8ee3264e3c32199c02d045a11dc01c830ba73e3bc2103c8a5040d0bee00590ac811b))) (q (ReplayFast.packedGroup 6 0x9e4169807706860a641a44155a15e11b482640ef81de042e13282e881df00fc13c82c5173654548f3808b21a2438491682a501de0d22045c4df058a4a6401f849f04f209ac136407b85a64182016c08b00f600b40138c99004e11cc074d51b21a1022e074807b804e072c0aa808b0216546c03d410b81160554016901b004e072ca7c904b02164362045c08b02ab05540ac81abaa363a0a0acc47d004e00b49d44155805a03fc05680e5084d02060b59210805b00b4040802702aa544464c4155805a03a66d08026805b020401381cb005a022ca88807b9ce201ec73d408b804e072c1c280d300f70624957402d80f6020432b86d509be1a9c16482a5076e00b4a88878d0b6a06aa016c2a50072137c2fe81cb084a08e4016408180f6009c040808b0866179a045c08b004e195c35382c92a760c1c3b2815505ca03ec2f3408b8116153c854408b88e6009a040c07b0102195c0b494f901d2009c0e5808b08660562045c0270396022c0acd0ab2082042e0c792ae8117072c2e2828720910206045807b0cae0204074c6a7059254ec18387652a3a055417892570375022e219901081033fec143901080f7195c01381cb00721b5426f807b23924ee4040849100b21114311811908ea434c07485b902b102060138081015a5222040c2d1004e53e49dc407b804e195c01c84df02a64ee48e4808100b21114b18808b02162bd40a6807b0742384a045c6570daa009c0e580a72772020422294592c62016404a803909be022c0428271226e003c96887430e7612e40ec84751f360d3c86941d9a8461204a008bf50ab2131c2a88be081030b440e5802707ae04749dc865702a600e436a84df01020764b178653090e152c33385dd23490b460e580ad050742bc2e290da83b3195c5ea8bd1011619740ec4081804e072c9dc83d70cae054c01c86d509be0a0cb1780810ca60b441e395c71ebe11d486990af093a18e464242d18cae054c26f91a3078d0a0e9dc811d0cae054c26f8bd505a23d7c25b828316690b465ec86f90e0243a20fcd53527a61c3c4f84077808a09e41a183492c3a0f3403b41cb8b8e009a07dc0fb08f102b623a80279de225140138ef105aa07e41bd83192d3e028c229815d090610ac091804b00da216442f915516ee1214056859f05ca0b440e5431983f20dec09182ef06310dee01c8fcc804f07e4033803909be3bc44a2969f02960dec01383a50a92570425b8bd2874b029c26f800b21a50dee23884df1de22514053800b210d0bbe2dc82ee8633029c26f800b045d0bbe0b1845480ef0c6403b943e85330f3414c961d0b9d0ba6a8a8279007e1182139d66b212107e61e981f884cb09e417741f985d20994b4f81f92a3639220fcc2e904ca5a7c27781f91c923c241d28ee32a223bfc1bd82730a3e1c047838b7d1e1d0e96b4f8f0909de11aca8882c92a760c1c77f876508f2547447383a5111e5132235d69f09790ba61e982e888c311448b4846b2a190f4e4a28ef085d300e426f81f90a920994174814b096e39b472e834f893a4f92174c2e9273e59b202ad51100a90ba62a484ef1c023b1c08e95112a363bfc784837b08f2147c4758f07121e2df42838f0e84cb07e410385c12c9d07e601c80a709be3bc4005822f1d261b549cf951125d242a4823901721a60dfc868805588a2015201cc5e108e600e20d5ce971d3a0ba474a4039869e14ac01c4175808a024c35382cd245a470c0f6861d07a61764312862b062e08ac1b6824b045216ec1c1403988c21b540fc80a7069e00e40d784ef09920c4c8d8817500ce12bc132938f051e06aa257c1f920b911860d780a709de46c42f0854909be12dc36a81f9069e1324189851320d60baca358f9683570bac2ea417583563a0c36a8039035e13bc8d8817504cb17848408d351f0506ae1a781af09de144c0d586d503f2029c0d784ef0a2646c42f0854909be12dc1898f9715f251aa0d5c2cf28923a5201cc34f0bca00e40fc81af095e46c423081aa807300e40fcc34f02d207e42f08513035e029c36a84ef236209949c7908909f63a1c7c745e58142593a132d39f04c907e61a781af03f213ba2e9c7091c31173e13c82d3007e0a642e9926c8b8f02542774175aa3605d21a7c513035e173c2f291b1069e171c2f9ce9921b613ec7cd45cf8b9e546c2e385e50b9e06bc1a791b10a261b540ba90db1f3634d485745e58bc2171ca2845e1835e0d3a2ead67d1831035635380d488c30fc423083848ba7091c18c45cf884e171e0d78471069d17069cf8471084d06ce04881b28703019c1c042a9a73e0aa211cc7fd047103ae02280ea8b7f018c74f41e3807e078a1e8c06707a1049618d81248b67118c71045b186da171a2d7c75300c516a623f80628b43121403145978906018a2cac0910aa105964a4816502be23221f1c83f07c508e636a82388b2349eca15454f850e411a29cd0d12ce642a2296d0e12ce642ba289d51302d11416a89964e89fb0ea43e54273886609ca27dc1930a6902be353953b059202ba198c2eb21a2405c12d87052ce60af485483310b425162277c33318bd134e74c852d0df238b2268c473099f11d486944cb9f663ab408f8d1e897b11c478544af8666186a0dfcf53095a06fa246ce7d1d2e0af4175825b0e0a05dc73d9321076e064c74a4477805e291201cc039040d) (q (ReplayFast.packedGroup 6 0xde0c48df8804f3a648578123005e10d4522400b83124ee4268847500163a6487081230159002e221942301fe3a62004c11d07a2396a002c4df027e0474734400186f6137c0538057012a000400285490142002a002c039000a00dc0b480570002034c004811d05d6009c36a80a7014a506ca8d80590a71002672e941b28923e3c16b82cf1ece0eac7ba400180ae05a426f80a700da0004004817908a2508c099400180da0bac02b8169006e001401380390daa029c03d811d00020294a0d9449055e0164869853921521bfc22894191c320f9486b40a5823a1b5402c8e92800304741758057006e001401380390daa029c000928f02ba016413d90ce80033a4c0008e9480f700dc137406d80ae001401384df014e39f4837831f004e2c8202bc169006e001401380390daa137c05380571de201ec175806d014a04740b5827b01a203bc1db85d10626572c07d81451ebe04ea0a2c16900ae029c26f86d50072009c00280371de201ec175806d014a04740b5827b01a203bc2e895cb076e59cc3c740fb888a508a077cef100f602940b5827b211103460a58e95179a0edc18940a5806e3e0a036c06d210d01ee053806d02d2015c00280270daa39f4834807b20d60edc2e88af92b9641b407d939520c501ee7788027006e3dec08e815480db00dc01380390daa029c03682eb00f6047402c407b806e322a02bc169006e001402b807b1de247241eb816b04f611d486d942308a21114296407b80f6133c778405989be152424e84b7189a01645e94001893a05b408e92eb0002047442e4059ac5e0c5c1b9836b029900de26f80a7006e029402c8009210d01660778169006e016406982eb000a009c01c86d5014e16e47419449059e0c4c62785dd1c3e526a02cc0d301de00dc002802700720162052c169000a06aa02cc2eb0daa029c7419449059e0c4c2a881a5180900de077816901a60bac01386d5014e3174052803702ea0c4c02c853901a20514b39908a828b14f42e890ad0e0a04ec9958aaf06ce0e0a09dd0ad09be42cc1f285c30eea37b48d38df281a3034c05280d12ce645ec14d90d881a3034c02c81b5215501660b4813b01a63174052945900b218dc24d90d0806f04ec06980ef02d231740528ef10662016401b80d1076e0514b39901b0756412a0a2c1c52159016609d803d01a605a405282eb004e00e436a84df28b2111402c9631092a05141228595225228d209dc0d301de317405280a71de2001401386d51d263a5c24687051ce205d409d40a589be31740b480ef01a600140528e8308a205640da90892846421a0dac18f29ae21dc48c94fb2101056602c96312986421a052c0ef02d2317477880d305d600e40bc845102b200dc06894232832405c85490d7057a0f942e940379de2034ca6b887310ee219c48c80372ace404201bc037057a0292068d0ab203245ec01b82bd01a105662288ef105d65164b1889f10c8212fc2cf8159036a1744a0c90d707ca01e496e41b5814e433c80c835d057a41242a88f5a82f30014741416f87ca402a0acc18f0962535a085c0930d4e5002077d08d01de00142388e8303b24a3a077c16901a6001401c86d509be01ec77880ef008a51bc8698e990312042c870852d0e0a516422280592c62508c24a91291495042e228942321b60bacb5f8161279103be778946f203a062401b82bd260203464398867014b058404c407b88e25142036c0270911015e01381b51de1001601c8fcd01a2015c069830b000a01b494680ef03b23e0a036c16f01a5001606880d323f621d418a806d000a21cc45a830b00ae01ec0858f83210e05e49a380a5055e45c481b410b81a203be091800280f701ec069c02720b9015e02b8ef081a3048c0b480270856034c08591fb10ee2ddc0ac81cb01de421c94694ff08fe167c06841d982f2421a0e5c10b02df048c21d900682b305a421580d3021647ec43c88c52cda05641df8f8282b30bac8439347055e4234a8794ff212101ee091843b00ae407403d8702821705a421f8435004e418c9c7906c81df048c17740d3886a05a402b806709be0c8c9c78efe80f7137c0538549001501de238822e80af0254277816900ae009c017812300ee4f6468f82eb29f241aa03bc51702d1015e01c8a59004e048c02b84731a3e0bac8344057887e10d46d0847321524e3c868402780ae009c741402d996e13dc68e4027805a009c0e5803909be012c017812300ee48d4176847510ea347c18a842b086a10fc239806b04a6034c03d908b012a137ca1180ef01fe0b4c94340ffa1b6058496d40efa66603ba03dc0ff084e01ec3149629267e42841a1954f2c25034e11790d3215207e4868407780ee072c0918027005e042c2168123005e412c069815900da4f6442c90492ba6508c221904082b3034c091842b284641240aac5ad0c25042e03b8a83004d03be86d824925b5022e31482f8805b009c045802d206e0f14803408b805a01de03b808a815b10fc23b408b8396048c013802f085a422a03bc02700ee11d4072908c80ef269c013405780ce00b401381cb0072029c36a84df007e05a4a8a80ad01de05bc045807702aa438402b845122d2543402481192552436a045c10b007e09e41628b9b2a2a479c04590e10d4e48b41d884aa81df02b40b495150072029c36a80ef00ee0554a8d90e080ef) (ReplayFast.packedGroup 6 0x1a84a0c85dd0fce4c1c0ac86891085002626f806f0011025e3b2952a804f160c013400980c64a3c945928d051e137c0a586a1011e0e0c29e81590a4e00241638d5f20ba048c12f8cc680df018c94786a1283217743f3845b0de207e432487c308d100e6005802100de05fc350808f00720e0a037c4df0042002c031806f2a36052c350808f0706044425b80970bf216cc13785a90d120a5466e409789be029c005802100de018ca8d814b022212dc0d286a1011e0e0c4b980970a2a151c2498157196a33cc2738cf082af029c2a840978016008403784df00c6546c0a5811112e61a840ab80970b5220b4341409789be029c005802100de018ca8d814b022212dc0d2809682231a84031808f0706137c29f81110b6609bc26a821f0812156c2e585a8843f1a8436580d18d0a165a037c06f02fe137c03784b7014e069400586a10042023c1c1928d251e15d40a586cb0752151c4e5897309be0342037c00b0d42008404783830072137c00580210232052c350808f02222804037840904da116c2d4406f8d42137c088928b0a4e029c037808f07061504122928d0b661b2c3028631043e1dac0d8c2650b2d002614784df029632e4682811d075a399400441198d42023c1c1928f007315642d040278b1a3372010c021025605f400586a109be029c01c821104f209ec0a58277050645bc8be8add0232165c4678689004d04660d88cb5023233ba141c6a10d961a3c2cb4277801600840be812b04ee00e213dd51b00c50616261968d0b16161c1e488cf030a0de213cc00b09be00e41088a01004204ac0be82778d42168413b897b070509de26f84b70b024fc2127ca1513362842108cb7d00c507e635086f10d96210441d86850736186201cc02109be002c01c81d881cb08441c1403989be00e40a580e5014e069401084b7025605f400585a11066025a072c0e500161a8436580390b2e137c0a58021025605f40abc0a7034a137c25b81f8807300e4072c0a7034a008426f84b7025605f400586a101ca093c0ab82718f7a018c35095df0a8e124cb18968d10521682127c0a7034a04ac0be84df029603460c48325196a33c4419917d09e603420b2c34506920bf413b40e5814e069401084df025605f400580630d424d84365827102ca089c3108625042603941c1824f0b2e116c0588563083a00ac24b854701921ea41b985a32631039605381a5025605f4072424f870609e4647842f0fc2151c24b802b2426093c22c4279ac620454a2c42718d421b2c255857529460e0a0fcc68f012f1544192403980424de404b803882cb029c0d28021025605f400586a10aea055e1c180e58aa227f2054c21f0d9500b6647842f26bd0086005806329f2002c03186a109be029c0d2817b02220084137802d0802165c2d088cf070610242d986cb0c8a4ec2016c4df00161a840bd81110042029c0d280a90f821f24138802d015746044678057a36e0cec98c402d80161f043508063245e039426f826f02f6029c0d281f902961b2405585a902ca167c2ae805702c200b44e1811d1ec902ae35086930d0a02ac0ab427187064eb42d940a980161a8401084df02f6044405381a50d96189c13880a909721d042cb8685119e46dc37842718d424b3c1c1426f8886576a010c4df001607e40bd8111014e06940a580630d42008420085270b2e1684af988cf070616cc2aa826588360492010c00b03f2018c01095f284571a8425585190d95008600584df03f205ec0888a01029609943e087c904da003c010826f236e4c6419d822b230109be0bd80a7034a233a115c6a1236e2c7498c86f109fe1924115863084db1a841c184090b66156cae885a884cb002c0bd86a109be4d843658265002e02a43b587d51ffa3122132c00b0d4212ac365952503f2011c18384df02f6044450083830a7e16cc3068597083a00ac064836f06e60ffc124c7f709d509168db83b484731504350821f0d96155c2d0421f843e323a088c06302221f1c2f4822082cb28440b28a3c844315a42e6856c843f1fdc2d9837116c107e6005806309be029ca8d8f5f29f228040d29089211642440c78775182100e68678f950016018c095811d031e16b46688039113221242bd8221215107662fc85a080eb000403a8ece83970c6c60685e91c3e176a0e4c4452441071626f84b702f232f20dacbf102f3127486a4175814e05ae0d2821e823304640e080d0811b174404640758002057c08e80751e4505662008029160a1f9c2ee94190b36166424996c923f105567058c7681a70c6c069414d83023de45f64145a8de423204bc473012d04fe30a8d8a812f3c1c04b8efe8277029c0d2855117c20584099c457095104965e78c6b09ce31a207fcc0f18060cb460340ef807a04bcab5927d2a85034e16f8125186d03466618d8d037a33d2056c2b529010296000907080f70004847405980020f2a005d69b001646a402c816880db081c1df83f080b35a6c24194f908560164a88908111de422202cd69b29f2137c053814b0aa206947418123178d002e0058ef080af062402b84df0296392c2259249255221dc5bb8919039201640af8ec880b3112c26f8435098239442bf880f0511015e08e81231c89002626f800880734a948c5402787921bc2005c4752772134400595112a3653e414190e0801711d40c4800b004d))))) (q (q (q (ReplayFast.packedGroup 6 0x31c3d48133876a13aa088c00500c61a84a8d951102220496261968d18b64d7a088c0050002018c2d0859f0b2e10ac35091072a22137ca8d81e30d96323c2178203002e05040c1817101ce0ff410440fd9726018a077c68916a9031e1c180b10ac610742db802a806f001401b8062811b4a14297400581de0004a8980fd01de001400091b1011a120c21585f30002031c86d912d215d03f604690d3006e03be046842681cf446c88a90f2811b11c404640c780764a3c0e481db272902ae30a908a811b1784000407785ea435a03ad51b1d2501c60d1807680df1cf4aec40659c7e41d2004c61504ba0ae4038400580120014a4493bd006f4dcc000400b97263c3a004cf0b000b4ef4000937311a500067e6807b0016168401b800b00c617742e880090d42001426f80a700ca0004047969f070607f427183c902b2149c2c0931916da01bc23d86cb061e393c9fc812480df1a844278c8e8003002c03186a1006e001400480010d9617440c0806f0b061bc42c0854500ca137c2cb845b0d1201d2037c6a109be01bc1c14001801600dc350808d0002160c06886f08003002c05586c90d420e0c04686570d6a00042cb86930d0a1a3c4c186f1135e26cc4db8967130e0ca41c58a33047610e40c689930782251a055c00b0d420e0c005808d05061a842cb86930d0a260c37889af136626dc4b389bb071628cc11d818d258608fc4c9408d8156019601b800b00c617742e8859f00121a8400284df014e0194047969f070607f41e481590a4e160498c8b6d0de2190c046847b0d960c3c72793f90361023626f8a0126320b942938b9f26c20b5c7bb914b080a402c7394065806e002c03185dd0d42137c03285450b02160c3788643140202343658075806e002c03185dd0ba2393c03a408d801600dc03185dd09be1a8403285830de2190c50085810ba2165c0f8807583023de49f84065806e002c03185d100121a8400284df2556005c4c580650d960604037c0630bba17440374065801600dc03185d10302002c9558065006e018c2ee84df0ba20024002806f9c3a003c00f89dd01f206749fc9191119d0196005803700c61774004800526c201940738f770802159a032c0630bba137c007801f0ba21a84818914b030202340ce88ce806f002c2d0800b006e001400484df014e46a40378075286246a42fc86a1011e0e0cb4f80410b2e29cc07786850c8a183436585151052031c98c802b061e0dcc03240ef8de21bcc2b185710496091c063802a80eb1a8404783832bbe00e4b4682d7299218ac2b5936080df002c03186a1006e023c1c184df00de110c19e8493084101be26f800b000a00dc8d485f90d42023c1c180410142165c53985750d9620a43de8b6d0de2031c300841d005500de004800b00ea01bc2d4842b026600dc74a88ef1d1901be26f806f0bf2029c0d2800b0d4203bc2ac83830aa225fa037c00b00de1682077c075001204ea055c0090016137c22d859680eb002c031938f0016168405381a50012002c00284df00de01d420085270aa2301a03ac5f90d4201d436591570f9215842ae9203081101d650085f9014e069403a85590ac24aac9b090312a4a015c2c940a58eda4c24624836f0e86135c7fe40758d4201d4467808d87120ffc12b838f176901d650085f90d420e0c20485410aaa16cc9b080570c9231243b680f527f20922037c0a7034a002c03185e903123de40c08be08013002c03186a109be0024047951b02320e0c05085a12a2200e45be8583191e01b6b4684c30d9500e6350808f0706577c2ba85f909c25a32010c0fd26310026005827b0016168405384df001600240108211007206047bc806300da0564293814c80db137c50086a1030a1b2c8188c8f2296161c1e48059942a28642728a288073544403140278d4216142c5838312064c62010c4df0016002405381a51ef206040ec800500c6546c3508063004200f40c489fd0706577cb4687e10fd2151c063848f279603e4138903504521b2a010c03d09be58c42229395159a143c0778865283e135c12785768013002c03194f90016018c35080a7034a002401080272b9615642b083b326c2341c36540278016029c0d280090042009c3508189007208e4200852714760e0a01cc00b1ebe018a013c06309be4de4222939529fe2ae42ac855f1402149c9558b0115fa13d458c4021814e06940c4824317c1002603186a12a363d7ca88822b0b421f042b08409005a02aa002c009004200140008f9d000205e431e887d1d610016010806d29f200240108001000a137c0a58174804300840bf80270076002c9cf8009014e029402c8a73062653e400480590002029c0d28189180a072c17385ad20b5009e0bd80218012000426f8027251e052c010803902be3e7201cc0391f39008600080090016009c02c928f000a137c0a580a7004205aa013c4df0016002402c8027004212dc0958001036a3e7201cc11d0389008629e80210119009e00480a7034a062403a816117c100863e385e90ad2088499a400980161a84010808f070600e429e817f09be002c3508021011e0e0c01c853d096e07f4053928f2516052c004806f0222586c94586a1011e138c0fe83830a7a137c053802726322db43788b9f0c8611ec1da830f0a4e0dcc26c812482231a8404784e303fa213c365406f80c6) (ReplayFast.packedGroup 6 0xb43658b851c3a03d2016c6a1071200b4a92914b236e2db4378860500b101b6350806d23021b2c19d82ad263101b62cb803708b6077c03185f50bd600b40369525236d025e3b38c008043001403186a1014e000400e80210d96460426f80e70bea17ac04b81e106c2038498c8b6d28260c3c9168e1d022203d204bc00500c61a840538001003a008436584df01ce17d409b8097051e02f49af83db06420a3c28d40bd89be0004002801d01ce04dc04b81d5014e0084000800500c617d41ec828f20e60f1c07f81932241025e002859709be0074000813708b6018c35080a700421b2c07385f50bd601144e58579236a004470e80f901fa0d5c2b5402d808a18ac676822526c22e7c67392630751008626f80e700c617d42f586a10b2e00b422d809703c20d840109525229602f45b686f10c920162010c0630d420d842fa85eb008a18ac6768225042a4d849af80210359025e2cb84df005a116c07380630bea17ac350812d02720454a92914b012e1fdc54385750c924aac318801f001e287204bc6a126321bc404b936106060b6208ac59709be00b422d80e700c617d42f586a1008a57543158115158e48b42b59361044a084c28787bb23aa1fbc2c980c6822b018c2fa80fd87b24242016c0630bea1a84b128c8f085e00b42c9820281cf018c2fa85eb0d42120c01b845b01ce078407e86cb22ae04445da850d01e904465248ee513d20ea207ec063090600dc22d85f500da02f407090312a49039e350812d027257ec3798345068e192c169939a80db018c2fa85eb0d424c645b686f105fa4754324805919ce1dac8a58745139640c202cc4a707ce03d201bc0630bea17acb128124803b001403180012a26001401b801d00af165c023c6a10d121a3c5aa8a870da21b2a00ec0050b2e0004002801d022200dc02380570a92060a02bc4df00c61a841378549096e015c8db83890e82080c26a817100b1015e26f80632a361a8403680570d9501b69af80e101f9015e35086850b662a1c1c1935f0b25011e0028063006e546c26f81110d4209bc00e8549096e4c645aa8637008e460436587b1139601b419d8ddf07120ff434f836f073210ac9eb859f00ae2a9476384471c9101b60028597000a018c35084df006e0074088826f08560f6492c85a480af11cc2a48e011dfe154c48893a0808f00dc00280d116a900de00286a1003a152408884df140200dc02386cb00ae4d7c1b88a870986194202bc005003a044426f8a01006e1a842a4806d008f1a8428c8c8f085e00b40fb820326c2089410d8140806f001408884df1402018c35080372a22011c02b86cb26be0ab450383db078e0c848364057808e00140319511006e044400e805726c24d7c1568a0707b60c742444057800a018ca8880370222137c00e8549014e3ddc02b40779346144202bca0100ae0b642ba83b280af1b2435081f72baa18ac1128213059a089c0a0813b0b2d011e00e85490306044402b801d0a92272c002814d263200dc26f8a01008e0f346ef83fd06de135c25d80e6808f00140a691810d42018c3788b6d26320004a88803709be029c0998047051e0b64049829d022a001408884df140201dc00e413389be0b34099414d800a1a8402b86f1012e044426f8a01003a11cc26f8549096e32947008c891e1d04ce4e9830f01fb0dcc1b5814f03c1015e00286a100c61bc498c9511006e044426f8a01003a152425b80a726c21b2c02b8f77008e0b64049829d022a060c0738d1121221dd407e8aa51c0103f62988db681cf137c2a484b727e1015e3509361059a04ca01bc0050222137c50080630002544401b80570f3e1fdc1f682d300c9015e0008005003a152408884df140200dc03184830d424c64378841b00ae460419c818300ef137c2a484b7078e34449f8405780c6120c20d84df140212dc5cf818302e201641d4403780c6544435093610d9640c4a92806500ae092200ec03709be044400280630d4201dc137801d2a3641a407e90a9009e055c93488591e0a405cb218c98803b01dc0888037000a018c35080010906039c3658a8509be044400280630d4201dc137803701ce1b2c8c08483003a10ac98c833b01dd039e0028063090a167c241842b09be1a8413786850d1e2d543798a8704064d7c9b0818302e2039c19d820880ef044407e8037000a137c5008077029a0a3c8688e7320d2435c3ba871b1b91053603b811101fa00dc00280630d42544428c91810d96130c16c968d07662b1c9af83db0b6659741304077800a044426f8a0101fa00dc03186a100020494a8890d100ca01dc9af93190de2025c8c08339078d01de35093610d96549402b87f700ed049635081250455044600280631726000207ec037000a018c350800109be03f4088814d04de48bc3149181059a41a4854904705ce48e443a88e902ae4e642658f1e82af10d474940efa4b20f64879401d803a03ba0a6c0050b2e00dc0538001000a03f408884df029a28040ab89cb096e1a8422d857902b2460416685630836060c0b893f082b31a840538b9f07521e7cb5b818302e20ed410490d682af0b4c8ab83ed173e4d7c1d4818302e228c45128a29100e435a0a6c1f70d424d8436590310c4218a43158625044e0894109821b233605042cb813b08b505060c18171145a28945148a0b0682204c574413b8706)) (q (ReplayFast.packedGroup 6 0x16603880591f9901ee2de83e51bd901ae175818f0a4e01ac8484077a38648b431083f50f7a0eba030c0611de101b67f283e521c901ae384931e80cb3db47dc8d6f1f4100c6018944480c700248474061934e012e038958d02d100e637d9108806f561465683df14864e34274403183a6302c1354021890605a200fc05f282a4db453295df09164e8a00ec18f00ee5372004c00900e1005ea8d80a100721682004c009002e0074a1384410b2e134200ec47500c6109a00bc017134e002200bc01f003a018c00b95f2803f00740288062803b002400e958d003d005e00b8009003a584400fd48908ea002200ed3b900130084031801f0042018c778800923c20072010c021211a24fc004d1a9001100860b48f0b08e25634782401d81421a84031808f070615d436580e52bd2272a00bd1e100c50026000800900c6007400b80211f2600c4a8980011fbe4b8c21584732846430a018c009002e00040108f93003a018c3508f0308ca544c8618fdf0cc64b8c035854c80430024031801f002f01c40048063295a00740048063014e008404a802f002e3e5c7ac94dd031e11cc43a8f95062a23a4b089427285206942638f991f1e10ac0bd9197082e199467c40178042025400b812b14b200740048c9d023600bc025967100d64a9a010cf83003a005c03080211fc63f840d4897080430074004806d0d42018c04783830062012c08d8021040201940b6834d21565ab40b990df21b256cc12f94a91139008601890cf004259c42159476803b0024031801d2a26002400e800100f63e4c74880631fbe00dc2398081218603ec8534037800201ec748801d006e3c0a03dc009003a018ca16844f00f6544c736407b8012018c00e942d089e175ca128e8d069a397200ec0710012018ca56800900c601ec00e844f08823a3203dc0170012018c350804f003a10ac22792591d2a39b474987d72536063c03bc5a7288d005e00b800880e30004842406d80c61a8424182d5128a113422095e90a32460201bc0370a4501ae2cf842b0b5100de00494f900c5007e2eb85a0803b165c004401780c6178c2d040098012109c7cd80012192005ca568fe7003e436ca168057085642bc81f801d10b1007e0188427000243241009671006e434a004c01f00120fc400096771f25007e23a806a803b007ca168463003901ae035800900da544c038800880db0024282806b802e000403583eb1fbe120c21592e280d70024007d67702d100260048ea100120fc40008f93295a00247cb806d1f32005c0258067014e3d64a6e818f10ea0c540358f7b04be1c440568f75034a003c7cc8f67051e054c09f406b87e2120c4a2842b230e3d9a004c009013a002402cd4ad02d1002600b80310002016403b8475002e01b4018804b001201ec8358fe321b2046c12f92e100d501ee00b93e110e6223c3d58fcc80130164018804b00f63c1c7f190d9090625143ab811b08564064004904880f70164018958d090610acb388d2080db00040368f9307e25844440406d80da01ec04ec00107d64dcc44a407b80da514c0b4406d802e0164018800100da01de7ef90c50a2e59c2036d1e100b101967e4820120d5008683490cf1fc2008486b40619e0e3b4c1008f0480b31094116833729b9015e2eb9424806f10aca1440218236063ca6e92a32b5d005e00b8e99026a081c000958d1d21007e2eb93a7085650b200ec42b24d1005e2df8001002e014486440178b7e005c0008483089e225200bc00115aa4212007c6ad1746254c04e922a8003000403d400582f23eda000c0050002003c00b806326e62e4ca89808f00b1005e03186a1011e0e0ca898b930b664dcc2cb80a10d961a142ba400f801e001400084df0b42018c35085df0bea015c3c6400f800a018c0009513000a168400280210b2e018c01b842b002e262c0308065000a018c00085eb0bea01b401b801f003a003c26f8e1d03b603dc524879f03ba165c2158021002e262c35080ee80db137c002801d006e018c00085eb0bea019470e800f003e000407c80f30ed22e042b580fc80cb008400280630d421b2c00085f50bd600dc007801f003a137c2cb868516aa2a1c3fb8ce700ca07742c940658d421b2c31480f92796549a030c4731e0e44b477f4037800a16840008005006e018c2f585f500b31a841344037800a1684010800500c61a843658383000217d406885b28043001403180012a26001401085a0805b1dac6004021803a001403186a10002137c2f585f50042076c0ee802d23021b2c4e58e1d01ca007c00780f7006e5acc1e3856720d900de01680050d42018c000801d00421b2c2fa81dd006e455c0328564805b000401081dd03a2076c00e800500c617d42f586a109be00b402c95250a3215d45cf810b0ae5016626f8001000a007401081db03a2077401680630bea17ac31580590d922e7c2b583a90a160f648394059800a018c00e800100425adc312862b09be076c0e881dd005a165c2fa86a126c20894109821b00b207c403b838280b30e8c02280a7261e03dc22d801f018a02c406383770fde13aa016c59700c617d42f5803708b600b4a92914b0aea2e7c9559361003e005c00780a501ed00b62cb86a10c56189416990310ad60d240b286f12262031403081168043001403180010bea17ac00e86a109be00841c481df00da) (q (ReplayFast.packedGroup 6 0x1c639e962d234202dc1be87fb2ae60db43198b9303ae01ae4e590910f220bd2031c28f0a62018a028c05f00a1015e80d903d00ae428a032c37d00b6069c18880ba80c3000401a928b090a019416094372bb9009e0478383004e03540308065109e1b2c0358b7d0a8d01ae0008483089a12149c7804f014201ac2fc87cf098616143ae80bb2dc244f418895370d310196242848305aa1b34367869305ee2e7a030c08f00020e0c01380d5009e019403882d525da120c2d88061001a5364366967f0c222992038c0010a8e420402f964b14ca5674308406d9f9e3a14a638f84809f00049cf87f100a62ef4009804e80cb0194242406baa26151a032c0a1004e10340308531051e120c031d05d08b657742eb85ef0a521fcc20090910a761c2438d90a280c30b5424284830d9a1b3c22d85ef173d0146ace8428804f00042cb85a10b5e023c1c185470ade544c5be80270792175c1398401016e1bc495f868907b1005e08c80512a22005a02cc4ad0966394a000c0011e79015e384851c80ab01546658dd909f2375202ac055199213b46eb405589ce1394667404b803200340784011802241a40008e93006a3d1a00ec0550909004e5de8b5d00a64a3ca24803b011e46c40e68195010613c414e82a10a1100467498011002600740298091009600fc35a831b0daa2ef4b16805709e255cc188808306da0e3402c80db013e5b3202cc09100a658b45de836d071a16743a08743092e133202bc04b17125b32025c6b50636012c02c956d00ad0166025805921a201841c3817706a1018602c90d100a6012c35a831b0daa2ef4b168311049a51640a981ef0c722cd464f405980961b540b4845109e22ee4469404b8096546c117404ba1a2012c35a8153166a30fa025c04b11a5015e00084751d81012e0008f47007608bc04980530d6a0c6c36a8b5d177a405c180829d0c2a096c8b384070056113c222820d21520c1408790c32b5a309c31c839d073e119a008ce930026015c869822f00b20074029804b06361b545de84f12c5a55cc188824d28b200440308c4121a218e40f7406186361b54242805505b100465de824700a658b45ae8091007e09d40158c4300c20e0c362801080c309d424b80110192150c79695b880b31fc44d38f0480af01d4117404b8006000436a804b1e8e0c6c8698055a51e1fc40298b5d177a0744027d573055218ca025c70501d2186a00ec0011e81004e0008e931e8e00741338012803b004c15e805301220abc00e9017007e020c08482b30d4e07b40758508803b004c18d86d509e2180c0488bbd04822d7401f827d03da0fe2009c2af28923c12000c04b000100267af8168800712140b44001a10e0184000969f128a000c7b38471000601840b48001128a01c402c8009040259dc80c4009928a39c49cf901c800705a4038967708e2002400190da8013000c03080012d3e0164004820108e23e6a004c0590b4e000c0308169000225140318071001217bc6fd895d02a6134c74b400980263a7402c80030002018c0388009035e05a4030936700aa4ba4872905121d20dfc859401380b2063c001800100c60184a848915116a11c474c944925d20abca48400382d20184000806300e200249cf967705aa53640018013090a1b3c36985ef230a5154027801d1d1a3a5c71e8e9c803b0184000969f00c60164100801d0fb23e7a027c059035e0184000939f02d20b5400984852d3e120c9fa86d30006251410e875f00e20024b3b85ef0d9e4614a6c806300d6019408d8bdd17b62f7c3ff90de8027000c0b4807100c20004a6c92ed00260b54b3b89452d3e018c0048059035e1524053804f2a7602bc92a86a705565494172923d07aa2e7c2f794770856015c035810500c901ae0b4807100c20004b3b939f1d29015e03180590b4e063c6cb8d990dae3652027c2d5273e251411b805706860e5c71f804e80af58741e6804fabd20ffa001c00302d100060b4800100074784038400180d64224052806300b2015c8bd887511d221e448d804f05d601c400481af02d2029c2eb94970002000c3828ff90c72106437284bf0fae166c1b28add152601ec74e40038002029403182eb00b206bc872806d0b7a402a000c16900e2525c052806300ae506421594991d2e015c05280632cda05a4a0c842b29321f4c80d8009014e01dcb36806100ae0164052806329321f4c80d928d02ba45ec43a804f11d24e8431d841510e6223c0358001256a056c00180c101860484262890906d20e9c81e405780e205a405e80572d5a42b202bc0bd00c60294175805900ae02c487d405782d201c402b80bd00d601c40b494d921e902f60388169018e02f4b56806b215502f60638063014a1c14175805900d602f48fd825f10f2231419a83e521bd02f6063966d00c60294175805900d601c4004816900c2029ca6c81af1d4643dc3f883e5080202f2063c07102d2525c0638e8502d2536403840c7818e018c052870505d601648fd825f10f2231470f8334818f05a403896ad210102f61898c4a816316f40b740ad89fa0ea4b0c40a582d201c4b3b906b00d701640c785a700c601c4004816900c2029c82e82eb260221dc48c950900d642442f7895d189e0c4c4658b890a623092035c05920ba018c038806102d2512422782af28ee01aa04ec5450f4e0e0a040c16d1f0d) (ReplayFast.packedGroup 6 0x356373800081a30dbc95e40c994ca0002061d0af21ce23b487440c1800216c4a3182ff01765354328873f0d52541a05fc00100be48cc96c842881133f9c86d90af248e3c2a03ec5f9090901d6349934e80e7144c06d8013011201cc5be807d0bae525caf680bf1d060a3c0a98359184e030487280c300ea40ba061c615204103060a98c25184e16f4b50407d8026022406080dc80e7000400980c10a2601cc01a8b7d1d0659dc0a580d12192432c86686630df62f62039d67716fa000403980130112032404f80a3001a12dc05b91a10fa20a8403e8585011d01ce289817f00024c44289809f251e003474191a12c5a0df4949836d02922df400980db0182144cb3b90cd0806035406183e5179e307c12c80728113022406080d9285a430a06cc44d2185022600080db0182144c06c80892c963a0c0a58fef1f52443c0a98b25039d036600080c101b210aca1690ef221a164421b8e8281b70324a2f40d981ca3a0c85490d101b2036a072c0c1292e430a06dc00101b643544268b7d0a2601348698fe11f2a478c86b9069208e4a541f2825f056a398206dc51300223f849738f9481b300042898035017e3a0c7f08f9521524b9c86a40d59fde11c47f840d18a263f7a061d0670183030406185130a45030606085131d06048c16140c18192030428989728193144c0bf40c797b22f3c1968bc88183144c06040c38a2605f409580c309be12dc7008bf08187144c52c84730002025426f8513129605f47ca811d018e030c5ae9311178a5294b1a839d0e6641a2063c001006a4a7a061cf95023a144c04a817d1296030626f929e800b001488840bf8002144c8ee969f001a1482035c2df00d60002048c091000102f620486ca8173130447288490862104a058c4451d0502be0919420814f0bd44d18202806f1f643808036814b58b41c691a081371ce4b0c40938fb229949b6818705ca15f48af8038811f02441c1407b890a16c403d4089888a5992040c45b00f7024402f8a650b12161421492d12c4501de5c9816880eb185487440719712010c4a2809129b217ea036c05f14ca4ff4b168113024d01ae18480be80a31fd40d0805080af0d4c1ec404fa906565a01dc6650cf637fa00ed573016618ca00bc3db0405004e04780130d4a0ea436580130d4a023c000801702d20e0c3d483a901420a9ca928483090a1324367844d0d1e1a1416a86f1007600742fc805d107a14cc032403b8002004c0b480a12a4a120c34784850d4a023c1c187a907522e4c84882f503ba075c8ff401780261cfc39c8741011e0ef2009c169002600047af801705aa00d42d7928b2682121424185b125da53e42b0800d0da602dc319967f2812044c6d483490d2657ca00bc001002603548d480170076014c08c8fed15aa036400e401780264dcc009800129f2422482e8f5f212203548d480a1011e100400b9611271e120c2428041003a01740329537009e015c0c580ff01660c8202bce6b04b23efa027c14b2aa601b405980ff031639ac7ec84a11fa1010635083cf017216cc2048040802f004c0008f5f080253e482e90910142023c1478531002e1a841e785a10b665634aa984090dde1e3417a40178142004c7af94f901aa005a00ec1432341005e844905d212201ac02b4013802e1a9c3508169009e004c00e908b20ba0284035d00703fe423a00ed5130581004e027800102d2028400b86a30d4242240308013210e007482e900705aa5a7c01a819f090616c49769521085624ec00680b7030e422c7c1908f023624f484094d90852421425f955728d2243448b401d81421a8418d801d1d0601ac845401d8d420074000406ba11e018e382838080271a8435186a7002652b47e640138002004c02f936d14ca4e1c214811309ae018c82e928b090a50dc7e640638e7a0c6c7e694f517260db436e806a8027004c844800109b6018c842401380024e7c009813080c7116c7e691b1096e3e0c84091010112381a027c169002e1214350804f0ade544c5be8273058210047e6905d0a4e31cc384908e809f00040b484850b3e005c241844d271e546c05086a10d4e4224030804f23625a7c0318187210a3a0ca17908080c7417484496e10176065c032953701fe062c7e64061a6b21fec028c3db0175013e0008483089a12dc242804f02fe07440ee8b93016e424400691950d8e00a2027c0010906113425b84850d421a9c945809f0146003436391a1016e55cc3198b9303ae4244014cdf71f06440484240279fc63f947f58fdb1c7a3fa200bc1690002023c05080270e7a1d0c27180d500c2421c82e8485009e00a431891810d96272c2b5883717265a347e6801703660a3c04d81630e6500a63a18001014202e40fa8483011e0e0c24b848f09c64e3c01489cb0b6601069d886ca8053000405090892a364e3c241844d200e011c32b84850b3e41743fe8b931e5601048d7809f01464fd400691a1016e18cc0c3836f0052094439982c704b201b4a1780811fa1010600080a1200e023c0bf80cb0082465401582af00b6069c05d82e5206e3a0c019825900a20d2c4e380f715b230b2028c1e911460812027c001011e0e0c01384e30e7a03540308483090a125c249848f0142013c0288063089a01c4006805d013e01d45c9817f00ca0dac9fc835b01ed01d64e590910fe62ae4365868f05e9)))) (q (q (ReplayFast.packedGroup 6 0x2048c00706fa0002027c007009d01c60388000808300040488040813b024404e416f89b600020b6d55d000105ae048839482cb024400383e882c7024419f4161800e5674000415f8002001c04885fa828f001c0a3415b8c6600020acc1f30001055e0038526829f0244101414d800e07ea00ac0910029052600392928287001c55f41418122103a09fc007170904ee048840a827314cc00041378122102209ac091080d04ce04883ee8263128c000412d879e0002093d6e100010496003905c8243001c8f1411f909a000208dd66f00010466003823c821304240004117ac5a000208ac3c3000104469fe8000821f4b34000410b9dda0002082d231000103f695f800081f744ec00040f781220ee207ac091280103be8ff800081d74db400040e9a86e0002073c091075103965b4800081c70244107405d80ba000206dc0910705036604880e281af001c18840b38166000206ac3090001030e00383fa8183001c20040bf8122086205ec00705bd02ee00382d8816f001c16d40ad800e0b8a052c00705b9026e003828c8127001c149408f800e0a2a029c05300010226003828e8057024401540818176000203dc0b7000101e68d0800080df0654000405f80be000202dc25f0d023fe202ac0012b5a3aec329404d800e3bea01cc3a10ce500d60008091014900c6000800704624ac40f5837c80530004003837500b60df200fc00100ba140200bc0910002104400b80ba801f36fc02a90c6800f05a4003800f0a2653e40478fe0801f007c2398039000e003c7ef8007007200040148169006216bc01a8e831fa642247ec8fcf1ebe2b92014c00102d216c40188483090a16bc9c78028807305a49b9808f210d001e00081690b6200c424184850b5e003c01a81af000e1cd401c8001006205a4003800f0e6a00d424184850b6216bc0404007809a05a400394f9011e405a003c04d001e405402690190002007c0b080351d0605a4241842b005e21fc44d889d111e0c5400392ba809b00040d781690b6200c424184850b5e003c01a804d00de000401881690336007c03c94f9150501e6000816900624e3c0cd800f003e00d474190412092491c822404d80f601e4000801f056e00d47418161009a598203cc00102d24e3c00f82b7006a3a0c0d7802f012a53e4044809310b6219c23980790131024e00080351d0605a4a7c801f005e08d42f34089800205a4a7c801f056e06bc00780351d06079cb30886d10d221ac45d831516ee585400080351d06007c0b48483085612142cf91a1017601240c38b3d258e071a03dc001035e05a42d88031090612142d7800f006a01be22d807b0051013600f82b7035e05a4241842b10da21a445d831524120b940494037800202449fe953d26da299424581988063007c23a8001001e007c037805f006247748738089009a11cc87090d31ebe53e4874803721b502260449489003d02269b98030800f001c794406f884e01bc044851321b50226000809b006a3a0c00f809501ae022204dc00f219101be00790c90ade01bc0b48001003e025401a8e8301820222037d0e7084e42bc000801f006a3a0c92384a100de3fdc7af845e80df000401a8e8309422e4c874400f82d252b40074031a0c2007a007c169000203640079611006a57ca007d5e901b200c4007809b0cae039403790db000200d40618e828127000400f80351d06468404980492721026e8f0809a8063036424291e10906178c29480310137323400f4031800216bc24180351d06007c017809b006200042d78c9b003d026e854808f88e6007a037c475003f007c778403988b600a6000805f14ca4db43198029022636a200fc013003e4232014c0912cfe4b4405e80d4803f00e400f81b90001007e0b48039090a17d484880010d6a00e40b484850bea4dcca56848301b60dbc00f806f0fa25a7c25b851301820fccb3c8028803f00040608513006a4afc22d91a1003e035405f808e80df00040b48039295a120c9b980db07e6039c1b784850bea1ad406085132cf254fc8958f0f015a026c39e874300de1acc053808f250a0e843478c0101d637da056c091090a17d4a5693730a26339c1d48df7014e137494283a10d1e03a204dc091000212142fa94ad26e6144c2a3808f013602b435984b5014e181c6fb9285074203ae26e80e9a7d60b82073c001006a0bcc9198347050a116a06dc001007216c491840c180020c348c78513090a2e4c06040d980020b2c0c8404d8002110c03689f0807300e4469804d02d253e401c8f0681270364000404d800200e40b4804d28c6036c7af84850b3e3c3400080931e1d013601c8eff000200e401a8e83009a039c22e8ed31e06062c91340e782d247840008169006a57cc06d40e5800216c417f91dd0176016c37b40db916e00e601c8945200d0356000893b0c16577c0474039800205a4241842b01b65634a7c80390092017c06a40dd823e3f7a06acfcd211242140c59227210100e600080d501b653e47af969f23424774172955f117222d4449893700723e0c3d5908880733f6484480392121036e00080d52d3e039400691a1016e0b940c3955f1172224c06d8f5924363f8206dc0e5001a037406d40e5ad3e148206ec0012d3e01cc8d080b705ca061caaf88b91126486c3d590ce81b75a7c44040d9a3420d1c05d805b0775) (q (ReplayFast.packedGroup 6 0x3d7c04690cd018204ec17a406980d20bec76982fb00021122034c055001e0bec8d4803080ab0ccc17d8041801200ea01bc001014600dc0bd8bca807703040ab8bce806f003c17d80a300025aec0cb8f02801f0bec0b481ab001e014c08b807b29f258ea007c053022e064c000800f008612142f480370292020c01d803f014900de24285e9001e00dc01dc001033e048462140378002003c0218006801f003c0014027807e07b409a4021826a056a007c05302d217440c9807b02b6043400780cd01be4652007c1690bd21744029815b028601ec06881172c7600dc013848300a601ec01085d102de045c08585e9032600040c480550f2a029c09b855d02e20a841518135007e01fc026800e806f02c40364027804e05a42f485d10042167c86f8053022e01ec0ad963b01a2044c0868111006e42cc86681e51f3d00de0c98053010a00f408a818902ca020a013c169035605a42f4805302160144010803700aa174401340218bc605a2000c16900d206bc0008013004202640b54021890a01cc0348f5f02ae06bc060802100021ad42a485e30f2a02a486f848301fa005c03c8117013a02c40b780412b5a00ec60f801f0292188404d403b98e600ec63590c7098243ea04ec04f18ea31cc63c8c77183e1d2405b92c280e701a40d7802106de121424185e300e500860d596110042195c0098069035e000435a84831ebe005c06181250d1e1a2434a8157250a051c60f8c7318f231546378c7103ee09543ac86d7125d01a60b4806926e653e47f14099a582108c24c406980020314034890701b501a603480c50356000c2f485e302b2008404e93730002118c35380d905ca035c3c895f10c4e057436982af0026051c09280a105223b4c7f48709013221bc88440d980d2031409280030bd200849b980c109061a5419040c5813a01a49b980030bd203042f1856f00020312054c0a705ea0f741ed81630fde03ec35080a902590316241801701fa0bd403c8a010f2a1e3435380d6813b000c03485e926e63faa034c0030ade004c03480c50bda0272062c0130c2d00060b484850f8e424406c80010bc601a2000c557037603642ab812d0f8e03749b980db02821b1c062916f06da0dac00040dd80d203662e8816880bb0174029937d1d8a0e4404940c585f6000c01087c7230253842fe8483005201ce07e815a804301cc01040b78f3238aa04ec46f087901ce0b48f5f0886584403984850ba205bc04e87c90aae157409b81410d8e1a6400f8635026502760ac85d126e603040b184ea80e701cc0b4844302b244f40ba865480e71a8c0b4817301b501c61d0815080df3d7c0a7406ba362014c0c980cd00f64654037829d05420684015406580224442012cb890049017e09c83f70209013e00f8092808705a4012d08d009e00949c781ab0086017c24291e100ca53e406087d102ae0552032c1250bf246a40a5866317b21c548598f9f219a489486f405f9ebe5a6a021c04f1f99009602780250086014c066807b03524652021c025009e02dc0d2807328be017c07580c9022e53e40d384850226066c93280c4806303747ac4025816e019402780d90062009404e8072804b46cc021848301fa019c03d807900d600640ad802b002a044c08380c5004a1bac6738fa501e900c606c8065006201c4039c067090500c606c804328be0194039848301fa019c03d803102c2063a06cd45f0086013c029819300f6045c087801d0122052406c8072821f013c8d9804300a601ec0cc819328be05fc09e810e80cb013c05b80650316120a05bc19f016e465406681a30249013e027969a8353045c0cc94f9034d0696b088064834759f40448c16831f144c032848300ce03142c796ab01b5036612380d9010504f609e818f0105068628180da833f0aec15791b3024a067c15f82b51ff5067e15d82af024a46cc82682b1203900d6029813d006906761c88217011d066e2ac80f483330dbc0868107026a020c1058164822302c4088419782463b4a0cacb7d02d106361cc815081af0db41b580d6810f00fc0c68189010d064e029807881c703f4071419180a600f406f8078810b014c01e807b00f2021c3988084806f02c401b406780ce116a0a8c06702a1052e033814a8127019c049408f80ce023a044c067011102160428e82810f021c741408381063a0a097c12f1d0504f609e8e82831f09f4741418d85023a0a03fc07f1d05062e2278e8283131144741403d807a3a0a01fc03f1d05014e0298e82808301042d040a78ffa029a046c68f011901460288162830b3a94092417782ee521a0c1c1bf02d1008e011812482f75afc09241718d8605c204bc55b012d05e61398168810b014c042408780a6021a041c053010505de12f8124818b017c214409d813a0324b3180f4813b03ac064805f0dd610a42c4848480c3018435887a901b5006600c80c502b5014604e805081ef160c2c580f7010105d602e807882e7118c9678485026e1b2a099c0db025a1a9c04840df853a00aa02dc70500b501960508173235212142eb8064806300a403c8091022e05241b6803101be04ca0b9d4d900ce57cc03541718c0e088a061c1390736030a035c17f28bd019624284830bde14a400b80c10fa213aa003c00700d500060038065000101b60368000803b001c00e800080c30184000405180a2) (ReplayFast.packedGroup 6 0x2c00181af002a2df48ca80430032064200ac00d000a002c04280b1211a04940d58193002200545be80d501ca42240b7804d18861c4461d90c70982425200ad08d024a00340d58023002e02b400a4017800200340298117000a064c00181af07be01040a481811ef21cca00ad08d0a6e310a006c00b0022001400181af003600540068017003a4234a36946e803b120c03a81ba802f000400f8089009e00b48d9804503da0e441ce82330a4a381400b81ba801b000400f81af003a0224027802d23660e74292802716fa0034241801901c5009e0008ce7211a067c53b8e05188d007600e908d008651ba00ec00900024e3c00984851de205e40178473212e480484940158036007c1298003035e00440058005055e067400e804d002a004c5be84831de202ec00c842b007202fc876804902ba040200ec0010036007c0ce8003035e0044002801d004e004c045848303761a9c04786930d960e7404b8cba804f0014092801b003a195c00f819d01964234241811f0d2a012c37f908e803b02245c482cd0289006e0048001000606bc008800b024a00141ef8321007e00ec0148c2b0036005414b80d5053e008c60e908d00262df40308c3111ae1c146894015800201340098b7d090602ec00c80fd00ce011400a815f005604b43508213030200c4365401b8052000c0d7800b024a00fc01d83df0642001432b8047018e07040de81b7184a1ccc07f85dd0166006400d8027002a03b442b802b048e0a742fb401b8012000c005812500520f7c190803f0076195c02380c7036e03fc4bb8c1d038230941f080050196271c00d8833185e04a414b801d009b010c05e40478012000c0d78011000a032c084815100e20e4c00d89c7004d00a6000812504b2317c0098025200d0076008800b16fa0f7c2418003024a0c840d78789008e00a40a880c7036e007407f4027804e0492025c0091952271c62b403f824a0c9c1958c2a8077318409240398012195c092800303ee00440d7810900e2054413f801b15d2009e60d832d18ad006e0928c2d065a32a2008c0032bd2055a007c0090002435a003c0011e0900160038003000a002caf48001035e12dc0a5866317a6269c26e4007800600140058013004a06bc003895d0296000425b8f83210e0d3c8424007a11a049404481532cfa001c6134005800606bc01d8001001e014c03d8187000600442418485085602c40c5859f003613740678005000611cc00090c3023a3e52002c00109ba001423981c30bce1a8486190cf0172226200dc0010006120c0c584b7035e04ac0be8bf08023009c0268001007e12dc013805300f6064c01c87310022029461c8c1700360462008c001007e064c25b802701aa00140568c38800b000426e84730022001201cc001007200fc25b80270326000c0d7817d02562f145f28bf117fa029426e84f901aa11cc0324039807e009c029807b0326000c0d7835f00720144056804a80a3009c026404b800212dc61a8c3902062f2a01cd62f007100fe005818b28ed009e00181af001e021c000803f00a601ec0be812b02b6009c0cc819f17c9003e5be800b82ae000e00080090006324c0b48b931f99000e7e68169001646c400184850012000428985f50be23e7c86690df21ae42cc0b784b702ce098c260849d00a6003c6a84003800200247e68169236259a40648187000617d40748f9f219a435c04f85350199002e0048fcd001605a2020c03d00a604f408a403b80020334290403780023f82018c09701f100b61b8836b0125005e000802c801b460402e80908013005c00481690ffa0034018816900ae121200bc169295a00260b48009002e00dc0ee8484806f005c004803702d203bc0eb8484806f3bc400080090a2600dc25b801708e6430c8678f950b562a943fe8139027e00ec1cc93e28077000428990cf02721ff4082811b024e058c86a81d7272500de00b80090ffa04e409f8003027207740eb814d009601ea00bc0370012144c3fe801705ea002428987fd02d2005c01b812509062a3c01d841f185e0cb463b403b8ffa144c00b841f1036200463c403780021ff401b875d01ce1f3a01bc0090ffa144c01b83d8801300040b487fd00620104004803b01ce1f3c3ae83d8807705a402087fd0012049417a8483083e2a3c01d832d103630ba020c00102d21ff403e403b82d21ff463b8801001231e201bcf3f01c20202018c7fd0181003e0e8807a801b005c004c05101ee1212003c0ab200d00060b4958d06660bec0078001000e3c0c8d4814b001a0102003c333001e048c00080091de20ccc17d800f2352052c01d40018666003c092800702ba05a40008095005e11d4864817b2cc221a4435831516ee08d40bb80af215e4384af790e8801b198c018400785f6003c0008125000e052c08491a9031a05441ce8037001a067c63080d280370cb4621400d85f6003c003814b02d253e400c8037021205440ad800d00364f2c1b1805901b500de003800f05f605a4084815107420dac0a591a9031a000405e80ad29f20114b1d801900de02049e582a101b6156c2aa83e2800f000401b805500d201cc8d4800700d901ce331800e80db01540078069024600dc0b482fb000246a405e80ad030607b40228061003200ac07980f106aa01b424085e90aba172406084ea80db05a417d800101fa))) (q (ReplayFast.packedGroup 3 0xa609280050d6a195c23a8437000e010c012811f0002016c00f4005800a004e00580131de10096012816880130024848400180022cd2013d6ad02d1008e4ae81688007000c6d2401f8002435200ec001219d006e00090d080330004861401780060cba00ac001215100460009016801b4e3c0b4400b88e600048434005800252240b480091e160094002800b21d240748648b93271e2df40198fe7215e480486d400b82d23c2c0928043023e0094873806321c100160b495e9001243a2001c169000200340298005007a064c0058011000606bc00a801316fa006401582470266060405a812f00690056002800d007a) (q (ReplayFast.packedGroup 2 0x40c9400380a600060028471003a001435a8125001e00540118043004a03ac013816d026200441728019003e0afc12c86ff002e230c18a800d0036054c0008089087e0614001805f006d008e0028475000d0076011800f032a0072011c00528de00a400d800f000a1ad401280770046004401b84a50031) (ReplayFast.packedGroup 1 0x58009032a001c00980050002003400180cd232a010c14e806b0041001e00984bd000d0036001807a800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37420 : (runProg 6 (evenMask 217) (s37420,get4 s37420 0) p37420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h30 h34 h38 h72 h77 h94 h98 h103 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6493 u30 30) u34 34) u94 94) u98 98)
  have u89 := (R (R (R (R Z6494 u30 30) u34 34) u94 94) u98 98)
  have u59 := (R (R (R (R Z6495 u30 30) u34 34) u94 94) u98 98)
  have u123 := (R (R (R (R Z6496 u30 30) u34 34) u94 94) u98 98)
  have u13 := (R (R (R (R (R Z7343 u30 30) u34 34) u77 77) u94 94) u98 98)
  have good : Claims4 f s37420 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3266,Z7505,(R u1 Z3 1)⟩,⟨Z898,Z4128,Z898,Z898⟩,⟨(R Z1656 u94 94),(R (R Z4767 u8 8) u72 72),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2488,(R Z5747 u120 120),Z2488,Z2488⟩⟩,⟨⟨Z187,Z3415,(R (R (R (R Z7688 u30 30) u34 34) u94 94) u98 98),Z187⟩,⟨Z1031,Z4316,Z1031,Z1031⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R Z4865 u8 8) u72 72),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨Z2670,Z6823,Z2670,Z2670⟩⟩,⟨⟨(R u27 Z522 27),Z3715,Z7802,(R u27 Z522 27)⟩,⟨Z1186,Z4518,Z1186,Z1186⟩,⟨Z2243,Z5073,Z2243,Z2243⟩,⟨Z2864,(R (R Z6993 u34 34) u98 98),Z2864,Z2864⟩⟩,⟨⟨(R (R Z721 u77 77) u94 94),(R (R Z3984 u8 8) u72 72),(R (R Z721 u77 77) u94 94),(R (R Z721 u77 77) u94 94)⟩,⟨(R u27 Z1398 27),Z4662,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2409,(R Z5189 u120 120),Z2409,Z2409⟩,⟨Z3092,Z7234,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3282,(R (R Z7530 u34 34) u98 98),(R u65 Z29 65)⟩,⟨Z925,Z4168,Z925,Z925⟩,⟨(R Z1812 u103 103),(R (R Z4789 u8 8) u72 72),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2568,Z5816,Z2568,Z2568⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3475,(R (R Z7727 u30 30) u94 94),(R (R Z296 u72 72) u102 102)⟩,⟨Z1072,Z4386,Z1072,Z1072⟩,⟨(R Z2139 u34 34),(R (R (R Z4890 u8 8) u72 72) u120 120),(R Z2139 u34 34),(R Z2139 u34 34)⟩,⟨(R u101 Z2729 101),Z6849,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z582,Z3762,Z7845,Z582⟩,⟨Z1206,Z4550,Z1206,Z1206⟩,⟨Z2262,Z5097,Z2262,Z2262⟩,⟨Z2880,Z7023,Z2880,Z2880⟩⟩,⟨⟨Z770,(R (R Z4016 u8 8) u72 72),Z770,Z770⟩,⟨(R u91 Z1430 91),(R Z4696 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2436,Z5364,Z2436,Z2436⟩,⟨(R u121 Z3136 121),Z7260,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3314 u120 120),(R (R Z7588 u34 34) u98 98),(R u65 Z66 65)⟩,⟨(R u91 Z967 91),Z4220,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1849,(R (R Z4808 u8 8) u72 72),Z1849,Z1849⟩,⟨Z2623,(R Z5870 u120 120),Z2623,Z2623⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z3546,(R (R Z7747 u34 34) u98 98),(R u13 (R u1 Z417 1) 13)⟩,⟨Z1111,Z4428,Z1111,Z1111⟩,⟨Z2175,Z4921,Z2175,Z2175⟩,⟨Z2771,Z6895,Z2771,Z2771⟩⟩,⟨⟨Z608,Z3828,Z608,Z608⟩,⟨(R Z1249 u120 120),Z4586,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z2310 101),Z5136,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2940 121),(R (R Z7122 u30 30) u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z796,(R (R Z4048 u8 8) u72 72),Z796,Z796⟩,⟨(R u27 Z1565 27),Z4730,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2453,(R Z5408 u120 120),Z2453,Z2453⟩,⟨Z3192,(R (R Z7401 u34 34) u98 98),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3357,(R (R Z7640 u30 30) u94 94),(R u65 Z129 65)⟩,⟨Z1011,Z4272,Z1011,Z1011⟩,⟨(R u101 Z1899 101),(R (R Z4846 u8 8) u72 72),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2652,Z6758,Z2652,Z2652⟩⟩,⟨⟨Z492,Z3619,(R (R Z7763 u34 34) u98 98),Z492⟩,⟨(R Z1146 u94 94),Z4466,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2224,Z5029,Z2224,Z2224⟩,⟨(R (R Z2829 u39 39) u53 53),(R (R Z6960 u30 30) u94 94),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨(R u13 Z673 13),Z3874,(R u13 Z673 13),(R u13 Z673 13)⟩,⟨(R (R Z1358 u89 89) u94 94),Z4622,(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,⟨Z2371,Z5169,Z2371,Z2371⟩,⟨(R u121 Z2975 121),Z7199,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4090,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1614,(R (R Z4751 u8 8) u72 72),Z1614,Z1614⟩,⟨Z2471,(R Z5495 u120 120),Z2471,Z2471⟩,⟨Z3239,(R (R Z7447 u34 34) u98 98),Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3270,(R (R Z7513 u30 30) u94 94),(R u1 Z10 1)⟩,⟨Z908,Z4136,Z908,Z908⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z4775 u8 8) u72 72),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2523 121),(R Z5770 u120 120),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z191,Z3437,(R (R (R (R Z7692 u30 30) u34 34) u94 94) u98 98),Z191⟩,⟨Z1035,Z4344,Z1035,Z1035⟩,⟨Z2064,(R (R Z4873 u8 8) u72 72),Z2064,Z2064⟩,⟨Z2681,(R (R Z6833 u30 30) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u91 Z546 91),Z3724,Z7811,(R u91 Z546 91)⟩,⟨Z1190,Z4526,Z1190,Z1190⟩,⟨Z2250,Z5079,Z2250,Z2250⟩,⟨Z2868,(R (R Z6997 u34 34) u98 98),Z2868,Z2868⟩⟩,⟨⟨(R u13 Z726 13),(R (R Z3992 u8 8) u72 72),(R u13 Z726 13),(R u13 Z726 13)⟩,⟨(R u27 Z1402 27),Z4670,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2415,Z5199,Z2415,Z2415⟩,⟨Z3096,(R (R Z7242 u30 30) u94 94),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3293,Z7551,(R u65 Z33 65)⟩,⟨Z929,Z4178,Z929,Z929⟩,⟨(R Z1817 u103 103),(R (R Z4794 u8 8) u72 72),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2580,Z5829,Z2580,Z2580⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3495,(R (R Z7735 u34 34) u98 98),(R (R Z321 u5 5) u8 8)⟩,⟨Z1092,Z4396,Z1092,Z1092⟩,⟨Z2144,(R (R (R Z4898 u8 8) u72 72) u120 120),Z2144,Z2144⟩,⟨(R u101 Z2738 101),Z6859,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z590,Z3780,Z590,Z590⟩,⟨Z1214,Z4558,Z1214,Z1214⟩,⟨Z2266,Z5101,Z2266,Z2266⟩,⟨Z2885,Z7047,Z2885,Z2885⟩⟩,⟨⟨(R Z774 u77 77),(R (R Z4024 u8 8) u72 72),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u13 Z1467 13),Z4706,(R u13 Z1467 13),(R u13 Z1467 13)⟩,⟨Z2440,Z5370,Z2440,Z2440⟩,⟨(R u121 Z3143 121),Z7272,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨Z88,Z3319,(R (R Z7592 u34 34) u98 98),Z88⟩,⟨(R u91 Z977 91),Z4234,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1853,(R (R Z4814 u8 8) u72 72),Z1853,Z1853⟩,⟨Z2632,(R (R Z6721 u34 34) u98 98),Z2632,Z2632⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z3564,(R (R Z7751 u34 34) u98 98),(R (R Z455 u77 77) u89 89)⟩,⟨Z1125,Z4442,Z1125,Z1125⟩,⟨Z2197,Z4957,Z2197,Z2197⟩,⟨Z2797,Z6908,Z2797,Z2797⟩⟩,⟨⟨Z612,Z3833,Z612,Z612⟩,⟨(R (R Z1253 u72 72) u120 120),Z4596,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2329,Z5151,Z2329,Z2329⟩,⟨(R u57 Z2947 57),(R (R Z7132 u34 34) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z802 u8 8),Z4060,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1572 27),(R (R Z4735 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2458,(R Z5412 u120 120),Z2458,Z2458⟩,⟨Z3201,(R (R Z7424 u34 34) u98 98),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z161,Z3375,(R (R Z7646 u34 34) u98 98),Z161⟩,⟨Z1015,Z4282,Z1015,Z1015⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R Z4850 u8 8) u72 72),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨Z2656,Z6762,Z2656,Z2656⟩⟩,⟨⟨Z499,Z3645,(R (R Z7767 u34 34) u98 98),Z499⟩,⟨Z1152,Z4478,Z1152,Z1152⟩,⟨Z2229,(R Z5043 u120 120),Z2229,Z2229⟩,⟨Z2843,(R (R Z6972 u34 34) u98 98),Z2843,Z2843⟩⟩,⟨⟨(R u13 Z680 13),Z3880,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z4634 u120 120),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R Z2379 u102 102),Z5175,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z2979 121),Z7208,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z836 1),Z4102,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R Z1628 u30 30),(R (R Z4755 u8 8) u72 72),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2475,(R Z5505 u120 120),Z2475,Z2475⟩,⟨Z3246,(R (R Z7451 u34 34) u98 98),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3274,(R (R Z7522 u34 34) u98 98),(R u65 Z21 65)⟩,⟨Z914,Z4150,Z914,Z914⟩,⟨Z1774,(R (R Z4781 u8 8) u72 72),Z1774,Z1774⟩,⟨Z2537,(R Z5779 u120 120),Z2537,Z2537⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3445,(R (R (R (R Z7696 u30 30) u34 34) u94 94) u98 98),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1039,(R Z4356 u120 120),Z1039,Z1039⟩,⟨(R u121 Z2100 121),(R (R Z4880 u8 8) u72 72),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2688,(R (R Z6841 u34 34) u98 98),Z2688,Z2688⟩⟩,⟨⟨(R u91 Z555 91),Z3745,Z7821,(R u91 Z555 91)⟩,⟨Z1196,Z4534,Z1196,Z1196⟩,⟨Z2254,(R Z5084 u120 120),Z2254,Z2254⟩,⟨Z2872,Z7003,Z2872,Z2872⟩⟩,⟨⟨(R u13 Z737 13),(R (R Z4000 u8 8) u72 72),(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R u91 Z1422 91),(R Z4680 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2424,(R Z5273 u120 120),Z2424,Z2424⟩,⟨(R Z3101 u123 123),(R (R Z7249 u34 34) u98 98),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3300,(R (R Z7567 u30 30) u94 94),(R u1 Z37 1)⟩,⟨Z933,Z4186,Z933,Z933⟩,⟨Z1825,(R (R Z4798 u8 8) u72 72),Z1825,Z1825⟩,⟨(R Z2591 u98 98),(R Z5853 u120 120),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3512,(R (R Z7739 u34 34) u98 98),(R (R Z326 u5 5) u39 39)⟩,⟨Z1096,(R Z4408 u120 120),Z1096,Z1096⟩,⟨Z2156,(R (R Z4902 u8 8) u72 72),Z2156,Z2156⟩,⟨(R u101 Z2746 101),Z6872,(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z596,Z3787,Z596,Z596⟩,⟨(R Z1224 u8 8),Z4568,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2270,Z5109,Z2270,Z2270⟩,⟨(R u57 Z2923 57),(R (R Z7085 u34 34) u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z778,(R (R Z4032 u8 8) u72 72),Z778,Z778⟩,⟨(R (R (R Z1498 u77 77) u89 89) u94 94),(R Z4714 u120 120),(R (R (R Z1498 u77 77) u89 89) u94 94),(R (R (R Z1498 u77 77) u89 89) u94 94)⟩,⟨Z2444,(R Z5378 u120 120),Z2444,Z2444⟩,⟨Z3158,Z7277,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3335,(R (R Z7596 u34 34) u98 98),(R u1 Z104 1)⟩,⟨Z985,Z4244,Z985,Z985⟩,⟨Z1863,(R (R (R Z4822 u8 8) u72 72) u120 120),Z1863,Z1863⟩,⟨(R Z2644 u123 123),Z6730,(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨Z472,Z3572,(R (R Z7755 u34 34) u98 98),Z472⟩,⟨Z1133,Z4450,Z1133,Z1133⟩,⟨Z2207,Z4981,Z2207,Z2207⟩,⟨(R Z2804 u102 102),(R (R Z6935 u30 30) u94 94),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z616,Z3860,Z616,Z616⟩,⟨(R (R Z1330 u25 25) u30 30),(R Z4606 u120 120),(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,⟨Z2348,Z5157,Z2348,Z2348⟩,⟨(R u57 Z2951 57),(R (R Z7136 u34 34) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z807,Z4068,Z807,Z807⟩,⟨(R u91 Z1586 91),(R (R Z4741 u8 8) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2463,(R Z5469 u120 120),Z2463,Z2463⟩,⟨(R Z3208 u94 94),(R (R Z7437 u30 30) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨Z165,Z3382,(R (R Z7650 u34 34) u98 98),Z165⟩,⟨Z1021,Z4296,Z1021,Z1021⟩,⟨(R u38 (R u37 Z1913 37) 38),(R (R Z4854 u8 8) u72 72),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z2660,(R (R Z6796 u34 34) u98 98),Z2660,Z2660⟩⟩,⟨⟨Z506,Z3689,Z7782,Z506⟩,⟨Z1176,(R Z4498 u120 120),Z1176,Z1176⟩,⟨Z2235,Z5064,Z2235,Z2235⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R (R (R Z6982 u30 30) u34 34) u94 94) u98 98),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z689,Z3884,Z689,Z689⟩,⟨(R u91 Z1387 91),Z4642,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2388,(R Z5179 u120 120),Z2388,Z2388⟩,⟨Z2998,Z7212,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z868 65),Z4110,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1642,(R (R Z4759 u8 8) u72 72),Z1642,Z1642⟩,⟨Z2479,(R Z5568 u120 120),Z2479,Z2479⟩,⟨Z3257,Z7471,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3278,(R (R Z7526 u34 34) u98 98),(R u65 Z25 65)⟩,⟨Z921,Z4158,Z921,Z921⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z4785 u8 8) u72 72),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2563,Z5799,Z2563,Z2563⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z3469,(R (R Z7714 u30 30) u94 94),(R (R Z268 u5 5) u8 8)⟩,⟨Z1044,Z4368,Z1044,Z1044⟩,⟨Z2112,(R (R Z4886 u8 8) u72 72),Z2112,Z2112⟩,⟨(R Z2695 u120 120),(R (R Z6845 u34 34) u98 98),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z565,Z3754,Z7832,Z565⟩,⟨Z1200,Z4542,Z1200,Z1200⟩,⟨Z2258,Z5090,Z2258,Z2258⟩,⟨Z2876,Z7016,Z2876,Z2876⟩⟩,⟨⟨Z758,(R (R Z4008 u8 8) u72 72),Z758,Z758⟩,⟨(R u91 Z1426 91),Z4688,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2432 u103 103),Z5297,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u57 Z3106 57),(R (R Z7253 u34 34) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3309,(R (R Z7581 u30 30) u94 94),(R u1 Z43 1)⟩,⟨(R u27 Z941 27),Z4204,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1835,(R (R Z4804 u8 8) u72 72),Z1835,Z1835⟩,⟨Z2600,(R Z5857 u120 120),Z2600,Z2600⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3522,(R (R Z7743 u34 34) u98 98),(R (R Z349 u72 72) u103 103)⟩,⟨Z1102,Z4418,Z1102,Z1102⟩,⟨(R Z2167 u98 98),Z4910,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨Z2766,Z6889,Z2766,Z2766⟩⟩,⟨⟨Z603,Z3822,Z603,Z603⟩,⟨Z1228,(R Z4576 u120 120),Z1228,Z1228⟩,⟨Z2274,Z5131,Z2274,Z2274⟩,⟨(R u121 Z2931 121),Z7111,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z784,(R (R Z4040 u8 8) u72 72),Z784,Z784⟩,⟨(R u27 Z1558 27),Z4722,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2448,Z5392,Z2448,Z2448⟩,⟨(R Z3181 u30 30),Z7283,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3351,Z7614,(R u65 Z118 65)⟩,⟨Z1001,Z4256,Z1001,Z1001⟩,⟨(R Z1867 u98 98),(R (R Z4840 u8 8) u72 72),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2648,Z6750,Z2648,Z2648⟩⟩,⟨⟨Z481,Z3613,(R (R Z7759 u34 34) u98 98),Z481⟩,⟨(R Z1142 u94 94),Z4458,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z2220 u123 123),(R Z5017 u120 120),(R Z2220 u123 123),(R Z2220 u123 123)⟩,⟨Z2813,Z6941,Z2813,Z2813⟩⟩,⟨⟨(R (R u13 (R Z640 u5 5) 13) u45 45),Z3864,(R (R u13 (R Z640 u5 5) 13) u45 45),(R (R u13 (R Z640 u5 5) 13) u45 45)⟩,⟨(R (R Z1354 u89 89) u94 94),Z4614,(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,⟨Z2359,Z5162,Z2359,Z2359⟩,⟨(R u57 Z2955 57),(R (R Z7192 u34 34) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z815,Z4080,Z815,Z815⟩,⟨(R u91 Z1596 91),(R (R (R Z4747 u8 8) u72 72) u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2467,Z5485,Z2467,Z2467⟩,⟨Z3219,(R (R Z7442 u30 30) u94 94),Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z176,Z3388,Z7669,Z176⟩,⟨Z1027,Z4304,Z1027,Z1027⟩,⟨(R u38 Z2025 38),(R (R Z4858 u8 8) u72 72),(R u38 Z2025 38),(R u38 Z2025 38)⟩,⟨Z2664,Z6806,Z2664,Z2664⟩⟩,⟨⟨Z510,Z3694,Z7791,Z510⟩,⟨Z1181,Z4510,Z1181,Z1181⟩,⟨Z2239,(R Z5069 u120 120),Z2239,Z2239⟩,⟨Z2860,(R (R Z6988 u30 30) u94 94),Z2860,Z2860⟩⟩,⟨⟨Z715,(R (R Z3976 u8 8) u72 72),Z715,Z715⟩,⟨Z1394,Z4652,Z1394,Z1394⟩,⟨(R (R Z2403 u39 39) u45 45),(R Z5183 u120 120),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨(R Z3074 u59 59),Z7223,(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z884,Z4118,Z884,Z884⟩,⟨Z1652,(R (R Z4763 u8 8) u72 72),Z1652,Z1652⟩,⟨Z2484,Z5723,Z2484,Z2484⟩,⟨(R Z3262 u123 123),(R (R Z7490 u30 30) u94 94),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3267,Z7506,(R u1 Z5 1)⟩,⟨Z901,Z4130,Z901,Z901⟩,⟨Z1657,(R (R Z4768 u8 8) u72 72),Z1657,Z1657⟩,⟨(R u57 Z2490 57),(R Z5749 u120 120),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z188 u72 72),Z3432,(R (R (R (R Z7689 u30 30) u34 34) u94 94) u98 98),(R Z188 u72 72)⟩,⟨Z1032,Z4328,Z1032,Z1032⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R Z4869 u8 8) u72 72),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2675,(R (R (R (R Z6829 u30 30) u34 34) u94 94) u98 98),Z2675,Z2675⟩⟩,⟨⟨(R u27 Z531 27),Z3716,Z7803,(R u27 Z531 27)⟩,⟨Z1187,Z4520,Z1187,Z1187⟩,⟨Z2245,Z5076,Z2245,Z2245⟩,⟨Z2865,(R (R Z6994 u34 34) u98 98),Z2865,Z2865⟩⟩,⟨⟨(R (R Z722 u77 77) u94 94),(R (R Z3986 u8 8) u72 72),(R (R Z722 u77 77) u94 94),(R (R Z722 u77 77) u94 94)⟩,⟨(R u27 Z1399 27),Z4664,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2411,Z5190,Z2411,Z2411⟩,⟨Z3093,(R (R (R (R Z7238 u30 30) u34 34) u94 94) u98 98),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3283,Z7533,(R u65 Z30 65)⟩,⟨Z926,Z4172,Z926,Z926⟩,⟨(R Z1813 u103 103),(R (R Z4790 u8 8) u72 72),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2571,(R Z5819 u120 120),Z2571,Z2571⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3488,(R (R Z7728 u30 30) u94 94),(R (R Z297 u72 72) u102 102)⟩,⟨Z1081,Z4388,Z1081,Z1081⟩,⟨Z2140,(R (R Z4891 u8 8) u72 72),Z2140,Z2140⟩,⟨(R u101 Z2732 101),Z6851,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z583,Z3763,Z7848,Z583⟩,⟨Z1208,Z4552,Z1208,Z1208⟩,⟨Z2263,(R Z5098 u120 120),Z2263,Z2263⟩,⟨Z2881,Z7029,Z2881,Z2881⟩⟩,⟨⟨(R Z771 u77 77),(R (R Z4018 u8 8) u72 72),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1446,Z4698,Z1446,Z1446⟩,⟨Z2437,Z5365,Z2437,Z2437⟩,⟨(R u121 Z3137 121),Z7265,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3315 u120 120),(R (R Z7589 u34 34) u98 98),(R u65 Z67 65)⟩,⟨(R u91 Z970 91),Z4222,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1850,(R (R (R Z4809 u8 8) u72 72) u120 120),Z1850,Z1850⟩,⟨Z2626,(R Z5871 u120 120),Z2626,Z2626⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z3547,(R (R Z7748 u34 34) u98 98),(R u13 (R u1 Z424 1) 13)⟩,⟨Z1114,Z4430,Z1114,Z1114⟩,⟨Z2179,Z4930,Z2179,Z2179⟩,⟨Z2784,Z6902,Z2784,Z2784⟩⟩,⟨⟨Z609,Z3829,Z609,Z609⟩,⟨(R (R Z1250 u72 72) u120 120),Z4590,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u101 Z2313 101),Z5137,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2942 121),(R (R Z7129 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4050,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1566 27),Z4732,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2454,Z5409,Z2454,Z2454⟩,⟨Z3195,Z7404,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3359,(R (R Z7643 u34 34) u98 98),(R u65 Z130 65)⟩,⟨Z1012,Z4274,Z1012,Z1012⟩,⟨(R u101 Z1901 101),(R (R Z4847 u8 8) u72 72),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2653,Z6759,Z2653,Z2653⟩⟩,⟨⟨Z496,Z3620,(R (R Z7764 u34 34) u98 98),Z496⟩,⟨(R Z1147 u94 94),Z4468,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2225,(R Z5032 u120 120),Z2225,Z2225⟩,⟨(R (R Z2830 u39 39) u53 53),(R (R Z6961 u34 34) u98 98),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨(R u13 Z675 13),Z3875,(R u13 Z675 13),(R u13 Z675 13)⟩,⟨(R u27 Z1364 27),Z4626,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2374,Z5171,Z2374,Z2374⟩,⟨(R u121 Z2976 121),Z7200,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z825 u72 72),Z4094,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1616,(R (R Z4752 u8 8) u72 72),Z1616,Z1616⟩,⟨Z2472,Z5496,Z2472,Z2472⟩,⟨Z3240,(R (R Z7448 u34 34) u98 98),Z3240,Z3240⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3271,(R (R Z7515 u30 30) u94 94),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z910,Z4138,Z910,Z910⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z4776 u8 8) u72 72),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2525 121),Z5774,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z192 u72 72),Z3439,(R (R (R (R Z7693 u30 30) u34 34) u94 94) u98 98),(R Z192 u72 72)⟩,⟨Z1036,Z4348,Z1036,Z1036⟩,⟨(R u57 Z2067 57),(R (R Z4874 u8 8) u72 72),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2682,(R (R Z6835 u30 30) u94 94),Z2682,Z2682⟩⟩,⟨⟨(R u91 Z548 91),Z3725,Z7818,(R u91 Z548 91)⟩,⟨Z1193,Z4528,Z1193,Z1193⟩,⟨Z2251,Z5081,Z2251,Z2251⟩,⟨Z2869,(R (R Z6998 u34 34) u98 98),Z2869,Z2869⟩⟩,⟨⟨(R u13 Z728 13),(R (R Z3994 u8 8) u72 72),(R u13 Z728 13),(R u13 Z728 13)⟩,⟨(R u27 Z1403 27),Z4672,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2418,Z5202,Z2418,Z2418⟩,⟨Z3098,(R (R Z7243 u30 30) u94 94),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3294,Z7553,(R u65 Z34 65)⟩,⟨Z930,Z4180,Z930,Z930⟩,⟨Z1818,(R (R (R Z4795 u8 8) u72 72) u120 120),Z1818,Z1818⟩,⟨Z2585,(R Z5833 u120 120),Z2585,Z2585⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3508,(R (R Z7736 u34 34) u98 98),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1093,Z4400,Z1093,Z1093⟩,⟨Z2147,(R (R (R Z4899 u8 8) u72 72) u120 120),Z2147,Z2147⟩,⟨(R u101 Z2740 101),Z6865,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z591,Z3783,Z591,Z591⟩,⟨Z1216,Z4562,Z1216,Z1216⟩,⟨Z2267,Z5105,Z2267,Z2267⟩,⟨(R u57 Z2915 57),Z7049,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z775,(R (R Z4026 u8 8) u72 72),Z775,Z775⟩,⟨(R (R Z1469 u25 25) u30 30),Z4708,(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,⟨Z2441,Z5375,Z2441,Z2441⟩,⟨(R u121 Z3144 121),Z7274,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3321,(R (R Z7593 u34 34) u98 98),(R u1 Z89 1)⟩,⟨(R u91 Z979 91),(R Z4238 u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1854,(R (R Z4815 u8 8) u72 72),Z1854,Z1854⟩,⟨Z2639,Z6722,Z2639,Z2639⟩⟩,⟨⟨Z459,Z3568,(R (R Z7752 u34 34) u98 98),Z459⟩,⟨Z1127,Z4444,Z1127,Z1127⟩,⟨Z2201,Z4958,Z2201,Z2201⟩,⟨(R (R Z2800 u102 102) u120 120),Z6911,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z613,Z3854,Z613,Z613⟩,⟨Z1307,Z4598,Z1307,Z1307⟩,⟨Z2341,Z5152,Z2341,Z2341⟩,⟨(R u57 Z2948 57),(R (R Z7133 u34 34) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z803 u8 8),Z4062,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1580 91),(R (R Z4736 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2460,(R Z5414 u120 120),Z2460,Z2460⟩,⟨Z3205,Z7427,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3376,(R (R Z7647 u34 34) u98 98),(R Z162 u8 8)⟩,⟨Z1016,Z4286,Z1016,Z1016⟩,⟨(R u38 (R u37 Z1907 37) 38),(R (R Z4851 u8 8) u72 72),(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨Z2657,(R (R Z6782 u30 30) u94 94),Z2657,Z2657⟩⟩,⟨⟨Z501,Z3647,(R (R Z7768 u34 34) u98 98),Z501⟩,⟨Z1158,Z4480,Z1158,Z1158⟩,⟨Z2230,(R Z5053 u120 120),Z2230,Z2230⟩,⟨Z2845,Z6975,Z2845,Z2845⟩⟩,⟨⟨Z682,Z3881,Z682,Z682⟩,⟨(R u91 Z1379 91),(R Z4636 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2380 u102 102),Z5176,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z2980 121),Z7209,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4104,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1631,(R (R Z4756 u8 8) u72 72),Z1631,Z1631⟩,⟨Z2476,Z5507,Z2476,Z2476⟩,⟨Z3247,(R (R Z7452 u34 34) u98 98),Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3275,(R (R Z7523 u34 34) u98 98),(R u65 Z22 65)⟩,⟨Z916,Z4152,Z916,Z916⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z4782 u8 8) u72 72),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2541,(R Z5783 u120 120),Z2541,Z2541⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3446,(R (R Z7699 u30 30) u94 94),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1040,Z4358,Z1040,Z1040⟩,⟨(R u121 Z2102 121),(R (R Z4882 u8 8) u72 72),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2689,(R (R Z6842 u34 34) u98 98),Z2689,Z2689⟩⟩,⟨⟨(R u91 Z557 91),Z3750,Z7822,(R u91 Z557 91)⟩,⟨Z1197,Z4536,Z1197,Z1197⟩,⟨Z2255,Z5085,Z2255,Z2255⟩,⟨Z2873,Z7004,Z2873,Z2873⟩⟩,⟨⟨(R u13 Z739 13),(R (R Z4002 u8 8) u72 72),(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u91 Z1423 91),Z4682,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2427,Z5282,Z2427,Z2427⟩,⟨(R Z3102 u123 123),(R (R Z7250 u34 34) u98 98),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3302,(R (R Z7568 u34 34) u98 98),(R u1 Z38 1)⟩,⟨Z934,Z4190,Z934,Z934⟩,⟨Z1826,(R (R Z4799 u8 8) u72 72),Z1826,Z1826⟩,⟨(R Z2592 u98 98),Z5854,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨Z343,Z3517,(R (R Z7740 u34 34) u98 98),Z343⟩,⟨Z1098,Z4410,Z1098,Z1098⟩,⟨Z2162,(R (R Z4903 u8 8) u72 72),Z2162,Z2162⟩,⟨Z2748,Z6877,Z2748,Z2748⟩⟩,⟨⟨Z598,Z3799,Z598,Z598⟩,⟨(R Z1225 u8 8),Z4570,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2271,Z5113,Z2271,Z2271⟩,⟨(R u57 Z2924 57),(R (R Z7097 u34 34) u98 98),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z780,(R (R (R Z4034 u8 8) u72 72) u120 120),Z780,Z780⟩,⟨(R (R Z1499 u77 77) u89 89),(R Z4716 u120 120),(R (R Z1499 u77 77) u89 89),(R (R Z1499 u77 77) u89 89)⟩,⟨Z2445,Z5379,Z2445,Z2445⟩,⟨Z3172,Z7278,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3337,Z7599,(R u65 Z115 65)⟩,⟨Z989,Z4246,Z989,Z989⟩,⟨Z1864,(R (R Z4823 u8 8) u72 72),Z1864,Z1864⟩,⟨(R Z2645 u123 123),Z6731,(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨Z475,Z3579,(R (R Z7756 u34 34) u98 98),Z475⟩,⟨Z1134,Z4452,Z1134,Z1134⟩,⟨Z2214,Z4988,Z2214,Z2214⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z6936 u34 34) u98 98),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z617,Z3861,Z617,Z617⟩,⟨(R Z1331 u25 25),(R Z4608 u120 120),(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R Z2352 u45 45),Z5158,(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨(R u57 Z2952 57),Z7141,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z809,Z4070,Z809,Z809⟩,⟨(R u91 Z1590 91),(R (R Z4742 u8 8) u72 72),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2464,Z5470,Z2464,Z2464⟩,⟨(R Z3209 u94 94),(R (R Z7438 u30 30) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3384,(R (R Z7651 u34 34) u98 98),(R Z166 u8 8)⟩,⟨Z1022,(R Z4298 u120 120),Z1022,Z1022⟩,⟨(R u38 (R u37 Z1914 37) 38),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨Z2661,Z6800,Z2661,Z2661⟩⟩,⟨⟨Z507,Z3690,Z7786,Z507⟩,⟨Z1177,(R Z4500 u120 120),Z1177,Z1177⟩,⟨Z2236,Z5065,Z2236,Z2236⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z6983 u30 30) u94 94),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z708,Z3885,Z708,Z708⟩,⟨(R u91 Z1388 91),Z4644,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2389,Z5180,Z2389,Z2389⟩,⟨Z3052,(R (R Z7216 u30 30) u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z875 65),Z4112,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1649,(R (R Z4760 u8 8) u72 72),Z1649,Z1649⟩,⟨Z2480,Z5569,Z2480,Z2480⟩,⟨(R Z3258 u123 123),Z7472,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3279,(R (R Z7527 u34 34) u98 98),(R u65 Z26 65)⟩,⟨Z922,Z4160,Z922,Z922⟩,⟨Z1799,(R (R Z4786 u8 8) u72 72),Z1799,Z1799⟩,⟨(R Z2564 u34 34),(R Z5803 u120 120),(R Z2564 u34 34),(R Z2564 u34 34)⟩⟩,⟨⟨Z290,Z3470,(R (R Z7715 u30 30) u94 94),Z290⟩,⟨(R (R Z1065 u5 5) u53 53),Z4372,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z2117,(R (R Z4887 u8 8) u72 72),Z2117,Z2117⟩,⟨(R Z2696 u120 120),(R (R Z6846 u34 34) u98 98),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z576,Z3756,Z7836,Z576⟩,⟨Z1201,Z4544,Z1201,Z1201⟩,⟨Z2259,Z5092,Z2259,Z2259⟩,⟨Z2877,Z7020,Z2877,Z2877⟩⟩,⟨⟨Z759,(R (R Z4010 u8 8) u72 72),Z759,Z759⟩,⟨(R u91 Z1427 91),Z4690,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2433 u103 103),(R Z5308 u120 120),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u57 Z3112 57),(R (R Z7254 u34 34) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3311 u120 120),(R (R Z7582 u30 30) u94 94),(R u65 Z62 65)⟩,⟨(R u27 Z945 27),Z4210,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1836,(R (R Z4805 u8 8) u72 72),Z1836,Z1836⟩,⟨Z2613,(R Z5863 u120 120),Z2613,Z2613⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3524,(R (R Z7744 u34 34) u98 98),(R (R Z350 u72 72) u103 103)⟩,⟨Z1105,Z4420,Z1105,Z1105⟩,⟨(R Z2168 u98 98),Z4911,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u38 Z2767 38),(R (R Z6890 u30 30) u94 94),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z604,Z3823,Z604,Z604⟩,⟨Z1229,Z4578,Z1229,Z1229⟩,⟨Z2275,Z5132,Z2275,Z2275⟩,⟨(R u121 Z2932 121),Z7113,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z787,(R (R Z4042 u8 8) u72 72),Z787,Z787⟩,⟨(R u27 Z1559 27),Z4724,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2449,Z5403,Z2449,Z2449⟩,⟨(R Z3183 u30 30),Z7285,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3352,Z7625,(R u65 Z125 65)⟩,⟨Z1002,Z4262,Z1002,Z1002⟩,⟨(R Z1868 u98 98),(R (R Z4842 u8 8) u72 72),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2649,Z6752,Z2649,Z2649⟩⟩,⟨⟨Z486,Z3614,(R (R Z7760 u34 34) u98 98),Z486⟩,⟨(R Z1143 u94 94),Z4460,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z2221 u123 123),Z5021,(R Z2221 u123 123),(R Z2221 u123 123)⟩,⟨Z2815,(R (R Z6948 u30 30) u94 94),Z2815,Z2815⟩⟩,⟨⟨(R (R u13 (R Z642 u5 5) 13) u45 45),Z3866,(R (R u13 (R Z642 u5 5) 13) u45 45),(R (R u13 (R Z642 u5 5) 13) u45 45)⟩,⟨(R (R Z1355 u89 89) u94 94),Z4616,(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,⟨Z2361,Z5163,Z2361,Z2361⟩,⟨(R u57 Z2956 57),Z7195,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z816,Z4082,Z816,Z816⟩,⟨(R u91 Z1597 91),(R (R Z4748 u8 8) u72 72),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2468,Z5489,Z2468,Z2468⟩,⟨(R Z3233 u59 59),(R (R Z7444 u34 34) u98 98),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨Z181,Z3390,Z7671,Z181⟩,⟨Z1028,Z4308,Z1028,Z1028⟩,⟨Z2028,(R (R Z4862 u8 8) u72 72),Z2028,Z2028⟩,⟨Z2665,(R (R Z6808 u34 34) u98 98),Z2665,Z2665⟩⟩,⟨⟨Z511,Z3696,Z7793,Z511⟩,⟨Z1182,Z4512,Z1182,Z1182⟩,⟨Z2240,Z5070,Z2240,Z2240⟩,⟨Z2861,(R (R Z6989 u30 30) u94 94),Z2861,Z2861⟩⟩,⟨⟨(R (R Z718 u77 77) u94 94),(R (R Z3978 u8 8) u72 72),(R (R Z718 u77 77) u94 94),(R (R Z718 u77 77) u94 94)⟩,⟨(R u27 Z1395 27),Z4654,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2404 u39 39) u45 45),Z5184,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨(R Z3075 u59 59),(R (R Z7228 u34 34) u98 98),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z894,Z4120,Z894,Z894⟩,⟨(R Z1653 u94 94),(R (R (R Z4764 u8 8) u72 72) u120 120),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2485,Z5724,Z2485,Z2485⟩,⟨(R Z3263 u123 123),(R (R Z7491 u34 34) u98 98),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3268,Z7509,(R u1 Z6 1)⟩,⟨Z904,Z4132,Z904,Z904⟩,⟨(R Z1658 u94 94),(R (R Z4770 u8 8) u72 72),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2516 121),Z5750,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z189 u72 72),Z3433,(R (R (R (R Z7690 u30 30) u34 34) u94 94) u98 98),(R Z189 u72 72)⟩,⟨Z1033,Z4332,Z1033,Z1033⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R Z4871 u8 8) u72 72),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2676,(R (R Z6830 u30 30) u94 94),Z2676,Z2676⟩⟩,⟨⟨(R u91 Z541 91),Z3718,Z7804,(R u91 Z541 91)⟩,⟨Z1188,Z4522,Z1188,Z1188⟩,⟨Z2248,Z5077,Z2248,Z2248⟩,⟨Z2866,(R (R Z6995 u34 34) u98 98),Z2866,Z2866⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z3988 u8 8) u72 72),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u27 Z1400 27),Z4666,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2412,Z5191,Z2412,Z2412⟩,⟨Z3094,(R (R Z7239 u30 30) u94 94),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3284,Z7540,(R u65 Z31 65)⟩,⟨Z927,(R Z4174 u120 120),Z927,Z927⟩,⟨(R Z1814 u103 103),(R (R Z4792 u8 8) u72 72),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2574,Z5820,Z2574,Z2574⟩⟩,⟨⟨(R Z298 u102 102),Z3489,(R (R Z7733 u34 34) u98 98),(R Z298 u102 102)⟩,⟨Z1089,Z4390,Z1089,Z1089⟩,⟨(R Z2141 u34 34),(R (R (R Z4894 u8 8) u72 72) u120 120),(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨(R u101 Z2734 101),Z6852,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z588,Z3775,Z588,Z588⟩,⟨Z1210,Z4554,Z1210,Z1210⟩,⟨Z2264,Z5099,Z2264,Z2264⟩,⟨Z2882,Z7038,Z2882,Z2882⟩⟩,⟨⟨(R Z772 u77 77),(R (R Z4020 u8 8) u72 72),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1447,Z4700,Z1447,Z1447⟩,⟨Z2438,Z5367,Z2438,Z2438⟩,⟨(R u121 Z3138 121),Z7267,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3316 u120 120),(R (R Z7590 u34 34) u98 98),(R u65 Z69 65)⟩,⟨(R u91 Z971 91),Z4226,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1851,(R (R Z4810 u8 8) u72 72),Z1851,Z1851⟩,⟨Z2627,Z6714,Z2627,Z2627⟩⟩,⟨⟨(R u65 Z434 65),Z3550,(R (R Z7749 u34 34) u98 98),(R u65 Z434 65)⟩,⟨Z1122,Z4434,Z1122,Z1122⟩,⟨(R Z2193 u59 59),(R Z4933 u120 120),(R Z2193 u59 59),(R Z2193 u59 59)⟩,⟨Z2786,(R (R Z6906 u30 30) u94 94),Z2786,Z2786⟩⟩,⟨⟨Z610,Z3830,Z610,Z610⟩,⟨(R (R Z1251 u72 72) u120 120),Z4592,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u101 Z2316 101),Z5141,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7130 u34 34) u98 98),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z800,Z4052,Z800,Z800⟩,⟨(R u27 Z1570 27),(R (R Z4733 u8 8) u72 72),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2455,Z5410,Z2455,Z2455⟩,⟨Z3196,(R (R Z7412 u30 30) u94 94),Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z139,Z3372,(R (R Z7644 u34 34) u98 98),Z139⟩,⟨Z1013,Z4278,Z1013,Z1013⟩,⟨(R u101 Z1902 101),(R (R Z4848 u8 8) u72 72),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2654,Z6760,Z2654,Z2654⟩⟩,⟨⟨Z497,Z3642,(R (R Z7765 u34 34) u98 98),Z497⟩,⟨Z1148,Z4470,Z1148,Z1148⟩,⟨Z2226,Z5033,Z2226,Z2226⟩,⟨(R Z2831 u39 39),Z6964,(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨(R u13 Z676 13),Z3876,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u27 Z1371 27),Z4630,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2376 u102 102),Z5172,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z2977 121),(R (R Z7204 u30 30) u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4096,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1626,(R (R Z4753 u8 8) u72 72),Z1626,Z1626⟩,⟨Z2473,Z5500,Z2473,Z2473⟩,⟨Z3241,(R (R Z7449 u34 34) u98 98),Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3272,(R (R Z7516 u30 30) u94 94),(R u65 Z19 65)⟩,⟨Z911,Z4140,Z911,Z911⟩,⟨Z1765,(R (R Z4777 u8 8) u72 72),Z1765,Z1765⟩,⟨(R u121 Z2529 121),(R Z5775 u120 120),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z193 u72 72),Z3441,(R (R (R (R Z7694 u30 30) u34 34) u94 94) u98 98),(R Z193 u72 72)⟩,⟨Z1037,Z4352,Z1037,Z1037⟩,⟨(R u121 Z2093 121),(R (R Z4876 u8 8) u72 72),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2683,(R (R Z6839 u34 34) u98 98),Z2683,Z2683⟩⟩,⟨⟨(R u91 Z550 91),Z3727,Z7819,(R u91 Z550 91)⟩,⟨Z1194,Z4530,Z1194,Z1194⟩,⟨Z2252,Z5082,Z2252,Z2252⟩,⟨Z2870,(R (R Z6999 u34 34) u98 98),Z2870,Z2870⟩⟩,⟨⟨Z729,(R (R Z3996 u8 8) u72 72),Z729,Z729⟩,⟨(R u27 Z1404 27),Z4676,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2420,Z5261,Z2420,Z2420⟩,⟨(R Z3099 u123 123),(R (R Z7244 u30 30) u94 94),(R Z3099 u123 123),(R Z3099 u123 123)⟩⟩⟩,⟨⟨⟨Z35,Z3296,Z7558,Z35⟩,⟨Z931,Z4182,Z931,Z931⟩,⟨Z1823,(R (R Z4796 u8 8) u72 72),Z1823,Z1823⟩,⟨(R Z2588 u98 98),(R Z5839 u120 120),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3509,(R (R Z7737 u34 34) u98 98),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1094,Z4402,Z1094,Z1094⟩,⟨Z2150,(R (R (R Z4900 u8 8) u72 72) u120 120),Z2150,Z2150⟩,⟨(R u101 Z2742 101),Z6869,(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z592,Z3784,Z592,Z592⟩,⟨Z1219,Z4564,Z1219,Z1219⟩,⟨Z2268,Z5106,Z2268,Z2268⟩,⟨(R u57 Z2916 57),Z7051,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4028 u8 8) u72 72),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R (R (R Z1494 u77 77) u89 89) u94 94),(R Z4710 u120 120),(R (R (R Z1494 u77 77) u89 89) u94 94),(R (R (R Z1494 u77 77) u89 89) u94 94)⟩,⟨Z2442,Z5376,Z2442,Z2442⟩,⟨(R u121 Z3150 121),Z7275,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3326,(R (R Z7594 u34 34) u98 98),(R u1 Z92 1)⟩,⟨(R u91 Z980 91),(R Z4240 u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1861,(R (R Z4817 u8 8) u72 72),Z1861,Z1861⟩,⟨(R Z2641 u123 123),Z6726,(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨Z460,Z3569,(R (R Z7753 u34 34) u98 98),Z460⟩,⟨Z1128,Z4446,Z1128,Z1128⟩,⟨Z2203,(R Z4962 u120 120),Z2203,Z2203⟩,⟨(R (R Z2802 u102 102) u120 120),Z6912,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z614,Z3858,Z614,Z614⟩,⟨Z1321,Z4602,Z1321,Z1321⟩,⟨Z2342,(R Z5153 u120 120),Z2342,Z2342⟩,⟨(R u57 Z2949 57),(R (R Z7134 u34 34) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z804,Z4064,Z804,Z804⟩,⟨(R u91 Z1584 91),(R (R Z4737 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2461,(R Z5427 u120 120),Z2461,Z2461⟩,⟨(R Z3206 u94 94),(R (R (R (R Z7434 u30 30) u34 34) u94 94) u98 98),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3378,(R (R Z7648 u34 34) u98 98),(R Z163 u8 8)⟩,⟨Z1018,Z4288,Z1018,Z1018⟩,⟨(R u38 (R u37 Z1908 37) 38),(R (R Z4852 u8 8) u72 72),(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨Z2658,(R (R Z6783 u34 34) u98 98),Z2658,Z2658⟩⟩,⟨⟨Z502,Z3649,Z7769,Z502⟩,⟨Z1164,Z4482,Z1164,Z1164⟩,⟨Z2233,Z5061,Z2233,Z2233⟩,⟨Z2847,Z6976,Z2847,Z2847⟩⟩,⟨⟨Z684,Z3882,Z684,Z684⟩,⟨(R u91 Z1380 91),Z4638,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2381 u102 102),Z5177,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z2981 121),Z7210,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z862 65),(R Z4106 u120 120),(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1640,(R (R Z4757 u8 8) u72 72),Z1640,Z1640⟩,⟨Z2477,Z5535,Z2477,Z2477⟩,⟨Z3251,Z7457,Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3276,(R (R Z7524 u34 34) u98 98),(R u65 Z23 65)⟩,⟨Z918,Z4154,Z918,Z918⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z4783 u8 8) u72 72),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2554,Z5789,Z2554,Z2554⟩⟩,⟨⟨Z247,Z3447,(R (R Z7701 u30 30) u94 94),Z247⟩,⟨Z1041,Z4360,Z1041,Z1041⟩,⟨(R u121 Z2106 121),(R (R Z4884 u8 8) u72 72),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2693,(R (R Z6843 u34 34) u98 98),Z2693,Z2693⟩⟩,⟨⟨(R u91 Z558 91),Z3752,Z7826,(R u91 Z558 91)⟩,⟨Z1198,(R Z4538 u120 120),Z1198,Z1198⟩,⟨Z2256,Z5086,Z2256,Z2256⟩,⟨Z2874,Z7008,Z2874,Z2874⟩⟩,⟨⟨Z755,(R (R Z4004 u8 8) u72 72),Z755,Z755⟩,⟨(R u91 Z1424 91),Z4684,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2429 u103 103),Z5293,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R Z3103 u123 123),(R (R Z7251 u34 34) u98 98),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3303,Z7571,(R u1 Z40 1)⟩,⟨Z935,Z4198,Z935,Z935⟩,⟨Z1827,(R (R Z4800 u8 8) u72 72),Z1827,Z1827⟩,⟨(R Z2593 u98 98),Z5855,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R Z347 u72 72),Z3519,(R (R Z7741 u34 34) u98 98),(R Z347 u72 72)⟩,⟨Z1099,Z4412,Z1099,Z1099⟩,⟨(R Z2164 u98 98),Z4904,(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨Z2753,Z6884,Z2753,Z2753⟩⟩,⟨⟨Z600,Z3818,Z600,Z600⟩,⟨(R Z1226 u8 8),Z4572,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2272,Z5117,Z2272,Z2272⟩,⟨(R u57 Z2926 57),Z7098,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z781,(R (R (R Z4036 u8 8) u72 72) u120 120),Z781,Z781⟩,⟨Z1553,(R Z4718 u120 120),Z1553,Z1553⟩,⟨Z2446,Z5381,Z2446,Z2446⟩,⟨Z3179,Z7279,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3339,Z7603,(R u65 Z116 65)⟩,⟨Z995,Z4250,Z995,Z995⟩,⟨(R Z1865 u98 98),(R (R Z4827 u8 8) u72 72),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R Z2646 u123 123),(R (R Z6738 u34 34) u98 98),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z478,Z3589,(R (R Z7757 u34 34) u98 98),Z478⟩,⟨Z1137,(R Z4454 u120 120),Z1137,Z1137⟩,⟨(R Z2217 u123 123),Z5005,(R Z2217 u123 123),(R Z2217 u123 123)⟩,⟨Z2806,Z6939,Z2806,Z2806⟩⟩,⟨⟨(R u13 Z621 13),Z3862,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨Z1347,Z4610,Z1347,Z1347⟩,⟨Z2356,Z5159,Z2356,Z2356⟩,⟨(R u57 Z2953 57),Z7143,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z810,Z4074,Z810,Z810⟩,⟨(R u91 Z1591 91),(R (R Z4745 u8 8) u72 72),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2465,Z5473,Z2465,Z2465⟩,⟨(R Z3210 u94 94),(R (R Z7439 u30 30) u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3385,Z7661,(R Z167 u8 8)⟩,⟨Z1025,(R Z4300 u120 120),Z1025,Z1025⟩,⟨(R u38 (R u37 Z1915 37) 38),(R (R Z4856 u8 8) u72 72),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨Z2662,Z6802,Z2662,Z2662⟩⟩,⟨⟨Z508,Z3691,Z7787,Z508⟩,⟨Z1178,Z4502,Z1178,Z1178⟩,⟨Z2237,Z5066,Z2237,Z2237⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z6985 u30 30) u94 94),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z710,Z3886,Z710,Z710⟩,⟨(R u91 Z1390 91),Z4646,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2392,Z5181,Z2392,Z2392⟩,⟨Z3069,(R (R Z7217 u34 34) u98 98),Z3069,Z3069⟩⟩,⟨⟨(R Z878 u89 89),Z4114,(R Z878 u89 89),(R Z878 u89 89)⟩,⟨Z1650,(R (R Z4761 u8 8) u72 72),Z1650,Z1650⟩,⟨Z2481,Z5677,Z2481,Z2481⟩,⟨(R Z3259 u123 123),Z7476,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3280,(R (R Z7528 u34 34) u98 98),(R u65 Z27 65)⟩,⟨Z923,Z4162,Z923,Z923⟩,⟨Z1801,(R (R Z4787 u8 8) u72 72),Z1801,Z1801⟩,⟨(R Z2565 u34 34),(R Z5812 u120 120),(R Z2565 u34 34),(R Z2565 u34 34)⟩⟩,⟨⟨(R Z294 u72 72),Z3471,(R (R Z7717 u30 30) u94 94),(R Z294 u72 72)⟩,⟨Z1069,Z4378,Z1069,Z1069⟩,⟨Z2130,(R (R Z4888 u8 8) u72 72),Z2130,Z2130⟩,⟨(R Z2698 u120 120),(R (R Z6847 u34 34) u98 98),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z578,Z3757,Z7839,Z578⟩,⟨Z1202,Z4546,Z1202,Z1202⟩,⟨Z2260,Z5093,Z2260,Z2260⟩,⟨Z2878,Z7021,Z2878,Z2878⟩⟩,⟨⟨Z760,(R (R Z4012 u8 8) u72 72),Z760,Z760⟩,⟨(R u91 Z1428 91),Z4692,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2434 u103 103),(R Z5309 u120 120),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u57 Z3118 57),(R (R Z7255 u34 34) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3312 u120 120),(R (R Z7584 u30 30) u94 94),(R u65 Z63 65)⟩,⟨(R u27 Z954 27),Z4214,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1837,(R (R Z4806 u8 8) u72 72),Z1837,Z1837⟩,⟨(R Z2616 u59 59),(R Z5865 u120 120),(R Z2616 u59 59),(R Z2616 u59 59)⟩⟩,⟨⟨(R Z352 u103 103),Z3525,(R (R Z7745 u34 34) u98 98),(R Z352 u103 103)⟩,⟨Z1107,Z4424,Z1107,Z1107⟩,⟨(R Z2169 u98 98),Z4912,(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨Z2768,(R (R Z6891 u34 34) u98 98),Z2768,Z2768⟩⟩,⟨⟨Z605,Z3824,Z605,Z605⟩,⟨Z1232,Z4582,Z1232,Z1232⟩,⟨(R u101 Z2304 101),(R Z5134 u120 120),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2933 121),(R (R (R (R Z7118 u30 30) u34 34) u94 94) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z789,(R (R Z4044 u8 8) u72 72),Z789,Z789⟩,⟨(R u27 Z1560 27),Z4726,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2451,(R Z5404 u120 120),Z2451,Z2451⟩,⟨Z3186,Z7290,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3353,(R (R (R (R Z7633 u30 30) u34 34) u94 94) u98 98),(R u65 Z126 65)⟩,⟨Z1005,Z4264,Z1005,Z1005⟩,⟨(R Z1870 u98 98),(R (R Z4844 u8 8) u72 72),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2650,(R (R Z6754 u34 34) u98 98),Z2650,Z2650⟩⟩,⟨⟨Z488,Z3615,(R (R Z7761 u34 34) u98 98),Z488⟩,⟨Z1144,Z4462,Z1144,Z1144⟩,⟨(R Z2222 u123 123),Z5022,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨Z2824,(R (R Z6949 u34 34) u98 98),Z2824,Z2824⟩⟩,⟨⟨Z671,Z3868,Z671,Z671⟩,⟨(R (R Z1356 u89 89) u94 94),Z4618,(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,⟨Z2367,Z5164,Z2367,Z2367⟩,⟨(R u121 Z2973 121),Z7196,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z819,Z4086,Z819,Z819⟩,⟨(R u91 Z1598 91),(R (R Z4749 u8 8) u72 72),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2469,(R Z5490 u120 120),Z2469,Z2469⟩,⟨(R Z3234 u59 59),(R (R Z7445 u34 34) u98 98),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨Z182,Z3412,Z7674,Z182⟩,⟨Z1029,Z4310,Z1029,Z1029⟩,⟨(R (R Z2036 u8 8) u39 39),(R (R Z4863 u8 8) u72 72),(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨Z2666,(R (R Z6819 u34 34) u98 98),Z2666,Z2666⟩⟩,⟨⟨Z512,Z3708,Z7797,Z512⟩,⟨Z1183,Z4514,Z1183,Z1183⟩,⟨Z2241,Z5071,Z2241,Z2241⟩,⟨Z2862,(R (R Z6990 u30 30) u94 94),Z2862,Z2862⟩⟩,⟨⟨(R Z719 u77 77),(R (R Z3980 u8 8) u72 72),(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u27 Z1396 27),(R Z4658 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z5187 u120 120),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨(R Z3076 u59 59),Z7230,(R Z3076 u59 59),(R Z3076 u59 59)⟩⟩,⟨⟨Z895,Z4122,Z895,Z895⟩,⟨(R Z1654 u94 94),(R (R Z4765 u8 8) u72 72),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2486,(R Z5734 u120 120),Z2486,Z2486⟩,⟨Z3264,(R (R Z7501 u30 30) u94 94),Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3269,(R (R (R (R Z7512 u30 30) u34 34) u94 94) u98 98),(R u1 Z9 1)⟩,⟨Z906,Z4134,Z906,Z906⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z4773 u8 8) u72 72),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2519 121),Z5753,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R Z190 u72 72),Z3436,(R (R (R (R Z7691 u30 30) u34 34) u94 94) u98 98),(R Z190 u72 72)⟩,⟨Z1034,Z4342,Z1034,Z1034⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z4872 u8 8) u72 72) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,⟨Z2677,(R (R Z6832 u30 30) u94 94),Z2677,Z2677⟩⟩,⟨⟨(R u91 Z544 91),Z3722,Z7807,(R u91 Z544 91)⟩,⟨Z1189,Z4524,Z1189,Z1189⟩,⟨Z2249,Z5078,Z2249,Z2249⟩,⟨Z2867,(R (R Z6996 u34 34) u98 98),Z2867,Z2867⟩⟩,⟨⟨Z724,(R (R Z3990 u8 8) u72 72),Z724,Z724⟩,⟨(R u27 Z1401 27),Z4668,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2414,Z5192,Z2414,Z2414⟩,⟨Z3095,(R (R Z7241 u30 30) u94 94),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3291,Z7546,(R u65 Z32 65)⟩,⟨Z928,(R Z4176 u120 120),Z928,Z928⟩,⟨Z1815,(R (R Z4793 u8 8) u72 72),Z1815,Z1815⟩,⟨Z2578,(R Z5828 u120 120),Z2578,Z2578⟩⟩,⟨⟨Z300,Z3491,(R (R Z7734 u34 34) u98 98),Z300⟩,⟨Z1091,Z4394,Z1091,Z1091⟩,⟨(R Z2143 u34 34),(R (R Z4895 u8 8) u72 72),(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨(R u101 Z2736 101),Z6856,(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨Z589,Z3776,Z589,Z589⟩,⟨Z1212,Z4556,Z1212,Z1212⟩,⟨Z2265,Z5100,Z2265,Z2265⟩,⟨Z2884,(R (R Z7043 u34 34) u98 98),Z2884,Z2884⟩⟩,⟨⟨(R Z773 u77 77),(R (R Z4022 u8 8) u72 72),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u13 Z1461 13),Z4704,(R u13 Z1461 13),(R u13 Z1461 13)⟩,⟨Z2439,(R Z5369 u120 120),Z2439,Z2439⟩,⟨(R u121 Z3142 121),Z7268,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3317,(R (R Z7591 u34 34) u98 98),(R Z87 u98 98)⟩,⟨(R u91 Z973 91),Z4228,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1852,(R (R Z4811 u8 8) u72 72),Z1852,Z1852⟩,⟨Z2630,(R (R Z6720 u30 30) u94 94),Z2630,Z2630⟩⟩,⟨⟨(R u65 Z441 65),Z3563,(R (R Z7750 u34 34) u98 98),(R u65 Z441 65)⟩,⟨Z1124,Z4438,Z1124,Z1124⟩,⟨(R Z2194 u59 59),Z4941,(R Z2194 u59 59),(R Z2194 u59 59)⟩,⟨Z2788,(R (R Z6907 u34 34) u98 98),Z2788,Z2788⟩⟩,⟨⟨Z611,Z3832,Z611,Z611⟩,⟨(R (R Z1252 u72 72) u120 120),Z4594,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2325 u77 77),Z5148,(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨Z2946,(R (R Z7131 u34 34) u98 98),Z2946,Z2946⟩⟩,⟨⟨(R Z801 u8 8),Z4058,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1571 27),(R (R Z4734 u8 8) u72 72),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2456,Z5411,Z2456,Z2456⟩,⟨Z3198,(R (R Z7413 u34 34) u98 98),Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z141,Z3373,(R (R Z7645 u34 34) u98 98),Z141⟩,⟨Z1014,Z4280,Z1014,Z1014⟩,⟨(R u101 Z1903 101),(R (R Z4849 u8 8) u72 72),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2655,Z6761,Z2655,Z2655⟩⟩,⟨⟨Z498,Z3644,(R (R Z7766 u34 34) u98 98),Z498⟩,⟨Z1151,Z4474,Z1151,Z1151⟩,⟨Z2227,Z5039,Z2227,Z2227⟩,⟨(R (R Z2832 u39 39) u53 53),(R (R Z6971 u30 30) u94 94),(R (R Z2832 u39 39) u53 53),(R (R Z2832 u39 39) u53 53)⟩⟩,⟨⟨(R u13 Z678 13),Z3879,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u27 Z1374 27),Z4632,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2377 u102 102),(R Z5174 u120 120),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z2978 121),(R (R Z7205 u34 34) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z829 u72 72),Z4098,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1627 u30 30),(R (R Z4754 u8 8) u72 72),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2474,(R Z5503 u120 120),Z2474,Z2474⟩,⟨Z3245,(R (R Z7450 u34 34) u98 98),Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3273,(R (R Z7519 u30 30) u94 94),(R u65 Z20 65)⟩,⟨Z913,Z4146,Z913,Z913⟩,⟨Z1773,(R (R (R Z4780 u8 8) u72 72) u120 120),Z1773,Z1773⟩,⟨(R u121 Z2532 121),Z5776,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3443,(R (R (R (R Z7695 u30 30) u34 34) u94 94) u98 98),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1038,(R Z4354 u120 120),Z1038,Z1038⟩,⟨(R u121 Z2096 121),(R (R Z4878 u8 8) u72 72),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2687,(R (R Z6840 u34 34) u98 98),Z2687,Z2687⟩⟩,⟨⟨(R u91 Z554 91),Z3729,Z7820,(R u91 Z554 91)⟩,⟨Z1195,Z4532,Z1195,Z1195⟩,⟨Z2253,Z5083,Z2253,Z2253⟩,⟨Z2871,(R (R Z7000 u34 34) u98 98),Z2871,Z2871⟩⟩,⟨⟨Z733,(R (R Z3998 u8 8) u72 72),Z733,Z733⟩,⟨(R u91 Z1421 91),(R Z4678 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2421,(R Z5264 u120 120),Z2421,Z2421⟩,⟨(R Z3100 u123 123),(R (R Z7248 u34 34) u98 98),(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3297,Z7565,(R u1 Z36 1)⟩,⟨Z932,Z4184,Z932,Z932⟩,⟨Z1824,(R (R Z4797 u8 8) u72 72),Z1824,Z1824⟩,⟨(R Z2590 u98 98),(R Z5843 u120 120),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3510,(R (R Z7738 u34 34) u98 98),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1095,(R Z4406 u120 120),Z1095,Z1095⟩,⟨Z2155,(R (R Z4901 u8 8) u72 72),Z2155,Z2155⟩,⟨(R u101 Z2745 101),Z6870,(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z593,Z3786,Z593,Z593⟩,⟨Z1223,Z4566,Z1223,Z1223⟩,⟨Z2269,Z5108,Z2269,Z2269⟩,⟨(R u57 Z2917 57),(R (R Z7072 u34 34) u98 98),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z777,(R (R Z4030 u8 8) u72 72),Z777,Z777⟩,⟨(R (R (R Z1496 u77 77) u89 89) u94 94),(R Z4712 u120 120),(R (R (R Z1496 u77 77) u89 89) u94 94),(R (R (R Z1496 u77 77) u89 89) u94 94)⟩,⟨Z2443,Z5377,Z2443,Z2443⟩,⟨Z3155,Z7276,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3331,(R (R Z7595 u34 34) u98 98),(R u1 Z101 1)⟩,⟨(R u91 Z982 91),Z4242,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1862,(R (R Z4819 u8 8) u72 72),Z1862,Z1862⟩,⟨(R Z2642 u123 123),Z6727,(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨Z471,Z3570,(R (R Z7754 u34 34) u98 98),Z471⟩,⟨Z1131,Z4448,Z1131,Z1131⟩,⟨Z2205,Z4963,Z2205,Z2205⟩,⟨(R (R Z2803 u102 102) u120 120),Z6915,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z615,Z3859,Z615,Z615⟩,⟨(R (R Z1329 u25 25) u30 30),Z4604,(R (R Z1329 u25 25) u30 30),(R (R Z1329 u25 25) u30 30)⟩,⟨Z2345,Z5155,Z2345,Z2345⟩,⟨(R u57 Z2950 57),(R (R Z7135 u34 34) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z806,Z4066,Z806,Z806⟩,⟨(R u91 Z1585 91),(R (R Z4740 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2462,Z5467,Z2462,Z2462⟩,⟨(R Z3207 u94 94),(R (R Z7435 u30 30) u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3380,(R (R Z7649 u34 34) u98 98),(R Z164 u8 8)⟩,⟨Z1019,Z4292,Z1019,Z1019⟩,⟨(R u38 (R u37 Z1909 37) 38),(R (R Z4853 u8 8) u72 72),(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨Z2659,(R (R Z6795 u30 30) u94 94),Z2659,Z2659⟩⟩,⟨⟨Z504,Z3651,Z7776,Z504⟩,⟨Z1175,Z4486,Z1175,Z1175⟩,⟨Z2234,Z5062,Z2234,Z2234⟩,⟨Z2850,Z6980,Z2850,Z2850⟩⟩,⟨⟨Z686,Z3883,Z686,Z686⟩,⟨(R u91 Z1381 91),Z4640,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2382,Z5178,Z2382,Z2382⟩,⟨(R u121 Z2982 121),Z7211,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4108 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1641,(R (R Z4758 u8 8) u72 72),Z1641,Z1641⟩,⟨Z2478,(R Z5538 u120 120),Z2478,Z2478⟩,⟨Z3252,Z7468,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3277,(R (R Z7525 u34 34) u98 98),(R u65 Z24 65)⟩,⟨Z920,Z4156,Z920,Z920⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z4784 u8 8) u72 72),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R Z2562 u34 34),Z5793,(R Z2562 u34 34),(R Z2562 u34 34)⟩⟩,⟨⟨(R u38 Z267 38),Z3449,(R (R Z7712 u30 30) u94 94),(R u38 Z267 38)⟩,⟨Z1042,Z4364,Z1042,Z1042⟩,⟨(R u121 Z2109 121),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2694 u120 120),(R (R Z6844 u34 34) u98 98),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z560,Z3753,Z7827,Z560⟩,⟨Z1199,(R Z4540 u120 120),Z1199,Z1199⟩,⟨Z2257,Z5088,Z2257,Z2257⟩,⟨Z2875,Z7015,Z2875,Z2875⟩⟩,⟨⟨Z757,(R (R Z4006 u8 8) u72 72),Z757,Z757⟩,⟨(R u91 Z1425 91),Z4686,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2430 u103 103),(R Z5294 u120 120),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3105,(R (R Z7252 u34 34) u98 98),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3306,(R (R (R (R Z7578 u30 30) u34 34) u94 94) u98 98),(R u1 Z41 1)⟩,⟨Z936,Z4202,Z936,Z936⟩,⟨Z1828,(R (R Z4802 u8 8) u72 72),Z1828,Z1828⟩,⟨Z2594,Z5856,Z2594,Z2594⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3521,(R (R Z7742 u34 34) u98 98),(R (R Z348 u72 72) u103 103)⟩,⟨Z1101,Z4416,Z1101,Z1101⟩,⟨(R Z2165 u98 98),Z4906,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨Z2764,Z6886,Z2764,Z2764⟩⟩,⟨⟨Z602,Z3820,Z602,Z602⟩,⟨(R Z1227 u8 8),(R Z4574 u120 120),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2273,Z5129,Z2273,Z2273⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7108 u34 34) u98 98),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z783,(R (R Z4038 u8 8) u72 72),Z783,Z783⟩,⟨(R u27 Z1554 27),(R Z4720 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2447,Z5387,Z2447,Z2447⟩,⟨(R Z3180 u30 30),Z7281,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3341,Z7606,(R u65 Z117 65)⟩,⟨Z999,Z4252,Z999,Z999⟩,⟨(R Z1866 u98 98),(R (R (R Z4834 u8 8) u72 72) u120 120),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2647,Z6749,Z2647,Z2647⟩⟩,⟨⟨Z480,Z3596,(R (R Z7758 u34 34) u98 98),Z480⟩,⟨Z1140,(R Z4456 u120 120),Z1140,Z1140⟩,⟨(R Z2219 u123 123),Z5014,(R Z2219 u123 123),(R Z2219 u123 123)⟩,⟨Z2811,Z6940,Z2811,Z2811⟩⟩,⟨⟨(R u13 Z630 13),Z3863,(R u13 Z630 13),(R u13 Z630 13)⟩,⟨Z1353,Z4612,Z1353,Z1353⟩,⟨Z2358,(R Z5161 u120 120),Z2358,Z2358⟩,⟨(R u57 Z2954 57),Z7190,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z813,Z4078,Z813,Z813⟩,⟨(R u91 Z1592 91),(R (R Z4746 u8 8) u72 72),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2466,Z5478,Z2466,Z2466⟩,⟨Z3211,(R (R Z7440 u30 30) u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z175,Z3386,Z7667,Z175⟩,⟨Z1026,Z4302,Z1026,Z1026⟩,⟨Z2011,(R (R Z4857 u8 8) u72 72),Z2011,Z2011⟩,⟨Z2663,Z6803,Z2663,Z2663⟩⟩,⟨⟨Z509,Z3692,Z7790,Z509⟩,⟨Z1180,Z4504,Z1180,Z1180⟩,⟨Z2238,Z5067,Z2238,Z2238⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z6986 u30 30) u94 94),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z712,(R (R Z3974 u8 8) u72 72),Z712,Z712⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4650,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2401,Z5182,Z2401,Z2401⟩,⟨(R Z3073 u59 59),Z7221,(R Z3073 u59 59),(R Z3073 u59 59)⟩⟩,⟨⟨Z883,Z4116,Z883,Z883⟩,⟨Z1651,(R (R Z4762 u8 8) u72 72),Z1651,Z1651⟩,⟨Z2482,(R Z5721 u120 120),Z2482,Z2482⟩,⟨(R Z3260 u123 123),Z7487,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3281,(R (R Z7529 u34 34) u98 98),(R u65 Z28 65)⟩,⟨Z924,Z4164,Z924,Z924⟩,⟨Z1811,(R (R Z4788 u8 8) u72 72),Z1811,Z1811⟩,⟨(R Z2567 u34 34),(R Z5813 u120 120),(R Z2567 u34 34),(R Z2567 u34 34)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3472,(R (R Z7719 u30 30) u94 94),(R (R Z295 u72 72) u102 102)⟩,⟨Z1070,Z4382,Z1070,Z1070⟩,⟨(R Z2138 u34 34),(R (R Z4889 u8 8) u72 72),(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨(R Z2699 u120 120),Z6848,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z580,Z3760,Z7843,Z580⟩,⟨Z1205,Z4548,Z1205,Z1205⟩,⟨Z2261,Z5096,Z2261,Z2261⟩,⟨Z2879,Z7022,Z2879,Z2879⟩⟩,⟨⟨Z768,(R (R Z4014 u8 8) u72 72),Z768,Z768⟩,⟨(R u91 Z1429 91),(R Z4694 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2435,Z5354,Z2435,Z2435⟩,⟨(R u121 Z3132 121),(R (R Z7256 u34 34) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3313,(R (R Z7585 u30 30) u94 94),(R u65 Z64 65)⟩,⟨(R u91 Z964 91),Z4218,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1838,(R (R Z4807 u8 8) u72 72),Z1838,Z1838⟩,⟨Z2621,(R Z5869 u120 120),Z2621,Z2621⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z3545,(R (R Z7746 u34 34) u98 98),(R u13 (R u1 Z411 1) 13)⟩,⟨Z1108,Z4426,Z1108,Z1108⟩,⟨Z2170,Z4914,Z2170,Z2170⟩,⟨(R u38 Z2770 38),Z6894,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨Z606,Z3825,Z606,Z606⟩,⟨Z1238,Z4584,Z1238,Z1238⟩,⟨(R u101 Z2307 101),Z5135,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2939 121),(R (R Z7121 u30 30) u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z793,(R (R Z4046 u8 8) u72 72),Z793,Z793⟩,⟨(R u27 Z1564 27),Z4728,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2452,Z5405,Z2452,Z2452⟩,⟨Z3187,(R (R Z7400 u30 30) u94 94),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3355,(R (R Z7636 u30 30) u94 94),(R u65 Z127 65)⟩,⟨Z1008,Z4270,Z1008,Z1008⟩,⟨(R u101 Z1898 101),(R (R (R Z4845 u8 8) u72 72) u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2651,Z6756,Z2651,Z2651⟩⟩,⟨⟨Z491,Z3616,(R (R Z7762 u34 34) u98 98),Z491⟩,⟨(R Z1145 u94 94),Z4464,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2223,Z5026,Z2223,Z2223⟩,⟨(R (R Z2827 u39 39) u53 53),Z6959,(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨(R u13 Z672 13),Z3873,(R u13 Z672 13),(R u13 Z672 13)⟩,⟨(R Z1357 u89 89),Z4620,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2368,Z5165,Z2368,Z2368⟩,⟨(R u121 Z2974 121),Z7197,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z822,Z4088,Z822,Z822⟩,⟨Z1606,(R (R Z4750 u8 8) u72 72),Z1606,Z1606⟩,⟨Z2470,Z5494,Z2470,Z2470⟩,⟨(R Z3236 u59 59),(R (R Z7446 u34 34) u98 98),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨Z183,Z3413,Z7676,Z183⟩,⟨Z1030,Z4312,Z1030,Z1030⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z4864 u8 8) u72 72) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨Z2667,Z6822,Z2667,Z2667⟩⟩,⟨⟨(R u27 Z518 27),Z3713,Z7798,(R u27 Z518 27)⟩,⟨Z1184,Z4516,Z1184,Z1184⟩,⟨Z2242,Z5072,Z2242,Z2242⟩,⟨Z2863,(R (R Z6992 u34 34) u98 98),Z2863,Z2863⟩⟩,⟨⟨(R (R Z720 u77 77) u94 94),(R (R Z3982 u8 8) u72 72),(R (R Z720 u77 77) u94 94),(R (R Z720 u77 77) u94 94)⟩,⟨(R u27 Z1397 27),(R Z4660 u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2407 u39 39),(R Z5188 u120 120),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨(R Z3077 u59 59),Z7231,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z896,Z4126,Z896,Z896⟩,⟨(R Z1655 u94 94),(R (R Z4766 u8 8) u72 72),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2487,Z5744,Z2487,Z2487⟩,⟨Z3265,(R (R Z7502 u34 34) u98 98),Z3265,Z3265⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37420 ok37420)
