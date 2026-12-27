import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s13070 : Store4 := (node (node (node (node (node (lf 286725) (lf 12953575611) (lf 8121131061) (lf 8855464068462118993960)) (node (lf 7822230220957885309074) (lf 1810629) (lf 70927023743073) (lf 9150593983432754987092)) (node (lf 1017911383462019235) (lf 70925010329693) (lf 3342673) (lf 127552744914976)) (node (lf 1466531) (lf 66528037642281) (lf 9150449837458353291292) (lf 15570796648))) (node (node (lf 10134560903) (lf 106115624304824) (lf 2040055) (lf 9298239972726016966702)) (node (lf 10330428900450345598984) (lf 15101206729) (lf 141304358969537) (lf 9372081019704308629600)) (node (lf 11342766243) (lf 15369789603) (lf 3506553) (lf 1044943974597197894)) (node (lf 1515699) (lf 16175177957) (lf 8855446047466539712540) (lf 9445777908613570691140))) (node (node (lf 13490266249) (lf 98531217821735768226848834) (lf 8523833403) (lf 8855446067257749012544)) (node (lf 51129505521691) (lf 122609976631495) (lf 3547567) (lf 135799618404372)) (node (lf 128104447385737) (lf 9003074083391570215076) (lf 8264852999531353325596) (lf 1044957168736731230)) (node (lf 8120639529) (lf 1144046262788341934) (lf 9372080982320913285148) (lf 140752253354076))) (node (node (lf 14161191059) (lf 57729259970569) (lf 115457138711704186634747966) (lf 9371954905720602493000)) (node (lf 105014032031887) (lf 12839366271999406669852) (lf 3391803) (lf 90169484083214)) (node (lf 130854635823270) (lf 66527500755045) (lf 7822203199355556839452) (lf 127555966140448)) (node (lf 1126004372998078618) (lf 111830139851395718072385586) (lf 8486403086197690269736) (lf 1126004372998078618)))) (node (node (node (lf 1335431) (lf 12819325103) (lf 16712114405) (lf 9298194933431208296488)) (node (lf 2080579607) (lf 1810573) (lf 70926889590881) (lf 9150666041026793046100)) (node (lf 99517145063557) (lf 70925010329633) (lf 3342685) (lf 15839035532)) (node (lf 103916265447589) (lf 136904835915977) (lf 8486403079600620503068) (lf 7674737355146901635140))) (node (node (lf 11208351879) (lf 565315) (lf 13872528070710259515496) (lf 9371846808334429126708)) (node (lf 101165338640532) (lf 14430150867) (lf 141304224686273) (lf 9150666050922397696102)) (node (lf 11745419427) (lf 57731139264581) (lf 3375485) (lf 999913475881549904)) (node (lf 1466519) (lf 1957999) (lf 8486529180390187106332) (lf 122059079008326))) (node (node (lf 1216014783430647814) (lf 126457260597382) (lf 139654890217658) (lf 9298276011418640646208)) (node (lf 121506572230805) (lf 1108007568553951382) (lf 3375385) (lf 1933491)) (node (lf 1044928033423917192) (lf 61029942616135) (lf 6862945485923151052828) (lf 1062957273728974862)) (node (lf 16711622837) (lf 7584211025) (lf 8855446048566051340318) (lf 15839592552))) (node (node (lf 1220629) (lf 128106595147913) (lf 141304358887615) (lf 9298185943824139583560)) (node (lf 855771350710796430) (lf 69825498701911) (lf 3522881) (lf 891794099475628052)) (node (lf 385065) (lf 62129454243913) (lf 9297942725255005323292) (lf 14898937888)) (node (lf 139100906021045) (lf 2007251) (lf 8265096200508301541416) (lf 139100906021045)))) (node (node (node (lf 4630683653) (lf 17114325167) (lf 16980549813) (lf 9372080988917983051816)) (node (lf 14429659287) (lf 7449747535) (lf 70926889394241) (lf 9372081014206750490710)) (node (lf 810740302977712260) (lf 141302345490653) (lf 3309935) (lf 127555966435432)) (node (lf 134702859460757) (lf 9150666052579048063144) (lf 9371846795140289593372) (lf 8117504248913009967172))) (node (node (lf 1122313) (lf 55531042054213) (lf 141303956185273) (lf 8855392020763685584954)) (node (lf 102815008792731) (lf 51132995625029) (lf 141303419248833) (lf 9298276037806919712880)) (node (lf 15503515783) (lf 130307766132901) (lf 3539325) (lf 14899314782)) (node (lf 1368215) (lf 110621361578709332567638062) (lf 8855473069064303984668) (lf 120960238452816))) (node (node (lf 14026924173) (lf 44535120453701) (lf 1711438235534524508) (lf 8412670170690432434248)) (node (lf 990895282651873428) (lf 8255152219) (lf 3326241) (lf 1044938476770623496)) (node (lf 876591) (lf 128108608413863) (lf 8412471988117571960860) (lf 15838855182)) (node (lf 12416524441) (lf 132507192107241) (lf 7822203205952626606120) (lf 9445777921807710224476))) (node (node (lf 117110136283283) (lf 8560226109437932765320) (lf 9445881521099733975230) (lf 9371981927318366765128)) (node (lf 53330676293661) (lf 123710025162911) (lf 3162439) (lf 1153002877863591956)) (node (lf 925737) (lf 57731273269289) (lf 8486340029205837201436) (lf 15570600040)) (node (lf 1135012671898730676) (lf 2056419) (lf 9298113868637915480104) (lf 1135012671898730676)))) (node (node (node (lf 11074117765) (lf 8657575969) (lf 991351) (lf 9298113871936450363438)) (node (lf 14429708439) (lf 1513262256791076936) (lf 70926084087873) (lf 9298240000213807661152)) (node (lf 1026919682161262724) (lf 140752589668560) (lf 3375481) (lf 936857583540109382)) (node (lf 9002839869819446395028) (lf 9150666052578913616040) (lf 9298113862040845713436) (lf 15839297604))) (node (node (lf 10268778629) (lf 125908377215173) (lf 1121531563521933496) (lf 9298239979323086733370)) (node (lf 102265185861787) (lf 990909030104334484) (lf 9482770506746634698944) (lf 16577036320)) (node (lf 92919941079177) (lf 9003074085041039229124) (lf 8264843990133075312664) (lf 17181016192)) (node (lf 4362543157) (lf 140203773452463) (lf 9298239962830412316700) (lf 140751448047696))) (node (node (lf 13959807112) (lf 44535120453641) (lf 141304224653533) (lf 8486511190180933402696)) (node (lf 1302559) (lf 53332555767837) (lf 3391797) (lf 7674737322161552801800)) (node (lf 7449468943) (lf 9076843046387410583718) (lf 9297915703657241051164) (lf 882808891392950298)) (node (lf 11585104751532957909018) (lf 132507057856721) (lf 8265006128515753967656) (lf 11585104751532957909018))) (node (node (lf 117110136316053) (lf 1712325) (lf 70927023841345) (lf 9372062992111659581512)) (node (lf 811043) (lf 139653010940062) (lf 3211601) (lf 12617613344)) (node (lf 434227) (lf 66527500738633) (lf 9371783744745506291740) (lf 13289095238)) (node (lf 4362592303) (lf 9224480056518695862450) (lf 9150593959243499175976) (lf 4362592303))))) (node (node (node (node (lf 1106053) (lf 12953575599) (lf 8389566549) (lf 9150611973642008690728)) (node (lf 7822230218758660702340) (lf 1941701) (lf 70927023743041) (lf 9298167936022699835476)) (node (lf 99517145063587) (lf 53332690051105) (lf 3359063) (lf 130851279847456)) (node (lf 1466515) (lf 62129453998121) (lf 7822320292945868685340) (lf 1933500))) (node (node (lf 11208302727) (lf 140750441922748) (lf 2089207) (lf 9298276001523035996206)) (node (lf 84122774184073) (lf 16174948553) (lf 141304358904001) (lf 8855473108646722584676)) (node (lf 11745435815) (lf 15504007331) (lf 3539321) (lf 1153030365654286406)) (node (lf 1564857) (lf 16980517101) (lf 9150593952646429409308) (lf 114362497499206))) (node (node (lf 110512261243017) (lf 127008023060679) (lf 17114833147) (lf 9150593972437638709312)) (node (lf 51129237069845) (lf 122609976631447) (lf 3383707) (lf 16577429536)) (node (lf 128105521160329) (lf 9003074085041038983332) (lf 8855148809891132719132) (lf 1153049057351958632)) (node (lf 12953526453) (lf 139654017630382) (lf 9297942726354516951070) (lf 127558247841886))) (node (node (lf 14161207443) (lf 57729796874249) (lf 115457138711704186634616894) (lf 8486529204579442917448)) (node (lf 122606218076303) (lf 12839492374438441861148) (lf 3522875) (lf 9530605582)) (node (lf 130853629116558) (lf 57731273498697) (lf 8264925057125391384604) (lf 936856480001851424)) (node (lf 106115557187765) (lf 2023669) (lf 8855337967672552390696) (lf 106115557187765)))) (node (node (node (lf 1335443) (lf 12819325087) (lf 16712114389) (lf 9150666016837537234984)) (node (lf 5838675991) (lf 1941645) (lf 70926889590849) (lf 9298239993616737894484)) (node (lf 125906229469349) (lf 70925010313297) (lf 3318163) (lf 108864268763206)) (node (lf 101716973625493) (lf 136905372803301) (lf 8855337961075482624028) (lf 108864805060676))) (node (node (lf 13355835527) (lf 581699) (lf 113643749955258445950943288) (lf 8855446060660679245876)) (node (lf 101165338640520) (lf 14430134419) (lf 141304224555201) (lf 9298240003512342544486)) (node (lf 15503515811) (lf 64328477483077) (lf 3391869) (lf 1044949472155336784)) (node (lf 1564839) (lf 69826572574823) (lf 8855464061865049227292) (lf 127556637229126))) (node (node (lf 11745353871) (lf 1035945575462789254) (lf 2072701) (lf 9372062987713613070400)) (node (lf 103914386137229) (lf 1108007568553853078) (lf 3490073) (lf 17181892736)) (node (lf 1044936279962468488) (lf 131407277777123) (lf 7379454319987958022172) (lf 108861181181966)) (node (lf 12953526441) (lf 8657969257) (lf 9298194927933650157598) (lf 140753058660456))) (node (node (lf 46732801155093) (lf 114912455598217) (lf 140204578824415) (lf 9371972920119112007752)) (node (lf 999903581552459926) (lf 53332690001951) (lf 3547567) (lf 9933258772)) (node (lf 925743) (lf 62129454243881) (lf 7379535384781250838556) (lf 1933344)) (node (lf 106115557138589) (lf 2007219) (lf 8486457129393218813992) (lf 106115557138589)))) (node (node (node (lf 9463472261) (lf 17114325151) (lf 16443547861) (lf 9371846805035894243374)) (node (lf 10671546515) (lf 5436465167) (lf 70926621089889) (lf 9298185957018279116896)) (node (lf 1026919682362613922) (lf 1153045214564942032) (lf 3359091) (lf 891820487754694724)) (node (lf 6936804533563976614036) (lf 8855486620552901755048) (lf 8412670146501176623132) (lf 8191291225207982391364))) (node (node (lf 10268778631) (lf 11953940565910847266882) (lf 1153058410315284712) (lf 9298122885732774887482)) (node (lf 102814874558611) (lf 64327672045637) (lf 9482770506747171700960) (lf 9372081028500401651824)) (node (lf 8486285992611741450374) (lf 134705812644005) (lf 3359103) (lf 15570403432)) (node (lf 2023591) (lf 140203907735783) (lf 9150620974244193681436) (lf 122059750096976))) (node (node (lf 14026924169) (lf 57729259987013) (lf 141304224768237) (lf 8855392028460266979400)) (node (lf 990895282651873420) (lf 6241869851) (lf 3522857) (lf 7305793433487435923464)) (node (lf 1342130966965370914) (lf 131407143526599) (lf 8486258964412544385052) (lf 130851414065166)) (node (lf 16711622825) (lf 141303419363565) (lf 9297942731852075089960) (lf 16711622825))) (node (node (lf 99516339658901) (lf 1044949476249731208) (lf 2105473) (lf 9150666034429723279432)) (node (lf 53330676293657) (lf 140202699579551) (lf 3162443) (lf 103364428922906)) (node (lf 925761) (lf 66528037642341) (lf 8855274910680699322396) (lf 1933476)) (node (lf 1135012671898730652) (lf 2056403) (lf 9371900844932887904296) (lf 1135012671898730652)))) (node (node (node (lf 11074183301) (lf 11806492703664705568800) (lf 1040503) (lf 8855446057362144362542)) (node (lf 14429642887) (lf 1513271052884099144) (lf 141304359002361) (lf 9372026976508780085344)) (node (lf 1026919682362613892) (lf 140752589652176) (lf 3408249) (lf 13288702022)) (node (lf 466967) (lf 909419) (lf 8265105201110486532124) (lf 140750642741316))) (node (node (lf 92919001325701) (lf 1026937276696404100) (lf 1153058410315186360) (lf 8265042170506912530496)) (node (lf 102265051635858) (lf 1098999269653250196) (lf 9482770504547611443392) (lf 135802974732358)) (node (lf 128104447402149) (lf 9003074085041039229092) (lf 9371846792941266337816) (lf 999920072951316572)) (node (lf 8120639541) (lf 139654084813030) (lf 9372026939125384740892) (lf 122060555403356))) (node (node (lf 13959790728) (lf 57729259986953) (lf 141304224653501) (lf 8855446071655795523656)) (node (lf 52229017165851) (lf 68725987057693) (lf 3522869) (lf 8560181037701221892104)) (node (lf 131403384938639) (lf 9076870068535266164902) (lf 9371702679952213475356) (lf 1044938477978583066)) (node (lf 138001394393243) (lf 141303419347153) (lf 9150449844055423057960) (lf 138001394393243))) (node (node (lf 117110136283269) (lf 1810641) (lf 70927023808625) (lf 9372081006510169096264)) (node (lf 11208532131) (lf 1144037465621446814) (lf 3244369) (lf 114358605185056)) (node (lf 483379) (lf 66527500738601) (lf 7379562406379015110684) (lf 13960183888)) (node (lf 4362592287) (lf 8389599349) (lf 9298167911833444024360) (lf 4362592287))))) (node (node (node (node (lf 1204357) (lf 12953575583) (lf 8389566517) (lf 8855473075661373751336)) (node (lf 7822230220957683957892) (lf 1613965) (lf 70927023611969) (lf 9298185950421209350228)) (node (lf 125905424130211) (lf 70925010329681) (lf 3195229) (lf 1343628)) (node (lf 1387172460663054386) (lf 66527500509225) (lf 8265042150715703230492) (lf 17181409408))) (node (node (lf 13355786375) (lf 140750441922744) (lf 2023655) (lf 9372080992216517935150)) (node (lf 101715094446217) (lf 16175079633) (lf 141304358772929) (lf 9150621013826612281444)) (node (lf 11342766215) (lf 126459139874978) (lf 3187075) (lf 13959790672)) (node (lf 1515687) (lf 16980484325) (lf 9298167905236374257692) (lf 8560226107782356140102))) (node (node (lf 7379454317793297612932) (lf 127008023044231) (lf 16980598971) (lf 9298167925027583557696)) (node (lf 51129505521685) (lf 118211661586583) (lf 3162383) (lf 16577511494)) (node (lf 828755251310133384) (lf 1892455) (lf 9371657643955939688476) (lf 130857722544238)) (node (lf 12416622761) (lf 1974385) (lf 9371846796239801221150) (lf 15839510622))) (node (node (lf 14161240211) (lf 110514274869385) (lf 141304358985967) (lf 8855464086054305038408)) (node (lf 122606218043535) (lf 1135030266232471708) (lf 3350935) (lf 129751902683150)) (node (lf 130854635823246) (lf 57731273498665) (lf 8412499009715336232988) (lf 990899676335603744)) (node (lf 106115557187741) (lf 2056437) (lf 9150485872852442087464) (lf 106115557187741)))) (node (node (node (lf 89070240841860) (lf 17114325179) (lf 16712114357) (lf 9298239969427482083368)) (node (lf 10268893331) (lf 5436465223) (lf 70926889525345) (lf 9372026969911710318676)) (node (lf 125905424130181) (lf 53332555735073) (lf 3228003) (lf 1540236)) (node (lf 103915996881045) (lf 136904835899561) (lf 9150485866255372320796) (lf 8560181070686570725444))) (node (node (lf 13355901063) (lf 811075) (lf 13872528070710259515448) (lf 9298059835337991585850)) (node (lf 1269787) (lf 117661972979858) (lf 141303956250817) (lf 9298276032309361573990)) (node (lf 11745419399) (lf 128108474425509) (lf 3416479) (lf 1153035863212425296)) (node (lf 1564823) (lf 69826572574767) (lf 9150611967044938924060) (lf 15839313990))) (node (node (lf 95668115988614) (lf 126458200121478) (lf 1711438235534573684) (lf 9372081002112122585152)) (node (lf 846763051944411276) (lf 6376104027) (lf 3522841) (lf 1112516666208354398)) (node (lf 1044936279962452104) (lf 131407277777095) (lf 7822176177757792567324) (lf 114358739402766)) (node (lf 12953526425) (lf 7584161873) (lf 9298239963929923944478) (lf 15973843054))) (node (node (lf 99516071190675) (lf 128107132035209) (lf 140204578824383) (lf 8855473093253559795784)) (node (lf 35736342749213) (lf 69825498701855) (lf 3195205) (lf 990873291277959188)) (node (lf 4362461225) (lf 66527500755017) (lf 7822257242551085383708) (lf 1153049056546455584)) (node (lf 139101174472885) (lf 2023651) (lf 8855392010868080934952) (lf 139101174472885)))) (node (node (node (lf 10000343173) (lf 1581121) (lf 16443547829) (lf 8265096203806836424750)) (node (lf 14429642899) (lf 5302181903) (lf 70926621089857) (lf 8855473106447699329120)) (node (lf 1026913085091496068) (lf 123709958095056) (lf 3539315) (lf 13154484292)) (node (lf 9002857885867424759972) (lf 9150634525732254580904) (lf 8855392004271011168284) (lf 8560226106682844512324))) (node (node (lf 92919001325703) (lf 11953868501719538221060) (lf 9445854497302812360888) (lf 8855446063959214129210)) (node (lf 837756402579759250) (lf 51132995510293) (lf 9482770506747171700928) (lf 81373256114196)) (node (lf 7046897705) (lf 134706081079461) (lf 3383707) (lf 1933452)) (node (lf 9076653869361316282518) (lf 132507192058031) (lf 9298194926834138529820) (lf 127557308317776))) (node (node (lf 114358739894408) (lf 40136939708425) (lf 139105067180221) (lf 9298113886230101524552)) (node (lf 8117414155484147122316) (lf 6376087579) (lf 3195179) (lf 7674728314962298044424)) (node (lf 385039) (lf 131407143297191) (lf 8855193845887406506012) (lf 15838904340)) (node (lf 16711622809) (lf 141303419363561) (lf 7822257249148155150376) (lf 16711622809))) (node (node (lf 117108525703317) (lf 745551) (lf 70927023841401) (lf 9298239987019668127816)) (node (lf 10625756967207516225564) (lf 139653010940118) (lf 3195211) (lf 10335911962)) (node (lf 7583834153) (lf 62129454227529) (lf 9150422815860589019164) (lf 990899682778251332)) (node (lf 1135012671898681500) (lf 1859795) (lf 8486511172588747358248) (lf 1135012671898681500)))) (node (node (node (lf 4764852231) (lf 141300197744829) (lf 974951) (lf 9298167915131978907694)) (node (lf 7895918115861830975622) (lf 1513271053890756686) (lf 141304359002337) (lf 9298276029010826690656)) (node (lf 1368103) (lf 106993846205060452603936802) (lf 3424633) (lf 990900779068653638)) (node (lf 516119) (lf 876643) (lf 9371909845535072895004) (lf 8191345268403510935620))) (node (node (lf 11342651529) (lf 1630279) (lf 8523849851) (lf 9150485886046581620800)) (node (lf 102265185853586) (lf 12618104419007622332438) (lf 9482761497348356702400) (lf 1146931)) (node (lf 101716168319113) (lf 8707908163813707907236) (lf 8855446045267516456984) (lf 1044956069225103452)) (node (lf 4362543129) (lf 131957436235950) (lf 9298275991627431346204) (lf 127558113624156))) (node (node (lf 10134659219) (lf 57729796874309) (lf 139104664527037) (lf 9150593976835685220424)) (node (lf 52228882915351) (lf 68725718556701) (lf 3359031) (lf 8560226073697495678984)) (node (lf 131404458745999) (lf 1908841) (lf 6862972507520915324956) (lf 127553684439066)) (node (lf 855787295844221082) (lf 1153054011597586640) (lf 9371810772940340330536) (lf 855787295844221082))) (node (node (lf 6641530511650192507012) (lf 1941713) (lf 70927023808609) (lf 8412724220483030745172)) (node (lf 15235063971) (lf 139652943757470) (lf 3260753) (lf 1146912)) (node (lf 1482931) (lf 57731139051561) (lf 8265006121918684200988) (lf 14765490268)) (node (lf 4228341791) (lf 8121131109) (lf 9371954888128416448552) (lf 4228341791))))) (node (node (node (node (lf 1335429) (lf 17114341567) (lf 16980582645) (lf 9150620980841263448104)) (node (lf 7822230220957885309060) (lf 1941725) (lf 70926889590897) (lf 8855473099850629562452)) (node (lf 125906229436579) (lf 53332689952801) (lf 3277149) (lf 120957286056028)) (node (lf 11363716797751741530132) (lf 132506789404901) (lf 8412616103305648078876) (lf 1044956072446328924))) (node (node (lf 10134610055) (lf 140750441906360) (lf 2023639) (lf 8265042163909842763828)) (node (lf 828746454143238280) (lf 5839167571) (lf 141304224751809) (lf 9150666049822886068324)) (node (lf 15503532199) (lf 1876069) (lf 3219847) (lf 990906276626792528)) (node (lf 1515671) (lf 138554573168868) (lf 9371954881531346681884) (lf 120959567364166))) (node (node (lf 1171471) (lf 117661167575174) (lf 17114816699) (lf 9371954901322555981888)) (node (lf 103914386186389) (lf 122609976533143) (lf 3326223) (lf 16577790056)) (node (lf 1044936279962468516) (lf 57731273482311) (lf 6420223628153316507676) (lf 9529720846)) (node (lf 12416622745) (lf 62129856913489) (lf 8855392005370522796062) (lf 140752387571806))) (node (node (lf 7748434236364146507923) (lf 114912455614601) (lf 141304358887647) (lf 9150611991234194735176)) (node (lf 122608365592719) (lf 1826911) (lf 3440961) (lf 103364026269716)) (node (lf 1071961176664227982) (lf 66528037642343) (lf 8855220867485170778140) (lf 14764703776)) (node (lf 103916399665309) (lf 2007267) (lf 9371846801737359360040) (lf 103916399665309)))) (node (node (node (lf 4630585349) (lf 12819226783) (lf 16980549845) (lf 9298275998224501112872)) (node (lf 10671562903) (lf 6376005711) (lf 70926889525313) (lf 8855446079352376918102)) (node (lf 125906229436549) (lf 70925010313249) (lf 3285391) (lf 120958896668764)) (node (lf 134702859460773) (lf 9150666052579048063176) (lf 9298059818845317169180) (lf 114362363281476))) (node (node (lf 13356032135) (lf 1613893) (lf 13872528070710259417144) (lf 9371846811632964010042)) (node (lf 32437673631771) (lf 1744981) (lf 141303956119745) (lf 9372081023002843512934)) (node (lf 15503581351) (lf 130307497681061) (lf 3441021) (lf 14765097052)) (node (lf 2023615) (lf 110620845065368920025317422) (lf 9298185919634883772444) (lf 8560280150977884684358))) (node (node (lf 9597722761) (lf 1646665) (lf 1711438235534573660) (lf 8265096218100487585864)) (node (lf 990878240020267148) (lf 6241869907) (lf 3211553) (lf 882808890184990728)) (node (lf 483375) (lf 131407277777063) (lf 8264898035527627112476) (lf 120955809267726)) (node (lf 16711688377) (lf 8657969233) (lf 9372080983420424912926) (lf 17181802624))) (node (node (lf 99516339626131) (lf 1044949476249747652) (lf 140203773386943) (lf 9150620998433449492552)) (node (lf 35736342749209) (lf 69825364418591) (lf 3260741) (lf 1044916486806503444)) (node (lf 532521) (lf 66527500754985) (lf 8412553052910864777244) (lf 129755526758468)) (node (lf 139100905971869) (lf 2023635) (lf 9150539916047970631720) (lf 139100905971869)))) (node (node (node (lf 11074084997) (lf 4362543137) (lf 16443416757) (lf 8855392014166615818286)) (node (lf 10671546503) (lf 1712209) (lf 70926620958785) (lf 9150666047623862812768)) (node (lf 8412526037914533249156) (lf 1153045214564942032) (lf 3252619) (lf 129755526561860)) (node (lf 9002857885867424759956) (lf 9150666052579047833768) (lf 9150539909450900865052) (lf 127556503011396))) (node (node (lf 110511187370119) (lf 11953940559313576148996) (lf 1153058410315284664) (lf 9298194943326812946490)) (node (lf 86871888846994) (lf 1098999269653364932) (lf 9482770506747171569856) (lf 81373256671252)) (node (lf 10920940896786378440712) (lf 130307497435301) (lf 3408255) (lf 15973056622)) (node (lf 1515577) (lf 140203907735727) (lf 9150666010240467468316) (lf 15839395920))) (node (node (lf 13959807116) (lf 57729796874311) (lf 141304224719085) (lf 9371900862525073948744)) (node (lf 990895282651824268) (lf 68725987057749) (lf 3309873) (lf 8560172030501967134728)) (node (lf 909359) (lf 9076870068535266394278) (lf 9150341751067296202780) (lf 9445777882225291624468)) (node (lf 9150449853405299277976) (lf 141303419347177) (lf 9297996775047603634216) (lf 9150449853405299277976))) (node (node (lf 99516071190661) (lf 1486246157188972610) (lf 70927023841377) (lf 9372026963314640552008)) (node (lf 10625756967207516209176) (lf 123160269340830) (lf 3178833) (lf 1153006176398475290)) (node (lf 1369155863667130408) (lf 62129454227497) (lf 9297996768450533867548) (lf 1044942878306795588)) (node (lf 4362592315) (lf 1728691) (lf 8855446054063609479208) (lf 4362592315)))) (node (node (node (lf 9597689991) (lf 141300197728441) (lf 974935) (lf 9298194936729743179822)) (node (lf 10330428896601853558792) (lf 1513271053890756680) (lf 141304359002305) (lf 9372063005305799114848)) (node (lf 3154452519) (lf 15504023779) (lf 3449251) (lf 999907978323411014)) (node (lf 93696104730989123072213014) (lf 1007723) (lf 8412724189696705167388) (lf 1062977068562448452))) (node (node (lf 13490135177) (lf 56630687899719) (lf 8389615675) (lf 9371846814931498893376)) (node (lf 1286173) (lf 12618104422856248573974) (lf 3514795) (lf 1466508)) (node (lf 128105521160357) (lf 9003056068993060733092) (lf 7895918118056491204636) (lf 1153042460282191964)) (node (lf 8120705081) (lf 139654084812974) (lf 9372062967922403770396) (lf 15839494236))) (node (node (lf 10403094675) (lf 44535120437257) (lf 9445872513900345000124) (lf 9298167929425630068808)) (node (lf 87421577519247) (lf 12839492374438441861204) (lf 3359035) (lf 15838806024)) (node (lf 104465350049934) (lf 62129454243941) (lf 7379481341585722294300) (lf 107764756545568)) (node (lf 1126004373065261234) (lf 1007733) (lf 8412616109902717845544) (lf 1126004373065261234))) (node (node (lf 7822122132367603810436) (lf 1712269) (lf 70927023808577) (lf 8855446078252865290324)) (node (lf 15235080355) (lf 53332690051153) (lf 3293521) (lf 122055186694176)) (node (lf 1532083) (lf 66528037642313) (lf 8855301932278463594524) (lf 14899707998)) (node (lf 8523341883) (lf 8121131093) (lf 8486529186987256873000) (lf 8523341883))))))
set_option maxRecDepth 524288 in
private def p13070 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6c411811890f700fc055487983be02ea27ec4fd053121de3db879904be1b7a439c00310691fa614883c90535061e3f48186905f02ec41780b68dab002c08b46d387fe10b22f2c2a500ae0a2418d45e190e617941b385e084b71b4c12d86d490eb0254006425b84c2096c3c446d384ba095c13186d290d70a6c00887d88bbf21ac2ef4531887e1132260c4c10a6116c61b785b090e70e041b5866e90e30da41bf83830c0d21be2128423077521b600d807c90a7006c040807f02fa214a3c5c25d04ae1e2a435c86b10da0e0c1ba860290db21ac305837d0d4d21ae1bf838506f21802434c8290089177e2ef88690cca0dec339486986ee0e0433345df8bc617941b985de90c32184128886789f213b42954865804a091a431c23509df13bc170486184a221623ecc7d9046904a600687fb025206d2231c269004a118a29ac4410a69217e21e844483f707ec10d47f783de1fda42ec85d0bca17841b085de90bb21741bd836f0cc5217633783650ccd139e24581bf085a139c10d44c7888611c21e3c291078e0a6a00ec4c70039213642683f290b710841c844c7898e140242cc30d0531215e169827690030294400435186a206d242ac1c70151214e02e81b490a3119c1dd482d817620b405b484f89de145a426c20b017514ae008852a909713cc226484982560c8c080484781320b2a422c0a90089210e0e38196878705740268213078521060ad815d036920fe07280e70369145e181851681930324409483d85820ab241dc1070019138e27183e09073009c01481b4904b03844124837841a0bf241ac009022d20ce05181b4906300bc0da482f8416077a416c20b02fd20ae0e380aa8a4f10342934827820600323f3c07d082e01fa3f1c39b05291f561bc855686970f441a54527839210da043c00b0229020604380050101131626285268a5b115c1fc452b856a08d2293c1550039149624d845e8a2f0b341704515858e0272207c40f08bd025e0da8093012e0032286c02500190cb607e832c89eb03ec006434b869a0ef2196c32d06960c92275c02b0099139601f8246841b111c10681de88c70d341244461851a209a0a1c015028508d61148234846708a41194237845208da216c419085910be20c842e8857106421542bd883e0af220dc41b08c5111620d8460848308ac120418586c21f520bcc1790309061e0bc818682ff05fc22244e389d6138a269c4eb09a5133627584cc898f139426342778a4e09da279c52d0a55138629684e0863b145c18e42958a4a0a521f0c51507c10c76286831c84ef13d413b429589e609da00ec29500390b2615582c886b710941ad47e1884a1f9a179c42305e51f7621087e08867108421947d388421f8a288c4250fb907860bf81e08873108421c4435884210d2033c18300cd065e0be819686b310941ac4357884a0d5a080c1810201102621387d28597109c165438d871a1022285c50b0a2120a601080230369209e12b829a823704fc0da41138236001c089482581be06d2282c5050a4e133c07a48238016020a410c0170282046a287c6f90de60304387450784321e12277c5070a1e13ba307c60f0bf611f4308481f88d205741df481d8012045240dc009022120660d6822083bf05fc0ef481783aa06d2268c4e509a1205608b818b0369204e02f80ba888b11140ef4811839a0882407c0a50369203607183f29017149c2824809852e016a403c04d003e016a402c42708460bf2401c42708460bd2400c13d00891ffe397830d0df90996012826504911ff60af83c28ff7060c0c0800c8ed31eec186876889af142c26b45098a02142414c827505c1050e0a180a500890a7e186829e8593025416444dd8846083426e4471884611c23fcc05f0019074e0e9814a8fef05f403981c7032d1f6627684f8886f108421b4149831a052221dc4210875128e21087d883b3081c2518224815f05ec05781d88a6b05ec0ec45338a6a14ca3fac42103a610d2276c52709d9137e29a84de8fe7083c0af47df8842074c3ef47f188421f7a28fc2050449140e10883bc89b7147c28144c18982136a3f7c17d03da070c20881968a3f14d428c44e789ce147628f851c8fdb028425f85208fd705f40e181968fd3136428d45138822117a274c4c109d11326210840d039210d2261c4c30a260f820b2c16509911f9e18f835889b314b426c44dd888e11c20cfc4c309ba067a1adc12f076a0d6a3efc4070869132e20a8198897f12fc26545dd82fe108c22383f8832b05f40ca419982fa06620b2c5350a05058e0b181ab02c9176e07d8132832705f40c94409884210243f141dd82fe07721a1c4210fbd0cf6212812b06460d5a113c33d07ce0d0a111c2270346088a2ecc5dd0bb211f42ed47e58c8e1a6c24a869e87e7017c05b433988260ce20e8c1d102950afe20f82be857710840e9843a85730ae41f482ba87cb0f941f982b6829b119c1df4149829206940a647e383a610e23f0c1d508751f7e0ea84388fbb04bc18f83568867102421942f381320bcc10982c907e611c23edc50f0a0d135629384d48fb3101c21b44f1839a0892024c52509e1007600e8048898b1494262419b8336067410d4127884a049c0da410d820a043400647d7839a02aa1afc35f0d520ddc303435f86be0d9430547d586be0d8c33947d381220b22214c4190851) (ReplayFast.packedGroup 6 0x155a095c12b02610d7e228835f0d4e13d4352413182620492176c2550dad08060e3820104410bae10081de85d30ba4175859b05de169a175c2ed05d61672174c5410a7e0ba42a24835821e227a092c07710fd048609281208f8f10fc0ff885f109614da0b3c1230096059a36dc28b0f050486090800c8b9f0c8408045c38b9a170c1d685ce8c030fd41f382b689eb0dac301445188a213d430083610c0913d61bd836f0d4511461c0836706e617fa227c15d00990f7e22783df08a10d3e23f84f481df06f4077413b82760d3a12ac6db04a90c9619783248f830144007438b839e0e2a3ddc05f1099008601088be8a2b070428a418f9196063a288c8510cbd104e02f884d07ed050e012814286a7218440e432581fa0d4c192415f8a06057a1f7c3b50a210ce619c841307ea0ada1f5c3ef07d623120b3c20f02cd1ee623b864289eb11d423e864489070f24148829c864704ac1918358871712b41c5843481df03bc0fd4481839a210a1fbc2b900be02941f783eb002e20a41fb80a309ea06d21fbc2b900be0f943d5887887df0f8c1f743eb87ee0fac15b447b88f6120432184830d3d120624084990c9511ee24a849308f6191a08cc01b031a0462379c70f0dce030c37947b18f621f0417f87b88f630c0418287b08f671f1c3d9830b0f750c3e00b8835008903de18780f690c30d141d74821852e015a35fc04700ad1436403805684eb143435f4011861a004443382b504ea218a364c3311041143614586c882ab0a34430401d82aa00720c0c1810306143246ac1810306005428648c3815601f2181c7b306061ec2452c0e311491c6602f88c28597024416542618e32094412e872084a7094c12e826091a707d405880ce91a315f42d284790b4d19ce2c5858906ce16322f1c31d0ce619b41b785e291930ad43df47b58226021c3da41e583ca02f2340c681090e19fa460c01500fe02140c181b490a3196c247863a907b09a412343ef87de0ada40ac207077d0fce06383f2804f02ec03283f88013006c4658009004e205226dc17d09b51f664518824869f00a41a746db84ba094412f86da8497009412547cf90620b1c12642df859a0b7a117c18d045d1ed60f480ba800f002c0038084845f08bc445426184c2094e3da82530f450a6e3ec829a8f9305fc10684b886130e641cb831f0681036e06d83088f5706343d546df84ba1f220bbc05d02ed03de10c80f68b5703f4006452b86f616aa26dc1c3036910261db83b907210f161f281e08553062c040400f801e1eda14fc2a9081201f2117c00b10d9003e36c822f001e230211bc355049905de02f80ea801f1dac0078772803320f41fc400f8dbe0064144800f02ed08d61d78345049105de3f487cc80331b7c1448019078a0f3c1e6800f09b6232414687c50f5a1f243e7834d10a10066007829f0f7d003e00784f909da08d411b82af064e14ac3aa80190f0505460a881768a5713e4276852a919f11ac22440198032032c0c68085119b002c08c48c18db2016a052c0a51181232e0be8181022d232642c87be8a5714ac3df434986920eba03fc0150146017403f48c784de0112462c13d027206d2461c0c70175023e04781b49183062c43648bf8146017404e48bd89fe142c1d748bb879a1f221a8c3070ed1050e134814306a209221d7c39b075d21de00b813d10ed22e6005811081cf039c45bc15d09d50b8616982e08763055c1d842e181820b8245ac15d01ce0132184c219061203d208dc13b0235176e027871a869f0d3c2ed4877831604423d5c05f018e21b236ec18d015108be36c822f10ed1b660278734875f055c1d7426184a21eaa12ac25504a6098436c42558f4a095436e47198e56094c38c48b384ba1cca41dc01f002e1fea087c10f1075021e0028086916305f40c08118915f035c45280d280571094213802b049913be15a84ef0a5522b615482b685ab10941264295851e0b5414a40938126023c43648ab80be031c00d818d010922a605f81f4914f062408948a580be02f244fc415032921c62138099036902c60f880b103e9216e212885a8fcf063408945e1812a1f9a15fc401057d1456243889e863b21c42f0402d805a1452116c22d0639020e00a80829113005c444441b83fe106a29ac1ff0a691fde20887f68593109c16443c784ba0f1a3f3c091058a1f9a281c5030775222e00d888a90cf219c42c401d879a007243fc06d00191f6e14782ff0531136e14784da89fb0b8414787db09f9136e1838298857f022c43f84db057d02d602f80b4914700bc27a433f867e0a0c19d4843812202a220bc41700f2210a215c1c1085522860e08381085d0826104815e913f0fec1c0842a913b10440ca489b80e602a2066c07301992266200887e912f08241df44e787f6139a44ac18d019d106e220841a9127071420a810b033122462068890839307240cb4891839210e2447c0c30de9118600b8189027a044200ec01d08c1207601582488327071c0c94801802e20023f3c7e7056e01fa31ec4850c79000e001881c84cf099c446c0250491222e0c68110901b031c4064889827203ec088408380ba028c0414887866a0cbc1fc418f822a044c07e818f07f108d6007825f0469221619883a68a230e1c288488385820194156488188b60e9a43fc1bb085920c6016883090fb002c00380829047)) (q (ReplayFast.packedGroup 6 0xe40338855031a1c2213dc5870ca20b743344267807600e43df405380a6003a122c24505ba0b6432f42458caa0b6c327420189620f720fec00f00ad06663eb840d08a2019c0e38891086e02a410e84ad007a029c1c94191850a09fc02c87c10edd051e0a3861d05b218620a3c2dd05b61852057c667015d050e0a3814305b60b5c2a641478be217ec16c8558828717a42a740a7884a04ac26d403b814e20ac0e3803b062202a403b806d0a3e20140a3801f028601320a3c27b0512015a0a1c203025100ee03380a7019a09ec01d882b038e02a418c84a50962087425780c9084a216c021838e8193019c0c8806d00ee078c0f681c702fa03fc0a182cb0a8100ee0e3859d04f6071c03380a70076109c240807703c6032441581470c0a0b2c18c8025043a04a40fe414786220bc4112820303f900ee0e38067014e00ec21081b3035e109405a80a9031a051c1af85e28077029c01d8207038e1294112403b80ce071c0cc803a83fb0a241004199832202a201dc06703da029c066882b03c6071c0be85410076066403b80ff040a087417e827b063103fe0be84db105203fc00641938242051a01dc3f107ea005c01d818e817304e42d840a780ce07ac0f680cd05c900e6143828b0326071c03381ed03c607ac01c83a70e3202ec05c820509b60f8c0cc80a7010d064e0c9806703da00e429f81fd02fa071c0f5882b04ce0be41d3803d006600fc13e8201040613d426d82250492109c1f6842107ae0ba41b486cc832705f40e3806703da00e429f882b03fa099c1d382450b36064c01e803f06c613d413e820082030634080812484cf081443882f501d509161d381c707ae0f6411282050406080602b8033009907f603381ed074e12c4152831a819b071c03c80a88073071c05481c700ce07b41d381ab044a0f6c0a48039019a16c401f83d7095a04ac1b1877083271cf43ae80c10e010526145805a82631cfc06186f081a31bac447872e819b019c0f683a70356029e01e80a6816b12c411240a780ce071c11280a707ae0522057c5af0b260b5c2cf4067838e019c0d5822080e707f4057406784ce0d74448826706ba02d403980cd00ce064c30581af0c0e14fc1008417038e0dac0e880d1048a20d409882ed067a0a8c1df433d838e0d5c19e83e7024a065a122c1c7082e080429f860b035e064c05a806700e60334133836b03a20344303856b0a9605a42af40d186ba05f412780d106ea105441a87e1063e09120e8c35d038e051c0e8803b807600d441342a3807e0a8a098c371026216b21b8c3710aa20d842a9437186de0dec2d442a38546016a1b5c267038e22743f7836b06ba040c0e8803502490dae3038193016a01cc0668267038e22741b5837108a2177a1b8c35d0a7e042c1b3831f06e10dae254822284cf071c201841104ce129c21b4267880612ac3f78077038e227405a8073019a019c0c9860b040a181c29f822309521574055803f006600f422c85ab09d620d402b839906d6099a2aec1c7113a02ac01f8033007a0be43e1810f073112ae255822288b30b9c16582e8880701cc22c840288ef00f40554459864e1e0c1d3822307ae1c42201c0b500e603340c986070402071c201856f029e1592201c89f0f060cc4388413787fe100c2de411f8382047c09b4073851201ca1bcc381085508c624484770b7d01ce05a80731056181c0e38417050a019c0c9828b06f2158401f80330abe20d42b282310f310de60c980b500e620ac1008607029e157401e81690a910dd62b8837481a303441be87d481a316b41c2855080e701cc06840b5838e226c05a436986ba0d641b142ed86f2161a0cac5a30b3e0dec2a740b58402182c10281c70169064e30582050402071c05f8193016b02d40544185830a0da20c9c60708b2088c258866f095e182c102806705120a2c0e382850cc6064c3e0827f00b200f4019883505d9064e0e38193032a0f9c080827f0f82049401980588cdf143c143878288b302fc30582050402105c1118855016a1b6c28782e508b21e0a336c3510ecd199e33382d905b61a12333c67d05ba1a4a332c00f00b1198e3ba875901821d7a176c2ed000600fc026805885db177c1cc82ec8bd317a416e85fa8c17071c1104607838e080c1104605840a03aa096c203025a136a033c1c700da019a301c7b10f6511f623e85c0846f00bc11b45ff891216e22c2c4870b0917f6095853e8bc7216c36345b181f604522cec06d0151166e25684c88b1f0cc41cc45858b7a124c2d245838b06163c16b8584848b09142a042ed8ec21d6c060878684b30954176878d04b21e521b8c3bf06ad0c761b885e3063a0db41c2860486d70dac451835686d70d5429f83be86cf0dac2c4855306ce15522c4c3810b610dae2ab85b706d616ca17dc2fb05d21dfa2b8c57106da0e142a945718a960dbc2c4456b806e02aa2a2c56b06da15c22a0c2ad08920fe229fc423040e136a27ac203084a04bc26d43718bc60c7435483710c150dd62c6855706e216ca0c2c18506ea19bc1b9866c88a300fc3eb43e988ea17f21bcc54b06f616321b1c36310b9019e0cb83e900cd0d8e228836306fa0de4303445188a20db41b8860288a317fc1c286a486d311441b486a306fe1a921b4c36d06d21a9a228c6670cc60d9c332437586ea0de4354436586161df2098c5b306ca) (q (ReplayFast.packedGroup 6 0xbc1aa8248816b11541fc40af862a0c6c1e9814c815b126c26340ab81da07ea053c1cf0869025e1078096811f083c047409b880a05e2045c1ef0a2501e620681c880ef026c43a406d81160a9c03582bd02ca027a033c5d90c1e11e424584910d3d00e61fd811f08ea134c291842a806700cc3eb403784720ae2019c067038e1b740194035806a155c2c683830b6d00d601a854b06fe155201ac3850702162a019c0330072071c265806d00ee003419080a7006e105423b803f067e00d41eb8734806b00d403c806703da12cc2fe8396814f00e420a81c70066029c26580b50251029e0e386dd00cd00de03381c70dba00da039c0730b4616142d0407380e616f424685b680e7124c2ff4037838e00e4265806d00ee089401981ab0b9e003201ac1c708ee071c01a80370086029a01bc1c7015200d401c841500ce071c0c68073015600dc05680af06360a041a080b586420492057c26d04d6089a056c28705420c6a039c067031a00d403c8039082a02b4039831f015e0d0413c831a815f019c01c841500f20634056803504fa0c6a056c281050e0c2411340a7844a08140558033009a1792039c07900ce071c1cb831d015206343b840438406089201ac12d015e037401a82dd00e612940338473019a01e40f1817102d617bc2f985d50ba20fec27a87c7075617aa01ac067043a033401c81ed038e010c05385f10216224c03b806d0242136c0a283ed006a0402053c17100e5010e039806703c607b4053804302e2175a021c06703da078c053821d0072071c0be81270216224c021863700ee01b4316812109b60514213824b019218ca053c073094a019c10e81ed038e029c05684db084e109434886af0186063405a8043028a19ec12580c9847e1b12061c06703da00e444980b582e21842056c1c7015206cc03381ed038e01dc03680b5029e1892053c07301ba02bc25284b100ce0874239803903fe11040538519015a111429b84e10a6a030406180c9023a03fc26d411d882a0fb436086b9031a04a207fc1c7036602a40558067031a01b403b84a50962087401c8415038e03fc09480b507821c0a064c067043a071c06440ad80f2019c0f683ad075602b40a1862309ea1ab2056c03900ce07b40e380ad0c3e18240858123007a0512056c17d09ea049c2e940a789be14cc0a3407381ba02bc25284b108e6033403c806703c607b408e80a70a32137c299807305ba1acc0a3863880e71a3431884410a6a106c03980ad05ce18142e3411d8d620b7434440a781ba02bc258806708e603340f181ed038e0474053813709ea05a416e85ed0d0e010c0b0865282d312c408e84730c1a1aac021867502c30db42144137826e0b74310814f0c7104de30b814f0c61029e03381ed019a12c408e80dd015e087423981c7015210ac1b7813705ba029c34341378962019c10e8473019a07b40a1868a823b0ffc1fd868a81bb12942588067043a11cc066807903d6078c0f681c702fa064409b80dd029e159a06ec06703d611cc10e84b102fa071c0f681e300f203342528191026e16dc2dd85b9087e037428c83fb007213d408e85551126048c03681d1085104762c4842a81bb07fc20c817b09be14cc0a78535083611142b380ad05ce0ea430281610a86047409180dd0aaa07040cf413782d205f40e3806703da078c0f58079019a11cc10e84b1094a064411d85bd0b32170409b82450a3208042ac812700860662122c44103fe14cc0a784450ad20eac27a85b4847710fc226813707f6165a0b4c17102d108062588067043a11cc066807903d607b42de81430b3105a6294853302fa071c03381ed03c607ac03c80cd08e6087425884a5032205a42ac85c1024e07fc2208445075616d20b4c5290a6605f40e3806703da078c0f58079019a11cc10e84b1094a0644100855b02d207fc42f84f50756154a100c5290a6605f40e3806703da078c0f58079019a11cc10e84b1094a06440938043040216cc2df81ff0756217a100c52f0a3a0fec0ccc42906fe19ca0c8c5730aee15e42b68575087a04dc226852f0a3a14542a48127008615142144169829e151a0a3c06703da07fc22080730a6a106c22280ad05ce18142e185cd09ea0eac2e5414380ce07b40e383ff06f210ac1b786ab0193029c0544043808602aa057c1c7015202bc033818d094a08740668039082a071c18880ab050e03241f6828106810326033818d00da01dc01c8415038e03fc064833a815f071c43d80af025b071c23b40af80ce12c410e8079014e0e5c18e87bc80f301e4257852680f3019c42a818d00da01e403b8039082a0e2c21081eb03da071c17287d70a4e0e3410e80ff02521c1c0a1817102d202d40a380ae82530a2c14283408173081c23840b5840604b409440af8b2a168416b85b88073033401c403b802e02e201cc03900ce071c228885500ee01b40c682a3007608040cc8395109204940198190807702bc03381eb10aa01dc133818d00da11440f681c7007602d4100814306fa1dc2100c03d0242051205ac2450b0500ee0e380ab038e019c01d8855054609fc12c8225095e00e41008451031a00f42ef8770815f0a8c03381eb10aa01dc13f826708a208ec01d803903da071c057827b04b202ac01e8033063602d425783990bbe029c12482530f3d096610e831a84ab096412a825a8547) (ReplayFast.packedGroup 6 0x52c101c8b700ad07a63a080ff0e79027602b81b9013a05f402d818b10de07a4005805d036a21044628355004507a60dc809d031605f443782831062006c00688a303ee040c0f4804b107e143c057889101821c0409181ab8a9e05c42d0409d813a06e4437805b022f0a0c08b8139027a23041f58093804a006c04941178036232c08b800b01f601f40528832813b052c0d181ab035a06e404e80250403113c02b414b8426083c1df409d8036052c08b800b1185024e02e85e10146024c04e41ff84661c9c394884f0df503e639380f90e5107960ff81e504ba1b3a0ffc1e50da107f623d87e50d2e11fc32040c1818207f41c0852a83fb16dc1bb85ac83f71dfc3c2830500910066437800b074a233c00c41f98776090c17e41f78036228c0da88310bc2091c010827283df20b41d3408390fa020c40740f583de0a3c07f829909f2140427684d1046603d43b241ef8dfe03d426784d109da1424119879c83db21c4418824683d3017c0c587bb105a20c408783a680e7028406b807283cb097c131877683730a2c0dc415182a21f6a0e2c20d112e077a0dfc0e700560d541da814683771da417f866c80d30f3403441b980b6066c0d9c04f0e0906a6186874e802b00543fc419b8516015a0c8c223063206ea0b9c78b04a61e320b6c2370369057e18082cd09dd054627c880b03c904d641480630019049623284b2813f0a2c04f40fd8926160207cc3010e5903de06f80e10076209446288a681b705bc32487b90c95030e24e84c680e3057c1de400981fa006c00485ab022e04940378071035103062aa855106e6155a04fc01d0e4902260d587e10a0501a61e787d0800f001c4454049818615f200ec1b9050e00740b986e302e61cbc0248297006205cc02d405387a60eea024c04900a60f340b68257051a216427f850b02e60d2439b404983720a0c0b98715047a05b4029835d052e09bc07b8257051a216428084d109f213b40d981731012007c4008049052e0c541ae826f061a0f3432d83d3032210ec0c6865d111201a4157860104660d641b0837b038901a645587310dea1ce406080da809303dc02983cd04ae05b4146885909f213b40a884f70092066c28084d109fe135c27d830d02e608ac034839d013d01a60cc806910161af407c86f501820b84169885705c60ac409a808881f3203438640f7850605b4029825702e606fc00886ea81130f8426184cd0a520224226409f81f20d1c194822c8113086407b80f50112027a0a8c32b056608ca09ac135042e05420f2c2ff05bd074600286d483930e6c1d8419985a206620e2c659008217d20e0c3d3110106fe0b98714837305cc39a41b382e61c120cfc46f077d05ce144817280b30a2c0d9828b033e01620d9c04f0e91007600e80528103032c0c6803d010106a61548852832f0f4c111405382e606a40dc816d0366065c0b980530e6505ee40688a501c620da0aac05f017a0fcc106405380a60a5c35f405382aa1b94029871682ab05ec38a81550dd506ee283857c82f705ec38641b982e620220d9c1730e5d067614b866482e70a14145816d036606740b982510f3105ce146817310b106ce06e828b0ea1067e14b819e835f104c45541a985061cd20cfc00f0f31067614587be81bb0374142828b0f31065e0cb87728337107420f824083330e7c13b419785161c120c9c28b1011064618d82230a0e18ea0c3c3bf00960be20c1c467062900ce0d88033111102de0f280b682f70634364417986360bda0b9c4c509ed051e41f814682db1dac14586fc82d7177c3f0831c8047008c09941698e7a1c0439580110ddd059e46487548277069c40c406b80d604ea04dc405013613042264165852e07f20b0c443080e149209dc4010376061c44c40c583520312014c15b027500260148008818b069c3e74011818a00420a1c2031029026e0dc809a825310940d781b308461ff2091c35106050426012883c80cb20bc0c18065110d03ce05f882d0de503c60a287e1077503be0d583590a05033643b800b014902ae1fd84e7085a06743f640a18df2050c3874097839a080c04781b501220bf203dc0970cf20594314807b0a4613a428d84f30c7e198424b81bf014219ec25b83fb0f0a02ac2c881e70a6218ba055c2db07bd02860e3817d0fee164407880ab043617140fc81f702de184c31785e7025207a436140978c7e025c0b785e6812f198431f853b01e619e40b2862900f6148c2748521097e05f424b81bf038a03340818109043603bc0cd81f90b8a05cc05086130cee00c4091809702ce052c1ea86ca819b059431481c50cc218fc29d80f30cf201ec29184e90a4212fc24b81bf0436066c0fc80a10c2600c4066407b8c7e198424b81bf0da6195c216842f07fa0d7433581610bce224c0e2810b00e201ec0c94161837e10b41fe866b085e22841b786770ce20fbc0b041658cf2198431f8497113219e431f8401037e146c26c817882c305b4309414d906209320a3c839009904be212812f036905161dd812f077d050e06286e6826f0c8c006412d87a20eea094c123011d048634b86990916190208fc69f0d42122c323411d8822065a080c1ab0346052a07fc2ff059a13f2076c02504d2011202cc29700b1037614b828b001d0336091814481930b0412640c3818616fc24285a2818711fc24b85a6805f)))) (q (q (ReplayFast.packedGroup 6 0x1d8c3c887930a0a145a008c3a10032050c1d2828b03720cd40a48025002e0a0c0188015013e069c0db813d08c206240e7821f039a0c5c3018045049e00443d5822f10fa03ac05f82af115a0f9405c801b00ca018c2e4401b81c205c434b80490d3100461278603062e0e941d0828b057202d400d80110d2e19fc29e806b0c55006e15c801b07961a5c2fb853d0c560dbc036869504861a3a00dc6810d05006618a81b9066a006c00a81490872005c01287fb074a0e84145805f097a00640858139021a07c40fa80b309ba033c1df805d1082082200cc1b9066a006c00a814908720e841d284bd0c06045c00b80250ff60a2c02f828301820064048818d014622240f881b509ba225a048c0a90122219412780108033052401281b9002e0a0c00a804500ae093c0948011031a1eac445801910f90046008872c80370c540dc8149002a0e940c481f1027a068c0d281a7002e00943fd83a10516017c141801b09720254223804503c2093c3d580b50e4a06ec1e680c18c8205bc2fb401b8372052400a83a5031207c409e83a105160a0c26e86030866045c0eb803f003502d60b4879680371cb400d87cb04ba1e6a00dc01b00f610f432f40b190de0e9c22e80b48137072c4534079816203a2034c4c90576044a008c069079a1db43d080110ead01ce03980790b6e125c2bf4079893203f203ac635029e186a039c5a30b4212542be406789921fd4089403783fa00dc0d540658e5a0f340f440638d1e1a6c34b853d0c560bbc15f403782621bda01ac20b116d009e055806701b605bc1a784890c9900362328469110e20c40068063055605b200dc63b0cbe189c288809a80330f140f84015851600d40cb80350286204400a81b900360cd43f5805b004a005c19b83250142035c111813b0442015c0d0813d039e0444022824f006e009c0ee8019062a03ac2758065093e0eec12182e90e61019606b80a109660ee41b381690eed009e0dc8057004a017c0138065023e049201ac01b0742005400d803500f20304039403580360e8400a805b0372006c19a80a101ae015c41d812900ea01841a1803d006a1e02060c3a500fd01d600a801b00ea10cc039c31b074a01cc3c24075802a016c00d80370082015c09481b91076035c0508017066a0c94088811f0f9206ac00c81bb0ef50186012805f002e0114123810500ee231200ac01b0742006c0dc805b004a005400b81070ff204841d2818b02fa017c087806100ba221c4678449059211b40b6401580360e840dc805b1112030405f802500be005c00d8335066e034c02b8015107604a40828083055e01d4456804502f6093c06f40c180360e8400d805b03720cdc44480cd04ea06e4049802500be083c0da407f897a060c25a4005800a22e2024c4750d3500be01781ec8037006c0dc804900b600f403f8113038e0472013c3d303720c9402d8017004d025625c84bd08d2205a024c01b01ae01fc1d180c100fe006c07f87df00b6015c0128041048e22340dc813d027220ec094812710e2088c05082c7012a012426381fa81ff030403f81b9064a115c229805b004a0104446824700ae04f4437883b02520fe41628126804f060401340df81fe1dea060c07f0746006c0dc80df0de6077c03c80c10f01037e04381ee804f21bc22b8453038a009a03fc01b01ae0e9c1e98223003604cc03c83a707a6016c3c2814b01be028428683b700fd037e06f80a100fd052e1e9831a826706e402d83a707a609d400d82230142015c0ef813d008222341d981bf062e1dec3c2836511a104a60a588b68243083444b81dc823f0c540578467009607e203fc07f11a1045e09081170d3a12543224117891e1234243864282071dec0f2854b0af605d42c540e18c1e0fa42fc40df804a037a01cc54f0b4a168c2d381950072158a06fc3b305e6093204ec30506161cea03fc23108fa16f2037c30b0e5d012601683128037016c012801b0092034c02b80e1089d012600d809d07a6045c10184c90416204c28782130092039c02b40498636088c0fd401b8372027413a805b004a017c1e981170992062c111801b0092034c03780151146040c1d1831b00ae20940aa82f90c0601fa055c11f069e1a7423c864280ff1e14033811f069e036a024c05b004a017c04e83d3022e13240dc818b050609d402480570a1a210402e81f680bf109c16a4049837209d4141805f0a1e0f4c0c5827500ae012409c81288093012c0c5802504ea0124005805d02ee06d40df813280930c6c025818b004a00c411182750036228c0f68871036a051c01f824d00fe180c29c83b307ca103c02485a3032215f42d281bd0155017e0c5801b00be228c06f81b507ee01fa08bc1170406045c100817f01a5080602d81df0372006c01e88cd10d907ee0fd877a83bf044c0dc417f81c2015a08bc1b90036037c02d8025050609d408b80d300be0054451808302fe0f940ef88ae82ff09d40dc805b0036037c08b80d300be228c089813d025301040f640df805604a204ec05b013a00940a58200813b06e404e886f01be05f40c5806f074e05fc00d80d300ae1f6405e40ff8efe03fc38740df8372006c02d8025013a21bc069805f002a2354451808301be034c02f828307ca071405e40df813a034c0dc805b11aa21bc02b80df118a044a10bc4bd08ca14b204ec09d041f) (ReplayFast.packedGroup 6 0x51c020818506460ee403b82fc80370e8c1af83230229005626487df0225000e1458283000500463d387a302a21ea2001c287062e015c0088003013e003413a80050e46180c011809f001a09d400287df008200b400a4011813e003413a80050e46000c3ef8101098e0c4c138801b0022005632e863b08fe01ea001c275000a0e8c004809f001a09d400281b90516000c00a8021004605141dd835907ce0fc4143845e8047131c1098211100d0086145828708aa1f9c0898723062e022c3da80d100e500560dc828b001a09d400284c90fe2074443981a3098e0eec09b801700b5000e1458009001a06e402a8017010e000c01d813700e1002613a83a5000b0034002800907a6119c07883a6801305240048005037200540cd801f116a0066111809b0449005614181b902920024002800d004e108c237846b110e017411281cd00690026002800d037200541e98467097212d4078814507760c4444881c106b20a0c1f383f104de0d0c3e981c5061e002200ac1b90292005409c813d000a066c143831b003e22d401180210516003404f8283100600641db814680330c6c1378723005a00bc00c4015800a066c14381490636007c45a81b9004600841458017001a027c141880304de00bc01d8113008a00540e3814680470e9c010c00d03720cdc13783a1000a066c0a4801f116a0a1c0dc8017001a027c43780f1051611ac391888700ba011401081b1034a03ec444815b004604ac054402188660c6c0b58021022d00561ad83630e41001600a83d3001a06e404f8287074e0a2c013886f01121194443814900ba00cc02184a1044206940e187e1000a00c41de82eb009600e445780a4808706e400a83d3074e21bc0068089004e1194443814900ba010a018c889006100ce0dc801507a60e9c437800d0112009c2328887029201741458283013e0124250821f04de005c4348721006605aa02ec017027a041409a88c480930034021c28304de06e40a48017002a0f4c1d3828b050e015c00f804500fe06e419a83428073028406b83670e4100561438014805f132413782bb0fba0c3a00ac28b0292015c00f8015037200bc111809b00860894102804c805f027c00680150506015c0a481b9003e0e9c017842309ba0edc026877903e207cc07b8894805f1c8c3018317015613240338113081600f4411802f11521de2017c7130e3e098438e815f0dd1005601784dd03720cd419b832f0292005c006809f002a015c00f83170c061c8c1d080ef022e0894278813d118d00d6137803480631f840184035802e21a402281c3103500c61d08070802b13240538014805f0034013402d82e6094c3c44027874203c2010c7a506161eba004c1b9051601541418421001a0eec0a283bf06b2074c025815d0012074405e80d50de6040a00dc28304a9006603d8019069e18f200cc6610cbe11d432e401583e21c2a006c1b9001a005413a834d025a110c1e8850310de0cc41928019018a119c08d83910a4e101c43980c907f100661e8834d0a0604b4437833106960c9426380c3015a127c2048217027e046c162814c802b00341e888850371003614381b9002a052400681c100320c6c00d809b044a081c10282f8803706e4010813d002e22c401d802500be006c02081b5058e091a010c1b9002e22c401d88a7010e0a2c012805f00ae039c41f81b5005a0b1c27240198372005400680190516026c0e08603062e052401880430042009c102850c8043026c0e081130fce021c26487ef03c607ac14583a70176076406880388033005400681490042006400dc041111a006c1d181290335006e1d383b50372005c458802500be0a2c02b850d01ee00d40f8889503e500660dc80150042003404387e70036070430183170292009402f8017050600bc12682b9003100be0dc80170fce068c0d68025108a0094121828b0786015a010c015001a052401080278372005c458802500be231409e832500822234123802f058a02c41da828b0a1900860dc81490506003400a87e7002e22c415c803b004a017c45381b5010e006c0e08603062e0084126801980321154156818e80330a2c00c8738804300340dc80150fce044c00d81c10c060c5c0a480171162009402f832501320b14058818f08aa0a2c28683b7004e11243e581e703b603440ca401b8372005400681c100d100661d383b30155004604e80f8801b06e419a8149004a017c00b83a1074a1fec0068011015e0c6c2338145003210e403f8143012e01840fc883f0fe500660068149002206e400a83a1074a005c01287fb0636119c0d381a30312087c03f81d500c207e408f80788023052400680110372005c01287fb00be0e8414581b900ae061c2358887058208dc41f82f6802306e400a8149001a005c01287fb074a0e84145833500be0a0c19281a5034604f42308189000a004410f80570032061c235888703c20b0417b804b00361ce4037872480370e84145807500361d0c1e6872c80370a2c1e787248033038c05b401183e207d40088083018e0f12008c1f503e20ae446980cf05f2220c2ee400d862a06e419a8011029210e41d080190286085400b80250ff60e94145832700be0a0c11284b3001a119400580fb020e221c0da82c510ca0ab412782af0572024c01080bf01b2006c0dd81ff02461d8a00dc0f503fe)) (q (ReplayFast.packedGroup 5 0x10401f82c10fce044444383e510f9008e016804f0e19000614883c9003200a40048011005a013c45987ff0fd213e440584ff0a1613b426a8229004e1ccc435829b04661adc35a86ed00020ca4195839b02ae0724011819905c2054c16784e30a6900c601681b3000e0a2c018402b80561aea019c289104100c600a86e0805300b4019801b802a1d1a00cc015005e01640184011852e004402b4015800e011c14b819a80230a2c003400b8052001a004c287000f0a5c01b800f0ea21dcc01c8035000e1e0c144802d002e0a5c01b800f002a118c0b18011031a032c0048108800f00ec3c18289005e00b400a82690212223416382c10032002c0038333056d006601682970f06005401b800f08c6058c00b801905120504017801b02ce0ae405481590c2e0e1c4534011852e00dc0178011062a059c15c801b02b2185201dc3c90037006c01640398ee600d445d8783051200dc01c81670eaa0a4c01b86df10d500e6017802d0512002c19c8006806f00bc3cc403582ca00c638a802f80620a5c01680030db200ba019c04f0df900c6140801d005e00c42ed802c80630a0c01682850ffe09941a2874505220f2445e8482805f0a5c1428056805b00b41428808805b00b43cc828b0e2a00b60c9819c80530a5c001828b0e6d009e37582b50e5d008e1148023078d004600887c480471f8c27b4013818e06ba003c18d01960204003400b8026032c0c681190226002c01e807c8043007438e401b802a118c3e64019828203b200ac01d0f590046183876a801b007438d400985920a7c04240058ea6000e0dc8003001a027c002833100110016006809f0ef2000c1e8819b000a006413a886f050e06e4014832d066202c400a8010803305740cf401581ca0b0c0bc4011866206d408d88a6800b000c0dc800d013e0cc4002800983821de2002c00307a200140dc833100110016001819b001a027c13a83d110de0a1c0dc801508960cc400281c1065a052400f814100320584204804d108e163c127845708a60fe404382ad055e004200cc0030336003413a83d110de0a1c0dc8149028200141988315002e00540e0881f00520a2c02983bf097610c41c48869025e023c16580a3011a035c07982fa800b0054001819b001a027c14381b905160524301831700461de40a083d105160cc422a87e7000a1b2404587b5006d00560dc800307a22212002c33107a2221429384a3027e044a001c09f001a09d4001800508b61de2001c1b904ea001400183a5074600260a1801880070a2c0018009013e003413a80050372016c00b8057002a1c8400d83a3027204f400f88b5002a005c43788c5107e) (q (ReplayFast.packedGroup 3 0x1413f80010dc500160008004800f001c000c00104fe1cd413e800180021afa003c0050012000c0078285000d0026145800280030a2c00087b6800f00043c7400580021d32001c7250003002c0168003009e002401680030ffe0a4400083c9053a13fc285800d04d20d4a001c0150066006c0d48291000200b41e4801d09061d2c27f802504d2142c11a40018002001414b80070006037439b4005852e000400a8005000d000600c8229005a0f24148802f003a00240188011009e22cc01587e909f213fc27b850b0002008c009839b075e09dc1a286f5005a001c0c6801f002e09d401782d3052a008439d881d049a) (ReplayFast.packedGroup 0 0x6000400340038e6a09f4001400180a2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13070 : (runProg 6 (evenMask 217) (s13070,get4 s13070 0) p13070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h24 h38 h44 h72 h80 h85 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u18 := (R u24 (R u22 (R u21 Z1096 21) 22) 24)
  have u30 := (R u24 (R u22 (R u21 Z1097 21) 22) 24)
  have u6 := (R u24 (R u22 (R u21 Z1098 21) 22) 24)
  have u54 := (R u24 (R u22 (R u21 Z1099 21) 22) 24)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s13070 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u91 Z1580 91),(R u57 Z2950 57),Z5404⟩,⟨Z508,(R u102 (R u101 Z1936 101) 102),Z3272,Z5799⟩,⟨(R Z878 u85 85),Z2438,Z3696,(R (R Z6942 u6 6) u80 80)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z2665,Z5145,(R (R (R Z7714 u30 30) u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1653 u80 80) u88 88),(R u121 (R u91 Z3029 91) 121),Z5582⟩,⟨(R Z590 u44 44),(R u102 Z2048 102),Z3297,Z5852⟩,⟨(R u91 Z964 91),(R u121 Z2523 121),Z3863,(R Z7005 u6 6)⟩,⟨(R u91 Z1378 91),(R u102 Z2791 102),Z5174,Z7765⟩⟩,⟨⟨(R u72 Z186 72),Z1786,(R u57 Z3118 57),Z5734⟩,⟨Z675,Z2207,Z3339,(R Z6176 u80 80)⟩,⟨Z1031,Z2592,Z5066,(R Z7027 u6 6)⟩,⟨(R u27 Z1403 27),(R Z2857 u103 103),Z5192,(R (R Z7822 u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z441 65),Z1834,Z3233,Z5773⟩,⟨Z764,(R Z2351 u38 38),Z3591,(R (R Z6887 u6 6) u18 18)⟩,⟨(R (R Z1196 u85 85) u88 88),Z2649,Z5106,(R (R Z7440 u30 30) u80 80)⟩,⟨(R Z1499 u85 85),(R u57 Z2929 57),Z5377,(R Z1499 u85 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u91 Z1590 91),(R u121 Z2974 121),Z5410⟩,⟨(R u27 Z518 27),(R u102 (R u101 Z1940 101) 102),Z3276,Z5811⟩,⟨Z923,Z2445,Z3749,(R (R (R Z6956 u6 6) u18 18) u54 54)⟩,⟨Z1344,Z2681,Z5152,Z7733⟩⟩,⟨⟨(R u65 Z126 65),(R u37 (R u1 Z1666 1) 37),(R Z3073 u44 44),Z5616⟩,⟨(R (R Z614 u80 80) u108 108),(R u121 Z2093 121),Z3305,Z5863⟩,⟨(R u91 Z973 91),Z2544,Z3873,(R Z7011 u6 6)⟩,⟨(R u91 Z1385 91),Z2806,Z5178,(R (R Z7777 u44 44) u108 108)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z1814 u97 97) u103 103),(R (R Z3155 u109 109) u117 117),Z5750⟩,⟨Z704,(R Z2219 u108 108),Z3432,(R (R (R Z6642 u44 44) u54 54) u108 108)⟩,⟨(R Z1038 u88 88),Z2600,Z5076,(R Z7134 u54 54)⟩,⟨(R u91 Z1424 91),(R u24 Z2869 24),Z5294,(R (R (R Z7827 u44 44) u54 54) u108 108)⟩⟩,⟨⟨Z459,Z1854,Z3246,Z5777⟩,⟨(R Z771 u80 80),Z2388,Z3619,(R Z6908 u6 6)⟩,⟨(R u24 (R u22 Z1202 22) 24),Z2653,Z5113,(R (R (R Z7469 u44 44) u80 80) u108 108)⟩,⟨Z1533,(R u121 Z2933 121),Z5383,Z1533⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u91 Z1597 91),(R u121 Z2979 121),Z5417⟩,⟨(R u91 Z548 91),(R u37 Z1961 37),Z3280,Z5837⟩,⟨(R Z930 u86 86),Z2464,Z3824,(R (R Z6988 u6 6) u30 30)⟩,⟨Z1352,Z2695,Z5156,Z7742⟩⟩,⟨⟨Z141,Z1726,Z3096,Z5676⟩,⟨Z647,Z2122,Z3310,Z5869⟩,⟨(R u91 Z982 91),Z2580,Z3879,(R (R (R Z7017 u6 6) u44 44) u108 108)⟩,⟨(R u91 Z1390 91),Z2830,Z5183,(R (R Z7797 u44 44) u108 108)⟩⟩,⟨⟨(R u72 Z383 72),Z1819,(R (R Z3184 u30 30) u54 54),Z5755⟩,⟨(R Z720 u80 80),(R u37 Z2284 37),Z3475,(R Z6835 u30 30)⟩,⟨(R u22 (R u21 Z1046 21) 22),Z2630,Z5082,(R (R (R Z7155 u44 44) u54 54) u108 108)⟩,⟨(R u91 Z1428 91),Z2886,Z5331,Z7839⟩⟩,⟨⟨Z495,Z1867,Z3260,Z5782⟩,⟨Z793,Z2415,Z3642,(R Z6916 u6 6)⟩,⟨(R u24 (R u22 Z1214 22) 24),Z2657,Z5133,(R (R (R Z7548 u18 18) u44 44) u108 108)⟩,⟨(R Z1548 u86 86),(R u121 Z2939 121),Z5388,(R Z1548 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u24 Z1626 24),(R u57 (R u27 Z3003 27) 57),Z5557⟩,⟨(R u91 Z557 91),(R (R Z2033 u8 8) u38 38),Z3284,Z5848⟩,⟨(R Z934 u86 86),(R (R Z2486 u80 80) u108 108),Z3858,(R Z7001 u6 6)⟩,⟨Z1357,Z2699,Z5163,(R (R (R Z7751 u44 44) u54 54) u108 108)⟩⟩,⟨⟨(R u72 Z178 72),Z1752,(R Z3102 u108 108),Z5703⟩,⟨(R (R Z668 u69 69) u109 109),(R Z2165 u108 108),Z3314,(R (R Z6044 u6 6) u80 80)⟩,⟨Z1018,Z2588,Z4914,(R (R (R Z7021 u6 6) u44 44) u108 108)⟩,⟨(R u27 Z1395 27),Z2850,Z5188,(R (R Z7802 u44 44) u108 108)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z1825,Z3198,Z5769⟩,⟨Z724,Z2342,Z3564,Z6848⟩,⟨(R u24 Z1158 24),Z2644,Z5086,(R Z7343 u30 30)⟩,⟨(R Z1470 u30 30),Z2897,Z5366,(R Z1470 u30 30)⟩⟩,⟨⟨Z501,(R u102 (R u101 Z1932 101) 102),Z3268,Z5787⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z2432 u103 103) u109 109),Z3690,(R (R (R Z6935 u6 6) u30 30) u80 80)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z2661,Z5137,(R (R (R Z7698 u30 30) u44 44) u108 108)⟩,⟨(R u27 Z1558 27),(R u121 Z2945 121),Z5400,(R u27 Z1558 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u91 Z1584 91),(R u57 Z2952 57),Z5405⟩,⟨Z509,(R u102 (R u101 Z1937 101) 102),Z3273,Z5800⟩,⟨Z911,Z2439,Z3716,(R (R Z6944 u6 6) u80 80)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z2666,Z5148,(R (R (R (R Z7715 u30 30) u44 44) u54 54) u108 108)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1656 u80 80) u88 88),(R u121 (R u91 Z3038 91) 121),Z5584⟩,⟨Z593,(R u72 Z2056 72),Z3299,Z5853⟩,⟨(R u91 Z967 91),(R u121 Z2529 121),Z3864,(R Z7008 u6 6)⟩,⟨(R u91 Z1379 91),(R u102 Z2793 102),Z5175,(R (R Z7769 u44 44) u108 108)⟩⟩,⟨⟨Z187,Z1799,(R u121 Z3132 121),Z5735⟩,⟨Z678,Z2209,Z3341,(R (R Z6308 u30 30) u80 80)⟩,⟨Z1035,Z2593,Z5069,(R Z7033 u6 6)⟩,⟨(R u91 Z1421 91),(R (R Z2858 u103 103) u117 117),Z5233,(R (R Z7823 u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z447 65),Z1837,Z3234,Z5774⟩,⟨Z765,(R Z2353 u38 38),Z3596,(R (R (R Z6894 u6 6) u44 44) u108 108)⟩,⟨(R (R Z1197 u85 85) u88 88),Z2650,Z5108,(R Z7445 u80 80)⟩,⟨Z1527,(R u121 Z2930 121),Z5378,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u91 Z1591 91),(R u121 Z2975 121),Z5412⟩,⟨(R u27 Z522 27),(R u102 (R u101 Z1941 101) 102),Z3277,Z5812⟩,⟨Z924,Z2449,Z3756,(R (R Z6983 u6 6) u30 30)⟩,⟨Z1347,Z2684,Z5153,(R (R Z7734 u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z127 65),(R u37 (R u1 Z1672 1) 37),Z3074,Z5634⟩,⟨(R (R Z616 u80 80) u108 108),(R u121 Z2106 121),Z3306,Z5864⟩,⟨(R u91 Z977 91),Z2555,Z3874,(R Z7012 u6 6)⟩,⟨(R u91 Z1387 91),Z2811,Z5179,(R (R Z7778 u44 44) u108 108)⟩⟩,⟨⟨(R u72 Z334 72),(R Z1815 u97 97),Z3158,Z5751⟩,⟨Z714,(R Z2221 u108 108),Z3437,(R (R Z6652 u44 44) u108 108)⟩,⟨(R Z1040 u88 88),Z2621,Z5078,(R (R Z7138 u44 44) u108 108)⟩,⟨(R u91 Z1425 91),(R u24 Z2877 24),Z5305,(R (R Z7829 u44 44) u108 108)⟩⟩,⟨⟨Z475,Z1857,Z3251,Z5778⟩,⟨(R Z773 u80 80),Z2389,Z3620,(R (R (R Z6910 u6 6) u44 44) u108 108)⟩,⟨(R u24 (R u22 Z1205 22) 24),Z2654,Z5128,(R (R (R (R Z7471 u44 44) u54 54) u80 80) u108 108)⟩,⟨Z1538,(R u121 Z2934 121),Z5385,Z1538⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u91 Z1598 91),(R u121 Z2980 121),Z5550⟩,⟨(R u91 Z550 91),(R u37 Z1962 37),Z3281,Z5841⟩,⟨(R Z931 u86 86),(R Z2482 u108 108),Z3833,(R Z6992 u6 6)⟩,⟨Z1354,Z2696,Z5159,Z7743⟩⟩,⟨⟨(R u72 Z172 72),(R Z1733 u38 38),(R Z3099 u108 108),Z5685⟩,⟨Z650,Z2134,Z3311,Z5871⟩,⟨Z985,Z2582,Z3880,(R (R (R Z7018 u6 6) u44 44) u108 108)⟩,⟨(R u91 Z1391 91),Z2837,Z5184,(R (R Z7798 u44 44) u108 108)⟩⟩,⟨⟨(R u72 Z386 72),Z1821,Z3186,Z5757⟩,⟨(R Z721 u80 80),(R u37 Z2285 37),Z3515,Z6839⟩,⟨(R u21 (R Z1068 u5 5) 21),Z2632,Z5083,(R (R Z7156 u44 44) u108 108)⟩,⟨(R u91 Z1429 91),Z2887,Z5338,(R u91 Z1429 91)⟩⟩,⟨⟨Z497,(R Z1870 u108 108),Z3264,Z5783⟩,⟨Z796,Z2427,Z3661,(R (R Z6921 u6 6) u30 30)⟩,⟨(R u24 (R u22 Z1216 22) 24),Z2658,Z5134,(R (R (R (R Z7549 u18 18) u44 44) u54 54) u108 108)⟩,⟨(R Z1550 u86 86),(R u121 Z2940 121),Z5389,(R Z1550 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1629 u30 30),(R u57 (R u27 Z3012 27) 57),Z5568⟩,⟨(R u91 Z558 91),(R (R Z2034 u8 8) u38 38),Z3291,Z5849⟩,⟨(R Z935 u86 86),(R (R Z2487 u80 80) u108 108),Z3859,(R (R (R Z7002 u6 6) u44 44) u108 108)⟩,⟨(R u27 Z1365 27),(R u37 (R u21 Z2716 21) 37),Z5165,(R (R Z7753 u44 44) u108 108)⟩⟩,⟨⟨Z181,(R Z1762 u97 97),(R Z3103 u108 108),Z5710⟩,⟨(R (R Z669 u69 69) u109 109),(R Z2169 u108 108),Z3315,(R Z6068 u6 6)⟩,⟨Z1019,Z2589,Z5020,(R Z7022 u6 6)⟩,⟨(R u27 Z1398 27),(R (R Z2853 u103 103) u117 117),Z5189,(R (R Z7818 u44 44) u108 108)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z1828,Z3199,Z5770⟩,⟨Z728,Z2345,Z3570,Z6852⟩,⟨Z1193,Z2645,Z5087,(R Z7349 u30 30)⟩,⟨Z1483,Z2899,Z5370,Z1483⟩⟩,⟨⟨Z505,(R u102 (R u101 Z1933 101) 102),Z3269,Z5788⟩,⟨(R u65 Z859 65),(R Z2433 u103 103),Z3691,(R (R Z6938 u6 6) u80 80)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z2662,Z5138,(R (R (R Z7705 u30 30) u44 44) u108 108)⟩,⟨(R u27 Z1559 27),(R u57 Z2947 57),Z5401,(R u27 Z1559 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u91 Z1585 91),(R u57 Z2953 57),Z5408⟩,⟨Z510,(R u102 (R u101 Z1938 101) 102),Z3274,Z5805⟩,⟨Z913,Z2443,Z3743,(R (R (R (R Z6952 u6 6) u18 18) u44 44) u108 108)⟩,⟨(R (R Z1329 u18 18) u30 30),Z2667,Z5150,(R (R (R Z7717 u30 30) u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1657 u80 80) u88 88),(R u121 (R u91 Z3040 91) 121),Z5586⟩,⟨Z605,(R u72 Z2057 72),Z3300,Z5854⟩,⟨(R u91 Z970 91),(R (R Z2537 u97 97) u117 117),Z3866,(R (R (R Z7009 u6 6) u44 44) u108 108)⟩,⟨(R u91 Z1380 91),(R u102 Z2796 102),Z5176,Z7772⟩⟩,⟨⟨Z191,Z1811,(R u121 Z3138 121),Z5736⟩,⟨Z684,Z2211,Z3382,(R (R Z6576 u44 44) u108 108)⟩,⟨(R Z1036 u88 88),Z2594,Z5072,(R (R Z7034 u6 6) u54 54)⟩,⟨(R u91 Z1422 91),Z2859,Z5276,(R (R (R Z7824 u44 44) u54 54) u108 108)⟩⟩,⟨⟨(R u65 Z450 65),Z1848,Z3239,Z5775⟩,⟨Z768,(R Z2378 u109 109),Z3613,(R (R Z6898 u6 6) u54 54)⟩,⟨(R (R Z1198 u85 85) u88 88),Z2651,Z5109,(R Z7447 u80 80)⟩,⟨Z1529,(R u121 Z2931 121),Z5379,Z1529⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R u91 Z1592 91),(R u121 Z2976 121),Z5413⟩,⟨(R u91 Z541 91),(R u37 Z1959 37),Z3278,Z5813⟩,⟨Z925,Z2450,Z3769,(R (R (R (R Z6985 u6 6) u30 30) u44 44) u108 108)⟩,⟨Z1350,Z2688,Z5154,Z7737⟩⟩,⟨⟨(R u65 Z129 65),(R u37 (R u1 Z1678 1) 37),(R Z3075 u44 44),Z5670⟩,⟨Z618,(R (R Z2112 u97 97) u109 109),Z3308,Z5866⟩,⟨(R u91 Z979 91),Z2571,Z3875,(R Z7015 u6 6)⟩,⟨(R u91 Z1388 91),Z2815,Z5180,(R (R (R Z7779 u44 44) u54 54) u108 108)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z1817 u97 97) u103 103),(R (R Z3180 u30 30) u54 54),Z5752⟩,⟨(R Z718 u80 80),(R u37 Z2278 37),Z3439,Z6676⟩,⟨(R Z1041 u88 88),Z2626,Z5079,(R (R Z7145 u44 44) u108 108)⟩,⟨(R u91 Z1426 91),(R u24 Z2878 24),Z5308,(R (R (R Z7830 u44 44) u54 54) u108 108)⟩⟩,⟨⟨Z488,Z1863,Z3252,Z5779⟩,⟨Z780,Z2392,Z3633,(R Z6911 u6 6)⟩,⟨(R u24 Z1206 24),Z2655,Z5129,(R Z7485 u80 80)⟩,⟨Z1539,(R u121 Z2936 121),Z5386,Z1539⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1606,(R u121 Z2981 121),Z5552⟩,⟨(R u91 Z554 91),(R u37 Z1971 37),Z3282,Z5843⟩,⟨(R Z932 u86 86),(R (R Z2483 u80 80) u108 108),Z3841,(R (R (R Z6994 u6 6) u44 44) u108 108)⟩,⟨Z1355,Z2697,Z5161,Z7744⟩⟩,⟨⟨Z175,(R Z1734 u38 38),Z3100,Z5689⟩,⟨(R Z665 u69 69),Z2135,Z3312,(R Z6033 u6 6)⟩,⟨(R u24 Z1007 24),Z2585,Z3881,(R (R (R (R Z7019 u6 6) u44 44) u54 54) u108 108)⟩,⟨(R u91 Z1393 91),Z2839,Z5185,(R (R Z7799 u44 44) u108 108)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z1822,Z3193,Z5759⟩,⟨Z722,(R u37 Z2291 37),Z3519,Z6840⟩,⟨(R u24 (R u21 Z1151 21) 24),Z2639,Z5084,(R (R (R Z7275 u44 44) u54 54) u108 108)⟩,⟨(R u91 Z1430 91),Z2890,Z5354,(R u91 Z1430 91)⟩⟩,⟨⟨Z498,(R u37 Z1879 37),Z3265,Z5784⟩,⟨(R Z801 u8 8),(R (R Z2429 u103 103) u109 109),Z3663,(R (R (R Z6925 u6 6) u44 44) u108 108)⟩,⟨(R u24 Z1219 24),Z2659,Z5135,(R Z7691 u30 30)⟩,⟨(R Z1552 u86 86),(R u121 Z2942 121),Z5398,(R Z1552 u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1636,(R u57 (R u27 Z3014 27) 57),Z5570⟩,⟨Z560,(R (R Z2035 u8 8) u38 38),Z3293,Z5850⟩,⟨Z936,Z2511,Z3860,(R Z7003 u6 6)⟩,⟨(R u27 Z1372 27),(R u37 (R u21 Z2719 21) 37),Z5171,Z7754⟩⟩,⟨⟨(R u72 Z184 72),Z1765,(R u57 Z3106 57),Z5714⟩,⟨(R (R Z670 u69 69) u109 109),(R Z2194 u44 44),Z3316,(R (R (R Z6073 u6 6) u44 44) u108 108)⟩,⟨Z1029,Z2590,Z5038,(R Z7023 u6 6)⟩,⟨(R u27 Z1400 27),(R (R Z2855 u103 103) u117 117),Z5190,(R (R Z7819 u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z434 65),Z1830,Z3202,Z5771⟩,⟨Z737,Z2348,Z3572,Z6859⟩,⟨Z1194,Z2647,Z5103,(R (R Z7379 u44 44) u108 108)⟩,⟨(R Z1494 u85 85),(R Z2911 u88 88),Z5372,(R Z1494 u85 85)⟩⟩,⟨⟨Z506,(R u102 (R u101 Z1934 101) 102),Z3270,Z5796⟩,⟨(R u65 Z866 65),(R (R Z2434 u103 103) u109 109),Z3692,(R (R (R (R Z6939 u6 6) u44 44) u80 80) u108 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z2663,Z5141,(R (R (R Z7712 u30 30) u44 44) u108 108)⟩,⟨(R u27 Z1565 27),(R u57 Z2948 57),Z5402,(R u27 Z1565 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u91 Z1586 91),(R u121 Z2973 121),Z5409⟩,⟨Z511,(R u102 (R u101 Z1939 101) 102),Z3275,Z5807⟩,⟨Z918,Z2444,Z3746,(R (R Z6953 u6 6) u18 18)⟩,⟨(R Z1331 u18 18),Z2674,Z5151,(R Z7719 u30 30)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1658 u80 80) u88 88),(R u121 (R u91 Z3041 91) 121),Z5610⟩,⟨(R Z612 u80 80),(R u57 Z2067 57),Z3303,Z5857⟩,⟨(R u91 Z971 91),Z2541,Z3868,(R Z7010 u6 6)⟩,⟨(R u91 Z1381 91),(R (R Z2801 u86 86) u117 117),Z5177,(R (R Z7776 u44 44) u108 108)⟩⟩,⟨⟨Z300,(R (R Z1813 u97 97) u103 103),(R u121 Z3144 121),Z5737⟩,⟨Z703,Z2214,Z3390,(R (R Z6640 u44 44) u108 108)⟩,⟨(R Z1037 u88 88),Z2597,Z5074,(R (R (R Z7075 u44 44) u80 80) u108 108)⟩,⟨(R u91 Z1423 91),Z2865,Z5281,(R (R Z7826 u44 44) u108 108)⟩⟩,⟨⟨Z455,Z1851,Z3245,Z5776⟩,⟨Z770,Z2382,Z3616,(R (R Z6906 u6 6) u30 30)⟩,⟨(R Z1199 u88 88),Z2652,Z5111,(R (R (R Z7468 u44 44) u80 80) u108 108)⟩,⟨Z1532,(R u121 Z2932 121),Z5381,Z1532⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u91 Z1596 91),(R u121 Z2978 121),Z5415⟩,⟨(R u91 Z544 91),(R u37 Z1960 37),Z3279,Z5819⟩,⟨Z929,Z2451,Z3823,(R (R Z6986 u6 6) u30 30)⟩,⟨Z1351,Z2694,Z5155,(R (R Z7741 u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z130 65),Z1712,(R Z3077 u44 44),Z5671⟩,⟨Z621,Z2117,Z3309,Z5868⟩,⟨(R u91 Z980 91),Z2574,Z3876,(R (R (R Z7016 u6 6) u44 44) u108 108)⟩,⟨(R u91 Z1389 91),Z2829,Z5181,Z7783⟩⟩,⟨⟨(R u72 Z380 72),Z1818,(R (R Z3182 u30 30) u54 54),Z5754⟩,⟨(R Z719 u80 80),(R u37 Z2281 37),Z3470,(R Z6829 u30 30)⟩,⟨(R u22 (R u21 Z1044 21) 22),Z2627,Z5081,(R (R Z7152 u44 44) u108 108)⟩,⟨(R u91 Z1427 91),(R u24 Z2879 24),Z5312,(R (R (R Z7831 u44 44) u54 54) u108 108)⟩⟩,⟨⟨Z491,(R Z1865 u108 108),Z3257,Z5780⟩,⟨Z783,Z2401,Z3637,(R Z6913 u6 6)⟩,⟨(R u24 (R u22 Z1212 22) 24),Z2656,Z5132,(R (R Z7528 u18 18) u54 54)⟩,⟨Z1545,(R u121 Z2937 121),Z5387,Z1545⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u24 Z1623 24),(R u121 Z2982 121),Z5555⟩,⟨(R u91 Z555 91),Z2011,Z3283,Z5847⟩,⟨Z933,(R Z2485 u80 80),Z3854,(R (R Z6998 u6 6) u54 54)⟩,⟨Z1356,Z2698,Z5162,(R (R Z7750 u44 44) u108 108)⟩⟩,⟨⟨Z176,(R Z1735 u38 38),(R Z3101 u108 108),Z5700⟩,⟨(R (R Z666 u69 69) u109 109),(R Z2164 u108 108),Z3313,(R Z6035 u6 6)⟩,⟨(R Z1013 u18 18),Z2586,Z3882,(R (R (R Z7020 u6 6) u44 44) u108 108)⟩,⟨Z1394,Z2841,Z5187,(R (R (R Z7800 u44 44) u54 54) u108 108)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z1824,Z3195,Z5760⟩,⟨(R Z723 u80 80),Z2341,Z3550,Z6844⟩,⟨(R u24 (R u21 Z1152 21) 24),Z2642,Z5085,Z7289⟩,⟨Z1446,Z2896,Z5361,Z1446⟩⟩,⟨⟨Z499,(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3267,Z5785⟩,⟨(R Z803 u8 8),(R (R Z2430 u103 103) u109 109),Z3689,(R Z6931 u6 6)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z2660,Z5136,(R Z7693 u30 30)⟩,⟨(R u27 Z1554 27),(R u121 Z2944 121),Z5399,(R u27 Z1554 27)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1645,(R u57 (R u27 Z3015 27) 57),Z5579⟩,⟨(R Z589 u44 44),(R (R Z2037 u8 8) u38 38),Z3294,Z5851⟩,⟨(R u27 Z941 27),(R u121 Z2516 121),Z3861,(R Z7004 u6 6)⟩,⟨(R u27 Z1377 27),(R u37 (R u21 Z2720 21) 37),Z5172,(R Z7763 u54 54)⟩⟩,⟨⟨(R u72 Z185 72),Z1773,(R u57 Z3112 57),Z5716⟩,⟨Z671,(R Z2195 u44 44),Z3337,(R (R (R Z6074 u6 6) u44 44) u108 108)⟩,⟨Z1030,Z2591,Z5065,(R Z7026 u6 6)⟩,⟨(R u27 Z1401 27),(R (R Z2856 u103 103) u117 117),Z5191,(R (R (R Z7820 u44 44) u54 54) u108 108)⟩⟩,⟨⟨(R u65 Z437 65),Z1831,Z3207,Z5772⟩,⟨Z761,(R Z2350 u38 38),Z3589,(R (R (R Z6866 u44 44) u54 54) u108 108)⟩,⟨(R (R Z1195 u85 85) u88 88),Z2648,Z5105,(R (R Z7434 u30 30) u80 80)⟩,⟨(R Z1495 u85 85),(R u57 Z2915 57),Z5376,(R Z1495 u85 85)⟩⟩,⟨⟨Z507,(R u102 (R u101 Z1935 101) 102),Z3271,Z5798⟩,⟨(R u65 Z872 65),Z2437,Z3694,(R (R Z6941 u6 6) u80 80)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z2664,Z5144,(R (R (R Z7713 u30 30) u44 44) u108 108)⟩,⟨(R u27 Z1566 27),(R u57 Z2949 57),Z5403,(R u27 Z1566 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13070 ok13070)
